// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use core_algebra::{AlgebraicField, Nat, SupportsNatConversions, SupportsU64Conversions};
use runtime_algebra::{
    gf2_128::{Gf2_128, Gf2_128Field},
    p256::{P256Element, P256Field},
    RuntimeNat,
};

use crate::{attribute::RequestedAttribute, concrete::builder::AssignmentBuilder};

const TIMESTAMP_BYTES: usize = 20;
const V7_ID_BYTES: usize = 32;
const V7_VALUE_BYTES: usize = 64;
const V6_ATTRIBUTE_BYTES: usize = 96;
const ELEMENT_VALUE: &[u8] = b"elementValue";

pub(crate) fn public_inputs_fit(version: usize, attrs: &[RequestedAttribute], now: &str) -> bool {
    now.len() <= TIMESTAMP_BYTES
        && attrs.iter().all(|attr| {
            let id_len = attr.id.len();
            let value_len = attr.cbor_value.len();
            // All supported identifiers fit into a CBOR text string with a one-
            // or two-byte header.
            if id_len >= V6_ATTRIBUTE_BYTES {
                return false;
            }
            let encoded_id_len = id_len + if id_len < 24 { 1 } else { 2 };
            if version >= 7 {
                encoded_id_len <= V7_ID_BYTES && value_len <= V7_VALUE_BYTES
            } else {
                let prefix_len = encoded_id_len + 1 + ELEMENT_VALUE.len();
                prefix_len <= V6_ATTRIBUTE_BYTES && value_len <= V6_ATTRIBUTE_BYTES - prefix_len
            }
        })
}

fn push_legacy_input_attrs(
    builder: &mut AssignmentBuilder<'_, Gf2_128Field>,
    version: usize,
    attrs: &[RequestedAttribute],
) {
    let zero = builder.field.zero();
    for la in attrs {
        if version >= 7 {
            let mut vbuf = Vec::with_capacity(3 + la.id.len());
            mdoc_zk_circuits::cbor::encode_cbor_string_into(&la.id, &mut vbuf);

            builder.push_raw_bytes(&vbuf);
            builder.push_pad(zero, (V7_ID_BYTES - vbuf.len()) * 8);

            let val_slice = &la.cbor_value;
            builder.push_raw_bytes(val_slice);
            builder.push_pad(zero, (V7_VALUE_BYTES - val_slice.len()) * 8);

            builder.push_bits_len((1 + 17 + 1 + la.id.len()) as u64, 8);
            builder.push_bits_len((la.cbor_value.len() + 12 + 1) as u64, 8);
        } else {
            let mut vbuf = Vec::new();
            mdoc_zk_circuits::cbor::encode_cbor_string_into(&la.id, &mut vbuf);
            mdoc_zk_circuits::cbor::encode_cbor_string_into(ELEMENT_VALUE, &mut vbuf);
            vbuf.extend_from_slice(&la.cbor_value);

            let len = vbuf.len();
            builder.push_raw_bytes(&vbuf);
            builder.push_pad(zero, (V6_ATTRIBUTE_BYTES - len) * 8);
            builder.push_bits_len(len as u64, 8);
        }
    }
}

pub fn push_legacy_input_hash(
    gf2: &Gf2_128Field,
    version: usize,
    attrs: &[RequestedAttribute],
    now_bytes: &[u8],
    macs: &[u128; 6],
    av: u128,
) -> Vec<Gf2_128> {
    let mut builder = AssignmentBuilder::new(gf2);
    builder.push_elt(&gf2.one());
    push_legacy_input_attrs(&mut builder, version, attrs);

    builder.push_raw_bytes(now_bytes);
    builder.push_pad(
        Gf2_128::from(2u128),
        (TIMESTAMP_BYTES - now_bytes.len()) * 8,
    );

    for &m in macs {
        builder.push_u128(m);
    }
    builder.push_u128(av);
    builder.into_inner()
}

pub fn push_legacy_input_sig<N: Nat<4>>(
    p256: &P256Field,
    pk_x_elt: P256Element,
    pk_y_elt: P256Element,
    device_sig_e: &N,
    macs: &[u128; 6],
    av: u128,
) -> Vec<P256Element> {
    let mut builder = AssignmentBuilder::new(p256);
    builder.push_elt(&p256.u64_to_element(1));
    builder.push_elt(&pk_x_elt);
    builder.push_elt(&pk_y_elt);

    // The full SHA-256 digest may exceed the P-256 base field modulus.
    let digest = <RuntimeNat<4> as Nat<4>>::from_limbs(&device_sig_e.to_limbs());
    builder.push_elt(&p256.reduce_nat(&digest));

    for &m in macs {
        builder.push_bits_len(m as u64, 64);
        builder.push_bits_len((m >> 64) as u64, 64);
    }
    builder.push_bits_len(av as u64, 64);
    builder.push_bits_len((av >> 64) as u64, 64);

    builder.into_inner()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_public_input_limits_match_circuit_encoding() {
        let mut attr = RequestedAttribute {
            namespace_id: Vec::new(),
            id: vec![b'a'; 30],
            cbor_value: vec![0; 64],
        };
        let now = "2026-12-01T00:00:00Z";
        assert!(public_inputs_fit(7, std::slice::from_ref(&attr), now));
        attr.id.push(b'a');
        assert!(!public_inputs_fit(7, std::slice::from_ref(&attr), now));
        attr.id.pop();
        attr.cbor_value.push(0);
        assert!(!public_inputs_fit(7, std::slice::from_ref(&attr), now));
        attr.cbor_value.truncate(51);
        assert!(public_inputs_fit(6, std::slice::from_ref(&attr), now));
        attr.cbor_value.push(0);
        assert!(!public_inputs_fit(6, std::slice::from_ref(&attr), now));
        assert!(!public_inputs_fit(7, &[], "2026-12-01T00:00:00.0Z"));
    }

    #[test]
    fn legacy_digest_encoding_reduces_modulo_the_field_prime() {
        let p256 = P256Field::new();
        let modulus = RuntimeNat::<4>::from_bytes_be(&[
            0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff,
        ]);
        let inputs = push_legacy_input_sig(&p256, p256.one(), p256.one(), &modulus, &[0; 6], 0);
        assert_eq!(inputs[3], p256.zero());
    }
}
