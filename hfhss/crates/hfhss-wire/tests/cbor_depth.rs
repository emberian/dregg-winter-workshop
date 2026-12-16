// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deeply nested CBOR is refused with an error instead of exhausting the stack.

use hfhss_wire::pouw::cbor::{decode_deterministic, CborError, CborVal, MAX_NESTING_DEPTH};
use hfhss_wire::pouw::WinningTileProof;

fn nested_arrays(depth: usize) -> Vec<u8> {
    let mut bytes = vec![0x81; depth]; // array of one item, `depth` times
    bytes.push(0x00);
    bytes
}

#[test]
fn nesting_at_the_limit_decodes() {
    let mut value = decode_deterministic(&nested_arrays(MAX_NESTING_DEPTH)).unwrap();
    for _ in 0..MAX_NESTING_DEPTH {
        let CborVal::Array(mut items) = value else { panic!("array expected") };
        value = items.pop().unwrap();
    }
    assert_eq!(value, CborVal::Uint(0));
}

#[test]
fn nesting_past_the_limit_is_refused() {
    assert_eq!(decode_deterministic(&nested_arrays(MAX_NESTING_DEPTH + 1)), Err(CborError::NestingTooDeep));
    let mut maps = vec![0xa1, 0x00]; // {0: {0: ...}}
    for _ in 0..MAX_NESTING_DEPTH {
        maps.extend_from_slice(&[0xa1, 0x00]);
    }
    maps.push(0x00);
    assert_eq!(decode_deterministic(&maps), Err(CborError::NestingTooDeep));
}

// 200,000 levels aborted the process with a stack overflow before the limit.
#[test]
fn hostile_proof_bytes_return_an_error() {
    let hostile = nested_arrays(200_000);
    assert_eq!(decode_deterministic(&hostile), Err(CborError::NestingTooDeep));
    assert!(WinningTileProof::from_deterministic_cbor(&hostile).is_err());
}
