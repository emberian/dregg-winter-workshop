// SPDX-License-Identifier: AGPL-3.0-or-later
// Each leg currently contributes 73,434 bytes of rows after the public
// indices. A different spacing only affects compression, never decoding.
pub const STRIDE: usize = 73_434;

pub fn unpack(packed: &[u8]) -> Vec<u8> {
    let mut bytes = packed.to_vec();
    for i in STRIDE..bytes.len() {
        bytes[i] = bytes[i].wrapping_add(bytes[i - STRIDE]);
    }
    bytes
}
