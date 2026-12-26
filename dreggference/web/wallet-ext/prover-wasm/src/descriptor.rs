// SPDX-License-Identifier: AGPL-3.0-or-later
//! Inverse of the byte shuffle in build.rs. The engine always reads the original bytes.
pub fn stride(name: &str) -> usize {
    if name.ends_with(".slrn") { 3 } else { 0 }
}

pub fn unpack(src: &[u8], name: &str) -> Vec<u8> {
    let stride = stride(name);
    let words = src.len() / 4;
    let mut out = Vec::with_capacity(src.len());
    for i in 0..words {
        let word = u32::from_le_bytes(std::array::from_fn(|lane| src[lane * words + i]));
        let value = if stride != 0 && i >= stride {
            let start = (i - stride) * 4;
            let prev = u32::from_le_bytes(out[start..start + 4].try_into().unwrap());
            prev.wrapping_add(word)
        } else {
            word
        };
        out.extend_from_slice(&value.to_le_bytes());
    }
    out.extend_from_slice(&src[4 * words..]);
    out
}
