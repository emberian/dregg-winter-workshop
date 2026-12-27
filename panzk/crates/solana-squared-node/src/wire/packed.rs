// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reversible framing of already signed bytes. A public part can have a
//! binary receipt prefix, appear inside a replay script, or be split at
//! cached orders. Preserve every literal byte, even in noncanonical JSON.
//!
//! A clear high bit is the original u32 length and literal bytes. With the
//! bit set, the low bits give the encoded length of a sequence of runs.
//! Each run has a u32 length in stored bytes. A set bit on a run expands
//! its bytes to lowercase hex. There is no dictionary or nesting here.

use super::BinReader;

const BINARY: u32 = 1 << 31;
const MIN_DIGITS: usize = 64;

fn literal(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

pub(crate) fn write(out: &mut Vec<u8>, bytes: &[u8]) {
    let start = out.len();
    let mut from = 0;
    let mut i = 0;
    while i < bytes.len() {
        let at = i;
        while i < bytes.len() && matches!(bytes[i], b'0'..=b'9' | b'a'..=b'f') {
            i += 1;
        }
        if i - at >= MIN_DIGITS {
            if from == 0 {
                // Reserve the lower bound once. Large batches typically have
                // several adjacent proofs, each larger than the last.
                out.reserve(bytes.len() / 2 + 512);
                out.extend_from_slice(&[0; 4]);
            }
            if at != from {
                literal(out, &bytes[from..at]);
            }
            let n = (i - at) / 2;
            out.extend_from_slice(&(BINARY | n as u32).to_le_bytes());
            let pos = out.len();
            out.resize(pos + n, 0);
            from = at + 2 * n;
            // The scan already established lowercase hex. Both alphabets
            // carry the low nibble, with bit 6 selecting the +9 correction.
            let digit = |b: u8| (b & 15) + 9 * (b >> 6);
            for (byte, &[hi, lo]) in out[pos..].iter_mut().zip(bytes[at..from].as_chunks::<2>().0) {
                *byte = (digit(hi) << 4) | digit(lo);
            }
        }
        i += 1;
    }
    if from == 0 {
        literal(out, bytes);
        return;
    }
    if from < bytes.len() {
        literal(out, &bytes[from..]);
    }
    let len = out.len() - start - 4;
    out[start..start + 4].copy_from_slice(&(BINARY | len as u32).to_le_bytes());
}

fn run<'a>(r: &mut BinReader<'a>) -> Option<(bool, &'a [u8])> {
    let word = r.u32()?;
    let (data, rest) = r.0.split_at_checked((word & !BINARY) as usize)?;
    r.0 = rest;
    Some((word & BINARY != 0, data))
}

/// Charge expanded bytes, including every literal, against the caller's
/// remaining budget. Allocate only for runs actually present in the frame.
pub(crate) fn append(r: &mut BinReader<'_>, out: &mut Vec<u8>, left: &mut usize) -> Option<()> {
    let (packed, data) = run(r)?;
    if !packed {
        *left = left.checked_sub(data.len())?;
        out.extend_from_slice(data);
        return Some(());
    }
    // Validate all lengths before reserving. Walk the short run headers
    // twice so that a series of large fields needs only one allocation.
    let mut runs = BinReader::new(data);
    let mut expanded = 0usize;
    let mut any = false;
    while !runs.is_empty() {
        let (binary, bytes) = run(&mut runs)?;
        if bytes.is_empty() {
            return None;
        }
        any |= binary;
        expanded = expanded.checked_add(bytes.len().checked_mul(if binary { 2 } else { 1 })?)?;
    }
    if !any {
        return None;
    }
    *left = left.checked_sub(expanded)?;
    out.reserve(expanded);
    let mut runs = BinReader::new(data);
    while !runs.is_empty() {
        let (binary, bytes) = run(&mut runs)?;
        if binary {
            let n = bytes.len() * 2;
            let pos = out.len();
            out.resize(pos + n, 0);
            hex::encode_to_slice(bytes, &mut out[pos..]).ok()?;
        } else {
            out.extend_from_slice(bytes);
        }
    }
    Some(())
}

pub(crate) fn read(r: &mut BinReader<'_>, mut max: usize) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    append(r, &mut bytes, &mut max)?;
    Some(bytes)
}
