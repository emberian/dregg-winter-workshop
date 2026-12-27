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

/// Exact byte length that [`write`] appends for `bytes`.
pub(crate) fn encoded_len(bytes: &[u8]) -> usize {
    let mut total = 0usize;
    let mut from = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let at = i;
        while i < bytes.len() && matches!(bytes[i], b'0'..=b'9' | b'a'..=b'f') {
            i += 1;
        }
        if i - at >= MIN_DIGITS {
            if from == 0 {
                total += 4;
            }
            if at != from {
                total += 4 + (at - from);
            }
            let n = (i - at) / 2;
            total += 4 + n;
            from = at + 2 * n;
        }
        i += 1;
    }
    if from == 0 {
        return 4 + bytes.len();
    }
    if from < bytes.len() {
        total += 4 + (bytes.len() - from);
    }
    total
}

pub(crate) fn write(out: &mut Vec<u8>, bytes: &[u8]) {
    let start = out.len();
    let expected = encoded_len(bytes);
    out.reserve(expected);
    let mut from = 0;
    let mut i = 0;
    while i < bytes.len() {
        let at = i;
        while i < bytes.len() && matches!(bytes[i], b'0'..=b'9' | b'a'..=b'f') {
            i += 1;
        }
        if i - at >= MIN_DIGITS {
            if from == 0 {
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
        debug_assert_eq!(out.len() - start, expected);
        return;
    }
    if from < bytes.len() {
        literal(out, &bytes[from..]);
    }
    let len = out.len() - start - 4;
    out[start..start + 4].copy_from_slice(&(BINARY | len as u32).to_le_bytes());
    debug_assert_eq!(out.len() - start, expected);
}

fn run<'a>(r: &mut BinReader<'a>) -> Option<(bool, &'a [u8])> {
    let word = r.u32()?;
    let (data, rest) = r.0.split_at_checked((word & !BINARY) as usize)?;
    r.0 = rest;
    Some((word & BINARY != 0, data))
}

fn packed_expanded_len(data: &[u8]) -> Option<usize> {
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
    any.then_some(expanded)
}

/// Validate one packed or literal entry, charge its expanded byte length
/// against `left`, and advance `r` without allocating or expanding bytes.
pub(crate) fn skip(r: &mut BinReader<'_>, left: &mut usize) -> Option<usize> {
    let (packed, data) = run(r)?;
    let expanded = if packed { packed_expanded_len(data)? } else { data.len() };
    *left = left.checked_sub(expanded)?;
    Some(expanded)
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
    let expanded = packed_expanded_len(data)?;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoded_len_and_skip_match_write_and_append_across_boundaries() {
        let cases: Vec<Vec<u8>> = vec![
            vec![],
            b"short".to_vec(),
            b"a".repeat(63),
            b"a".repeat(64),
            b"a".repeat(65),
            [b"\"pre\":\"".as_slice(), &b"0f".repeat(32), b"\",\"mid\":\"".as_slice(), &b"ab".repeat(32), b"c\"".as_slice()].concat(),
            [&b"0".repeat(65)[..], b"z", &b"f".repeat(64)[..]].concat(),
            b"A".repeat(128),
            [b"{\"x\":\"".as_slice(), &b"deadbeef".repeat(1024), b"\"}".as_slice()].concat(),
        ];
        for raw in &cases {
            let expected = encoded_len(raw);
            let mut buf = Vec::with_capacity(expected);
            write(&mut buf, raw);
            assert_eq!(buf.len(), expected);
            assert_eq!(buf.capacity(), expected);

            let mut r_skip = BinReader::new(&buf);
            let mut left_skip = raw.len();
            assert_eq!(skip(&mut r_skip, &mut left_skip), Some(raw.len()));
            assert_eq!(left_skip, 0);
            assert!(r_skip.is_empty());

            let mut r_read = BinReader::new(&buf);
            let decoded = read(&mut r_read, raw.len()).unwrap();
            assert_eq!(decoded, *raw);
            assert!(r_read.is_empty());

            if !raw.is_empty() {
                let mut r_over = BinReader::new(&buf);
                let mut tight = raw.len() - 1;
                assert_eq!(skip(&mut r_over, &mut tight), None);
            }
        }
        // Corrupt packed frames rejected equally by skip and append:
        // (1) packed frame with no binary runs
        let mut no_binary = Vec::new();
        let inner = [4u32.to_le_bytes().as_slice(), b"test"].concat();
        no_binary.extend_from_slice(&(BINARY | inner.len() as u32).to_le_bytes());
        no_binary.extend_from_slice(&inner);
        assert_eq!(skip(&mut BinReader::new(&no_binary), &mut 64), None);
        assert_eq!(read(&mut BinReader::new(&no_binary), 64), None);

        // (2) packed frame with empty binary run
        let mut empty_run = Vec::new();
        let inner_empty = (BINARY | 0u32).to_le_bytes();
        empty_run.extend_from_slice(&(BINARY | inner_empty.len() as u32).to_le_bytes());
        empty_run.extend_from_slice(&inner_empty);
        assert_eq!(skip(&mut BinReader::new(&empty_run), &mut 64), None);
        assert_eq!(read(&mut BinReader::new(&empty_run), 64), None);
    }
}
