//! Deterministic CBOR (RFC 8949 §4.2 core profile), zero external dependencies.
//!
//! Shared canonical codec for pinned descriptors and structured metadata (never bulk proof or
//! witness hot paths). Enforces shortest-form integer heads, rejects indefinite lengths and
//! reserved additional-info tags, and requires strictly ascending lexicographic encoded map keys.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cbor {
    Uint(u64),
    /// Negative integer denoting `-1 - n`.
    Nint(u64),
    Bytes(Vec<u8>),
    Text(Vec<u8>),
    Array(Vec<Cbor>),
    Map(Vec<(Cbor, Cbor)>),
}

impl Cbor {
    /// Construct a canonical `Cbor::Map` sorted strictly by RFC 8949 §4.2 encoded key bytes,
    /// returning `None` if duplicate keys are present.
    pub fn sorted_map(entries: Vec<(Cbor, Cbor)>) -> Option<Self> {
        let mut keyed: Vec<(Vec<u8>, Cbor, Cbor)> = entries
            .into_iter()
            .map(|(k, v)| (encode_to_vec(&k), k, v))
            .collect();
        keyed.sort_by(|a, b| a.0.cmp(&b.0));
        if keyed.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }
        Some(Cbor::Map(keyed.into_iter().map(|(_, k, v)| (k, v)).collect()))
    }
}

fn head(out: &mut Vec<u8>, maj: u8, n: u64) {
    let m = maj << 5;
    match n {
        0..=23 => out.push(m | n as u8),
        24..=0xff => out.extend_from_slice(&[m | 24, n as u8]),
        0x100..=0xffff => {
            out.push(m | 25);
            out.extend_from_slice(&(n as u16).to_be_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            out.push(m | 26);
            out.extend_from_slice(&(n as u32).to_be_bytes());
        }
        _ => {
            out.push(m | 27);
            out.extend_from_slice(&n.to_be_bytes());
        }
    }
}

/// Encode `v` into `out` (assumes `Cbor::Map` entries are already in canonical key order, e.g. via
/// [`Cbor::sorted_map`] or [`decode`]).
pub fn encode(v: &Cbor, out: &mut Vec<u8>) {
    match v {
        Cbor::Uint(n) => head(out, 0, *n),
        Cbor::Nint(n) => head(out, 1, *n),
        Cbor::Bytes(b) => {
            head(out, 2, b.len() as u64);
            out.extend_from_slice(b);
        }
        Cbor::Text(b) => {
            head(out, 3, b.len() as u64);
            out.extend_from_slice(b);
        }
        Cbor::Array(xs) => {
            head(out, 4, xs.len() as u64);
            xs.iter().for_each(|x| encode(x, out));
        }
        Cbor::Map(kvs) => {
            head(out, 5, kvs.len() as u64);
            for (k, val) in kvs {
                encode(k, out);
                encode(val, out);
            }
        }
    }
}

/// Convenience wrapper returning the canonical dCBOR byte vector of `v`.
pub fn encode_to_vec(v: &Cbor) -> Vec<u8> {
    let mut out = Vec::new();
    encode(v, &mut out);
    out
}

fn take<'a>(r: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if r.len() < n {
        return None;
    }
    let (h, t) = r.split_at(n);
    *r = t;
    Some(h)
}

fn dec_head(r: &mut &[u8]) -> Option<(u8, u64)> {
    let b = take(r, 1)?[0];
    let (maj, ai) = (b >> 5, b & 31);
    let (k, lo) = match ai {
        0..=23 => return Some((maj, ai as u64)),
        24 => (1, 24u64),
        25 => (2, 0x100),
        26 => (4, 0x1_0000),
        27 => (8, 0x1_0000_0000),
        _ => return None,
    };
    let n = take(r, k)?.iter().fold(0u64, |a, &x| a << 8 | x as u64);
    (n >= lo).then_some((maj, n))
}

fn dec(r: &mut &[u8], depth: usize) -> Option<Cbor> {
    if depth == 0 {
        return None;
    }
    let (maj, n) = dec_head(r)?;
    Some(match maj {
        0 => Cbor::Uint(n),
        1 => Cbor::Nint(n),
        2 => Cbor::Bytes(take(r, usize::try_from(n).ok()?)?.to_vec()),
        3 => {
            let bytes = take(r, usize::try_from(n).ok()?)?;
            core::str::from_utf8(bytes).ok()?;
            Cbor::Text(bytes.to_vec())
        }
        4 => {
            let count = usize::try_from(n).ok()?;
            if count > r.len() {
                return None;
            }
            let mut xs = Vec::with_capacity(count);
            for _ in 0..count {
                xs.push(dec(r, depth - 1)?);
            }
            Cbor::Array(xs)
        }
        5 => {
            let count = usize::try_from(n).ok()?;
            if count > r.len() / 2 {
                return None;
            }
            let (mut kvs, mut prev): (Vec<(Cbor, Cbor)>, Option<&[u8]>) =
                (Vec::with_capacity(count), None);
            for _ in 0..count {
                let start = *r;
                let k = dec(r, depth - 1)?;
                let kb = &start[..start.len() - r.len()];
                if prev.is_some_and(|p| p >= kb) {
                    return None;
                }
                prev = Some(kb);
                kvs.push((k, dec(r, depth - 1)?));
            }
            Cbor::Map(kvs)
        }
        _ => return None,
    })
}

pub const MAX_DCBOR_DEPTH: usize = 64;

/// Strictly decode canonical RFC 8949 §4.2 dCBOR bytes (rejecting non-minimal lengths, duplicate
/// or unsorted map keys, indefinite framing, and trailing bytes).
pub fn decode(bytes: &[u8]) -> Option<Cbor> {
    let mut r = bytes;
    let v = dec(&mut r, MAX_DCBOR_DEPTH)?;
    r.is_empty().then_some(v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_vectors_and_noncanonical_rejection() {
        use Cbor::*;
        assert!(decode(&[0x61, 0xff]).is_none());
        assert_eq!(decode(&[0x41, 0xff]), Some(Bytes(vec![0xff])));
        assert_eq!(encode_to_vec(&Uint(1_000_000)), [0x1a, 0x00, 0x0f, 0x42, 0x40]);
        assert_eq!(encode_to_vec(&Uint(u64::MAX)), [0x1b, 255, 255, 255, 255, 255, 255, 255, 255]);
        assert_eq!(encode_to_vec(&Nint(999)), [0x39, 0x03, 0xe7]);
        let m = Cbor::sorted_map(vec![
            (Text(b"b".to_vec()), Array(vec![Uint(2), Uint(3)])),
            (Text(b"a".to_vec()), Uint(1)),
        ])
        .unwrap();
        assert_eq!(encode_to_vec(&m), [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x82, 0x02, 0x03]);
        assert_eq!(decode(&encode_to_vec(&m)), Some(m));

        // Duplicate key rejected by `sorted_map`.
        assert_eq!(
            Cbor::sorted_map(vec![(Uint(7), Uint(1)), (Uint(7), Uint(2))]),
            None
        );

        for bad in [
            &[0x18, 0x17][..],
            &[0x19, 0, 0xff],
            &[0xa2, 0x61, 0x62, 1, 0x61, 0x61, 2],
            &[0xa2, 0x61, 0x61, 1, 0x61, 0x61, 2],
            &[0x9f, 1, 0xff],
            &[0xf6],
            &[1, 0],
            &[0x82, 1],
            // Huge claimed array length without backing bytes rejected without OOM.
            &[0x9a, 0xff, 0xff, 0xff, 0xff],
        ] {
            assert_eq!(decode(bad), None, "{bad:x?}");
        }

        // Exhaustive 1..3-byte canonical roundtrip: every accepted short encoding re-encodes identically.
        for a in 0..=255u8 {
            for b in 0..=255u8 {
                for c in [0u8, 1, 0x17, 0x18, 0x61, 0x80, 0xa1, 0xff] {
                    for s in [&[a][..], &[a, b], &[a, b, c]] {
                        if let Some(v) = decode(s) {
                            assert_eq!(encode_to_vec(&v), s);
                        }
                    }
                }
            }
        }
    }
}
