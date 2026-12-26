// SPDX-License-Identifier: AGPL-3.0-or-later
//! Little-endian fixed-width streams. Every caller packs whole bytes.
pub fn pack(values: impl IntoIterator<Item = i32>, bits: usize) -> Vec<u8> {
    let mut out = Vec::new();
    pack_into(values, bits, &mut out);
    out
}
pub(super) fn pack_into(values: impl IntoIterator<Item = i32>, bits: usize, out: &mut Vec<u8>) {
    let it = values.into_iter();
    out.clear();
    out.reserve(it.size_hint().0 * bits / 8);
    let (mut buf, mut len) = (0u64, 0);
    for v in it {
        debug_assert!((0..1 << bits).contains(&v));
        buf |= (v as u64) << len;
        len += bits;
        while len >= 8 {
            out.push(buf as u8);
            buf >>= 8;
            len -= 8;
        }
    }
    assert_eq!(len, 0);
}
pub fn unpack(raw: &[u8], bits: usize) -> impl Iterator<Item = i32> + '_ {
    let mut bytes = raw.iter();
    let (mut buf, mut len) = (0u64, 0);
    std::iter::from_fn(move || {
        while len < bits {
            buf |= (*bytes.next()? as u64) << len;
            len += 8;
        }
        len -= bits;
        let x = buf & ((1 << bits) - 1);
        buf >>= bits;
        Some(x as i32)
    })
}
pub fn compress(x: i64, q: i32, bits: usize) -> i32 {
    let q = q as i64;
    (((x.rem_euclid(q) * (1 << bits) + q / 2) / q) as i32) & ((1 << bits) - 1)
}
pub fn decompress(x: i32, q: i32, bits: usize) -> i32 {
    // Match numpy.rint's ties-to-even (notably 2*q/4).
    let a = x as i64 * q as i64;
    ((a + (1 << (bits - 1)) - 1 + ((a >> bits) & 1)) >> bits) as i32
}
