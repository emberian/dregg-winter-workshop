//! SHA-256 as a Boolean quadratic system.
//!
//! A word is 32 bit forms, bit `i` of weight `2^i`; rotations and shifts permute forms and
//! cost nothing. Integer values stay below `2^40`, far below `q`, so each linear constraint
//! below holds over `F_q` exactly when it holds over the integers.
//!
//! * XOR3 and majority of bits `a, b, c` share one constraint `a + b + c = s + 2m` with fresh
//!   bits `s, m`: the two-bit decomposition of a value in `0..=3` is unique.
//! * `Ch(e, f, g) = g + e (f - g)` is one product and one fresh bit.
//! * A sum of words mod `2^32` is one constraint `sum = z + 2^32 carry` with fresh output bits
//!   `z` and enough carry bits for the largest possible sum.
//!
//! Constants fold: an operation whose inputs are all constants emits nothing.

use crate::circuit::{Builder, Lin};

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
pub const IV: [u32; 8] =
    [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// 32 bit forms, least significant first.
pub type Word = Vec<Lin>;

pub fn cword(v: u32) -> Word {
    (0..32).map(|i| Lin::bit((v >> i) & 1 == 1)).collect()
}

fn rotr(x: &Word, r: usize) -> Word {
    (0..32).map(|i| x[(i + r) % 32].clone()).collect()
}

fn shr(x: &Word, r: usize) -> Word {
    (0..32).map(|i| if i + r < 32 { x[i + r].clone() } else { Lin::default() }).collect()
}

fn xor_maj(b: &mut Builder, x: &Lin, y: &Lin, z: &Lin) -> (Lin, Lin) {
    if x.is_const() && y.is_const() && z.is_const() {
        let s = x.cval() + y.cval() + z.cval();
        return (Lin::constant(s & 1), Lin::constant(s >> 1));
    }
    let sum = x.add(y).add(z);
    let t = b.val(&sum);
    let s = b.fresh(t.map(|t| t & 1 == 1));
    let m = b.fresh(t.map(|t| t >> 1 == 1));
    b.linear(sum, s.add(&m.scale(2)));
    (s, m)
}

fn ch(b: &mut Builder, e: &Lin, f: &Lin, g: &Lin) -> Lin {
    if e.is_const() {
        assert!(e.cval() == 0 || e.cval() == 1, "Ch selector is a constant that is not a bit");
        return if e.cval() == 1 { f.clone() } else { g.clone() };
    }
    if f.is_const() && g.is_const() {
        return if f.cval() == g.cval() { f.clone() } else { e.scale(f.cval() - g.cval()).add(g) };
    }
    let v = b.bitval(e).map(|ev| if ev { b.bitval(f).unwrap() } else { b.bitval(g).unwrap() });
    let x = b.fresh(v);
    b.quadratic(vec![(e.clone(), f.sub(g))], x.sub(g));
    x
}

fn xor3w(b: &mut Builder, x: &Word, y: &Word, z: &Word) -> Word {
    (0..32).map(|i| xor_maj(b, &x[i], &y[i], &z[i]).0).collect()
}

fn majw(b: &mut Builder, x: &Word, y: &Word, z: &Word) -> Word {
    (0..32).map(|i| xor_maj(b, &x[i], &y[i], &z[i]).1).collect()
}

fn chw(b: &mut Builder, e: &Word, f: &Word, g: &Word) -> Word {
    (0..32).map(|i| ch(b, &e[i], &f[i], &g[i])).collect()
}

fn word_sum(words: &[&Word]) -> (Lin, i128) {
    let mut lhs = Lin::default();
    let mut max = 0i128;
    for w in words {
        for (i, f) in w.iter().enumerate() {
            lhs = lhs.add(&f.scale(1 << i));
        }
        max += if w.iter().all(Lin::is_const) {
            w.iter().enumerate().map(|(i, f)| f.cval() << i).sum::<i128>()
        } else {
            (1 << 32) - 1
        };
    }
    (lhs, max)
}

/// The sum of `words` mod `2^32`.
pub fn add(b: &mut Builder, words: &[&Word]) -> Word {
    let (lhs, max) = word_sum(words);
    if lhs.is_const() {
        let v = lhs.cval() & 0xffff_ffff;
        return cword(v as u32);
    }
    let total = b.val(&lhs);
    let z: Word = (0..32).map(|i| b.fresh(total.map(|t| (t >> i) & 1 == 1))).collect();
    let nc = 128 - (max >> 32).leading_zeros() as usize;
    let mut rhs = Lin::default();
    for (i, zi) in z.iter().enumerate() {
        rhs = rhs.add(&zi.scale(1 << i));
    }
    for t in 0..nc {
        let c = b.fresh(total.map(|v| (v >> (32 + t)) & 1 == 1));
        rhs = rhs.add(&c.scale(1 << (32 + t)));
    }
    b.linear(lhs, rhs);
    z
}

/// Constrain the sum of `words` mod `2^32` to the public constant `target`.
pub fn add_eq(b: &mut Builder, words: &[&Word], target: u32) {
    let (lhs, max) = word_sum(words);
    let total = b.val(&lhs);
    let nc = 128 - (max >> 32).leading_zeros() as usize;
    let mut rhs = Lin::constant(target as i128);
    for t in 0..nc {
        let c = b.fresh(total.map(|v| (v >> (32 + t)) & 1 == 1));
        rhs = rhs.add(&c.scale(1 << (32 + t)));
    }
    b.linear(lhs, rhs);
}

/// The 64 rounds of the compression function on `state` and a 16-word `block`, before the
/// feed-forward. Returns the working variables `a..h`.
pub fn rounds(b: &mut Builder, state: &[Word], block: &[Word]) -> Vec<Word> {
    assert!(state.len() == 8 && block.len() == 16);
    let mut w: Vec<Word> = block.to_vec();
    for t in 16..64 {
        let x = &w[t - 15];
        let s0 = xor3w(b, &rotr(x, 7), &rotr(x, 18), &shr(x, 3));
        let y = &w[t - 2];
        let s1 = xor3w(b, &rotr(y, 17), &rotr(y, 19), &shr(y, 10));
        let next = add(b, &[&s1, &w[t - 7], &s0, &w[t - 16]]);
        w.push(next);
    }
    let mut v: Vec<Word> = state.to_vec();
    for (t, wt) in w.iter().enumerate() {
        let (a, bb, c, d, e, f, g, h) = (&v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7]);
        let s1 = xor3w(b, &rotr(e, 6), &rotr(e, 11), &rotr(e, 25));
        let chv = chw(b, e, f, g);
        let s0 = xor3w(b, &rotr(a, 2), &rotr(a, 13), &rotr(a, 22));
        let mj = majw(b, a, bb, c);
        let k = cword(K[t]);
        let t1: [&Word; 5] = [h, &s1, &chv, &k, wt];
        let new_e = add(b, &[d, t1[0], t1[1], t1[2], t1[3], t1[4]]);
        let new_a = add(b, &[t1[0], t1[1], t1[2], t1[3], t1[4], &s0, &mj]);
        v = vec![new_a, a.clone(), bb.clone(), c.clone(), new_e, e.clone(), f.clone(), g.clone()];
    }
    v
}

/// One compression with feed-forward: the next chaining state as fresh bits.
pub fn compress(b: &mut Builder, state: &[Word], block: &[Word]) -> Vec<Word> {
    let v = rounds(b, state, block);
    (0..8).map(|i| add(b, &[&state[i], &v[i]])).collect()
}

/// The constant IV as words.
pub fn iv() -> Vec<Word> {
    IV.iter().map(|v| cword(*v)).collect()
}

/// SHA-256 padding of a message of `bits.len() / 8` bytes given as an MSB-first bit stream,
/// split into blocks of 16 words.
pub fn pad(bits: &[Lin]) -> Vec<Vec<Word>> {
    assert!(bits.len().is_multiple_of(8));
    let len = bits.len() as u64;
    let mut s: Vec<Lin> = bits.to_vec();
    s.push(Lin::bit(true));
    while s.len() % 512 != 448 {
        s.push(Lin::default());
    }
    s.extend((0..64).map(|i| Lin::bit((len >> (63 - i)) & 1 == 1)));
    s.chunks(512)
        .map(|blk| blk.chunks(32).map(|c| (0..32).map(|i| c[31 - i].clone()).collect()).collect())
        .collect()
}

/// A 512-bit MSB-first stream as 16 words.
pub fn block_words(bits: &[Lin]) -> Vec<Word> {
    assert_eq!(bits.len(), 512);
    bits.chunks(32).map(|c| (0..32).map(|i| c[31 - i].clone()).collect()).collect()
}

/// Constrain the compression of `block` from `state` (with feed-forward) to the public `digest`.
pub fn compress_eq(b: &mut Builder, state: &[Word], block: &[Word], digest: &[u8; 32]) {
    let v = rounds(b, state, block);
    for i in 0..8 {
        let h = u32::from_be_bytes(digest[4 * i..4 * i + 4].try_into().unwrap());
        add_eq(b, &[&state[i], &v[i]], h);
    }
}

/// The digest of an MSB-first message bit stream, as fresh bits (eight words).
pub fn digest(b: &mut Builder, bits: &[Lin]) -> Vec<Word> {
    let mut state = iv();
    for blk in pad(bits) {
        state = compress(b, &state, &blk);
    }
    state
}

/// Constrain the digest of an MSB-first message bit stream to the public `digest`. The last
/// feed-forward compares with the constant, which needs only its carry bits.
pub fn digest_eq(b: &mut Builder, bits: &[Lin], digest: &[u8; 32]) {
    let blocks = pad(bits);
    let mut state = iv();
    for (k, blk) in blocks.iter().enumerate() {
        if k + 1 < blocks.len() {
            state = compress(b, &state, blk);
        } else {
            let v = rounds(b, &state, blk);
            for i in 0..8 {
                let h = u32::from_be_bytes(digest[4 * i..4 * i + 4].try_into().unwrap());
                add_eq(b, &[&state[i], &v[i]], h);
            }
        }
    }
}

/// Eight digest words back to an MSB-first bit stream (big-endian bytes).
pub fn words_to_bits(words: &[Word]) -> Vec<Lin> {
    words.iter().flat_map(|w| (0..32).rev().map(move |i| w[i].clone())).collect()
}

/// Bytes as an MSB-first stream of fresh bits (values given when tracking).
pub fn fresh_bytes(b: &mut Builder, len: usize, value: Option<&[u8]>) -> Vec<Lin> {
    if let Some(v) = value {
        assert_eq!(v.len(), len);
    }
    (0..8 * len).map(|k| b.fresh(value.map(|v| (v[k / 8] >> (7 - k % 8)) & 1 == 1))).collect()
}

/// Public bytes as constant MSB-first bits.
pub fn const_bytes(v: &[u8]) -> Vec<Lin> {
    (0..8 * v.len()).map(|k| Lin::bit((v[k / 8] >> (7 - k % 8)) & 1 == 1)).collect()
}

/// The statement "there is a message of `len` bytes whose SHA-256 is `digest`", with the
/// witness when `message` is given.
pub fn preimage(digest: &[u8; 32], len: usize, message: Option<&[u8]>) -> (crate::bqs::Bqs, Option<Vec<u8>>) {
    let mut b = Builder::new(message.is_some());
    let bits = fresh_bytes(&mut b, len, message);
    digest_eq(&mut b, &bits, digest);
    b.finish()
}
