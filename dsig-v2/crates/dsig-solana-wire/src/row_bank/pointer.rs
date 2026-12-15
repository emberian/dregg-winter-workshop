//! JSP2's eight Keccak boundary claims share one host batch. Each point
//! has six bit coordinates, five lane coordinates and six port coordinates.
//! Fixed checkpoint/output addresses are runs of 25 words. The input is a
//! run of 17 followed by eight copies of the zero word or eight capacity
//! words from the preceding permutation. Factor out the low five address
//! bits to share a shifted dot product across all ports and four segments.
use crate::field::{Ext5 as F, SlabExt};
use crate::row_prefix::port_word;
use crate::row_tree::suffix::tower_element;
use dsig_field::keccak::{RC, round};

// Scratch offsets in Ext5 elements. First two slots are pad and weight.
const CURSOR: usize = 2 * 40;
const STEPS: u8 = 4;
const BITS: usize = 3;
const HIGH: usize = 4;
const LOW: usize = HIGH + 256;
const PORT: usize = LOW + 32;
const WORD: usize = PORT + 64;
const BIT: usize = WORD + 32;
const RUN17: usize = BIT + 64;
const RUN25: usize = RUN17 + 64;
const D: usize = RUN25 + 64;
const TEMP: usize = D + 32;
pub const SCRATCH: usize = 40 * (TEMP + 32);

#[inline]
fn get(s: &[u8], i: usize) -> F {
    F::read_le(s, i * 40)
}

#[inline]
fn put(s: &mut [u8], i: usize, z: F) {
    z.write_le(s, i * 40)
}

#[inline]
fn add(s: &mut [u8], i: usize, z: F) {
    put(s, i, get(s, i) ^ z)
}

fn draw(f: &[u8], i: usize) -> F {
    tower_element(f[64 * i..64 * i + 40].try_into().unwrap())
}

fn point(f: &[u8], input: bool, i: usize) -> F {
    if input {
        // Bottom row followed by final layer's six non-segment y draws.
        draw(f, if i < 11 { 210 + i } else { 190 + i - 11 })
    } else {
        // r0 is squeezed contiguously, not one challenge per hash pair.
        let off = 78 * 64 + 40 * i;
        tower_element(f[off..off + 40].try_into().unwrap())
    }
}

/// Expand only prefixes reaching a live address. High bits are split
/// first and parents visited in reverse, to avoid a second buffer.
#[inline(never)]
fn expand(s: &mut [u8], base: usize, r: &[F], first: usize, end: usize) {
    put(s, base, F::ONE ^ r[r.len() - 1]);
    put(s, base + 1, r[r.len() - 1]);
    for k in (0..r.len() - 1).rev() {
        let pre = r[k].pre_mul();
        let hi = (end - 1) >> k;
        for i in ((first >> (k + 1))..=(hi >> 1)).rev() {
            let v = get(s, base + i);
            let b = F::pre_mul_apply(&pre, v);
            put(s, base + 2 * i, v ^ b);
            put(s, base + 2 * i + 1, b);
        }
    }
}

#[inline(never)]
fn addresses(f: &[u8], s: &mut [u8]) {
    let high: [_; 8] = core::array::from_fn(|i| draw(f, 233 + i));
    let low: [_; 5] = core::array::from_fn(|i| draw(f, 228 + i));
    // The zero word is 859. The final checkpoint ends at 6175.
    // The carry arm can read one additional high address with zero weight.
    expand(s, HIGH, &high, 859 >> 5, (6175 >> 5) + 2);
    expand(s, LOW, &low, 0, 32);
}

/// Padding is independent for each six-round group. Inputs are zero,
/// outputs use just that group's round constants applied to zero.
const PAD: [[u64; 25]; 4] = {
    let mut a = [[0; 25]; 4];
    let mut i = 0;
    while i < 24 {
        round(&mut a[i / 6], RC[i]);
        i += 1;
    }
    a
};

#[inline(never)]
fn selectors(f: &[u8], s: &mut [u8], input: bool) {
    // Pull the common selector out of all 48 weighted port products.
    let mut bits = F::ONE ^ point(f, input, 0) ^ draw(f, 222);
    for i in 1..6 {
        bits *= F::ONE ^ point(f, input, i) ^ draw(f, 222 + i);
    }
    put(s, BITS, bits);
    let ports: [_; 6] = core::array::from_fn(|i| point(f, input, i + 11));
    let words: [_; 5] = core::array::from_fn(|i| point(f, input, i + 6));
    expand(s, PORT, &ports, 0, 48);
    expand(s, WORD, &words, 0, 25);
    if !input {
        let beta = draw(f, 221);
        let mut pad = F::ZERO;
        let mut missing = F::ONE;
        for j in 0..42 {
            missing ^= get(s, PORT + j);
        }
        // Reverse Horner. The six short permutations are absent from
        // segments 0 and 1, present in 2 and 3.
        for (segment, state) in PAD.iter().enumerate() {
            if segment == 2 {
                for j in 42..48 {
                    missing ^= get(s, PORT + j);
                }
            }
            let mut zv = F::ZERO;
            for (j, &word) in state.iter().enumerate() {
                let mut word = word;
                let mut value = F::ZERO;
                while word != 0 {
                    value ^= get(s, BIT + word.trailing_zeros() as usize);
                    word &= word - 1;
                }
                zv ^= get(s, WORD + j) * value;
            }
            pad = pad * beta ^ missing * zv;
        }
        put(s, 0, pad);
    }
}

/// D[d] = sum_{a-c=d} eq(x,a) eq(r,c) on the low k bits. Adding one
/// coordinate gives a trinomial with exponents -2^k, 0, +2^k and
/// coefficients r(1+x), 1+r+x, x(1+r). They sum to one.
#[inline(never)]
fn extend(s: &mut [u8], half: usize, x: F, r: F) {
    let both = x * r;
    let neg = (r ^ both).pre_mul();
    let pos = (x ^ both).pre_mul();
    s[TEMP * 40..(TEMP + 32) * 40].fill(0);
    for j in 16 + 1 - half..16 + half {
        let v = get(s, D + j);
        let lo = F::pre_mul_apply(&neg, v);
        let hi = F::pre_mul_apply(&pos, v);
        add(s, TEMP + j - half, lo);
        add(s, TEMP + j, v ^ hi ^ lo);
        add(s, TEMP + j + half, hi);
    }
    s.copy_within(TEMP * 40..(TEMP + 32) * 40, D * 40);
}

#[inline(never)]
fn shifts_start(f: &[u8], s: &mut [u8], input: bool) {
    s[RUN17 * 40..SCRATCH].fill(0);
    put(s, D + 16, F::ONE);
    for i in 0..3 {
        extend(s, 1 << i, draw(f, 228 + i), point(f, input, 6 + i));
    }
    let x3 = draw(f, 231);
    let x4 = draw(f, 232);
    let r3 = point(f, input, 9);
    let r4 = point(f, input, 10);
    // RUN25 has an eight-word block at c=16..23. D contains only
    // three low bits, so expand the two remaining address bits here.
    for high in 0..4 {
        let a = if high & 1 == 0 { x3 ^ F::ONE } else { x3 };
        let b = if high & 2 == 0 { x4 ^ F::ONE } else { x4 };
        let pre = (a * b * (F::ONE ^ r3) * r4).pre_mul();
        for j in 9..24 {
            add(
                s,
                RUN25 + 8 * high + j,
                F::pre_mul_apply(&pre, get(s, D + j)),
            );
        }
    }
}

#[inline(never)]
fn shifts_finish(f: &[u8], s: &mut [u8], input: bool) {
    extend(s, 8, draw(f, 231), point(f, input, 9));
    let x4 = draw(f, 232);
    let r4 = point(f, input, 10);
    // Both runs begin with c=0..15.
    for high in 0..2 {
        let a = if high == 0 { x4 ^ F::ONE } else { x4 };
        let pre = (a * (F::ONE ^ r4)).pre_mul();
        for j in 1..32 {
            let c = F::pre_mul_apply(&pre, get(s, D + j));
            let at = 16 + 16 * high + j;
            if input {
                add(s, RUN17 + at, c);
            }
            add(s, RUN25 + at, c);
        }
    }
    // The final singleton has c=16 or c=24, respectively.
    let a = get(s, WORD + 16).pre_mul();
    let b = get(s, WORD + 24).pre_mul();
    for i in 0..32 {
        let v = get(s, LOW + i);
        if input {
            add(s, RUN17 + 16 + i, F::pre_mul_apply(&a, v));
        }
        add(s, RUN25 + 8 + i, F::pre_mul_apply(&b, v));
    }
}

/// Signed shifts are biased by 32. At base 32*h + l the carry-free
/// terms have a-c=l and the remaining terms have a-c=l-32.
#[inline]
fn run(s: &[u8], table: usize, base: usize) -> F {
    let h = HIGH + (base >> 5);
    let l = table + (base & 31);
    get(s, h) * get(s, l + 32) ^ get(s, h + 1) * get(s, l)
}

/// Two segments apart the base addresses differ by just 17 or 25.
/// Pair the runs before applying the high address and port weights.
/// At base 32h+l the shifted run contributes to (h,h+1) or (h+1,h+2).
/// D and TEMP are dead after shifts_finish and hold beta² times a run.
#[inline(never)]
fn gather(f: &[u8], s: &mut [u8], input: bool, pair: usize) {
    let beta = draw(f, 221);
    let first = pair + usize::from(!input);
    let extra = first == 1;
    let delta = if first == 0 { 17 } else { 25 };
    let table = if first == 0 { RUN17 } else { RUN25 };
    let pre = beta.square().pre_mul();
    // The odd checkpoints have even base (3926+50p). On output,
    // preserve these weighted entries for the next pair.
    let parity = if !input && !extra { 1 } else { 0 };
    for l in (parity..64).step_by(if extra || !input { 2 } else { 1 }) {
        put(s, D + l, F::pre_mul_apply(&pre, get(s, table + l)));
    }
    let mut sum = F::ZERO;
    for p in 0..42 {
        let base = port_word(p, first, 0);
        let h = HIGH + (base >> 5);
        let l = base & 31;
        let m = (l + delta) & 31;
        let (a, b) = (get(s, D + l + 32), get(s, D + l));
        let (c, d) = (get(s, RUN25 + m + 32), get(s, RUN25 + m));
        let value = if l + delta < 32 {
            (a ^ c) * get(s, h) ^ (b ^ d) * get(s, h + 1)
        } else {
            a * get(s, h) ^ (b ^ c) * get(s, h + 1) ^ d * get(s, h + 2)
        };
        sum ^= value * get(s, PORT + p);
    }
    // Six short ports have only the last two segments.
    for p in 42..48 {
        sum ^= run(s, table, port_word(p, first, 0)) * get(s, PORT + p);
    }
    if first == 0 {
        // Input capacity is eight zero words, except for five continuing
        // sponges. Correct the zero-port sum and use their prior outputs.
        let mut merged = F::ZERO;
        let mut zero = F::ZERO;
        for p in 0..42 {
            zero ^= get(s, PORT + p);
        }
        for p in [1, 19, 37, 39, 41] {
            let w = get(s, PORT + p);
            zero ^= w;
            let base = port_word(p, 0, 17) - 17;
            merged ^= w * (run(s, RUN25, base) ^ run(s, RUN17, base));
        }
        let mut tail = F::ZERO;
        for j in 17..25 {
            tail ^= get(s, WORD + j);
        }
        let at = port_word(0, 0, 17);
        let cap = tail * get(s, HIGH + (at >> 5)) * get(s, LOW + (at & 31));
        let mut short = F::ZERO;
        for p in 42..48 {
            short ^= get(s, PORT + p);
        }
        sum ^= F::pre_mul_apply(&pre, merged ^ zero * cap) ^ short * cap;
    }
    // Horner on the two interleaved segment pairs. The preceding
    // input contribution must still receive four total beta factors.
    let prev = if input && pair == 0 {
        F::ZERO
    } else if pair == 0 {
        F::pre_mul_apply(&pre, get(s, 1)) * beta
    } else {
        get(s, 1) * beta
    };
    put(s, 1, prev ^ get(s, BITS) * sum);
}

/// The caller supplies a zeroed stage and the frozen prefix transcript.
/// The first two tower elements are the public pad and the batch weight.
pub fn step(frames: &[u8], scratch: &mut [u8]) -> Option<bool> {
    let s = scratch.get_mut(..SCRATCH)?;
    let f = frames.get(..264 * 64)?;
    let phase = s[CURSOR];
    match phase {
        0 => {
            addresses(f, s);
        }
        1 => {
            selectors(f, s, true);
            shifts_start(f, s, true);
            shifts_finish(f, s, true);
            gather(f, s, true, 0);
        }
        2 => {
            gather(f, s, true, 1);
            let bits: [_; 6] = core::array::from_fn(|i| point(f, false, i));
            expand(s, BIT, &bits, 0, 64);
            selectors(f, s, false);
            shifts_start(f, s, false);
        }
        3 => {
            shifts_finish(f, s, false);
            gather(f, s, false, 0);
            gather(f, s, false, 1);
        }
        _ => return None,
    }
    s[CURSOR] += 1;
    Some(s[CURSOR] == STEPS)
}

/// Pull the pointer residual back to the original padded sends. The
/// messages are evaluations at 0 and polynomial-basis 2, *not* c0 and c2.
/// If a=2, the quadratic coefficient is (m2 + m0 + a*claim)/(a²+a).
/// The independent claim-batch contribution to slot 519 is added elsewhere.
#[inline(never)]
pub fn hidden(frames: &[u8], scratch: &[u8], out: &mut [u8], scale: F) -> Option<F> {
    use crate::field::GF2_64;
    use crate::row_tree::suffix::tower_word;
    let f = frames.get(..264 * 64)?;
    if *scratch.get(CURSOR)? != STEPS || out.len() < 520 * 40 {
        return None;
    }
    let a = GF2_64(tower_word(2));
    let inv = (a.square() ^ a).inverse();
    add(out, 519, get(scratch, 1) * scale);
    let mut coeff = scale;
    for i in (0..19).rev() {
        let r = draw(f, 222 + i);
        let t = (coeff * (r.square() ^ r)).mul_gf64(inv);
        add(out, 481 + 2 * i, coeff ^ t);
        add(out, 482 + 2 * i, t);
        coeff = coeff * r ^ t.mul_gf64(a);
    }
    let public = get(scratch, 0) * coeff;
    let beta = draw(f, 221);
    for start in [139, 477] {
        for i in (0..4).rev() {
            add(out, start + i, coeff);
            coeff *= beta;
        }
    }
    Some(public)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use crate::field::{eq_eval_f, fill_eq_table_f, mle_u64_with_eq_f};
    use std::vec;

    // Independent dense reference for the eight boundary claims in
    // keccak_in_place::shared_claims and BilinearGather::eval.
    fn dense(f: &[u8]) -> (F, F) {
        let x: [F; 19] = core::array::from_fn(|i| draw(f, 222 + i));
        let mut words = vec![F::ZERO; 8192];
        fill_eq_table_f(&x[6..], &mut words);
        let mut power = F::ONE;
        let mut pad = F::ZERO;
        let mut weight = F::ZERO;
        for input in [false, true] {
            let r: [F; 17] = core::array::from_fn(|i| point(f, input, i));
            let mut bits = [F::ZERO; 64];
            let mut lanes = [F::ZERO; 32];
            let mut ports = [F::ZERO; 64];
            fill_eq_table_f(&r[..6], &mut bits);
            fill_eq_table_f(&r[6..11], &mut lanes);
            fill_eq_table_f(&r[11..], &mut ports);
            for seg in (0..4).rev() {
                let mut total = F::ZERO;
                let mut active = F::ZERO;
                for (port, &p) in ports[..48].iter().enumerate() {
                    let start = if port < 42 { 0 } else { 2 };
                    if seg < start {
                        continue;
                    }
                    active ^= p;
                    let state = seg - start + usize::from(!input);
                    for (i, &c) in lanes[..25].iter().enumerate() {
                        total ^= p * c * words[port_word(port, state, i)];
                    }
                }
                if !input {
                    let mut z = F::ZERO;
                    for (i, &a) in PAD[seg].iter().enumerate() {
                        z ^= lanes[i] * mle_u64_with_eq_f(a, &bits);
                    }
                    pad ^= power * (F::ONE ^ active) * z;
                }
                weight ^= power * eq_eval_f(&r[..6], &x[..6]) * total;
                power *= draw(f, 221);
            }
        }
        (pad, weight)
    }

    #[test]
    fn shifted_pointer_matches_dense() {
        let mut f = [0; 264 * 64];
        for (i, b) in f.iter_mut().enumerate() {
            *b = (i * i + 7 * i + (i >> 7)) as u8;
        }
        let mut s = vec![0; SCRATCH];
        assert_eq!(step(&f[..240 * 64], &mut s), None);
        for i in 0..STEPS {
            assert_eq!(step(&f, &mut s), Some(i + 1 == STEPS));
        }
        assert_eq!((get(&s, 0), get(&s, 1)), dense(&f));
        assert_eq!(step(&f, &mut s), None);
    }

    /// ROW_FIXTURES points to the local JSP2 row export directory.
    #[test]
    #[ignore = "requires browser row export"]
    fn browser_pointer_batch() {
        use crate::keccak::HostKeccak256;
        use crate::row_tree::suffix::Schedule;
        let path = std::path::PathBuf::from(std::env::var_os("ROW_FIXTURES").unwrap());
        let proof = std::fs::read(path.join("row-proof.bin")).unwrap();
        let statement = std::fs::read(path.join("row-statement.bin")).unwrap();
        let bind = std::fs::read(path.join("row-bind.bin")).unwrap();
        let schedule = if proof[3] == b'E' {
            Schedule::Everyday80
        } else {
            Schedule::Standard128
        };
        let mut f = vec![0; crate::row_prefix::SCRATCH_BYTES];
        crate::row_prefix::replay(&HostKeccak256, schedule, &statement, &proof, &mut f).unwrap();
        let mut s = vec![0; SCRATCH];
        while !step(&f, &mut s).unwrap() {}
        assert_eq!((get(&s, 0), get(&s, 1)), dense(&f));
        let weight = |i: usize| {
            let at = 1040 + 240 * i;
            tower_element(bind[at..at + 40].try_into().unwrap())
        };
        // Pointer and claim batch are zero checks 13 and 26. The
        // latter adds the third claim's coefficient to the final slot.
        let mut out = vec![0; 578 * 40];
        let lambda = draw(&f, 263);
        let scale = (0..13).fold(F::ONE, |v, _| v * lambda);
        hidden(&f, &s, &mut out, scale).unwrap();
        let third = (243..263).fold(scale.square() * draw(&f, 242).square(), |v, j| {
            v * draw(&f, j)
        });
        add(&mut out, 519, third);
        for i in 481..520 {
            assert_eq!(get(&out, i), weight(i), "slot {i}");
        }
    }
}
