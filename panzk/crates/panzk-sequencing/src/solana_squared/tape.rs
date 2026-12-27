// SPDX-License-Identifier: AGPL-3.0-or-later
//! The words of a circuit written in Lean's `Dsig.Compiler.SlabDsl`, in the order its combinators allocate them.
//!
//! Each method is the combinator of the same meaning: it returns the value the combinator's wire has, and appends the words the
//! combinator allocates. The compiled Lean check of a circuit ([`dsig_slab::slab_circuit::LoadedSlabCircuit::lean_check`]) says
//! whether a tape is a witness.

use dsig_field::keccak::{RC12, State, round};

#[derive(Default)]
pub struct Tape(pub Vec<u64>);

/// `a + b + cin` and the word of its carries: bit `i` is the carry out of bit `i` (Lean `carryRow`).
fn carries(a: u64, b: u64, cin: u64) -> (u64, u64) {
    let sum = a.wrapping_add(b).wrapping_add(cin);
    let into = a ^ b ^ sum;
    (sum, (a & b) | ((a ^ b) & into))
}

impl Tape {
    pub fn word(&mut self, w: u64) -> u64 {
        self.0.push(w);
        w
    }

    pub fn words<const N: usize>(&mut self, w: [u64; N]) -> [u64; N] {
        self.0.extend(w);
        w
    }

    /// `selectMaskW`, `selectMaskVec`.
    pub fn select<const N: usize>(&mut self, mask: bool, t: [u64; N], f: [u64; N]) -> [u64; N] {
        self.words(if mask { t } else { f })
    }

    /// `addNoOverflowW`.
    pub fn add(&mut self, a: u64, b: u64) -> Option<u64> {
        a.checked_add(b).map(|s| self.word(s))
    }

    /// The scratch word of `assertLtW a b`.
    pub fn less(&mut self, a: u64, b: u64) {
        self.word(carries(a, !b, 1).1);
    }

    /// The scratch word of `assertLeW a b`, and of `assertGatedLeW`.
    pub fn at_most(&mut self, a: u64, b: u64) {
        self.word(carries(b, !a, 1).1);
    }

    /// The scratch word of `assertNonZeroW`.
    pub fn nonzero(&mut self, x: u64) {
        self.word(carries(x, u64::MAX, 0).1);
    }

    /// `SwapClear.divideW`: `⌊x * n / d⌋`. `None` when it has more than 64 bits, or `d` is zero.
    pub fn divide(&mut self, x: u64, n: u64, d: u64) -> Option<u64> {
        let p = x as u128 * n as u128;
        let q = u64::try_from(p.checked_div(d as u128)?).ok()?;
        let s = q as u128 * d as u128;
        let r = (p - s) as u64;
        let c = carries(s as u64, r, 0).1;
        let high = (s >> 64) as u64;
        self.words([q, r, p as u64, (p >> 64) as u64, s as u64, high, c, carries(high, 0, c >> 63).1]);
        self.less(r, d);
        Some(q)
    }

    /// `Dsig.Compiler.SlabMulWords.rowM` of `x * y`: the factors, a zero, and for each bit of `y` its mask, `x` shifted under the mask and the sum so far.
    pub fn product_words(&mut self, x: u64, y: u64) -> Option<u64> {
        x.checked_mul(y)?;
        self.words([x, y, 0]);
        let mut sum = 0;
        for i in 0..64 {
            let mask = ((y >> i) & 1).wrapping_neg();
            let term = mask & (x << i);
            sum += term;
            self.words([mask, term, sum]);
        }
        Some(sum)
    }

    /// `Dealer.subNoUnderflowW`: `a - b` with no underflow (`b <= a`).
    pub fn sub_no_underflow(&mut self, a: u64, b: u64) -> Option<u64> {
        let diff = a.checked_sub(b)?;
        let c = carries(a, !b, 1).1;
        self.words([c, diff]);
        Some(diff)
    }

    /// `Dealer.mulNoOverflowW`: `a * b` with `hi = 0`.
    pub fn mul_no_overflow(&mut self, a: u64, b: u64) -> Option<u64> {
        let prod = a.checked_mul(b)?;
        self.words([prod, 0]);
        Some(prod)
    }

    /// `carryRow bit allOnes 0`: turns `{0, 1}` into `{0, u64::MAX}`.
    pub fn bit_mask(&mut self, bit: u64) -> u64 {
        let m = carries(bit, u64::MAX, 0).1;
        self.word(m)
    }

    /// `Dealer.divModW` (backed by `SlabDivWide`): `(⌊x * n / d⌋, (x * n) % d)`.
    pub fn div_mod_wide(&mut self, x: u64, n: u64, d: u64) -> Option<(u64, u64)> {
        if d == 0 {
            return None;
        }
        let p = u128::from(x) * u128::from(n);
        let lo = p as u64;
        let hi = (p >> 64) as u64;
        if hi >= d {
            return None;
        }
        let q = (p / u128::from(d)) as u64;
        let r = (p % u128::from(d)) as u64;
        let s = u128::from(q) * u128::from(d);
        let s_lo = s as u64;
        let s_hi = (s >> 64) as u64;
        let b0 = carries(hi, !d, 1).1;
        let b5 = carries(s_lo, r, 0).1;
        let b6 = carries(s_hi, 0, b5 >> 63).1;
        let b7 = carries(r, !d, 1).1;
        self.words([lo, hi, b0, q, r, s_lo, s_hi, b5, b6, b7]);
        Some((q, r))
    }

    /// `Dealer.turboShakeWordsW`: emits `blocks * 325` bank state words for word-aligned `(pfx ++ words)`.
    pub fn sponge_words_bank(&mut self, pfx: &[u64], words: &[u64]) -> [u64; 4] {
        let total = pfx.len() + words.len();
        let blocks = total / 17 + 1;
        let mut st: State = [0; 25];
        for b in 0..blocks {
            for j in 0..17 {
                let idx = b * 17 + j;
                let mut w = if idx < pfx.len() {
                    pfx[idx]
                } else if idx < total {
                    words[idx - pfx.len()]
                } else {
                    0
                };
                if idx == total {
                    w ^= 0x1f;
                }
                if b + 1 == blocks && j == 16 {
                    w ^= 0x8000_0000_0000_0000;
                }
                st[j] ^= w;
            }
            self.words(st);
            for rc in RC12 {
                round(&mut st, rc);
                self.words(st);
            }
        }
        [st[0], st[1], st[2], st[3]]
    }

    /// `turboShake1BlockW`: the state after `tag` and `words` are absorbed, and after each round.
    pub fn sponge(&mut self, tag: &[u8], words: &[u64]) -> [u64; 4] {
        self.sponge_parts(tag, &[words])
    }

    /// Absorb the little-endian words in order, even when the tag ends mid-word.
    pub fn sponge_parts(&mut self, tag: &[u8], parts: &[&[u64]]) -> [u64; 4] {
        let mut block = [0u8; 200];
        let mut at = tag.len();
        assert!(at <= 135, "one block");
        block[..at].copy_from_slice(tag);
        for &part in parts {
            assert!(part.len() <= (135 - at) / 8, "one block");
            for word in part {
                block[at..at + 8].copy_from_slice(&word.to_le_bytes());
                at += 8;
            }
        }
        block[at] = 0x1f;
        block[135] ^= 0x80;
        let mut st: State = std::array::from_fn(|i| u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().expect("8 bytes")));
        self.words(st);
        for rc in RC12 {
            round(&mut st, rc);
            self.words(st);
        }
        [st[0], st[1], st[2], st[3]]
    }
}
