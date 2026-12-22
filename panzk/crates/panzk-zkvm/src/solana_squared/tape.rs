// SPDX-License-Identifier: AGPL-3.0-or-later
//! The words of a circuit written in Lean's `Dsig.Compiler.SlabDsl`, in the order its combinators allocate them.
//!
//! Each method is the combinator of the same meaning: it returns the value the combinator's wire has, and appends the words the
//! combinator allocates. The compiled Lean check of a circuit ([`dsig_slab::slab_circuit::LoadedSlabCircuit::lean_check`]) says
//! whether a tape is a witness.

use dsig_field::keccak::{RC12, State, round};

#[derive(Default)]
pub(super) struct Tape(pub Vec<u64>);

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

    /// The word of the carries of `a + b`.
    pub fn carry(&mut self, a: u64, b: u64) {
        self.word(carries(a, b, 0).1);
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

    /// `turboShake1BlockW`: the state after `tag` and `words` are absorbed, and after each round.
    pub fn sponge(&mut self, tag: &[u8], words: &[u64]) -> [u64; 4] {
        let mut block = tag.to_vec();
        block.extend(words.iter().flat_map(|w| w.to_le_bytes()));
        assert!(block.len() <= 135, "one block");
        block.push(0x1f);
        block.resize(200, 0);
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
