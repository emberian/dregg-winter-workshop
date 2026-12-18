//! One evaluation of the compiled `BinPcs` opening verifier, `Dsig.Verifier.BinPcsC`
//! (dsig-v2/lean/Dsig/Verifier/BinPcsC.lean, compiled and linked by `build.rs`): the state its
//! operations `bp_*` act on, reached through the address every call carries as its first
//! argument, so the compiled code keeps no global state.
//!
//! The Lean proofs (`Dsig.Verifier.BinPcsCCoins`) are about the instance whose operations are
//! `Dsig.Spine.BinPcsVerify`'s (`Dsig.Verifier.BinPcsCModel.instModel`). What the operations here
//! must do for a theorem there to describe a run here:
//!
//! * handles name `GF(2^320)` values that never change: `zero`, `one`, and every value an
//!   operation makes (`pext`, `draw_ext`); a handle that names no value fails the evaluation;
//! * `word(i)`: word `i` of the statement (the parameters' `descriptor_words`), zero past them;
//! * `pext(k, i)`, `pword(k, i)`: the proof's values and words by kind, zero past what it holds
//!   (`BinPcsCModel.pextM`, `pwordM`); the parsed proof is what `BinPcsVerify.decodeProof`
//!   reads, the one precondition the theorems name;
//! * the token is `len + 2^32 lenW` of the two scratch lists, which only grow: `push(t, h)` and
//!   `push_w(t, w)` append when `t` is the current token, `get(t, i)` and `get_w(t, i)` read an
//!   entry below the token's length, and a transcript operation takes the current token and
//!   returns it; anything else fails the evaluation, as does a list reaching `2^32` entries;
//! * `align`, `absorb_word`, `absorb_ext`, `draw_ext`, `draw_word` are `BinTranscript`'s;
//!   `drawn` is the last word `draw_word` drew;
//! * `assert_zero(t, h)` fails the evaluation unless `h`'s value is zero;
//! * `claim(0, _)` is the number of claims, `claim(1, i)` the number of coordinates of claim
//!   `i`'s point, zero past them (`BinPcsCModel.claimM`); `cpt(i, j)` and `cval(i)` are claim
//!   `i`'s coordinate `j` and value as handles, zero past them;
//! * `mul`, `add`, `mul_g` (`BinExt::mul_gf64` by a word), `of_g` (`BinExt::from_gf64`), `mul_y`
//!   make the handle of the value they compute; `bit(h, k)` is bit `k` of `h`'s value
//!   (`BinExt::bit`, zero from `k = 320`); `gmul` is `GF2_64`'s product of two words, `ginv`
//!   its inverse of a word (zero at zero).
//!
//! A failed evaluation has no result.
// The compiled verifier replaces `verify_inner`'s covered path at the switch; until then only
// the test beside the Rust replay runs it.
#![cfg(test)]

use crate::merkle::BinDigest;
use crate::{BinExt, BinPcsProof, BinTranscript, GF2_64};

unsafe extern "C" {
    fn bp_words_ok(cx: u64) -> u64;
    fn bp_coins_bound(cx: u64, t: u64) -> u64;
    fn bp_algebra(cx: u64, t: u64) -> u64;
    fn bp_tw_table(cx: u64, t: u64) -> u64;
    fn bp_twiddle(cx: u64, t: u64, tb: u64, step: u64, j: u64) -> u64;
    fn bp_point(cx: u64, t: u64, tb: u64, step: u64, idx: u64) -> u64;
    fn bp_sort_queries(cx: u64, t: u64, qb: u64, q: u64) -> u64;
}

const ZERO_H: u64 = 0;
const ONE_H: u64 = 1;
const LOW: u64 = 0xffff_ffff;

/// The state of one evaluation.
pub(crate) struct Arena<'a> {
    vals: Vec<BinExt>,
    scratch: Vec<u64>,
    scratch_w: Vec<u64>,
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    proof: &'a BinPcsProof,
    t: &'a mut BinTranscript,
    last: u64,
    failed: bool,
    /// Products in `GF(2^320)` (`mul`), by a `GF(2^64)` word (`mul_g`), and in `GF(2^64)` (`gmul`).
    pub(crate) products: [u64; 3],
    /// Inverses in `GF(2^64)` (`ginv`).
    pub(crate) inverses: u64,
}

impl<'a> Arena<'a> {
    /// An evaluation of the statement `words` and `claims` on `proof`, drawing from `t`.
    pub(crate) fn new(
        words: &'a [u64],
        claims: &'a [(Vec<BinExt>, BinExt)],
        proof: &'a BinPcsProof,
        t: &'a mut BinTranscript,
    ) -> Self {
        Self {
            vals: vec![BinExt::ZERO, BinExt::ONE],
            scratch: Vec::new(),
            scratch_w: Vec::new(),
            words,
            claims,
            proof,
            t,
            last: 0,
            failed: false,
            products: [0; 3],
            inverses: 0,
        }
    }

    pub(crate) fn failed(&self) -> bool {
        self.failed
    }

    /// The scratch list's values (`None` once a handle names no value).
    pub(crate) fn scratch_values(&self) -> Option<Vec<BinExt>> {
        self.scratch.iter().map(|&h| self.vals.get(h as usize).copied()).collect()
    }

    pub(crate) fn scratch_words(&self) -> &[u64] {
        &self.scratch_w
    }

    fn token(&self) -> u64 {
        self.scratch.len() as u64 | (self.scratch_w.len() as u64) << 32
    }

    fn make(&mut self, v: BinExt) -> u64 {
        if v == BinExt::ZERO {
            return ZERO_H;
        }
        self.vals.push(v);
        (self.vals.len() - 1) as u64
    }

    fn value(&mut self, h: u64) -> BinExt {
        match self.vals.get(h as usize) {
            Some(&v) => v,
            None => {
                self.failed = true;
                BinExt::ZERO
            }
        }
    }

    /// A transcript operation's token: the current one, else the evaluation fails.
    fn current(&mut self, t: u64) -> bool {
        let ok = t == self.token();
        self.failed |= !ok;
        ok
    }

    fn pext(&mut self, k: u64, i: u64) -> u64 {
        let p = self.proof;
        let i = i as usize;
        let v = match k {
            0 => p.lane_evals.get(i / 64).map(|l| l[i % 64]),
            1 => p.sumcheck.get(i / 2).map(|m| m[i % 2]),
            2 => p.fold_terms.get(i / 2).map(|m| m[i % 2]),
            3 => p.final_coeffs.get(i).copied(),
            _ => None,
        };
        self.make(v.unwrap_or(BinExt::ZERO))
    }

    fn pword(&self, k: u64, i: u64) -> u64 {
        let p = self.proof;
        match k {
            0 => (match i {
                0 => p.lane_evals.len(),
                1 => p.sumcheck.len(),
                2 => p.fold_terms.len(),
                3 => p.inner_roots.len(),
                4 => p.final_coeffs.len(),
                5 => p.openings.len(),
                6 => p.canopies.len(),
                _ => 0,
            }) as u64,
            1 => p.pow_nonce,
            2 => p.inner_roots.get(i as usize / 8).map_or(0, |d: &BinDigest| {
                let w = (i % 8) as usize * 8;
                u64::from_le_bytes(d[w..w + 8].try_into().expect("eight bytes"))
            }),
            _ => 0,
        }
    }

    fn push(&mut self, t: u64, h: u64) -> u64 {
        if t != self.token() || h as usize >= self.vals.len() || self.scratch.len() as u64 >= LOW {
            self.failed = true;
            return self.token();
        }
        self.scratch.push(h);
        self.token()
    }

    fn get(&mut self, t: u64, i: u64) -> u64 {
        if i >= t & LOW || (t & LOW) as usize > self.scratch.len() {
            self.failed = true;
            return ZERO_H;
        }
        self.scratch[i as usize]
    }

    fn push_w(&mut self, t: u64, w: u64) -> u64 {
        if t != self.token() || self.scratch_w.len() as u64 >= LOW {
            self.failed = true;
            return self.token();
        }
        self.scratch_w.push(w);
        self.token()
    }

    fn get_w(&mut self, t: u64, i: u64) -> u64 {
        if i >= t >> 32 || (t >> 32) as usize > self.scratch_w.len() {
            self.failed = true;
            return 0;
        }
        self.scratch_w[i as usize]
    }

    fn align(&mut self, t: u64) -> u64 {
        if self.current(t) {
            self.t.align();
        }
        t
    }

    fn absorb_word(&mut self, t: u64, w: u64) -> u64 {
        if self.current(t) {
            self.t.absorb_word(b"binpcs/lean", w);
        }
        t
    }

    fn absorb_ext(&mut self, t: u64, h: u64) -> u64 {
        let v = self.value(h);
        if self.current(t) {
            self.t.absorb_ext(b"binpcs/lean", &[v]);
        }
        t
    }

    fn draw_ext(&mut self, t: u64) -> u64 {
        if !self.current(t) {
            return t;
        }
        let v = self.t.challenge_ext();
        let h = self.make(v);
        self.push(t, h)
    }

    fn draw_word(&mut self, t: u64) -> u64 {
        if self.current(t) {
            self.last = self.t.draw_word();
        }
        t
    }

    fn assert_zero(&mut self, t: u64, h: u64) -> u64 {
        if self.value(h) != BinExt::ZERO {
            self.failed = true;
        }
        t
    }

    fn mul(&mut self, a: u64, b: u64) -> u64 {
        self.products[0] += 1;
        let v = self.value(a) * self.value(b);
        self.make(v)
    }

    fn add(&mut self, a: u64, b: u64) -> u64 {
        let v = self.value(a) + self.value(b);
        self.make(v)
    }

    fn mul_g(&mut self, a: u64, g: u64) -> u64 {
        self.products[1] += 1;
        let v = self.value(a).mul_gf64(GF2_64(g));
        self.make(v)
    }

    fn mul_y(&mut self, a: u64) -> u64 {
        let v = self.value(a).mul_y();
        self.make(v)
    }

    fn bit(&mut self, a: u64, k: u64) -> u64 {
        let v = self.value(a);
        if k < 320 { v.bit(k as usize) } else { 0 }
    }

    fn cpt(&mut self, i: u64, j: u64) -> u64 {
        let v = self.claims.get(i as usize).and_then(|(z, _)| z.get(j as usize).copied());
        self.make(v.unwrap_or(BinExt::ZERO))
    }

    fn cval(&mut self, i: u64) -> u64 {
        let v = self.claims.get(i as usize).map(|(_, v)| *v);
        self.make(v.unwrap_or(BinExt::ZERO))
    }

    /// Run `f` with the address the compiled code passes back to every operation.
    fn call(&mut self, f: impl FnOnce(u64) -> u64) -> u64 {
        let cx = self as *mut Self as usize as u64;
        f(cx)
    }
}

/// The arena an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`Arena::call`] passed for the duration of its call into the compiled
/// code, and nothing else borrows the arena meanwhile.
unsafe fn arena<'b>(cx: u64) -> &'b mut Arena<'b> {
    unsafe { &mut *(cx as usize as *mut Arena<'b>) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_zero(_cx: u64) -> u64 {
    ZERO_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_one(_cx: u64) -> u64 {
    ONE_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_word(cx: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    a.words.get(i as usize).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_pext(cx: u64, k: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.pext(k, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_pword(cx: u64, k: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.pword(k, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_push(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.push(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_get(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.get(t, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_push_w(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { arena(cx) }.push_w(t, w)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_get_w(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.get_w(t, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_align(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.align(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_absorb_word(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { arena(cx) }.absorb_word(t, w)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_absorb_ext(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.absorb_ext(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_draw_ext(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.draw_ext(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_draw_word(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.draw_word(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_drawn(cx: u64, _t: u64) -> u64 {
    unsafe { arena(cx) }.last
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_claim(cx: u64, k: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    match k {
        0 => a.claims.len() as u64,
        1 => a.claims.get(i as usize).map_or(0, |(z, _)| z.len() as u64),
        _ => 0,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_assert_zero(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.assert_zero(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.mul(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.add(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_mul_g(cx: u64, a: u64, g: u64) -> u64 {
    unsafe { arena(cx) }.mul_g(a, g)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_of_g(cx: u64, g: u64) -> u64 {
    unsafe { arena(cx) }.make(BinExt::from_gf64(GF2_64(g)))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_mul_y(cx: u64, a: u64) -> u64 {
    unsafe { arena(cx) }.mul_y(a)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_bit(cx: u64, a: u64, k: u64) -> u64 {
    unsafe { arena(cx) }.bit(a, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_gmul(cx: u64, a: u64, b: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    ar.products[2] += 1;
    (GF2_64(a) * GF2_64(b)).0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_ginv(cx: u64, a: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    ar.inverses += 1;
    GF2_64(a).inverse().0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_cpt(cx: u64, i: u64, j: u64) -> u64 {
    unsafe { arena(cx) }.cpt(i, j)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_cval(cx: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.cval(i)
}

/// Whether the compiled code takes the statement `words` (`BinPcsC.wordsOk`).
pub(crate) fn words_ok(words: &[u64], proof: &BinPcsProof) -> bool {
    let mut t = BinTranscript::new(b"dsig-binfield/binpcs-lean/words");
    let mut a = Arena::new(words, &[], proof, &mut t);
    // SAFETY: the compiled code reaches the arena only through the operations above, each given
    // `cx`; the arena is not otherwise used until the call returns.
    let ok = a.call(|cx| unsafe { bp_words_ok(cx) });
    ok == 1 && !a.failed
}

/// Run the compiled replay of an opening inside a proof (`BinPcsC.coinsBound`, the export
/// `bp_coins_bound`) on `proof` at the statement `words`, drawing from `t`. The arena after it:
/// on its scratch list `eta`, `alpha` and every round's pair (a tail round's as `(r, 0)`), on its
/// word list the grinding word and the drawn stage-0 fiber indices.
pub(crate) fn coins_bound<'a>(
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    proof: &'a BinPcsProof,
    t: &'a mut BinTranscript,
) -> Arena<'a> {
    let mut a = Arena::new(words, claims, proof, t);
    // SAFETY: as in `words_ok`.
    let tk = a.call(|cx| unsafe { bp_coins_bound(cx, 0) });
    if tk != a.token() {
        a.failed = true;
    }
    a
}

/// Run the compiled checks of an opening inside a proof before its query phase
/// (`BinPcsC.algebraChecked`, the export `bp_algebra`): the code's own checks of the statement,
/// the claims and the proof's lengths, the transcript's coins, the column checks, the sum-check's
/// last claim and the grinding checks. The arena after it; a refusal is `failed()`.
pub(crate) fn algebra<'a>(
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    proof: &'a BinPcsProof,
    t: &'a mut BinTranscript,
) -> Arena<'a> {
    let mut a = Arena::new(words, claims, proof, t);
    // SAFETY: as in `words_ok`.
    let tk = a.call(|cx| unsafe { bp_algebra(cx, 0) });
    if tk != a.token() {
        a.failed = true;
    }
    a
}

mod tests {
    use super::*;
    use crate::pcs::{BinPcsParams, BoundStatement, commit, open_bound_with_coins, verify_bound};
    use crate::poly::mle_eval_bits;
    use crate::{BinTarget, Destination};
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    /// The compiled replay draws what the prover drew and leaves the transcript where the Rust
    /// verifier leaves it, on openings at plan-table shapes (one and two stages, one and several
    /// claims, with and without grinding).
    #[test]
    fn compiled_coins_bound_match_the_rust_replay() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 1u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 2),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 3),
            (18, BinTarget::Everyday80, Destination::Offchain, 2, 5),
            (20, BinTarget::Common128, Destination::Chain, 1, 4),
            (20, BinTarget::Common128, Destination::Offchain, 1, 6),
        ] {
            let mut rng = SplitMix64::new(seed);
            let params = BinPcsParams::for_destination(n, target, dest).expect("a plan-table shape");
            let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
                .map(|_| {
                    let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
                    let v = mle_eval_bits(&words, &z);
                    (z, v)
                })
                .collect();
            let bound = BoundStatement::new(&params, &comm);
            let start = BinTranscript::new(b"binpcs-lean/coins");
            let (proof, coins) =
                open_bound_with_coins(&bound, &state, &claims, None, &mut start.clone()).expect("honest opening");

            let desc = params.descriptor_words();
            assert!(words_ok(&desc, &proof), "n = {n} {target:?}: the code takes the descriptor");
            let mut tl = start.clone();
            let a = coins_bound(&desc, &claims, &proof, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?}");
            let s = a.scratch_values().expect("handles");
            let total_folds = params.word_vars - params.final_vars;
            assert_eq!(s.len(), 2 + 2 * params.word_vars);
            assert_eq!((s[0], s[1]), (coins.eta, coins.ring_alpha));
            let folds: Vec<(BinExt, BinExt)> = (0..total_folds).map(|j| (s[2 + 2 * j], s[3 + 2 * j])).collect();
            assert_eq!(folds, coins.folds);
            assert!((total_folds..params.word_vars).all(|j| s[3 + 2 * j] == BinExt::ZERO));
            let ws = a.scratch_words();
            assert_eq!(ws.len(), 1 + params.queries);
            if params.pow_bits > 0 {
                assert_eq!(ws[0] & ((1u64 << params.pow_bits) - 1), 0, "the grinding word passes");
            }
            let mut q: Vec<usize> = ws[1..].iter().map(|&x| x as usize).collect();
            q.sort_unstable();
            q.dedup();
            assert_eq!(q, coins.queries);
            drop(a);

            let mut tr = start.clone();
            assert_eq!(verify_bound(&bound, &comm, &claims, &proof, &mut tr), Ok(()));
            assert_eq!(tl.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the Rust's does");
            assert_eq!((tl.pending_len(), tl.squeeze_pos()), (tr.pending_len(), tr.squeeze_pos()));
        }
    }

    /// An honest opening at a plan-table shape: its parameters, bound statement, commitment,
    /// claims, proof and the transcript before it.
    fn honest_case(
        n: usize,
        target: BinTarget,
        dest: Destination,
        k: usize,
        seed: u64,
    ) -> (BinPcsParams, crate::pcs::BinCommitment, Vec<(Vec<BinExt>, BinExt)>, BinPcsProof, BinTranscript) {
        let mut rng = SplitMix64::new(seed);
        let params = BinPcsParams::for_destination(n, target, dest).expect("a plan-table shape");
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
            .map(|_| {
                let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        let bound = BoundStatement::new(&params, &comm);
        let start = BinTranscript::new(b"binpcs-lean/algebra");
        let (proof, _) =
            open_bound_with_coins(&bound, &state, &claims, None, &mut start.clone()).expect("honest opening");
        (params, comm, claims, proof, start)
    }

    /// The compiled checks before the query phase (the coins, the column checks, the sum-check's
    /// last claim, grinding) take every honest opening and leave the transcript where the Rust
    /// verifier's does, and refuse every opening with a changed lane, claim value, sum-check
    /// message, fold term or final coefficient, which the Rust verifier refuses too.
    #[test]
    fn compiled_algebra_agrees_with_the_rust_verifier() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 11u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 12),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 13),
            (20, BinTarget::Common128, Destination::Offchain, 1, 14),
        ] {
            let (params, comm, claims, proof, start) = honest_case(n, target, dest, k, seed);
            let bound = BoundStatement::new(&params, &comm);
            let desc = params.descriptor_words();
            let mut tl = start.clone();
            let a = algebra(&desc, &claims, &proof, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?}: the compiled checks take an honest opening");
            let products = a.products;
            drop(a);
            let mut tr = start.clone();
            assert_eq!(verify_bound(&bound, &comm, &claims, &proof, &mut tr), Ok(()));
            assert_eq!(tl.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the Rust's does");
            assert!(products[0] > 0 && products[1] > 0 && products[2] > 0);

            let one = BinExt::ONE;
            let mut cases: Vec<(&str, Vec<(Vec<BinExt>, BinExt)>, BinPcsProof)> = Vec::new();
            let mut p = proof.clone();
            p.lane_evals[k - 1][5] += one;
            cases.push(("lane", claims.clone(), p));
            let mut c = claims.clone();
            c[0].1 += one;
            cases.push(("claim value", c, proof.clone()));
            let mut p = proof.clone();
            p.sumcheck[params.word_vars - 1][0] += one;
            cases.push(("last sum-check message", claims.clone(), p));
            let mut p = proof.clone();
            p.fold_terms[0][1] += one;
            cases.push(("fold term", claims.clone(), p));
            let mut p = proof.clone();
            p.final_coeffs[0] += one;
            cases.push(("final coefficient", claims.clone(), p));
            for (what, c, p) in &cases {
                let mut tr = start.clone();
                assert!(verify_bound(&bound, &comm, c, p, &mut tr).is_err(), "n = {n} {target:?} {what}");
                let mut tl = start.clone();
                assert!(algebra(&desc, c, p, &mut tl).failed(), "n = {n} {target:?}: a changed {what} is refused");
            }
        }
    }

    /// The compiled twiddle table (`BinPcsC.twTable`) with `twiddleC` and `pointC` read from it is
    /// `Subspaces::coset(d0, word_vars + 1)` at every step, and the compiled sort of the drawn
    /// stage-0 fiber indices (`BinPcsC.sortGo`) is `sort_unstable` then `dedup`, on the coins of
    /// openings at plan-table shapes and on a list with repeats.
    #[test]
    fn compiled_twiddles_and_query_sort_match_the_rust() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 21u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 22),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 23),
            (20, BinTarget::Common128, Destination::Offchain, 1, 24),
        ] {
            let (params, _comm, claims, proof, start) = honest_case(n, target, dest, k, seed);
            let desc = params.descriptor_words();
            let mut tl = start.clone();
            let mut a = coins_bound(&desc, &claims, &proof, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?}");
            let t0 = a.token();
            let tb = t0 >> 32;
            // SAFETY: as in `words_ok`.
            let t1 = a.call(|cx| unsafe { bp_tw_table(cx, t0) });
            assert!(!a.failed() && t1 == a.token(), "n = {n} {target:?}: the table is pushed");
            let d0 = params.word_vars + params.log_inv_rate;
            let steps = params.word_vars + 1;
            assert_eq!((t1 >> 32) - tb, (steps * (d0 + 1)) as u64);
            let sub = crate::pcs::Subspaces::coset(d0, steps);
            let mut rng = SplitMix64::new(seed);
            for step in 0..steps {
                let width = d0.saturating_sub(step + 1);
                for r in 0..24u64 {
                    let j = if r < 4 { r } else { rng.next_u64() } & ((1u64 << width) - 1);
                    // SAFETY: as in `words_ok`.
                    let got = a.call(|cx| unsafe { bp_twiddle(cx, t1, tb, step as u64, j) });
                    assert_eq!(got, sub.twiddle(step, j as usize).0, "n = {n} step {step} j {j}");
                    let idx = (j << 1) | (r & 1);
                    // SAFETY: as in `words_ok`.
                    let got = a.call(|cx| unsafe { bp_point(cx, t1, tb, step as u64, idx) });
                    assert_eq!(got, sub.point(step, idx as usize).0, "n = {n} step {step} idx {idx}");
                }
            }
            assert_eq!(a.inverses, steps as u64);
            let q = params.queries as u64;
            // SAFETY: as in `words_ok`.
            let t2 = a.call(|cx| unsafe { bp_sort_queries(cx, t1, 1, q) });
            assert!(!a.failed() && t2 == a.token());
            let mut want = a.scratch_words()[1..1 + q as usize].to_vec();
            want.sort_unstable();
            want.dedup();
            assert_eq!(a.scratch_words()[(t1 >> 32) as usize..], want[..], "n = {n} {target:?}: the sorted queries");
        }
        // A list with repeats, the largest word the code takes and zero.
        let params = BinPcsParams::for_target(14, BinTarget::Qrom128).expect("a plan-table shape");
        let desc = params.descriptor_words();
        let (_, _, _, proof, start) = honest_case(14, BinTarget::Qrom128, Destination::Offchain, 1, 25);
        let mut t = start.clone();
        let mut a = Arena::new(&desc, &[], &proof, &mut t);
        let list = [7u64, 3, 7, 0, u64::MAX - 1, 3, 12, 0, 7];
        a.scratch_w.extend_from_slice(&list);
        let t0 = a.token();
        // SAFETY: as in `words_ok`.
        let t1 = a.call(|cx| unsafe { bp_sort_queries(cx, t0, 0, list.len() as u64) });
        assert!(!a.failed() && t1 == a.token());
        assert_eq!(a.scratch_words()[list.len()..], [0, 3, 7, 12, u64::MAX - 1]);
    }

    /// A descriptor word the code does not take refuses the evaluation before it draws anything.
    #[test]
    fn compiled_coins_bound_refuse_a_descriptor_out_of_range() {
        let params = BinPcsParams::for_target(14, BinTarget::Qrom128).expect("a plan-table shape");
        let proof = BinPcsProof {
            lane_evals: Vec::new(),
            sumcheck: Vec::new(),
            fold_terms: Vec::new(),
            inner_roots: Vec::new(),
            final_coeffs: Vec::new(),
            openings: Vec::new(),
            pow_nonce: 0,
            canopies: Vec::new(),
            digest_width: params.digest_width(),
        };
        let mut desc = params.descriptor_words();
        desc[1] = 71;
        assert!(!words_ok(&desc, &proof));
        let start = BinTranscript::new(b"binpcs-lean/coins");
        let mut t = start.clone();
        assert!(coins_bound(&desc, &[], &proof, &mut t).failed());
        assert_eq!(t.state(), start.state());
    }
}
