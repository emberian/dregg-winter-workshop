//! Windows of committed runs checked against each other by one identity ([`WindowCo`]): the
//! compare of two read-only runs (`memcmp` of account keys, call data against code, ...) with no
//! work per word beyond one pass of a sum-check, and nothing committed beside the runs.
//!
//! Lean leads: `Dsig.Piop.SpanRlc` (two runs of `n` words that agree in
//! `rlc(a, r) = Σ r^i a_i` at a random `r` are equal except with probability `(n - 1) / 2^320`:
//! `rlc_roots_le_binExt320`, `rlc_map_roots_le` for words embedded injectively) and
//! `Dsig.Piop.SpanWindow` (the weights, their extension and the claim's value: `mle_powLt`,
//! `mle_window`, `window_sum`; compare from the hinted first difference: `firstDiff_of_hint`,
//! `window_eq_of_rlc`).
//!
//! **Relation.** A segment of `2^k` words holds runs. Each [`WindowPair`] `(a, b, n)` states that
//! words `a .. a + n` equal words `b .. b + n` of the segment.
//!
//! **Protocol** (after the commitment). The pairs are public and absorbed. Draw `r` and `beta`.
//! With `F(y)` the segment's word `y` embedded in `GF(2^320)` (`BinExt::from_gf64`, injective and
//! linear in the word's bits), pair `k` contributes
//! `beta^k (r^b Σ_{y ∈ [a, a+n)} r^y F(y) + r^a Σ_{y ∈ [b, b+n)} r^y F(y))`, which is
//! `beta^k r^(a+b) (rlc(A, r) + rlc(B, r))` (`window_sum`): zero for every `k` exactly when the
//! identities hold (characteristic 2). So the prover runs one degree-2 sum-check of
//! `Σ_y W(y) F(y) = 0` over the segment's word variables, `W` the sum of the pairs' weights, and
//! sends `F~(rho)` at its point. The verifier evaluates `W~(rho)` itself: pair `k` is
//! `beta^k (r^b (P(a+n) + P(a)) + r^a (P(b+n) + P(b)))` with `P(m) = pow_prefix(rho, m, r)`, the
//! extension of `[x < m] r^x` (Lean `powPrefix`, `mle_powLt`), `O(k^2)` field operations per
//! call. `F~(rho)` is one claim on the bit table: with `c_j = X^(2^j)`, `F(y) = Σ_u bit(u, y)
//! Π_j c_j^(u_j)`, so `F~(rho) = Π_j (1 + c_j) · m~(z, rho)` at `z_j = c_j / (1 + c_j)`.
//!
//! **Soundness.** If some pair differs, `Σ_k beta^k r^(a+b) (rlc(A) + rlc(B))` is a nonzero
//! polynomial in `beta` for all but the `r` that hide that pair (at most `n - 1` of them), so the
//! sum is nonzero except with probability `(n - 1 + #pairs) / 2^320`; the sum-check then ends at a
//! false claim except on a `2k / 2^320` fraction of its points.
//!
//! **Limit: hiding.** The pairs' offsets and lengths are public (view words) and `F~(rho)` is sent
//! in the clear. That is fine for public chain data; a hiding use needs another design.

use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_product_with, reduce_round};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/window/v1";
const LABEL_ROUND: &[u8] = b"dsig-spine/window/round";
const LABEL_FINAL: &[u8] = b"dsig-spine/window/final";

/// Bit-in-word variables.
const BIT_VARS: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowError {
    /// A window outside the segment, a segment of no whole word, or a proof of the wrong size.
    Shape,
    /// The sum-check does not end at `W~(rho) F~(rho)`.
    Final,
}

/// Words `a .. a + len` of the segment equal words `b .. b + len`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindowPair {
    pub a: usize,
    pub b: usize,
    pub len: usize,
}

/// Window identities on one segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WindowCo {
    pub seg: SegId,
    pub pairs: Vec<WindowPair>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WindowProof {
    pub rounds: Vec<Vec<BinExt>>,
    /// `F~(rho)`.
    pub value: BinExt,
}

/// `r^e`.
fn pow(r: BinExt, mut e: usize) -> BinExt {
    let (mut acc, mut base) = (BinExt::ONE, r);
    while e > 0 {
        if e & 1 == 1 {
            acc *= base;
        }
        base *= base;
        e >>= 1;
    }
    acc
}

/// `eq(z, k)` at the bits of `k`, least significant first; zero when `k ≥ 2^|z|` (Lean
/// `Tiling.eqAt`).
fn eq_at(z: &[BinExt], k: usize) -> BinExt {
    z.iter()
        .enumerate()
        .fold(BinExt::ONE, |acc, (i, &zi)| acc * if (k >> i) & 1 == 1 { zi } else { BinExt::ONE ^ zi })
        * BinExt::from_bit(k >> z.len() == 0)
}

/// The extension of `[x < n] r^x` at `z` (Lean `SpanWindow.powPrefix`, `mle_powLt`).
pub fn pow_prefix(z: &[BinExt], n: usize, r: BinExt) -> BinExt {
    match z.split_first() {
        None => BinExt::from_bit(n != 0),
        Some((&z0, z)) => {
            let (q, rr) = (n / 2, r * r);
            let b = pow_prefix(z, q, rr);
            let a = if n % 2 == 1 { b ^ (pow(rr, q) * eq_at(z, q)) } else { b };
            a ^ (z0 * ((r * b) ^ a))
        }
    }
}

/// `c_j = X^(2^j)` in `GF(2^64)`, embedded.
fn lane_c(j: usize) -> BinExt {
    BinExt::from_gf64(GF2_64(1u64 << (1 << j)))
}

impl WindowCo {
    pub fn new(layout: &Layout, seg: SegId, pairs: Vec<WindowPair>) -> Result<Self, WindowError> {
        let co = Self { seg, pairs };
        co.word_vars(layout)?;
        Ok(co)
    }

    /// The segment's word variables, after checking every window fits.
    fn word_vars(&self, layout: &Layout) -> Result<usize, WindowError> {
        let vars = layout.segments().get(self.seg.0).ok_or(WindowError::Shape)?.vars;
        let wv = vars.checked_sub(BIT_VARS).ok_or(WindowError::Shape)?;
        let words = 1usize << wv;
        let fits = |s: usize, n: usize| s.checked_add(n).is_some_and(|e| e <= words);
        if !self.pairs.iter().all(|p| fits(p.a, p.len) && fits(p.b, p.len)) {
            return Err(WindowError::Shape);
        }
        Ok(wv)
    }

    fn bind(&self, t: &mut BinTranscript) -> (BinExt, BinExt) {
        let mut words = vec![self.seg.0 as u64, self.pairs.len() as u64];
        for p in &self.pairs {
            words.extend([p.a as u64, p.b as u64, p.len as u64]);
        }
        t.absorb_words(LABEL, &words);
        (t.challenge_ext(), t.challenge_ext())
    }

    /// `W` over the segment's words.
    fn weights(&self, words: usize, r: BinExt, beta: BinExt) -> Vec<BinExt> {
        let mut w = vec![BinExt::ZERO; words];
        let mut g = BinExt::ONE;
        for p in &self.pairs {
            for (s, other) in [(p.a, p.b), (p.b, p.a)] {
                let mut c = g * pow(r, other) * pow(r, s);
                for x in &mut w[s..s + p.len] {
                    *x ^= c;
                    c *= r;
                }
            }
            g *= beta;
        }
        w
    }

    /// `W~(rho)`, the verifier's.
    fn weight_eval(&self, rho: &[BinExt], r: BinExt, beta: BinExt) -> BinExt {
        let window = |s: usize, n: usize| pow_prefix(rho, s + n, r) ^ pow_prefix(rho, s, r);
        let mut g = BinExt::ONE;
        self.pairs.iter().fold(BinExt::ZERO, |acc, p| {
            let term = g * ((pow(r, p.b) * window(p.a, p.len)) ^ (pow(r, p.a) * window(p.b, p.len)));
            g *= beta;
            acc ^ term
        })
    }

    /// The table claim of `F~(rho) = value`: `m~(z, rho) = value / Π_j (1 + c_j)`.
    fn claim(&self, layout: &Layout, rho: &[BinExt], value: BinExt) -> Claim {
        let mut scale = BinExt::ONE;
        let mut point = Vec::with_capacity(BIT_VARS + rho.len());
        for j in 0..BIT_VARS {
            let c = lane_c(j);
            let d = BinExt::ONE ^ c;
            point.push(c * d.inverse());
            scale *= d;
        }
        point.extend_from_slice(rho);
        (layout.lift(self.seg, &point), value * scale.inverse())
    }
}

impl CoProver for WindowCo {
    type Proof = WindowProof;
    type Error = WindowError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WindowProof, Vec<Claim>), WindowError> {
        let wv = self.word_vars(table.layout)?;
        let (r, beta) = self.bind(t);
        let f: Vec<BinExt> = table.segment(self.seg).iter().map(|&x| BinExt::from_gf64(GF2_64(x))).collect();
        let w = self.weights(1 << wv, r, beta);
        let mut rounds = Vec::with_capacity(wv);
        let (rho, finals) = prove_product_with(vec![w, f], |msg| {
            t.absorb_ext(LABEL_ROUND, msg);
            rounds.push(msg.to_vec());
            t.challenge_ext()
        });
        let value = finals[1];
        t.absorb_ext(LABEL_FINAL, &[value]);
        let claim = self.claim(table.layout, &rho, value);
        Ok((WindowProof { rounds, value }, vec![claim]))
    }
}

impl CoVerifier for WindowCo {
    type Proof = WindowProof;
    type Error = WindowError;

    fn verify(&self, layout: &Layout, proof: &WindowProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WindowError> {
        let wv = self.word_vars(layout)?;
        if proof.rounds.len() != wv {
            return Err(WindowError::Shape);
        }
        let (r, beta) = self.bind(t);
        let mut claim = BinExt::ZERO;
        let mut rho = Vec::with_capacity(wv);
        for msg in &proof.rounds {
            t.absorb_ext(LABEL_ROUND, msg);
            let x = t.challenge_ext();
            claim = reduce_round(claim, msg, 2, x).ok_or(WindowError::Shape)?;
            rho.push(x);
        }
        t.absorb_ext(LABEL_FINAL, &[proof.value]);
        if claim != self.weight_eval(&rho, r, beta) * proof.value {
            return Err(WindowError::Final);
        }
        Ok(vec![self.claim(layout, &rho, proof.value)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    /// `pow_prefix` is the extension of `[x < n] r^x`: at a Boolean point it is `r^x` below `n`
    /// and zero above, and it is multilinear.
    fn random_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn pow_prefix_is_the_extension_of_the_window_weight() {
        let mut rng = XofRng::from_seed([5; 32]);
        let r = random_ext(&mut rng);
        let k = 5;
        for n in [0, 1, 7, 16, 31, 32, 40] {
            for x in 0..1usize << k {
                let z: Vec<BinExt> = (0..k).map(|i| BinExt::from_bit((x >> i) & 1 == 1)).collect();
                let want = if x < n { pow(r, x) } else { BinExt::ZERO };
                assert_eq!(pow_prefix(&z, n, r), want, "n = {n}, x = {x}");
            }
            let z: Vec<BinExt> = (0..k).map(|_| random_ext(&mut rng)).collect();
            let sum = (0..1usize << k).fold(BinExt::ZERO, |acc, x| {
                acc ^ (if x < n { pow(r, x) } else { BinExt::ZERO } * eq_at(&z, x))
            });
            assert_eq!(pow_prefix(&z, n, r), sum, "n = {n} at a random point");
        }
    }

    fn setup(differ: bool) -> (Layout, Vec<u64>, WindowCo) {
        let layout = Layout::new(&[("other", 9), ("runs", 6 + 10)]).unwrap();
        let seg = layout.id("runs").unwrap();
        let mut rng = XofRng::from_seed([9; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let base = layout.word_range(seg).start;
        let pairs = vec![
            WindowPair { a: 3, b: 500, len: 37 },
            WindowPair { a: 100, b: 101, len: 1 },
            WindowPair { a: 700, b: 900, len: 124 },
        ];
        for p in &pairs {
            for i in 0..p.len {
                words[base + p.b + i] = words[base + p.a + i];
            }
        }
        if differ {
            words[base + 900 + 77] ^= 1 << 40;
        }
        (layout.clone(), words, WindowCo::new(&layout, seg, pairs).unwrap())
    }

    fn roundtrip(differ: bool) -> Result<(), String> {
        let (layout, words, co) = setup(differ);
        let mut t = BinTranscript::new(b"window-test");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"win", &mut t).map_err(|e| format!("{e:?}"))?;
        let proof = sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?;
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let mut tv = BinTranscript::new(b"window-test");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"win", &mut tv).map_err(|e| format!("{e:?}"))?;
        sv.run(&co, &proof, &mut tv).map_err(|e| format!("{e:?}"))?;
        sv.finish(&opening, &mut tv).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn equal_windows_prove_and_open() {
        roundtrip(false).unwrap();
    }

    #[test]
    fn a_window_that_differs_in_one_bit_does_not_verify() {
        assert!(roundtrip(true).is_err());
    }
}
