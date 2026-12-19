//! Several claims on one packed bit table, reduced to one before the opening.
//!
//! **Linear claims.** The claims are made on a table `P` that is a public linear image of the
//! committed table `m : {0,1}^n -> {0,1}` (bit `b` of word `w` is index `64 w + b`), given by a
//! [`ClaimView`]: a claim `P~(z) = v` is the linear claim `sum_k c_k <m, w_k> = v`, each [`Term`]
//! `c_k w_k` a weight on `m`'s positions in product form, `w(u, y) = prod_j lane_j[u_j] eq(point, y)`
//! for bit `u` of word `y`. With `lane_j = (1 + z_j, z_j)`, `<m, w> = m~(z)`; other lane pairs
//! weigh the bits of a word otherwise (`(1, X^(2^j))` evaluates the word as a `GF(2^64)` element).
//! [`Identity`] is `m` itself (one term, `m~(z)`); a tiled [`crate::Layout`] maps a logical claim
//! to its pieces.
//!
//! **Batch.** With a challenge `gamma` drawn after every claim is absorbed, the claims become the
//! single sum `sum_x m(x) K(x) = sum_i gamma^i v_i` for `K = sum_i gamma^i sum_k c_ik w_ik`. A
//! degree-2 sum-check, variable `0` first, reduces it to `m~(r) = v` at a fresh point `r`. Each
//! round sends `(c0, c2)` of `g(X) = c0 + c1 X + c2 X^2`; in characteristic 2 the round claim
//! `g(0) + g(1)` is `c1 + c2`, which fixes `c1`. The verifier is the Lean definition
//! `Dsig.Verifier.ClaimBatchC.receive` compiled to C (`crate::claim_batch_lean`), in both modes:
//! it absorbs the claim count and the claims' values, draws `gamma`, runs the rounds, receives
//! `m~(r)` and checks the last round against `m~(r) K~(r)`, evaluating `K~(r)` itself from the
//! view's words (`ClaimView::shape_words`), which
//! `Dsig.Verifier.ClaimBatchCSound.batchWeight_eq_weightAt'` proves is `ClaimBatch.weightAt` of
//! the claims' linear claims. A claim's point is bound before it reaches the batch (derived from
//! earlier challenges by a coprocessor, or absorbed on entry by [`BoundClaims::bind_external`]);
//! its terms are a public function of the point and the view, which the caller has bound (the slab
//! absorbs its layout with the commitment).
//!
//! The slab ([`crate::slab`]) runs it whenever there are two claims or more, or the layout is
//! tiled, so its `BinPcs` opening always proves one plain claim: the opening's per-claim cost
//! (64 lane values, 2,560 bytes, and a pass over the claim's words) is paid once. `dsig-compress`
//! uses it for the claims its OuterLab71 wrap discharges.
//!
//! **Prover.** Nothing of size `2^n` is built per claim. A term's word point has a Boolean tail
//! (a claim lifted from a segment, a piece's selector), so `eq(point, .)` lives on one aligned
//! block of words, its *support*. One parallel pass gives every term's 64 lane values
//! `s(u) = sum_y eq(point, y) m(u, y)` over its support ([`dsig_binfield::pcs::lane_evals`]);
//! terms with the same lane pairs (the terms of one claim) share a 64-entry weight table and sum
//! their scaled lane values, and the six in-word rounds fold these. After them, at `rho`,
//! `M(y) = m~(rho, y)` (one byte-table pass) and `K'(y) = sum_k c_k lane_k(rho) eq(point_k, y)`
//! (one pass over the supports) are tables of `2^(n-6)` entries; each remaining round folds both
//! and computes the next round's message in the same pass.
//!
//! **Soundness** (Lean: `Dsig.Spine.ClaimBatch.claim_batch_sound`, over linear claims with
//! product-form weights). If some claim is false, `sum_i gamma^i (P~(z_i) - v_i)` is a nonzero
//! polynomial in `gamma` of degree below the number of claims `K`, so at most `K - 1` values of
//! `gamma` hide it; for every other `gamma` the batched sum is false and the sum-check ends at a
//! point where the reduced claim is false except on a `2n / 2^320` fraction of its challenges.
//! Every claim is absorbed before `gamma`: values chosen after it can cancel (`v_0 + gamma d`,
//! `v_1 + d`).

use dsig_binfield::ext::{fold_slice, mul_add_slice, pair_products_c02};
use dsig_binfield::pcs::{lane_evals, lane_evals_strided};
use dsig_binfield::poly::StreamingEq;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::par;

use crate::bit_stream::ByteLut;
use crate::claim_batch_lean::{Padded, TilingWeight};
use crate::hidden::{Hid, Plain, Tx};

/// `m~(point) = value` on a packed bit table (`point[i]` binds index bit `i`).
pub type BinClaim = (Vec<BinExt>, BinExt);

pub(crate) const LABEL_HEAD: &[u8] = b"dsig-slab/claim-batch/v1";
const LABEL_POINT: &[u8] = b"dsig-slab/claim-batch/point";
pub(crate) const LABEL_VALUE: &[u8] = b"dsig-slab/claim-batch/value";
pub(crate) const LABEL_ROUND: &[u8] = b"dsig-slab/claim-batch/round";
pub(crate) const LABEL_FINAL: &[u8] = b"dsig-slab/claim-batch/final";

/// Bit-in-word variables, bound first.
const LANE_VARS: usize = 6;

/// One term `coef * <m, w>` of a linear claim, `w(u, y) = prod_j lane[j][u_j] * eq(point, y)` for
/// bit `u` of word `y`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub coef: BinExt,
    /// The weight of the six bit-in-word variables, one pair per variable: bit `u` of a word
    /// weighs `prod_j lane[j][u_j]`. `eq(z, .)` is `lane[j] = [1 + z_j, z_j]`.
    pub lane: [[BinExt; 2]; LANE_VARS],
    /// The point of the word variables.
    pub point: Vec<BinExt>,
}

impl Term {
    /// `coef * m~(z)` (`z` a table point, bit-in-word coordinates first).
    pub fn eq(coef: BinExt, z: &[BinExt]) -> Self {
        assert!(z.len() >= LANE_VARS, "a point of whole words");
        Self { coef, lane: core::array::from_fn(|j| [BinExt::ONE ^ z[j], z[j]]), point: z[LANE_VARS..].to_vec() }
    }

    /// The term's value `coef * <m, w>` on the packed table `words`.
    pub fn eval(&self, words: &[u64]) -> BinExt {
        assert_eq!(words.len(), 1 << self.point.len());
        let s = support_lanes(words, &self.point);
        let w = lane_table(&self.lane);
        self.coef * w.iter().zip(&s).fold(BinExt::ZERO, |acc, (a, b)| acc ^ (*a * *b))
    }
}

#[cfg(test)]
impl Term {
    /// The term's weight at the committed point `r`, written out:
    /// `coef · Π_j ((1 + r_j) lane_j[0] + r_j lane_j[1]) · eq(point, r[6..])`. The verifier takes
    /// this from the compiled Lean (`crate::claim_batch_lean`); tests compare against this form.
    pub(crate) fn weight_at(&self, r: &[BinExt]) -> BinExt {
        assert_eq!(r.len(), LANE_VARS + self.point.len());
        let lane = self.lane.iter().zip(r).fold(BinExt::ONE, |acc, ([a, b], &rj)| acc * (*a ^ (rj * (*a ^ *b))));
        self.coef * lane * dsig_binfield::poly::eq_eval(&self.point, &r[LANE_VARS..])
    }
}

/// The 64 lane weights `prod_j lane[j][u_j]`.
fn lane_table(lane: &[[BinExt; 2]; LANE_VARS]) -> Vec<BinExt> {
    let mut t = vec![BinExt::ZERO; 1 << LANE_VARS];
    t[0] = BinExt::ONE;
    for (j, [a, b]) in lane.iter().enumerate() {
        for i in 0..1usize << j {
            let v = t[i];
            t[i] = v * *a;
            t[i | 1 << j] = v * *b;
        }
    }
    t
}

/// The aligned block of words on which `eq(point, .)` does not vanish: `point[k..]` is Boolean
/// with bits `sel`, so the block is words `sel << k ..` of length `2^k`. `(k, sel << k)`.
fn support(point: &[BinExt]) -> (usize, usize) {
    let k = point.iter().rposition(|&c| c != BinExt::ZERO && c != BinExt::ONE).map_or(0, |i| i + 1);
    let sel = point[k..].iter().enumerate().fold(0usize, |acc, (i, &c)| acc | (usize::from(c == BinExt::ONE) << i));
    (k, sel << k)
}

/// The 64 lane values `s(u) = sum_y eq(point, y) bit_u(words[y])`, read over the support.
fn support_lanes(words: &[u64], point: &[BinExt]) -> [BinExt; 64] {
    let (k, base) = support(point);
    lane_evals(1 << k, |w| words[base + w], &point[..k])
}

/// The claims' table as a public linear image of the committed table: the claim `P~(z) = v` is
/// `sum_k terms(z)_k = v` on the committed table. The view must be fixed (bound into the
/// transcript, or a public parameter) before the claims are absorbed.
pub trait ClaimView {
    /// Variables of the claims' table: the length of a claim's point.
    fn claim_vars(&self) -> usize;
    /// Variables of the committed table.
    fn committed_vars(&self) -> usize;
    /// The terms of a claim at `z`; their points have `committed_vars() - 6` coordinates. The
    /// prover's: the verifier weighs the claims by [`ClaimView::shape_words`].
    fn terms(&self, z: &[BinExt]) -> Vec<Term>;
    /// The view as the words of the compiled tiling weight (`Dsig.Verifier.ClaimBatchC`, the
    /// layout of `layout::shape_words_of`): what the verifier weighs the batch by. Its terms must be
    /// those words' terms (`ClaimBatchSpec.Shape.terms`).
    fn shape_words(&self) -> Vec<u64>;
}

/// The committed table itself, of `.0` variables: `terms(z) = [m~(z)]`.
pub struct Identity(pub usize);

impl ClaimView for Identity {
    fn claim_vars(&self) -> usize {
        self.0
    }

    fn committed_vars(&self) -> usize {
        self.0
    }

    fn terms(&self, z: &[BinExt]) -> Vec<Term> {
        vec![Term::eq(BinExt::ONE, z)]
    }

    /// An untiled table of `.0` variables with no segments.
    fn shape_words(&self) -> Vec<u64> {
        vec![0, self.0 as u64, self.0 as u64, 0, 0, 0]
    }
}

/// A linear claim's weight `W` on the committed table as the claim batch's prover reads it: a
/// family of words (its *blocks*) with, per block, the bit weights `W(64 y + u)`.
///
/// * [`LinearFamily::lanes`]: the `64 x 64` matrix `T[u'][u] = sum_y W(64 y + u') bit_u(m(y))`
///   on the committed words (row `u'` the weight's bit position, column `u` the table's), from which
///   the six in-word rounds run on the groups `(delta_u', T[u'])`.
/// * [`LinearFamily::bind`]: after them, at `rho`, the word weights
///   `kappa(y) = sum_u' eq(rho, u') W(64 y + u')` over each block, as `(first word, weights)`.
///
/// The verifier evaluates `W~` at the batch's end point itself; the family is the prover's.
pub trait LinearFamily: Send + Sync {
    fn lanes(&self) -> &[BinExt];
    fn bind(&self, eq6: &[BinExt; 1 << LANE_VARS]) -> Vec<(usize, Vec<BinExt>)>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBatchProof {
    /// `(c0, c2)` of each round polynomial, variable `0` first.
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(r)` at the sum-check point `r`.
    pub value: BinExt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimBatchError {
    /// No claims, claims not on the view's table, fewer than 7 variables, a table of the wrong
    /// size, a view whose terms do not fit its table, or a proof with the wrong round count.
    Shape,
    /// The final round claim is not `value * K~(r)`.
    FinalCheck,
}

impl ClaimBatchProof {
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * BIN_EXT_BYTES
    }

    pub fn write_to(&self, w: &mut Writer) {
        self.rounds.iter().for_each(|r| w.exts(r));
        w.ext(self.value);
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        self.write_to(&mut w);
        w.finish()
    }

    /// Read a proof over `num_vars` variables.
    pub fn read_from(r: &mut Reader<'_>, num_vars: usize) -> Option<Self> {
        let flat = r.exts(num_vars.checked_mul(2)?)?;
        let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        Some(Self { rounds, value: r.ext()? })
    }

    /// Decode a proof over `num_vars` variables; `None` unless the length is exact.
    pub fn from_bytes(num_vars: usize, bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let proof = Self::read_from(&mut r, num_vars)?;
        r.finish()?;
        Some(proof)
    }
}

/// Evidence that every external claim point reaching an inside-proof claim batch was absorbed into
/// the Fiat–Shamir transcript on entry (`push_claims`), while coprocessor claims have points
/// derived by the verifier from earlier transcript challenges (`wire.md` §2.3, §9.5).
///
/// Mirrors [`dsig_binfield::pcs::BoundStatement`]: standalone callers of [`prove_claim_batch`]
/// and [`verify_claim_batch`] bind their claims with [`BoundClaims::bind_external`] first.
pub struct BoundClaims(());

impl BoundClaims {
    /// Start an inside-proof claim accumulator before any external claims have entered.
    pub fn empty() -> Self {
        Self(())
    }

    /// Absorb an externally supplied batch of claims `(count, each point, each value)` into `t`
    /// where they enter (`push_claims`).
    pub fn bind_external(&mut self, claims: &[BinClaim], t: &mut BinTranscript) {
        t.absorb_count(LABEL_HEAD, claims.len());
        for (z, v) in claims {
            t.absorb_ext(LABEL_POINT, z);
            t.absorb_ext(LABEL_VALUE, &[*v]);
        }
    }
}

/// Absorb an inside-proof claim batch's count and values (points were either derived from earlier
/// transcript challenges by a coprocessor or absorbed on entry by [`BoundClaims::bind_external`])
/// and draw `gamma`.
fn bind_claims_bound(_bound: &BoundClaims, t: &mut BinTranscript, claims: &[BinClaim]) -> BinExt {
    t.absorb_count(LABEL_HEAD, claims.len());
    for (_, v) in claims {
        t.absorb_ext(LABEL_VALUE, &[*v]);
    }
    t.challenge_ext()
}

/// `gamma^0, ..., gamma^(k - 1)`.
fn powers(gamma: BinExt, k: usize) -> Vec<BinExt> {
    core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma)).take(k).collect()
}

fn shape(claims: &[BinClaim]) -> Result<usize, ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    if n <= LANE_VARS || claims.iter().any(|(z, _)| z.len() != n) {
        return Err(ClaimBatchError::Shape);
    }
    Ok(n)
}

/// Entries per parallel job of a word round; below `PAR_ENTRIES` a round runs on the caller.
const ROUND_JOB: usize = 1 << 11;
const PAR_ENTRIES: usize = 1 << 13;

/// Fold `(sk, sm)` at `r` into `(dk, dm)` and return the next round's message on them (zero
/// once a single entry is left), in one pass.
fn fold_round(sk: &[BinExt], sm: &[BinExt], r: BinExt, dk: &mut [BinExt], dm: &mut [BinExt]) -> [BinExt; 2] {
    let msg_of = |k: &[BinExt], m: &[BinExt]| if k.len() >= 2 { pair_products_c02(k, m) } else { [BinExt::ZERO; 2] };
    dsig_field::traffic::pass::<BinExt>(dk.len(), 4, 2);
    if dk.len() < PAR_ENTRIES {
        fold_slice(sk, r, dk);
        fold_slice(sm, r, dm);
        return msg_of(dk, dm);
    }
    let mut jobs: Vec<(&mut [BinExt], &mut [BinExt], [BinExt; 2])> =
        dk.chunks_mut(ROUND_JOB).zip(dm.chunks_mut(ROUND_JOB)).map(|(k, m)| (k, m, [BinExt::ZERO; 2])).collect();
    par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
        for (i, (k, m, msg)) in part.iter_mut().enumerate() {
            let at = 2 * (off + i) * ROUND_JOB;
            fold_slice(&sk[at..at + 2 * k.len()], r, k);
            fold_slice(&sm[at..at + 2 * m.len()], r, m);
            *msg = msg_of(k, m);
        }
    });
    jobs.iter().fold([BinExt::ZERO; 2], |[x0, x2], (_, _, [y0, y2])| [x0 ^ *y0, x2 ^ *y2])
}

/// The streams of `K'` for the GPU ([`crate::quad::SparseWeights`]): each term's low table and
/// its block scales `c_k lane_k(rho) block_scale(j)`.
#[cfg(feature = "vulkan")]
fn weight_streams(streams: &[Option<(usize, usize, StreamingEq, BinExt)>], n: usize) -> dsig_vulkan::sumcheck::WeightStreams {
    let mut w = crate::quad::SparseWeights::new(n);
    for (base, count, eq, scale) in streams.iter().flatten() {
        w.stream(*base, *count, eq.lo_table(), (0..count / eq.lo_len()).map(|j| *scale * eq.block_scale(j)));
    }
    w.into_device()
}

/// Word variables bound off the terms' banks before the tables are written: a block is
/// `2^STAGE_VARS` words. Eight byte tables of `2^(6 + STAGE_VARS)` weights (640 KiB) stay in L2.
const STAGE_VARS: usize = 3;

/// A term's banks over blocks of `2^k` words: block `h0 + i` (`i < blocks`) has the row weight
/// `hi[i]` (`eq(point[k..kt], i)`, or `1` for a support inside one block), and
/// `banks[b][u] = sum_i hi[i] bit_u(word((h0 + i) 2^k + b))` for every position `b` of a block.
struct TermBanks {
    h0: usize,
    blocks: usize,
    /// `eq(point[k..kt], .)` streamed, when the support spans `blocks > 1` blocks.
    hi: Option<StreamingEq>,
    banks: Vec<[BinExt; 64]>,
}

/// The banks of the term at `point` (bit-in-word coordinates excluded) on `words`, `2^k` words a
/// block: one pass over the term's support, and over the rest of its block when the support is
/// smaller than a block (the block's other words enter the batch's message through `M`).
fn term_banks(words: &[u64], point: &[BinExt], k: usize) -> TermBanks {
    let (kt, base) = support(point);
    if kt >= k {
        let banks = lane_evals_strided(1 << (kt - k), 1 << k, |r| words[base + r], &point[k..kt]);
        let hi = (kt > k).then(|| StreamingEq::new(&point[k..kt]));
        TermBanks { h0: base >> k, blocks: 1 << (kt - k), hi, banks }
    } else {
        let h0 = base >> k;
        let banks = (0..1usize << k)
            .map(|b| {
                let w = words[(h0 << k) + b];
                core::array::from_fn(|u| BinExt::from_bit((w >> u) & 1 == 1))
            })
            .collect();
        TermBanks { h0, blocks: 1, hi: None, banks }
    }
}

/// The message `[c0, c2]` of a round on the bilinear table `gm[x][y] = sum_h K(h, x) M(h, y)`
/// (`d x d`, row-major): `c0 = sum_i gm[2i][2i]`, `c2` the same on the pairs' sums.
fn gamma_message(gm: &[BinExt], d: usize) -> [BinExt; 2] {
    let mut c = [BinExt::ZERO; 2];
    for i in 0..d / 2 {
        let (e, o) = (2 * i, 2 * i + 1);
        let (ee, eo, oe, oo) = (gm[e * d + e], gm[e * d + o], gm[o * d + e], gm[o * d + o]);
        c[0] ^= ee;
        c[1] ^= ee ^ eo ^ oe ^ oo;
    }
    c
}

/// Fold both indices of `gm` (`d x d`) at `r`, as `fold_slice` folds a table: entry `x` of the
/// folded table is `(1 + r) t[2x] + r t[2x + 1]`.
fn gamma_fold(gm: &[BinExt], d: usize, r: BinExt) -> Vec<BinExt> {
    let h = d / 2;
    let w = [BinExt::ONE ^ r, r];
    let mut out = vec![BinExt::ZERO; h * h];
    for x in 0..h {
        for y in 0..h {
            let mut acc = BinExt::ZERO;
            for (a, wa) in w.iter().enumerate() {
                for (c, wc) in w.iter().enumerate() {
                    acc ^= *wa * *wc * gm[(2 * x + a) * d + 2 * y + c];
                }
            }
            out[x * h + y] = acc;
        }
    }
    out
}

/// `M_k(h) = m~(rho, r_k, h)` for every block `h` of `2^k` words: the words read once, through
/// one byte table per position of a block (weights `eq(r_k, b) eq(rho, u)`), eight blocks at a
/// time.
fn stage_m(words: &[u64], eq6: &[BinExt; 1 << LANE_VARS], ek: &[BinExt], k: usize) -> Vec<BinExt> {
    let luts: Vec<ByteLut> = ek.iter().map(|&e| ByteLut::new(&core::array::from_fn(|u| e * eq6[u]))).collect();
    let nh = words.len() >> k;
    dsig_field::traffic::stream(core::mem::size_of_val(words), nh * BIN_EXT_BYTES);
    par::fill_vec(nh, BinExt::ZERO, ROUND_JOB, |off, part| {
        let mut chunks = part.chunks_exact_mut(8);
        let mut h = off;
        for out in &mut chunks {
            for (b, lut) in luts.iter().enumerate() {
                let w8: [u64; 8] = core::array::from_fn(|i| words[((h + i) << k) + b]);
                if w8.iter().any(|&v| v != 0) {
                    let v = lut.eval8(&w8);
                    for i in 0..8 {
                        out[i] ^= v[i];
                    }
                }
            }
            h += 8;
        }
        for o in chunks.into_remainder() {
            for (b, lut) in luts.iter().enumerate() {
                let w = words[(h << k) + b];
                if w != 0 {
                    *o ^= lut.eval(w);
                }
            }
            h += 1;
        }
    })
}

/// `K_k(h) = sum_t c_t eq(point_t[k..], h)` over the blocks `h` of `2^k` words, `c_t` the term's
/// scale times `eq(point_t[..k], r_k)`: each term adds its blocks.
fn stage_k(nh: usize, terms: &[(TermBanks, BinExt)]) -> Vec<BinExt> {
    // Chunks start at multiples of `STREAM_ALIGN`, which every `StreamingEq` low table divides; a
    // support of fewer blocks lies inside one chunk (it is aligned to its own power-of-two size).
    const STREAM_ALIGN: usize = 1 << 10;
    par::fill_vec_aligned(nh, BinExt::ZERO, STREAM_ALIGN, ROUND_JOB / STREAM_ALIGN, |off, part| {
        let end = off + part.len();
        for (tb, c) in terms {
            if *c == BinExt::ZERO || tb.h0 + tb.blocks <= off || tb.h0 >= end {
                continue;
            }
            match &tb.hi {
                None => part[tb.h0 - off] ^= *c,
                Some(eq) => {
                    let step = eq.lo_len();
                    for at in (tb.h0.max(off)..(tb.h0 + tb.blocks).min(end)).step_by(step) {
                        let s = *c * eq.block_scale((at - tb.h0) / step);
                        if s != BinExt::ZERO {
                            mul_add_slice(s, eq.lo_table(), &mut part[at - off..at - off + step]);
                        }
                    }
                }
            }
        }
    })
}

/// Reduce `claims` on the packed bit table `words` to one claim. Returns the proof and the point
/// `r`; the reduced claim is `(r, proof.value)`.
///
/// The claims are not checked against the table: a false claim yields a reduced claim that is
/// false except with the probability in the module documentation.
pub fn prove_claim_batch(
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    prove_claim_batch_in(&Identity(shape(claims)?), words, claims, t)
}

/// [`prove_claim_batch`] for claims on the table `view` makes of the committed table `words`.
pub fn prove_claim_batch_in<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    let mut bound = BoundClaims::empty();
    bound.bind_external(claims, t);
    prove_claim_batch_bound_in(&bound, view, words, claims, t)
}

/// Inside-proof [`prove_claim_batch`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn prove_claim_batch_bound(
    bound: &BoundClaims,
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    prove_claim_batch_bound_in(bound, &Identity(shape(claims)?), words, claims, t)
}

/// Inside-proof [`prove_claim_batch_in`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn prove_claim_batch_bound_in<V: ClaimView + ?Sized>(
    bound: &BoundClaims,
    view: &V,
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || nc <= LANE_VARS || words.len() != 1usize << (nc - LANE_VARS) {
        return Err(ClaimBatchError::Shape);
    }
    let gamma = bind_claims_bound(bound, t, claims);
    prove_claim_batch_with_gammas(view, words, claims, &powers(gamma, claims.len()), t)
}

fn prove_claim_batch_with_gammas<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claims: &[BinClaim],
    gammas: &[BinExt],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    let mut tx = Tx::plain(t);
    let (rounds, point, value, _) = prove_claim_batch_core(view, words, claims.iter().map(|(z, _)| z.as_slice()), gammas, &[], |msg| {
        let sent = tx.send_pair(LABEL_ROUND, msg);
        (sent, tx.draw_challenge())
    })?;
    t.absorb_ext(LABEL_FINAL, &[value]);
    Ok((ClaimBatchProof { rounds, value }, point))
}

/// Inside-proof hiding claim batch (`hiding.md` §8 item 5, `ZKU1`): absorbs the
/// claim count and each claim's public constant part `h.c`, draws `gamma`, runs the degree-2
/// claim-batch sum-check on `words` with every round's `[c0, c2]` padded through `Tx::padded`
/// (`2 * view.committed_vars()` bank slots at `batch_base .. batch_base + 2 * nc`), reveals the
/// final evaluation `m~(r)` in the clear, and returns `(proof, r, final_bank_query)`.
///
/// The caller checks `final_bank_query` (if `Some`) against the committed bank via `WordClaim` and
/// opens `(r, proof.value)` via `UniformPlan`.
pub fn prove_claim_batch_hidden<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claims: &[(Vec<BinExt>, Hid)],
    batch_base: usize,
    pads: &[BinExt],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>, Option<SparseQuery>), ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    let nc = view.committed_vars();
    if n <= LANE_VARS
        || n != view.claim_vars()
        || nc <= LANE_VARS
        || words.len() != 1usize << (nc - LANE_VARS)
        || pads.len() != 2 * nc
        || claims.iter().any(|(z, _)| z.len() != n)
    {
        return Err(ClaimBatchError::Shape);
    }
    t.absorb_count(LABEL_HEAD, claims.len());
    for (_, h) in claims {
        t.absorb_ext(LABEL_VALUE, &[h.c]);
    }
    let gamma = t.challenge_ext();
    let gammas = powers(gamma, claims.len());
    let (rounds, point, value, w_at) = {
        let mut tx = Tx::padded(t, pads);
        let res = prove_claim_batch_core(view, words, claims.iter().map(|(z, _)| z.as_slice()), &gammas, &[], |msg| {
            let sent = tx.send_pair(LABEL_ROUND, msg);
            (sent, tx.draw_challenge())
        })?;
        debug_assert!(tx.used_exactly(2 * nc));
        res
    };
    t.absorb_ext(LABEL_FINAL, &[value]);
    // K(r) already came out of the same folds as M(r). The verifier
    // independently reconstructs K(r) from the authenticated claims.
    let mut hid_claim = claims
        .iter()
        .zip(&gammas)
        .fold(Hid::from(BinExt::ZERO), |acc, ((_, h), &g)| acc + h.clone() * g);
    for (j, (&sent, &r)) in rounds.iter().zip(&point).enumerate() {
        let m0 = Hid::padded(sent[0], batch_base + 2 * j);
        let m2 = Hid::padded(sent[1], batch_base + 2 * j + 1);
        hid_claim = m0 + (hid_claim + m2.clone() + m2 * r) * r;
    }
    let diff = hid_claim + Hid::from(value * w_at);
    let query = if diff.is_public() {
        if diff.c != BinExt::ZERO {
            return Err(ClaimBatchError::FinalCheck);
        }
        None
    } else {
        Some(SparseQuery { terms: diff.terms, value: diff.c })
    };
    Ok((ClaimBatchProof { rounds, value }, point, query))
}

/// Verifier half of [`prove_claim_batch_hidden`]: replays the padded claim-batch rounds on `Hid`,
/// absorbs the clear final value `proof.value`, and returns the reduced plain claim
/// `(r, proof.value)` together with the single linear [`SparseQuery`] on the bank that ties the
/// hidden sum-check to `proof.value * K~(r)`.
pub fn verify_claim_batch_hidden<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[(Vec<BinExt>, Hid)],
    batch_base: usize,
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<(BinClaim, Option<SparseQuery>), ClaimBatchError> {
    let (claim, query, _, _) = verify_claim_batch_hidden_with_weights(view, claims, batch_base, proof, t)?;
    Ok((claim, query))
}

/// The same verifier, exposing its initial constant and terminal tiling weight
/// to the fixed-point book. The weight depends on the query points even when
/// the opened value is zero and cannot be recovered by division in that case.
pub fn verify_claim_batch_hidden_with_weights<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[(Vec<BinExt>, Hid)],
    batch_base: usize,
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<(BinClaim, Option<SparseQuery>, BinExt, BinExt), ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    let words = shaped(view, n, claims.iter().map(|(z, _)| z.len()), proof)?;
    let points: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    let mut alg = Padded::new(batch_base);
    let r = crate::claim_batch_lean::receive(&mut alg, t, &words, &points, claims.iter().map(|(_, h)| h.clone()).collect(), None, &sent(proof))
        .ok_or(ClaimBatchError::FinalCheck)?;
    if alg.bad() || alg.queries.len() > 1 {
        return Err(ClaimBatchError::FinalCheck);
    }
    Ok(((r.point, r.value), alg.queries.pop(), r.initial.c, r.weight))
}

/// The view's words for claims of logical variables `n` with points of the lengths `lens` and a
/// proof of `proof.rounds` rounds: a shape refusal unless the points are the view's, the tables
/// have more than the word's six variables, the proof has one round per committed variable and
/// the compiled code takes the words (`ClaimBatchC.wordsOk`).
fn shaped<V: ClaimView + ?Sized>(
    view: &V,
    n: usize,
    mut lens: impl Iterator<Item = usize>,
    proof: &ClaimBatchProof,
) -> Result<Vec<u64>, ClaimBatchError> {
    let nc = view.committed_vars();
    let words = view.shape_words();
    if n <= LANE_VARS
        || n != view.claim_vars()
        || nc <= LANE_VARS
        || proof.rounds.len() != nc
        || lens.any(|l| l != n)
        || !crate::claim_batch_lean::words_ok(&words)
    {
        return Err(ClaimBatchError::Shape);
    }
    Ok(words)
}

/// The claim batch's statement words on `view` for `claims` claims of the view's claim
/// variables, and the proof's values in the order the receiver takes them: what the flat
/// verifier's `batch` runs (`crate::flat_lean`).
pub(crate) fn flat_batch<V: ClaimView + ?Sized>(view: &V, claims: usize, proof: &ClaimBatchProof) -> Result<(Vec<u64>, Vec<BinExt>), ClaimBatchError> {
    let n = view.claim_vars();
    Ok((shaped(view, n, core::iter::repeat_n(n, claims), proof)?, sent(proof)))
}

/// The proof's values in the order the receiver takes them: each round's `[c0, c2]`, then `m~(r)`.
fn sent(proof: &ClaimBatchProof) -> Vec<BinExt> {
    proof.rounds.iter().flatten().copied().chain([proof.value]).collect()
}

/// Clear round messages `[c0, c2]` and final value `m~(point)` that `claim_batch` computes on
/// `words` at fixed challenges `point` (for two-witness whole-proof view simulation tests).
#[cfg(test)]
pub(crate) fn claim_batch_clear_rounds_at<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claim_points: &[&[BinExt]],
    gammas: &[BinExt],
    point: &[BinExt],
) -> (Vec<[BinExt; 2]>, BinExt) {
    let mut idx = 0usize;
    let (rounds, _, value, _) = prove_claim_batch_core(view, words, claim_points.iter().copied(), gammas, &[], |msg| {
        let r = point[idx];
        idx += 1;
        (msg, r)
    })
    .expect("valid shape for claim_batch_clear_rounds_at");
    (rounds, value)
}

fn expand_points<'a, V: ClaimView + ?Sized>(
    view: &V,
    points: impl IntoIterator<Item = &'a [BinExt]>,
    gammas: &[BinExt],
) -> Result<Vec<Term>, ClaimBatchError> {
    let words_vars = view.committed_vars() - LANE_VARS;
    let mut out = Vec::new();
    for (z, &g) in points.into_iter().zip(gammas) {
        for mut term in view.terms(z) {
            if term.point.len() != words_vars {
                return Err(ClaimBatchError::Shape);
            }
            term.coef *= g;
            out.push(term);
        }
    }
    Ok(out)
}

fn prove_claim_batch_core<'a, V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claim_points: impl IntoIterator<Item = &'a [BinExt]>,
    gammas: &[BinExt],
    families: &[(&dyn LinearFamily, BinExt)],
    mut step_round: impl FnMut([BinExt; 2]) -> ([BinExt; 2], BinExt),
) -> Result<(Vec<[BinExt; 2]>, Vec<BinExt>, BinExt, BinExt), ClaimBatchError> {
    let nc = view.committed_vars();
    let terms = expand_points(view, claim_points, gammas)?;
    let mut rounds = Vec::with_capacity(nc);
    let mut point = Vec::with_capacity(nc);

    // In-word rounds. Consecutive terms with the same lane pairs (the terms of one claim) share
    // the weight table `prod_j lane_j` and sum their scaled lane values.
    // Each term's banks over blocks of `2^k` words, in one pass over its support; its lanes are
    // their combination by `eq(point[..k], .)`.
    let k = STAGE_VARS.min(nc - LANE_VARS);
    let banks: Vec<TermBanks> = par::map_range(terms.len(), 1, |i| term_banks(words, &terms[i].point, k));
    let lanes: Vec<[BinExt; 64]> = terms
        .iter()
        .zip(&banks)
        .map(|(term, tb)| {
            let lo = dsig_binfield::poly::eq_table(&term.point[..k]);
            let mut s = [BinExt::ZERO; 64];
            for (e, bank) in lo.iter().zip(&tb.banks) {
                if *e != BinExt::ZERO {
                    for (a, v) in s.iter_mut().zip(bank) {
                        *a ^= *e * *v;
                    }
                }
            }
            s
        })
        .collect();
    let mut group_of = Vec::with_capacity(terms.len());
    let mut groups: Vec<([[BinExt; 2]; LANE_VARS], Vec<BinExt>)> = Vec::new();
    for (term, s) in terms.iter().zip(&lanes) {
        if groups.last().is_none_or(|(lane, _)| *lane != term.lane) {
            groups.push((term.lane, vec![BinExt::ZERO; 1 << LANE_VARS]));
        }
        let g = groups.len() - 1;
        for (acc, v) in groups[g].1.iter_mut().zip(s) {
            *acc ^= term.coef * *v;
        }
        group_of.push(g);
    }
    let mut tables: Vec<(Vec<BinExt>, Vec<BinExt>)> = groups.into_iter().map(|(lane, s)| (lane_table(&lane), s)).collect();
    // The families' groups: bit position `u'` weighs `delta_u'` in the word, and its lanes are row
    // `u'` of the families' matrices, scaled by their coefficients.
    if !families.is_empty() {
        let mut rows = vec![BinExt::ZERO; 1 << (2 * LANE_VARS)];
        for (f, c) in families {
            let t = f.lanes();
            assert_eq!(t.len(), rows.len(), "a family's lanes are a 64 x 64 matrix");
            mul_add_slice(*c, t, &mut rows);
        }
        for (u, row) in rows.chunks_exact(1 << LANE_VARS).enumerate() {
            if row.iter().any(|&x| x != BinExt::ZERO) {
                let mut delta = vec![BinExt::ZERO; 1 << LANE_VARS];
                delta[u] = BinExt::ONE;
                tables.push((delta, row.to_vec()));
            }
        }
    }
    let mut scratch = (vec![BinExt::ZERO; 1 << (LANE_VARS - 1)], vec![BinExt::ZERO; 1 << (LANE_VARS - 1)]);
    for _ in 0..LANE_VARS {
        let msg = tables.iter().fold([BinExt::ZERO; 2], |[x0, x2], (w, s)| {
            let [p0, p2] = pair_products_c02(w, s);
            [x0 ^ p0, x2 ^ p2]
        });
        let (sent, r) = step_round(msg);
        rounds.push(sent);
        point.push(r);
        for (w, s) in &mut tables {
            let half = w.len() / 2;
            fold_slice(w, r, &mut scratch.0[..half]);
            fold_slice(s, r, &mut scratch.1[..half]);
            w.truncate(half);
            s.truncate(half);
            w.copy_from_slice(&scratch.0[..half]);
            s.copy_from_slice(&scratch.1[..half]);
        }
    }

    // Word rounds over `K'(y) = sum_t s_t eq(point_t, y)` (`s_t = c_t lane_t(rho)`) and
    // `M(y) = m~(rho, y)`. Split `y = (b, h)`, `b` the low `k` word variables. The first `k`
    // rounds read off `Gamma[b][b'] = sum_h K'(h, b) M(h, b')`, which is
    // `sum_t s_t eq(point_t[..k], b) beta_t[b']` with `beta_t[b'] = sum_u eq(rho, u) banks_t[b'][u]`;
    // a round's folds act on `Gamma`'s two indices. Then `K_k` and `M_k`, of `2^(n-6-k)` entries,
    // are written once (`M_k` in one pass over the words) and the rounds go on dense.
    let eq6: [BinExt; 1 << LANE_VARS] = dsig_binfield::poly::eq_table(&point).try_into().expect("six bound variables");
    let scales: Vec<BinExt> = (0..terms.len()).map(|i| tables[group_of[i]].0[0] * terms[i].coef).collect();
    let n = words.len();
    // On the GPU the device builds `K'` from the terms' streams and `M` from the words, and runs
    // every word round.
    #[cfg(feature = "vulkan")]
    if nc - LANE_VARS >= 2 && families.is_empty() {
        let streams: Vec<Option<(usize, usize, StreamingEq, BinExt)>> = (0..terms.len())
            .map(|i| {
                if scales[i] == BinExt::ZERO {
                    return None;
                }
                let (kt, base) = support(&terms[i].point);
                Some((base, 1usize << kt, StreamingEq::new(&terms[i].point[..kt]), scales[i]))
            })
            .collect();
        if let Some((weight, value)) = crate::quad::gpu_rounds_on_streams(|| weight_streams(&streams, n), words, &eq6, |msg| {
            let (sent, r) = step_round(msg);
            rounds.push(sent);
            point.push(r);
            r
        }) {
            return Ok((rounds, point, value, weight));
        }
    }
    let d = 1usize << k;
    let mut gm = vec![BinExt::ZERO; d * d];
    for ((term, tb), &s) in terms.iter().zip(&banks).zip(&scales) {
        if s == BinExt::ZERO {
            continue;
        }
        let lo = dsig_binfield::poly::eq_table(&term.point[..k]);
        let beta: Vec<BinExt> = tb.banks.iter().map(|bank| bank.iter().zip(&eq6).fold(BinExt::ZERO, |acc, (v, e)| acc ^ (*v * *e))).collect();
        for (x, &l) in lo.iter().enumerate() {
            let sl = s * l;
            if sl != BinExt::ZERO {
                for (y, &bv) in beta.iter().enumerate() {
                    gm[x * d + y] ^= sl * bv;
                }
            }
        }
    }
    // The families' word weights at `rho`, each block widened to whole groups of `2^k` words: the
    // first `k` rounds run on them densely (`M` on the block's words through the byte table of
    // `eq(rho, .)`), their messages added to `Gamma`'s, and what is left after the `k` folds is
    // `kappa_k`, added into `K_k`.
    let mut regions: Vec<(usize, Vec<BinExt>, Vec<BinExt>)> = Vec::new();
    let mut phase = (!families.is_empty()).then(crate::slab::PhaseTimer::start);
    for (f, c) in families {
        // `kappa` is linear in the bit weights: binding at `c eq(rho, .)` scales it by `c`.
        let ceq: [BinExt; 1 << LANE_VARS] = core::array::from_fn(|u| *c * eq6[u]);
        for (base, w) in f.bind(&ceq) {
            let lo = base & !(d - 1);
            let len = (base + w.len()).div_ceil(d) * d - lo;
            let kv = if lo == base && len == w.len() {
                w
            } else {
                let mut kv = vec![BinExt::ZERO; len];
                kv[base - lo..base - lo + w.len()].copy_from_slice(&w);
                kv
            };
            regions.push((lo, kv, crate::quad::word_values(&words[lo..lo + len], &eq6)));
        }
    }
    let mut region_msg = regions.iter().fold([BinExt::ZERO; 2], |[x0, x2], (_, kv, mv)| {
        let [y0, y2] = if kv.len() >= 2 { pair_products_c02(kv, mv) } else { [BinExt::ZERO; 2] };
        [x0 ^ y0, x2 ^ y2]
    });
    if let Some(p) = phase.as_mut() {
        p.lap("claim batch: families bound at rho, M on their blocks");
    }
    let mut dd = d;
    for _ in 0..k {
        let [g0, g2] = gamma_message(&gm, dd);
        let (sent, r) = step_round([g0 ^ region_msg[0], g2 ^ region_msg[1]]);
        rounds.push(sent);
        point.push(r);
        gm = gamma_fold(&gm, dd, r);
        dd /= 2;
        region_msg = [BinExt::ZERO; 2];
        for (_, kv, mv) in &mut regions {
            let half = kv.len() / 2;
            let (mut dk, mut dm) = (par::fill_vec(half, BinExt::ZERO, ROUND_JOB, |_, _| {}), par::fill_vec(half, BinExt::ZERO, ROUND_JOB, |_, _| {}));
            let [y0, y2] = fold_round(kv, mv, r, &mut dk, &mut dm);
            region_msg = [region_msg[0] ^ y0, region_msg[1] ^ y2];
            *kv = dk;
            *mv = dm;
        }
    }
    if let Some(p) = phase.as_mut() {
        p.lap("claim batch: first word rounds");
    }
    let rk = &point[LANE_VARS..LANE_VARS + k];
    let ek = dsig_binfield::poly::eq_table(rk);
    let mut m_tab = stage_m(words, &eq6, &ek, k);
    let staged: Vec<(TermBanks, BinExt)> = terms
        .iter()
        .zip(banks)
        .zip(&scales)
        .map(|((term, tb), &s)| {
            let c = if s == BinExt::ZERO { s } else { s * dsig_binfield::poly::eq_eval(&term.point[..k], rk) };
            (tb, c)
        })
        .collect();
    let mut k_tab = stage_k(n >> k, &staged);
    drop(staged);
    for (lo, kv, _) in regions {
        for (a, x) in k_tab[lo >> k..].iter_mut().zip(kv) {
            *a ^= x;
        }
    }
    if let Some(p) = phase.as_mut() {
        p.lap("claim batch: M_k and K_k");
    }
    let mut msg = if k_tab.len() >= 2 { pair_products_c02(&k_tab, &m_tab) } else { [BinExt::ZERO; 2] };
    for _ in k..nc - LANE_VARS {
        let (sent, r) = step_round(msg);
        rounds.push(sent);
        point.push(r);
        let half = k_tab.len() / 2;
        let (mut dk, mut dm) = (par::fill_vec(half, BinExt::ZERO, ROUND_JOB, |_, _| {}), par::fill_vec(half, BinExt::ZERO, ROUND_JOB, |_, _| {}));
        msg = fold_round(&k_tab, &m_tab, r, &mut dk, &mut dm);
        k_tab = dk;
        m_tab = dm;
    }
    if let Some(p) = phase.as_mut() {
        p.lap("claim batch: dense rounds");
    }
    let (value, weight) = (m_tab[0], k_tab[0]);
    Ok((rounds, point, value, weight))
}

/// Verify [`prove_claim_batch`] for `claims`; returns the reduced claim `(r, m~(r))`, which the
/// caller must still discharge against the table's commitment.
pub fn verify_claim_batch(
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    verify_claim_batch_in(&Identity(shape(claims)?), claims, proof, t)
}

/// [`verify_claim_batch`] for claims on the table `view` makes of the committed table; the
/// reduced claim is on the committed table.
pub fn verify_claim_batch_in<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let mut bound = BoundClaims::empty();
    bound.bind_external(claims, t);
    verify_claim_batch_bound_in(&bound, view, claims, proof, t)
}

/// Inside-proof [`verify_claim_batch`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn verify_claim_batch_bound(
    bound: &BoundClaims,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    verify_claim_batch_bound_in(bound, &Identity(shape(claims)?), claims, proof, t)
}

/// Inside-proof [`verify_claim_batch_in`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn verify_claim_batch_bound_in<V: ClaimView + ?Sized>(
    _bound: &BoundClaims,
    view: &V,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    let words = shaped(view, n, claims.iter().map(|(z, _)| z.len()), proof)?;
    let points: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    let r = crate::claim_batch_lean::receive(&mut Plain, t, &words, &points, claims.iter().map(|(_, v)| *v).collect(), None, &sent(proof))
        .ok_or(ClaimBatchError::FinalCheck)?;
    Ok((r.point, r.value))
}

/// Prover-side tiling-weight advice: each claim's tiling weight `t_i` at the sum-check endpoint
/// `r` (the compiled Lean over the view's words, `crate::claim_batch_lean`).
pub fn collect_tiling_advice<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[BinClaim],
    r: &[BinExt],
) -> Result<Vec<BinExt>, ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || r.len() != nc || nc <= LANE_VARS {
        return Err(ClaimBatchError::Shape);
    }
    let points: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    TilingWeight::new(view.shape_words()).and_then(|mut w| w.each(r, &points)).ok_or(ClaimBatchError::Shape)
}

/// Deferred/holographic [`verify_claim_batch_in`]: replays the exact same Fiat-Shamir transcript
/// and degree-2 sumcheck without evaluating the view's tiling weight. Instead it uses
/// prover-supplied `tiling_vals[i]` (one field element per claim), checks
/// `final_claim == proof.value * sum_i gamma^i * tiling_vals[i]`, and emits `claims.len()` typed
/// [`crate::carried_public::PublicMatrixClaim`] obligations targeting `matrix_id` into `acc`.
#[allow(clippy::too_many_arguments)]
pub fn verify_claim_batch_deferred(
    matrix_id: dsig_binfield::BinDigest,
    claim_vars: usize,
    committed_vars: usize,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    tiling_vals: &[BinExt],
    acc: &mut dyn crate::carried_public::DeferredPublicEval,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let mut bound = BoundClaims::empty();
    bound.bind_external(claims, t);
    verify_claim_batch_bound_deferred(&bound, matrix_id, claim_vars, committed_vars, claims, proof, tiling_vals, acc, t)
}

/// Inside-proof deferred/holographic [`verify_claim_batch_bound_in`]: absorbs only claim count and
/// values (requiring [`BoundClaims`]) and defers tiling-weight evaluations into `acc`.
#[allow(clippy::too_many_arguments)]
pub fn verify_claim_batch_bound_deferred(
    _bound: &BoundClaims,
    matrix_id: dsig_binfield::BinDigest,
    claim_vars: usize,
    committed_vars: usize,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    tiling_vals: &[BinExt],
    acc: &mut dyn crate::carried_public::DeferredPublicEval,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    if n != claim_vars || committed_vars <= LANE_VARS || proof.rounds.len() != committed_vars || tiling_vals.len() != claims.len() {
        return Err(ClaimBatchError::Shape);
    }
    // The deferred form reads only the variable counts of the view: the words of a tiled table of
    // no segments, whose weight it never evaluates.
    let words = [1, claim_vars as u64, committed_vars as u64, 0, 0, 0];
    let points: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    let (point, value) = crate::claim_batch_lean::receive(
        &mut Plain,
        t,
        &words,
        &points,
        claims.iter().map(|(_, v)| *v).collect(),
        Some(tiling_vals),
        &sent(proof),
    )
    .map(|r| (r.point, r.value))
    .ok_or(ClaimBatchError::FinalCheck)?;
    let kind = crate::carried_public::PublicMatrixKind::ClaimBatchTiling { claim_vars, committed_vars };
    for ((z, _), &tv) in claims.iter().zip(tiling_vals) {
        let mut full_pt = Vec::with_capacity(claim_vars + committed_vars);
        full_pt.extend_from_slice(z);
        full_pt.extend_from_slice(&point);
        acc.defer(crate::carried_public::PublicMatrixClaim { matrix_id, kind: kind.clone(), point: full_pt, claimed_val: tv });
    }
    Ok((point, value))
}

/// A linear claim's weight extension `W~` at a point of the committed table, the verifier's own
/// evaluation (`None` refuses).
pub type WeightAt<'a> = &'a (dyn Fn(&[BinExt]) -> Option<BinExt> + Sync);

/// The claim batch over point claims and linear claims on an untiled committed table `words`:
/// the point claims' values and then the linear claims' values are absorbed, `gamma` drawn, and
/// the one sum-check runs on the claims' terms and the families' blocks together. Returns the
/// proof, the point `r` and every claim's weight at `r` (point claims first), which
/// [`verify_claim_batch_linear`] hands the compiled receiver in its deferred form and then checks
/// against its own evaluations.
#[allow(clippy::type_complexity)]
pub fn prove_claim_batch_linear(
    bound: &BoundClaims,
    words: &[u64],
    claims: &[BinClaim],
    linear: &[(&dyn LinearFamily, WeightAt<'_>, BinExt)],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>, Vec<BinExt>), ClaimBatchError> {
    if !words.len().is_power_of_two() || (claims.is_empty() && linear.is_empty()) {
        return Err(ClaimBatchError::Shape);
    }
    let nc = words.len().trailing_zeros() as usize + LANE_VARS;
    if claims.iter().any(|(z, _)| z.len() != nc) {
        return Err(ClaimBatchError::Shape);
    }
    let all: Vec<BinClaim> = claims.iter().cloned().chain(linear.iter().map(|(_, _, v)| (Vec::new(), *v))).collect();
    let gamma = bind_claims_bound(bound, t, &all);
    let g = powers(gamma, all.len());
    let fams: Vec<(&dyn LinearFamily, BinExt)> = linear.iter().zip(&g[claims.len()..]).map(|((f, _, _), &c)| (*f, c)).collect();
    let mut tx = Tx::plain(t);
    let (rounds, point, value, _) =
        prove_claim_batch_core(&Identity(nc), words, claims.iter().map(|(z, _)| z.as_slice()), &g[..claims.len()], &fams, |msg| {
            let sent = tx.send_pair(LABEL_ROUND, msg);
            (sent, tx.draw_challenge())
        })?;
    t.absorb_ext(LABEL_FINAL, &[value]);
    let mut phase = crate::slab::PhaseTimer::start();
    let mut weights: Vec<BinExt> = claims.iter().map(|(z, _)| dsig_binfield::poly::eq_eval(z, &point)).collect();
    for (_, w, _) in linear {
        weights.push(w(&point).ok_or(ClaimBatchError::Shape)?);
    }
    phase.lap("claim batch: weights at the end point");
    Ok((ClaimBatchProof { rounds, value }, point, weights))
}

/// Verify [`prove_claim_batch_linear`] on a committed table of `nc` variables: the compiled
/// receiver (`ClaimBatchC.receive`, deferred form) checks the rounds and the last one against the
/// claims' weights `weights`, then each weight is checked against the verifier's own evaluation at
/// the returned point: `eq(z_i, r)` for a point claim, `W~(r)` for a linear claim.
pub fn verify_claim_batch_linear(
    _bound: &BoundClaims,
    nc: usize,
    claims: &[BinClaim],
    linear: &[(WeightAt<'_>, BinExt)],
    proof: &ClaimBatchProof,
    weights: &[BinExt],
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let k = claims.len() + linear.len();
    if nc <= LANE_VARS || k == 0 || proof.rounds.len() != nc || weights.len() != k || claims.iter().any(|(z, _)| z.len() != nc) {
        return Err(ClaimBatchError::Shape);
    }
    let zero = vec![BinExt::ZERO; nc];
    let points: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).chain(linear.iter().map(|_| zero.as_slice())).collect();
    let values: Vec<BinExt> = claims.iter().map(|(_, v)| *v).chain(linear.iter().map(|(_, v)| *v)).collect();
    let words = [1, nc as u64, nc as u64, 0, 0, 0];
    let r = crate::claim_batch_lean::receive(&mut Plain, t, &words, &points, values, Some(weights), &sent(proof))
        .ok_or(ClaimBatchError::FinalCheck)?;
    let own = claims
        .iter()
        .map(|(z, _)| Some(dsig_binfield::poly::eq_eval(z, &r.point)))
        .chain(linear.iter().map(|(w, _)| w(&r.point)));
    if own.zip(weights).any(|(o, &w)| o != Some(w)) {
        return Err(ClaimBatchError::FinalCheck);
    }
    Ok((r.point, r.value))
}

#[cfg(test)]
mod tests;
