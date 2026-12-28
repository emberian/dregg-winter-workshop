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
//! their scaled lane values, and the six in-word rounds fold these. A bilinear histogram
//! then gives the first `k` word rounds without either dense table. Only after that prefix
//! do we materialize the two tables of `2^(n-6-k)` entries. See
//! `Dsig.Spine.Char2SplitEqSvo.rounds` and `materialize`.
//!
//! **Soundness** (Lean: `Dsig.Spine.ClaimBatch.claim_batch_sound`, over linear claims with
//! product-form weights). If some claim is false, `sum_i gamma^i (P~(z_i) - v_i)` is a nonzero
//! polynomial in `gamma` of degree below the number of claims `K`, so at most `K - 1` values of
//! `gamma` hide it; for every other `gamma` the batched sum is false and the sum-check ends at a
//! point where the reduced claim is false except on a `2n / |E|` fraction of its challenges (`E` the
//! challenge field: `GF(2^320)` for the strict tiers, `GF(2^192)` for Everyday80).
//! Every claim is absorbed before `gamma`: values chosen after it can cancel (`v_0 + gamma d`,
//! `v_1 + d`).

use std::collections::HashMap;

use dsig_binfield::ext::{dot, fold_slice, mul_add_slice, pair_products_c02};
use dsig_binfield::pcs::{lane_evals, lane_evals_multi};
use dsig_binfield::poly::StreamingEq;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::par;

use crate::bit_stream::ByteLut;
use crate::claim_batch_lean::Padded;
use crate::hidden::{Hid, Plain, Tx, Val};
use crate::intmul::MulField;

/// `m~(point) = value` on a packed bit table (`point[i]` binds index bit `i`), over the challenge
/// field `E`.
pub type BinClaim<E = BinExt> = (Vec<E>, E);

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
pub struct Term<E: ChallengeField = BinExt> {
    pub coef: E,
    /// The weight of the six bit-in-word variables, one pair per variable: bit `u` of a word
    /// weighs `prod_j lane[j][u_j]`. `eq(z, .)` is `lane[j] = [1 + z_j, z_j]`.
    pub lane: [[E; 2]; LANE_VARS],
    /// The point of the word variables.
    pub point: Vec<E>,
}

impl<E: ChallengeField> Term<E> {
    /// `coef * m~(z)` (`z` a table point, bit-in-word coordinates first).
    pub fn eq(coef: E, z: &[E]) -> Self {
        assert!(z.len() >= LANE_VARS, "a point of whole words");
        Self { coef, lane: core::array::from_fn(|j| [E::ONE ^ z[j], z[j]]), point: z[LANE_VARS..].to_vec() }
    }

    /// The term's value `coef * <m, w>` on the packed table `words`.
    pub fn eval(&self, words: &[u64]) -> E {
        assert_eq!(words.len(), 1 << self.point.len());
        let s = support_lanes(words, &self.point);
        let w = lane_table(&self.lane);
        self.coef * w.iter().zip(&s).fold(E::ZERO, |acc, (a, b)| acc ^ (*a * *b))
    }
}

#[cfg(test)]
impl<E: ChallengeField> Term<E> {
    /// The term's weight at the committed point `r`, written out:
    /// `coef · Π_j ((1 + r_j) lane_j[0] + r_j lane_j[1]) · eq(point, r[6..])`. The verifier takes
    /// this from the compiled Lean (`crate::claim_batch_lean`); tests compare against this form.
    pub(crate) fn weight_at(&self, r: &[E]) -> E {
        assert_eq!(r.len(), LANE_VARS + self.point.len());
        let lane = self.lane.iter().zip(r).fold(E::ONE, |acc, ([a, b], &rj)| acc * (*a ^ (rj * (*a ^ *b))));
        self.coef * lane * dsig_binfield::poly::eq_eval(&self.point, &r[LANE_VARS..])
    }
}

/// The 64 lane weights `prod_j lane[j][u_j]`.
fn lane_table<E: ChallengeField>(lane: &[[E; 2]; LANE_VARS]) -> Vec<E> {
    let mut t = vec![E::ZERO; 1 << LANE_VARS];
    t[0] = E::ONE;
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
fn support<E: ChallengeField>(point: &[E]) -> (usize, usize) {
    let k = point.iter().rposition(|&c| c != E::ZERO && c != E::ONE).map_or(0, |i| i + 1);
    let sel = point[k..].iter().enumerate().fold(0usize, |acc, (i, &c)| acc | (usize::from(c == E::ONE) << i));
    (k, sel << k)
}

/// The 64 lane values `s(u) = sum_y eq(point, y) bit_u(words[y])`, read over the support.
fn support_lanes<E: ChallengeField>(words: &[u64], point: &[E]) -> [E; 64] {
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
    /// The terms of a claim at `z`, over the challenge field of its point; their points have
    /// `committed_vars() - 6` coordinates. The prover's: the verifier weighs the claims by
    /// [`ClaimView::shape_words`].
    fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>>;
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

    fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>> {
        vec![Term::eq(E::ONE, z)]
    }

    /// An untiled table of `.0` variables with no segments.
    fn shape_words(&self) -> Vec<u64> {
        vec![0, self.0 as u64, self.0 as u64, 0, 0, 0]
    }
}

/// A linear claim's weight `W` on the committed table, as the claim batch's prover reads it: a
/// family of blocks of words with the bit weights `W(64 y + u)` on them.
///
/// * [`LinearFamily::lanes`]: the `64 x 64` matrix `T[u'][u] = sum_y W(64 y + u') bit_u(m(y))` on
///   the committed words (row `u'` the weight's bit position, column `u` the table's), row-major;
///   the six in-word rounds run on the groups `(delta_u', T[u'])`.
/// * [`LinearFamily::bind`]: after them, the word weights `kappa(y) = sum_u' e[u'] W(64 y + u')`
///   over each block, as `(first word, weights)`, for the bit weights `e` it is handed (the batch
///   hands `c eq(rho, .)`, `c` the claim's batching coefficient: `kappa` is linear in `e`).
///
/// A block's `kappa` costs the batch what a sum-check over the block's words costs (its first
/// word rounds run densely on the block); a weight of the form `prod_j lane_j[u_j] eq(point, y)`
/// is a [`Term`] instead, which costs one lanes pass and no product per word. The verifier
/// evaluates `W~` at the batch's end point itself ([`verify_claim_batch_linear`]).
pub trait LinearFamily<E: ChallengeField = BinExt>: Send + Sync {
    fn lanes(&self) -> &[E];
    fn bind(&self, e: &[E; 1 << LANE_VARS]) -> Vec<(usize, Vec<E>)>;
}

/// A claim batch's proof over the challenge field `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBatchProof<E: ChallengeField = BinExt> {
    /// `(c0, c2)` of each round polynomial, variable `0` first.
    pub rounds: Vec<[E; 2]>,
    /// `m~(r)` at the sum-check point `r`.
    pub value: E,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimBatchError {
    /// No claims, claims not on the view's table, fewer than 7 variables, a table of the wrong
    /// size, a view whose terms do not fit its table, or a proof with the wrong round count.
    Shape,
    /// The final round claim is not `value * K~(r)`.
    FinalCheck,
}

impl<E: ChallengeField> ClaimBatchProof<E> {
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * E::BYTES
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
    pub fn decode_from(r: &mut Reader<'_>, num_vars: usize) -> Option<Self> {
        let flat = r.fields(num_vars.checked_mul(2)?)?;
        let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        Some(Self { rounds, value: r.field()? })
    }
}

impl ClaimBatchProof {
    /// [`ClaimBatchProof::decode_from`] at `GF(2^320)`.
    pub fn read_from(r: &mut Reader<'_>, num_vars: usize) -> Option<Self> {
        Self::decode_from(r, num_vars)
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
    pub fn bind_external<E: ChallengeField>(&mut self, claims: &[(Vec<E>, E)], t: &mut BinTranscript) {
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
fn bind_claims_bound<E: ChallengeField>(_bound: &BoundClaims, t: &mut BinTranscript, claims: &[BinClaim<E>]) -> E {
    t.absorb_count(LABEL_HEAD, claims.len());
    for (_, v) in claims {
        t.absorb_ext(LABEL_VALUE, &[*v]);
    }
    t.challenge_field()
}

/// `gamma^0, ..., gamma^(k - 1)`.
fn powers<E: ChallengeField>(gamma: E, k: usize) -> Vec<E> {
    core::iter::successors(Some(E::ONE), |p| Some(*p * gamma)).take(k).collect()
}

fn shape<E: ChallengeField>(claims: &[BinClaim<E>]) -> Result<usize, ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    if n <= LANE_VARS || claims.iter().any(|(z, _)| z.len() != n) {
        return Err(ClaimBatchError::Shape);
    }
    Ok(n)
}

/// Entries per parallel job of a word round; below `PAR_ENTRIES` a round runs on the caller.
const ROUND_JOB: usize = 1 << 11;
const PAR_ENTRIES: usize = 1 << 13;
type FoldScratch<E> = ([E; 1 << (LANE_VARS - 1)], [E; 1 << (LANE_VARS - 1)]);

/// Fold `(sk, sm)` at `r` into `(dk, dm)` and return their contribution to the next message
/// (zero if there is no next round on these tables).
fn fold_round<E: ChallengeField>(sk: &[E], sm: &[E], r: E, dk: &mut [E], dm: &mut [E], next: bool) -> [E; 2] {
    let msg_of = |k: &[E], m: &[E]| if next { pair_products_c02(k, m) } else { [E::ZERO; 2] };
    dsig_field::traffic::pass::<E>(dk.len(), 4, 2);
    if dk.len() < PAR_ENTRIES {
        fold_slice(sk, r, dk);
        fold_slice(sm, r, dm);
        return msg_of(dk, dm);
    }
    let mut jobs: Vec<(&mut [E], &mut [E], [E; 2])> =
        dk.chunks_mut(ROUND_JOB).zip(dm.chunks_mut(ROUND_JOB)).map(|(k, m)| (k, m, [E::ZERO; 2])).collect();
    par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
        for (i, (k, m, msg)) in part.iter_mut().enumerate() {
            let at = 2 * (off + i) * ROUND_JOB;
            fold_slice(&sk[at..at + 2 * k.len()], r, k);
            fold_slice(&sm[at..at + 2 * m.len()], r, m);
            *msg = msg_of(k, m);
        }
    });
    jobs.iter().fold([E::ZERO; 2], |[x0, x2], (_, _, [y0, y2])| [x0 ^ *y0, x2 ^ *y2])
}

/// Compact the folded tables in place. Only the first chunk needs scratch (reuse the lane
/// buffers). After `p` outputs, inputs below `2p` are dead, so the next `p` outputs can be
/// written directly, in parallel, without aliasing any unread input or moving them again.
/// Every boundary between chunks is even, keeping the next message's pairs intact.
fn fold_in_place<E: ChallengeField>(k: &mut Vec<E>, m: &mut Vec<E>, r: E, scratch: &mut FoldScratch<E>, next: bool) -> [E; 2] {
    let half = k.len() / 2;
    debug_assert_eq!(k.len(), m.len());
    debug_assert!(k.len().is_multiple_of(2) && (!next || half.is_multiple_of(2)));
    let mut p = half.min(scratch.0.len());
    let (dk, dm) = (&mut scratch.0[..p], &mut scratch.1[..p]);
    let mut msg = fold_round(&k[..2 * p], &m[..2 * p], r, dk, dm, next);
    k[..p].copy_from_slice(dk);
    m[..p].copy_from_slice(dm);
    while p < half {
        let end = (2 * p).min(half);
        let (dk, sk) = k[..2 * end].split_at_mut(2 * p);
        let (dm, sm) = m[..2 * end].split_at_mut(2 * p);
        let [c0, c2] = fold_round(sk, sm, r, &mut dk[p..end], &mut dm[p..end], next);
        msg[0] ^= c0;
        msg[1] ^= c2;
        p = end;
    }
    k.truncate(half);
    m.truncate(half);
    msg
}

/// The streams of `K'` for the GPU ([`crate::quad::SparseWeights`]): each term's low table and
/// its block scales `c_k lane_k(rho) block_scale(j)`.
#[cfg(feature = "vulkan")]
fn weight_streams<E: ChallengeField>(streams: &[Option<(usize, usize, StreamingEq<E>, E)>], n: usize) -> dsig_vulkan::sumcheck::WeightStreams<E> {
    let mut w = crate::quad::SparseWeights::new(n);
    for (base, count, eq, scale) in streams.iter().flatten() {
        w.stream(*base, *count, eq.lo_table(), (0..count / eq.lo_len()).map(|j| *scale * eq.block_scale(j)));
    }
    w.into_device()
}

/// Use a wider prefix for the larger tables. Bound the quadratic histogram
/// and keep the tiny-table path cheap.
const STAGE_VARS: usize = 3;
const MAX_STAGE_VARS: usize = 6;

fn stage_vars(word_vars: usize) -> usize {
    match word_vars {
        0..=13 => STAGE_VARS.min(word_vars),
        14..=17 => 4,
        18..=29 => 5,
        _ => MAX_STAGE_VARS,
    }
}

/// The support needed by `stage_k` after Gamma has consumed the banks.
struct TermSupport<E: ChallengeField> {
    h0: usize,
    blocks: usize,
    /// `eq(point[k..kt], .)` streamed, when the support spans `blocks > 1` blocks.
    hi: Option<StreamingEq<E>>,
}

/// `banks[b][u] = sum_i hi[i] bit_u(word((h0 + i) 2^k + b))` for every position `b` of a block.
/// A single block has high weight one. Borrow it in packed form, including
/// positions outside the term's support: the folds mix those positions in.
enum Banks<'a, E> {
    Packed(&'a [u64]),
    Weighted(Vec<[E; 64]>),
}

/// The banks of every term (points without their bit-in-word coordinates) on `words`, `2^k` words
/// a block: terms on one support share one pass over it ([`lane_evals_multi`]: each group of rows
/// is read and transposed once for all of them), and a term whose support is smaller than a block
/// reads its block's words as bits (the block's other words enter the batch's message through `M`).
fn term_banks<'a, E: ChallengeField>(words: &'a [u64], points: &[&[E]], k: usize) -> (Vec<TermSupport<E>>, Vec<Banks<'a, E>>) {
    let mut by_support: Vec<((usize, usize), Vec<usize>)> = Vec::new();
    let mut full = HashMap::new();
    let mut out: Vec<Option<(TermSupport<E>, Banks<'a, E>)>> = (0..points.len()).map(|_| None).collect();
    for (i, p) in points.iter().enumerate() {
        let key = support(p);
        if key.0 <= k {
            let h0 = key.1 >> k;
            let block = &words[h0 << k..(h0 + 1) << k];
            out[i] = Some((TermSupport { h0, blocks: 1, hi: None }, Banks::Packed(block)));
            continue;
        }
        let g = *full.entry(key).or_insert(by_support.len());
        if g == by_support.len() {
            by_support.push((key, Vec::new()));
        }
        by_support[g].1.push(i);
    }
    // Large supports of a table on the device are folded there, `2^slot` words a block, and the
    // block's variables above `k` here.
    #[cfg(feature = "vulkan")]
    by_support.retain(|((kt, base), ids)| {
        let (kt, base) = (*kt, *base);
        // `2^(kt - slot)` weights go up and `2^(slot + 6)` sums come back: about as many of each.
        let slot = (kt.saturating_sub(5) / 2).clamp(k, kt);
        for &i in ids {
            let Some(folded) = crate::gpu::maybe_lane_fold(&words[base..base + (1 << kt)], 1 << slot, || dsig_binfield::poly::eq_table(&points[i][slot..kt])) else {
                return true;
            };
            let mid = dsig_binfield::poly::eq_table(&points[i][k..slot]);
            let banks = par::map_range(1 << k, 1, |b| {
                let mut bank = [E::ZERO; 64];
                for (j, &e) in mid.iter().enumerate() {
                    mul_add_slice(e, &folded[64 * ((j << k) | b)..][..64], &mut bank);
                }
                bank
            });
            let support = TermSupport { h0: base >> k, blocks: 1 << (kt - k), hi: Some(StreamingEq::new(&points[i][k..kt])) };
            out[i] = Some((support, Banks::Weighted(banks)));
        }
        false
    });
    let compute = |g: usize| {
        let ((kt, base), ids) = &by_support[g];
        let (kt, base) = (*kt, *base);
        let eqs: Vec<StreamingEq<E>> = ids.iter().map(|&i| StreamingEq::new(&points[i][k..kt])).collect();
        let refs: Vec<&StreamingEq<E>> = eqs.iter().collect();
        let banks = lane_evals_multi(1 << (kt - k), 1 << k, |r| words[base + r], &refs);
        ids.iter()
            .zip(banks)
            .zip(eqs)
            .map(|((&i, banks), eq)| {
                let support = TermSupport { h0: base >> k, blocks: 1 << (kt - k), hi: Some(eq) };
                (i, (support, Banks::Weighted(banks)))
            })
            .collect::<Vec<_>>()
    };
    // A row dispatch in lane_evals_multi can only claim workers idle at
    // its start. Under an outer dispatch, a long group can run alone even
    // after the other groups finish. Give groups of at least 64K rows the
    // pool directly. Small groups still share a dispatch. Both paths write
    // banks by original term index.
    let mut small = Vec::new();
    for (g, ((kt, _), _)) in by_support.iter().enumerate() {
        if *kt - k >= 16 {
            for (i, tb) in compute(g) {
                out[i] = Some(tb);
            }
        } else {
            small.push(g);
        }
    }
    let groups = par::map_range(small.len(), 1, |j| compute(small[j]));
    for (i, tb) in groups.into_iter().flatten() {
        out[i] = Some(tb);
    }
    out.into_iter().map(|tb| tb.expect("every term has its banks")).unzip()
}

/// Tiles of one claim often have identical lane and low-word weights.
/// All prefix operations are linear in their high histograms. Combine
/// these before doing the two projections and the quadratic outer product.
/// The suffix still reads every original term with its own high support.
fn prefix_banks<'a, E: ChallengeField>(
    terms: &[Term<E>], banks: Vec<Banks<'a, E>>, k: usize,
) -> Vec<(usize, E, Banks<'a, E>)> {
    let mut out = Vec::with_capacity(banks.len());
    let mut it = banks.into_iter().enumerate().peekable();
    while let Some((i, bank)) = it.next() {
        let same = |&(j, ref b): &(usize, Banks<'_, E>)| {
            matches!(b, Banks::Weighted(_)) && terms[i].lane == terms[j].lane
                && terms[i].point[..k] == terms[j].point[..k]
        };
        if matches!(bank, Banks::Weighted(_)) && it.peek().is_some_and(same) {
            let mut sum = vec![[E::ZERO; 64]; 1 << k];
            let mut add = |j: usize, b: Banks<'a, E>| {
                let Banks::Weighted(rows) = b else { unreachable!() };
                mul_add_slice(terms[j].coef, rows.as_flattened(), sum.as_flattened_mut());
            };
            add(i, bank);
            while let Some((j, b)) = it.next_if(same) {
                add(j, b);
            }
            out.push((i, E::ONE, Banks::Weighted(sum)));
        } else {
            out.push((i, terms[i].coef, bank));
        }
    }
    out
}

/// The message `[c0, c2]` of a round on the bilinear table `gm[x][y] = sum_h K(h, x) M(h, y)`
/// (`d x d`, row-major): `c0 = sum_i gm[2i][2i]`, `c2` the same on the pairs' sums.
fn gamma_message<E: ChallengeField>(gm: &[E], d: usize) -> [E; 2] {
    let mut c = [E::ZERO; 2];
    for i in 0..d / 2 {
        let (e, o) = (2 * i, 2 * i + 1);
        let (ee, eo, oe, oo) = (gm[e * d + e], gm[e * d + o], gm[o * d + e], gm[o * d + o]);
        c[0] ^= ee;
        c[1] ^= ee ^ eo ^ oe ^ oo;
    }
    c
}

/// Fold both indices of `gm` at the same `r`. In characteristic two the four
/// weights are `1 + r², r + r², r + r², r²`. Compact in row order: the output
/// at `x*h + y` never passes the first input `2*x*d + 2*y` of its block.
fn gamma_fold<E: ChallengeField>(gm: &mut [E], d: usize, r: E) {
    let h = d / 2;
    for x in 0..h {
        for y in 0..h {
            let i = 2 * (x * d + y);
            let ee = gm[i];
            let cross = gm[i + 1] ^ gm[i + d];
            let all = ee ^ cross ^ gm[i + d + 1];
            gm[x * h + y] = ee ^ (r * (cross ^ (r * all)));
        }
    }
}

/// `M_k(h) = m~(rho, r_k, h)` for every block `h` of `2^k` words: the words read once, through
/// one byte table per position of a block (weights `eq(r_k, b) eq(rho, u)`), eight blocks at a
/// time.
fn stage_m<E: ChallengeField>(words: &[u64], eq6: &[E; 1 << LANE_VARS], ek: &[E], k: usize) -> Vec<E> {
    let nh = words.len() >> k;
    dsig_field::traffic::stream(core::mem::size_of_val(words), nh * E::BYTES);
    let mut table = vec![E::ZERO; nh];
    // Bound the portable byte-table working set independently of the cut.
    // Each pass reads a disjoint stripe of words and accumulates in M_k.
    const STRIPE: usize = 4;
    for (stripe, weights) in ek.chunks(STRIPE).enumerate() {
        let luts: Vec<ByteLut<E>> = weights.iter().map(|&e| ByteLut::new(&core::array::from_fn(|u| e * eq6[u]))).collect();
        let words = &words[stripe * STRIPE..];
        par::for_each_chunk_mut(&mut table, ROUND_JOB, |off, part| {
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
        });
    }
    table
}

/// `K_k(h) = sum_t c_t eq(point_t[k..], h)` over the blocks `h` of `2^k` words, `c_t` the term's
/// scale times `eq(point_t[..k], r_k)`: each term adds its blocks.
fn stage_k<E: ChallengeField>(nh: usize, terms: &[(TermSupport<E>, E)]) -> Vec<E> {
    // Chunks start at multiples of `STREAM_ALIGN`, which every `StreamingEq` low table divides; a
    // support of fewer blocks lies inside one chunk (it is aligned to its own power-of-two size).
    const STREAM_ALIGN: usize = 1 << 10;
    par::fill_vec_aligned(nh, E::ZERO, STREAM_ALIGN, ROUND_JOB / STREAM_ALIGN, |off, part| {
        let end = off + part.len();
        for (tb, c) in terms {
            if *c == E::ZERO || tb.h0 + tb.blocks <= off || tb.h0 >= end {
                continue;
            }
            match &tb.hi {
                None => part[tb.h0 - off] ^= *c,
                Some(eq) => {
                    let step = eq.lo_len();
                    for at in (tb.h0.max(off)..(tb.h0 + tb.blocks).min(end)).step_by(step) {
                        let s = *c * eq.block_scale((at - tb.h0) / step);
                        if s != E::ZERO {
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
pub fn prove_claim_batch<E: ChallengeField>(
    words: &[u64],
    claims: &[BinClaim<E>],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>), ClaimBatchError> {
    prove_claim_batch_in(&Identity(shape(claims)?), words, claims, t)
}

/// [`prove_claim_batch`] for claims on the table `view` makes of the committed table `words`.
pub fn prove_claim_batch_in<V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    words: &[u64],
    claims: &[BinClaim<E>],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>), ClaimBatchError> {
    let mut bound = BoundClaims::empty();
    bound.bind_external(claims, t);
    prove_claim_batch_bound_in(&bound, view, words, claims, t)
}

/// Inside-proof [`prove_claim_batch`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn prove_claim_batch_bound<E: ChallengeField>(
    bound: &BoundClaims,
    words: &[u64],
    claims: &[BinClaim<E>],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>), ClaimBatchError> {
    prove_claim_batch_bound_in(bound, &Identity(shape(claims)?), words, claims, t)
}

/// Inside-proof [`prove_claim_batch_in`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn prove_claim_batch_bound_in<V: ClaimView + ?Sized, E: ChallengeField>(
    bound: &BoundClaims,
    view: &V,
    words: &[u64],
    claims: &[BinClaim<E>],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>), ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || nc <= LANE_VARS || words.len() != 1usize << (nc - LANE_VARS) {
        return Err(ClaimBatchError::Shape);
    }
    let gamma = bind_claims_bound(bound, t, claims);
    prove_claim_batch_with_gammas(view, words, claims, &powers(gamma, claims.len()), t)
}

fn prove_claim_batch_with_gammas<V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    words: &[u64],
    claims: &[BinClaim<E>],
    gammas: &[E],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>), ClaimBatchError> {
    let mut tx = Tx::<E>::plain(t);
    let (rounds, point, value, _) = prove_claim_batch_core(view, words, claims.iter().map(|(z, _)| z.as_slice()), gammas, &[], SentRounds(&mut tx))?;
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
pub fn prove_claim_batch_hidden<V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    words: &[u64],
    claims: &[(Vec<E>, Hid<E>)],
    batch_base: usize,
    pads: &[E],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>, Option<SparseQuery<E>>), ClaimBatchError> {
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
    let gamma: E = t.challenge_field();
    let gammas = powers(gamma, claims.len());
    let (rounds, point, value, w_at) = {
        let mut tx = Tx::padded(t, pads);
        let res = prove_claim_batch_core(view, words, claims.iter().map(|(z, _)| z.as_slice()), &gammas, &[], SentRounds(&mut tx))?;
        // Every round value left under its own pad, and no pad is left over.
        if !tx.used_exactly(2 * nc) {
            return Err(ClaimBatchError::Shape);
        }
        res
    };
    t.absorb_ext(LABEL_FINAL, &[value]);
    // K(r) already came out of the same folds as M(r). The verifier
    // independently reconstructs K(r) from the authenticated claims.
    let mut hid_claim = Hid::weighted_sum(claims.iter().map(|(_, h)| h), gammas.into_iter());
    for (j, (&sent, &r)) in rounds.iter().zip(&point).enumerate() {
        let m0 = Hid::padded(sent[0], batch_base + 2 * j);
        let m2 = Hid::padded(sent[1], batch_base + 2 * j + 1);
        hid_claim = m0 + (hid_claim + m2.clone() + m2 * r) * r;
    }
    let diff = hid_claim + Hid::from(value * w_at);
    let query = if diff.is_public() {
        if diff.c != E::ZERO {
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
pub fn verify_claim_batch_hidden<V: ClaimView + ?Sized, E: MulField>(
    view: &V,
    claims: &[(Vec<E>, Hid<E>)],
    batch_base: usize,
    proof: &ClaimBatchProof<E>,
    t: &mut BinTranscript,
) -> Result<(BinClaim<E>, Option<SparseQuery<E>>), ClaimBatchError> {
    let (claim, query, _, _) = verify_claim_batch_hidden_with_weights(view, claims, batch_base, proof, t)?;
    Ok((claim, query))
}

/// The same verifier, exposing its initial constant and terminal tiling weight
/// to the fixed-point book. The weight depends on the query points even when
/// the opened value is zero and cannot be recovered by division in that case.
pub fn verify_claim_batch_hidden_with_weights<V: ClaimView + ?Sized, E: MulField>(
    view: &V,
    claims: &[(Vec<E>, Hid<E>)],
    batch_base: usize,
    proof: &ClaimBatchProof<E>,
    t: &mut BinTranscript,
) -> Result<(BinClaim<E>, Option<SparseQuery<E>>, E, E), ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    let words = shaped(view, n, claims.iter().map(|(z, _)| z.len()), proof)?;
    let points: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    let mut alg = Padded::new(batch_base);
    let r = crate::native::flat::claim_batch(&mut alg, t, &words, &points, claims.iter().map(|(_, h)| h), None, &sent(proof))
        .ok_or(ClaimBatchError::FinalCheck)?;
    if alg.bad() || alg.queries.len() > 1 {
        return Err(ClaimBatchError::FinalCheck);
    }
    Ok(((r.point, r.value), alg.queries.pop(), r.initial.c, r.weight))
}

/// The view's words for claims of logical variables `n` with points of the lengths `lens` and a
/// proof of `proof.rounds` rounds: a shape refusal unless the points are the view's, the tables
/// have more than the word's six variables, the proof has one round per committed variable and
/// the receiver takes the words (`ClaimBatchC.wordsOk`).
fn shaped<V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    n: usize,
    mut lens: impl Iterator<Item = usize>,
    proof: &ClaimBatchProof<E>,
) -> Result<Vec<u64>, ClaimBatchError> {
    let nc = view.committed_vars();
    let words = view.shape_words();
    if n <= LANE_VARS
        || n != view.claim_vars()
        || nc <= LANE_VARS
        || proof.rounds.len() != nc
        || lens.any(|l| l != n)
        || !crate::native::flat::words_ok(&words)
    {
        return Err(ClaimBatchError::Shape);
    }
    Ok(words)
}

/// The claim batch's statement words on `view` for `claims` claims of the view's claim
/// variables, and the proof's values in the order the receiver takes them: what the flat
/// verifier's `batch` runs (`crate::flat_lean`).
pub(crate) fn flat_batch<V: ClaimView + ?Sized, E: ChallengeField>(view: &V, claims: usize, proof: &ClaimBatchProof<E>) -> Result<(Vec<u64>, Vec<E>), ClaimBatchError> {
    let n = view.claim_vars();
    Ok((shaped(view, n, core::iter::repeat_n(n, claims), proof)?, sent(proof)))
}

/// The proof's values in the order the receiver takes them: each round's `[c0, c2]`, then `m~(r)`.
fn sent<E: ChallengeField>(proof: &ClaimBatchProof<E>) -> Vec<E> {
    proof.rounds.iter().flatten().copied().chain([proof.value]).collect()
}

/// Clear round messages `[c0, c2]` and final value `m~(point)` that `claim_batch` computes on
/// `words` at fixed challenges `point` (for two-witness whole-proof view simulation tests).
#[cfg(test)]
pub(crate) fn claim_batch_clear_rounds_at<V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    words: &[u64],
    claim_points: &[&[E]],
    gammas: &[E],
    point: &[E],
) -> (Vec<[E; 2]>, E) {
    let (rounds, _, value, _) = prove_claim_batch_core(view, words, claim_points.iter().copied(), gammas, &[], RoundsAt { point, next: 0 })
        .expect("valid shape for claim_batch_clear_rounds_at");
    (rounds, value)
}

fn expand_points<'a, V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    points: impl IntoIterator<Item = &'a [E]>,
    gammas: &[E],
) -> Result<Vec<Term<E>>, ClaimBatchError> {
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

/// Where a claim batch's rounds go: each round's message in, what the proof carries and the
/// challenge out ([`Self::step`]), and how a device continues the rounds for the next `rounds`
/// rounds without the host ([`crate::quad::RoundStart`]; `None` when only the host can).
trait BatchRounds<E: ChallengeField> {
    fn step(&mut self, msg: [E; 2]) -> ([E; 2], E);
    #[cfg(feature = "vulkan")]
    fn start(&self, rounds: usize) -> Option<crate::quad::RoundStart<E>>;
}

/// The rounds sent on a prover's channel under [`LABEL_ROUND`], each challenge drawn after its round.
struct SentRounds<'a, 't, E: ChallengeField>(&'a mut Tx<'t, E>);

impl<E: ChallengeField> BatchRounds<E> for SentRounds<'_, '_, E> {
    fn step(&mut self, msg: [E; 2]) -> ([E; 2], E) {
        let sent = self.0.send_pair(LABEL_ROUND, msg);
        (sent, self.0.draw_challenge())
    }

    #[cfg(feature = "vulkan")]
    fn start(&self, rounds: usize) -> Option<crate::quad::RoundStart<E>> {
        self.0.round_start(rounds)
    }
}

/// The rounds at a fixed point, its coordinates taken in order; messages kept as computed.
#[cfg(test)]
struct RoundsAt<'a, E: ChallengeField> {
    point: &'a [E],
    next: usize,
}

#[cfg(test)]
impl<E: ChallengeField> BatchRounds<E> for RoundsAt<'_, E> {
    fn step(&mut self, msg: [E; 2]) -> ([E; 2], E) {
        self.next += 1;
        (msg, self.point[self.next - 1])
    }

    #[cfg(feature = "vulkan")]
    fn start(&self, rounds: usize) -> Option<crate::quad::RoundStart<E>> {
        Some(crate::quad::RoundStart::Given(self.point.get(self.next..self.next + rounds)?.to_vec()))
    }
}

fn prove_claim_batch_core<'a, V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    words: &[u64],
    claim_points: impl IntoIterator<Item = &'a [E]>,
    gammas: &[E],
    families: &[(&dyn LinearFamily<E>, E)],
    ch: impl BatchRounds<E>,
) -> Result<(Vec<[E; 2]>, Vec<E>, E, E), ClaimBatchError> {
    let k = stage_vars(view.committed_vars() - LANE_VARS);
    prove_claim_batch_at(view, words, claim_points, gammas, families, ch, k)
}

// The cut is a local choice, independent of the transcript.
fn prove_claim_batch_at<'a, V: ClaimView + ?Sized, E: ChallengeField>(
    view: &V,
    words: &[u64],
    claim_points: impl IntoIterator<Item = &'a [E]>,
    gammas: &[E],
    families: &[(&dyn LinearFamily<E>, E)],
    mut ch: impl BatchRounds<E>,
    k: usize,
) -> Result<(Vec<[E; 2]>, Vec<E>, E, E), ClaimBatchError> {
    let nc = view.committed_vars();
    let terms = expand_points(view, claim_points, gammas)?;
    let mut rounds = Vec::with_capacity(nc);
    let mut point = Vec::with_capacity(nc);

    // In-word rounds. Consecutive terms with the same lane pairs (the terms of one claim) share
    // the weight table `prod_j lane_j` and sum their scaled lane values.
    // Each term's banks over blocks of `2^k` words, in one pass over its support; its lanes are
    // their combination by `eq(point[..k], .)`.
    debug_assert!(k <= MAX_STAGE_VARS && k <= nc - LANE_VARS);
    let mut phase = crate::slab::trace_enabled().then(crate::slab::PhaseTimer::start);
    let mut lap = |what: &str| {
        if let Some(p) = phase.as_mut() {
            p.lap(what);
        }
    };
    let points: Vec<&[E]> = terms.iter().map(|t| t.point.as_slice()).collect();
    let (supports, banks) = term_banks(words, &points, k);
    drop(points);
    let banks = prefix_banks(&terms, banks, k);
    lap("claim batch: term banks");
    let lanes: Vec<[E; 64]> = par::map_range(banks.len(), 16, |t| {
        let (i, _, bank) = &banks[t];
        let lo = dsig_binfield::poly::eq_table(&terms[*i].point[..k]);
        match bank {
            Banks::Packed(block) => dsig_binfield::poly::packed_lanes(block, &lo),
            Banks::Weighted(rows) => {
                let mut s = [E::ZERO; 64];
                for (e, bank) in lo.iter().zip(rows) {
                    if *e != E::ZERO {
                        mul_add_slice(*e, bank, &mut s);
                    }
                }
                s
            }
        }
    });
    let mut group_of = Vec::with_capacity(terms.len());
    let mut groups: Vec<([[E; 2]; LANE_VARS], Vec<E>)> = Vec::new();
    for term in &terms {
        if groups.last().is_none_or(|(lane, _)| *lane != term.lane) {
            groups.push((term.lane, vec![E::ZERO; 1 << LANE_VARS]));
        }
        group_of.push(groups.len() - 1);
    }
    for ((i, coef, _), s) in banks.iter().zip(&lanes) {
        mul_add_slice(*coef, s, &mut groups[group_of[*i]].1);
    }
    drop(lanes);
    let mut tables: Vec<(Vec<E>, Vec<E>)> = groups.into_iter().map(|(lane, s)| (lane_table(&lane), s)).collect();
    // The families' groups: bit position `u'` of a word weighs `delta_u'`, and its lanes are row
    // `u'` of the families' matrices, each scaled by its claim's coefficient.
    if !families.is_empty() {
        let mut rows = vec![E::ZERO; 1 << (2 * LANE_VARS)];
        for (f, c) in families {
            let t = f.lanes();
            if t.len() != rows.len() {
                return Err(ClaimBatchError::Shape);
            }
            mul_add_slice(*c, t, &mut rows);
        }
        for (u, row) in rows.chunks_exact(1 << LANE_VARS).enumerate() {
            if row.iter().any(|&x| x != E::ZERO) {
                let mut delta = vec![E::ZERO; 1 << LANE_VARS];
                delta[u] = E::ONE;
                tables.push((delta, row.to_vec()));
            }
        }
    }
    let mut scratch = ([E::ZERO; 1 << (LANE_VARS - 1)], [E::ZERO; 1 << (LANE_VARS - 1)]);
    for _ in 0..LANE_VARS {
        let msg = tables.iter().fold([E::ZERO; 2], |[x0, x2], (w, s)| {
            let [p0, p2] = pair_products_c02(w, s);
            [x0 ^ p0, x2 ^ p2]
        });
        let (sent, r) = ch.step(msg);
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
    lap("claim batch: in-word rounds");
    let eq6: [E; 1 << LANE_VARS] = dsig_binfield::poly::eq_table(&point).try_into().expect("six bound variables");
    let scales: Vec<E> = (0..terms.len()).map(|i| tables[group_of[i]].0[0] * terms[i].coef).collect();
    let bank_scales: Vec<E> = banks.iter().map(|(i, c, _)| tables[group_of[*i]].0[0] * *c).collect();
    drop(tables);
    drop(group_of);
    let n = words.len();
    // On the GPU the device builds `K'` from the terms' streams and `M` from the words, and runs
    // every word round.
    #[cfg(feature = "vulkan")]
    if nc - LANE_VARS >= 2 && families.is_empty() {
        let streams: Vec<Option<(usize, usize, StreamingEq<E>, E)>> = (0..terms.len())
            .map(|i| {
                if scales[i] == E::ZERO {
                    return None;
                }
                let (kt, base) = support(&terms[i].point);
                Some((base, 1usize << kt, StreamingEq::new(&terms[i].point[..kt]), scales[i]))
            })
            .collect();
        let start = ch.start(n.trailing_zeros() as usize);
        if let Some((weight, value)) = crate::quad::gpu_rounds_on_streams(|| weight_streams(&streams, n), words, &eq6, start, |msg| {
            let (sent, r) = ch.step(msg);
            rounds.push(sent);
            point.push(r);
            r
        }) {
            return Ok((rounds, point, value, weight));
        }
    }
    let d = 1usize << k;
    let lut = banks.iter().any(|(_, _, b)| matches!(b, Banks::Packed(_))).then(|| ByteLut::new(&eq6));
    let mut gm = par::fold_range(
        banks.len(),
        16,
        || vec![E::ZERO; d * d],
        |mut gm, t| {
            if bank_scales[t] == E::ZERO {
                return gm;
            }
            let lo = dsig_binfield::poly::eq_table(&terms[banks[t].0].point[..k]);
            let mut beta = [E::ZERO; 1 << MAX_STAGE_VARS];
            let beta = &mut beta[..d];
            match &banks[t].2 {
                Banks::Weighted(rows) => {
                    for (b, bank) in beta.iter_mut().zip(rows) {
                        *b = dot(bank, &eq6);
                    }
                }
                Banks::Packed(block) => {
                    let lut = lut.as_ref().expect("packed block projection");
                    for (b, &word) in beta.iter_mut().zip(*block) {
                        *b = lut.eval(word);
                    }
                }
            }
            for (&l, row) in lo.iter().zip(gm.chunks_exact_mut(d)) {
                let sl = bank_scales[t] * l;
                if sl != E::ZERO {
                    mul_add_slice(sl, beta, row);
                }
            }
            gm
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
            a
        },
    );
    drop((banks, bank_scales, lut));
    lap("claim batch: Gamma");
    // The families' word weights at `rho`, each block widened to whole groups of `2^k` words: the
    // first `k` rounds run on them densely (`M` on the block's words through the byte table of
    // `eq(rho, .)`), their messages added to `Gamma`'s, and what the `k` folds leave is `kappa_k`,
    // added into `K_k`.
    let mut regions: Vec<(usize, Vec<E>, Vec<E>)> = Vec::new();
    if !families.is_empty() {
        let lut = ByteLut::new(&eq6);
        for (f, c) in families {
            let ceq: [E; 1 << LANE_VARS] = core::array::from_fn(|u| *c * eq6[u]);
            for (base, w) in f.bind(&ceq) {
                if w.is_empty() || base + w.len() > n {
                    return Err(ClaimBatchError::Shape);
                }
                let lo = base & !(d - 1);
                let len = (base + w.len()).div_ceil(d) * d - lo;
                let kv = if lo == base && len == w.len() {
                    w
                } else {
                    let mut kv = vec![E::ZERO; len];
                    kv[base - lo..base - lo + w.len()].copy_from_slice(&w);
                    kv
                };
                let mv = par::fill_vec(len, E::ZERO, ROUND_JOB, |off, part| {
                    for (i, m) in part.iter_mut().enumerate() {
                        let x = words[lo + off + i];
                        if x != 0 {
                            *m = lut.eval(x);
                        }
                    }
                });
                regions.push((lo, kv, mv));
            }
        }
        lap("claim batch: families bound at rho, M on their blocks");
    }
    let mut region_msg = regions.iter().fold([E::ZERO; 2], |[x0, x2], (_, kv, mv)| {
        let [y0, y2] = if kv.len() >= 2 { pair_products_c02(kv, mv) } else { [E::ZERO; 2] };
        [x0 ^ y0, x2 ^ y2]
    });
    let mut dd = d;
    for _ in 0..k {
        let [g0, g2] = gamma_message(&gm, dd);
        let (sent, r) = ch.step([g0 ^ region_msg[0], g2 ^ region_msg[1]]);
        rounds.push(sent);
        point.push(r);
        // Only another Gamma message needs a smaller matrix.
        if dd > 2 {
            gamma_fold(&mut gm, dd, r);
        }
        dd /= 2;
        region_msg = [E::ZERO; 2];
        for (_, kv, mv) in &mut regions {
            // The last fold can leave an odd number of blocks. The next round runs on K_k/M_k.
            let [y0, y2] = fold_in_place(kv, mv, r, &mut scratch, dd > 1);
            region_msg = [region_msg[0] ^ y0, region_msg[1] ^ y2];
        }
    }
    drop(gm);
    lap("claim batch: first word rounds");
    let rk = &point[LANE_VARS..LANE_VARS + k];
    let ek = dsig_binfield::poly::eq_table(rk);
    let staged: Vec<(TermSupport<E>, E)> = terms
        .into_iter()
        .zip(supports)
        .zip(scales)
        .map(|((term, tb), s)| {
            let c = if s == E::ZERO { s } else { s * dsig_binfield::poly::eq_eval(&term.point[..k], rk) };
            (tb, c)
        })
        .collect();
    // Release the regions' M buffers, then consume their remaining weights before allocating M_k.
    let weights: Vec<_> = regions.into_iter().map(|(lo, kv, _)| (lo, kv)).collect();
    let mut k_tab = stage_k(n >> k, &staged);
    drop(staged);
    for (lo, kv) in weights {
        for (a, x) in k_tab[lo >> k..].iter_mut().zip(kv) {
            *a ^= x;
        }
    }
    let mut m_tab = stage_m(words, &eq6, &ek, k);
    lap("claim batch: M_k and K_k");
    let mut msg = if k_tab.len() >= 2 { pair_products_c02(&k_tab, &m_tab) } else { [E::ZERO; 2] };
    for _ in k..nc - LANE_VARS {
        let (sent, r) = ch.step(msg);
        rounds.push(sent);
        point.push(r);
        let next = k_tab.len() > 2;
        msg = fold_in_place(&mut k_tab, &mut m_tab, r, &mut scratch, next);
    }
    lap("claim batch: dense rounds");
    let (value, weight) = (m_tab[0], k_tab[0]);
    Ok((rounds, point, value, weight))
}

/// Verify [`prove_claim_batch`] for `claims`; returns the reduced claim `(r, m~(r))`, which the
/// caller must still discharge against the table's commitment.
pub fn verify_claim_batch<E: MulField>(
    claims: &[BinClaim<E>],
    proof: &ClaimBatchProof<E>,
    t: &mut BinTranscript,
) -> Result<BinClaim<E>, ClaimBatchError> {
    verify_claim_batch_in(&Identity(shape(claims)?), claims, proof, t)
}

/// [`verify_claim_batch`] for claims on the table `view` makes of the committed table; the
/// reduced claim is on the committed table.
pub fn verify_claim_batch_in<V: ClaimView + ?Sized, E: MulField>(
    view: &V,
    claims: &[BinClaim<E>],
    proof: &ClaimBatchProof<E>,
    t: &mut BinTranscript,
) -> Result<BinClaim<E>, ClaimBatchError> {
    let mut bound = BoundClaims::empty();
    bound.bind_external(claims, t);
    verify_claim_batch_bound_in(&bound, view, claims, proof, t)
}

/// Inside-proof [`verify_claim_batch`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn verify_claim_batch_bound<E: MulField>(
    bound: &BoundClaims,
    claims: &[BinClaim<E>],
    proof: &ClaimBatchProof<E>,
    t: &mut BinTranscript,
) -> Result<BinClaim<E>, ClaimBatchError> {
    verify_claim_batch_bound_in(bound, &Identity(shape(claims)?), claims, proof, t)
}

/// Inside-proof [`verify_claim_batch_in`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn verify_claim_batch_bound_in<V: ClaimView + ?Sized, E: MulField>(
    _bound: &BoundClaims,
    view: &V,
    claims: &[BinClaim<E>],
    proof: &ClaimBatchProof<E>,
    t: &mut BinTranscript,
) -> Result<BinClaim<E>, ClaimBatchError> {
    let n = shape(claims)?;
    let words = shaped(view, n, claims.iter().map(|(z, _)| z.len()), proof)?;
    let points: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    let r = crate::native::flat::claim_batch(&mut Plain, t, &words, &points, claims.iter().map(|(_, v)| v), None, &sent(proof))
        .ok_or(ClaimBatchError::FinalCheck)?;
    Ok((r.point, r.value))
}

/// Prover-side tiling-weight advice: each claim's tiling weight `t_i` at the sum-check endpoint
/// `r` (`ClaimBatchC.claimWeight` over the view's words, [`crate::native::flat`]).
pub fn collect_tiling_advice<V: ClaimView + ?Sized, E: MulField>(
    view: &V,
    claims: &[BinClaim<E>],
    r: &[E],
) -> Result<Vec<E>, ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || r.len() != nc || nc <= LANE_VARS {
        return Err(ClaimBatchError::Shape);
    }
    let points: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    crate::native::flat::tiling_weights(&view.shape_words(), r, &points).ok_or(ClaimBatchError::Shape)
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
    let (point, value) = crate::native::flat::claim_batch(
        &mut Plain,
        t,
        &words,
        &points,
        claims.iter().map(|(_, v)| v),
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
pub type WeightAt<'a, E = BinExt> = &'a (dyn Fn(&[E]) -> Option<E> + Send + Sync);

/// The claim batch over point claims and linear claims on an untiled committed table `words`:
/// the point claims' values and then the linear claims' values are absorbed, `gamma` drawn, and
/// the one sum-check runs on the claims' terms and the families' blocks together
/// (`Dsig.Spine.LinearBatch.linear_batch_sound_evals`). Returns the proof, the point `r` and every
/// claim's weight at `r` (point claims first): [`verify_claim_batch_linear`] hands them to the
/// compiled receiver in its deferred form and checks each against its own evaluation.
#[allow(clippy::type_complexity)]
pub fn prove_claim_batch_linear<E: ChallengeField>(
    bound: &BoundClaims,
    words: &[u64],
    claims: &[BinClaim<E>],
    linear: &[(&dyn LinearFamily<E>, WeightAt<'_, E>, E)],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof<E>, Vec<E>, Vec<E>), ClaimBatchError> {
    if !words.len().is_power_of_two() || (claims.is_empty() && linear.is_empty()) {
        return Err(ClaimBatchError::Shape);
    }
    let nc = words.len().trailing_zeros() as usize + LANE_VARS;
    if claims.iter().any(|(z, _)| z.len() != nc) {
        return Err(ClaimBatchError::Shape);
    }
    let all: Vec<BinClaim<E>> = claims.iter().cloned().chain(linear.iter().map(|(_, _, v)| (Vec::new(), *v))).collect();
    let gamma = bind_claims_bound(bound, t, &all);
    let g = powers(gamma, all.len());
    let fams: Vec<(&dyn LinearFamily<E>, E)> = linear.iter().zip(&g[claims.len()..]).map(|((f, _, _), &c)| (*f, c)).collect();
    let mut tx = Tx::<E>::plain(t);
    let (rounds, point, value, _) =
        prove_claim_batch_core(&Identity(nc), words, claims.iter().map(|(z, _)| z.as_slice()), &g[..claims.len()], &fams, SentRounds(&mut tx))?;
    t.absorb_ext(LABEL_FINAL, &[value]);
    let mut weights: Vec<E> = claims.iter().map(|(z, _)| dsig_binfield::poly::eq_eval(z, &point)).collect();
    for (_, w, _) in linear {
        weights.push(w(&point).ok_or(ClaimBatchError::Shape)?);
    }
    Ok((ClaimBatchProof { rounds, value }, point, weights))
}

/// Verify [`prove_claim_batch_linear`] on a committed table of `nc` variables: the compiled
/// receiver (`ClaimBatchC.receive`, deferred form) checks the rounds and the last one against the
/// claims' weights `weights`, and then every weight is checked against the verifier's own
/// evaluation at the returned point: `eq(z_i, r)` for a point claim, `W~(r)` for a linear claim.
/// Nothing rests on the prover's `weights`: a wrong one is refused here.
pub fn verify_claim_batch_linear<E: MulField>(
    _bound: &BoundClaims,
    nc: usize,
    claims: &[BinClaim<E>],
    linear: &[(WeightAt<'_, E>, E)],
    proof: &ClaimBatchProof<E>,
    weights: &[E],
    t: &mut BinTranscript,
) -> Result<BinClaim<E>, ClaimBatchError> {
    let k = claims.len() + linear.len();
    if nc <= LANE_VARS || k == 0 || proof.rounds.len() != nc || weights.len() != k || claims.iter().any(|(z, _)| z.len() != nc) {
        return Err(ClaimBatchError::Shape);
    }
    let zero = vec![E::ZERO; nc];
    let points: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).chain(linear.iter().map(|_| zero.as_slice())).collect();
    let values: Vec<E> = claims.iter().map(|(_, v)| *v).chain(linear.iter().map(|(_, v)| *v)).collect();
    let words = [1, nc as u64, nc as u64, 0, 0, 0];
    let r = crate::native::flat::claim_batch(&mut Plain, t, &words, &points, values.iter(), Some(weights), &sent(proof)).ok_or(ClaimBatchError::FinalCheck)?;
    let own = claims.iter().map(|(z, _)| Some(dsig_binfield::poly::eq_eval(z, &r.point))).chain(linear.iter().map(|(w, _)| w(&r.point)));
    if own.zip(weights).any(|(o, &w)| o != Some(w)) {
        return Err(ClaimBatchError::FinalCheck);
    }
    Ok((r.point, r.value))
}

#[cfg(test)]
mod tests;
