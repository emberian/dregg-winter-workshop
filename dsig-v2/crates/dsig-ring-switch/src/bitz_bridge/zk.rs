//! The composed zero-knowledge BitZ bridge: [`commit_and_open_zk`] commits a
//! bit vector and proves `bits~(r_p) = v_p` over `Ext5`, and [`verify_opening_zk`] checks it.
//!
//! # The protocol
//!
//! 1. The masked integer round `(hat, R)` of the plain bridge.
//! 2. **One hiding commitment** ([`dsig_binfield::zk_pcs`]) to a single `GF(2^320)`-valued oracle
//!    with three regions:
//!    - the blinded data table `D'` (`zk_leaf::blinded_table`) and the blinded mask table `M'`,
//!      lifted one packed 64-bit word per symbol as in `zk_bitpcs`;
//!    - the mask bank: both GKRs' layer masks and the leaf sumcheck's mask (`zk_masks`).
//!
//!    It is committed before the first challenge.
//! 3. The two zero-knowledge grand-product GKRs ([`crate::bitz_gkr::prove_zk`]) on the plain
//!    bridge's hat and correction leaves.
//! 4. The leaf reduction (`zk_leaf`), ending in one claim on each blinded table and both
//!    last-layer `R` values.
//! 5. Ring switching for each table claim, as in `zk_bitpcs`:
//!    - the 64 lanes are sent and checked against the claim (`zk_bitpcs::check_lanes`);
//!    - each table's linear query (`zk_bitpcs::ring_query_weight`) is placed at its region.
//! 6. Every mask value the protocol revealed is a sparse linear query on the bank: the GKR
//!    sumcheck masks, the layer triples, `R_a(r_0, r_1)`, `R_c(r_0, r_1)` and the leaf mask. These
//!    are combined with powers of a challenge `gamma`, drawn after all their values are bound,
//!    into one query. The oracle is then opened **once** with three linear queries.
//!
//! One opening of the shared oracle replaces three. That is what makes the proof smaller than
//! the WHIR route's at log_n 16 and above (the table under *Measured*). Combining the bank queries
//! first keeps the opening to three queries, so prover memory and verifier time do not grow with
//! the number of mask values. The verifier keeps them structured
//! (`zk_pcs::verify_structured`): the bank query as its nonzero entries and the two ring-switch
//! weights as `(region, z_hi, alpha)`, evaluated at the folding point without a table of the
//! oracle's size. The prover still builds the three tables.
//!
//! # Zero knowledge
//!
//! Per component, at fixed verifier coins:
//! - the integer round: `Dsig.Crypto.BitzMaskedRound.bitz_masked_round_abort_distance`, a
//!   statistical distance;
//! - the GKR views: `Dsig.Crypto.BitzZkGkrCompose.gkr_zk_composition`, a bijection;
//! - the leaf transcript and both tables' lanes: `Dsig.Crypto.BitzZkLeaf.leaf_zk_simulator`, a
//!   bijection, holding the two `R` values fixed;
//! - the opening: `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`, which takes
//!   \[Dia25, Lemma 4.4\] as a hypothesis.
//!
//! `Dsig.Crypto.BitzZkBridge.bridge_zk_composition` composes the last three after the integer
//! round: at fixed coins satisfying its good-coin, spanning and \[Dia25, Lemma 4.4\] hypotheses,
//! and given its honest-prover couplings, the views after `(hat, R)` of two witnesses with the
//! same GKR claims are related by an explicit bijection of the prover's randomness
//! (`mapRand_involutive`). `Dsig.Crypto.BitzZkHvzk.bridge_hvzk` composes the integer round with
//! it: for every test of the whole view, the real and simulated acceptance counts differ by at
//! most `(n + m) 2^-s` of the coin space, the round's statistical distance. Only in that sense is
//! the bridge called HVZK, and the statement's hypotheses are these:
//! - the interactive model, with ideal commitments (no salted Merkle roots or paths) and no
//!   Fiat-Shamir;
//! - fixed verifier coins satisfying the good-coin and spanning conditions (over random coins
//!   their failure probability adds to the bound and is not stated);
//! - \[Dia25, Lemma 4.4\];
//! - the honest-prover couplings and the abstract model (the Rust code's instantiation is tested
//!   on runs, not proved);
//! - the simulator's post-round state is an argument fixed before the witness with witness-free
//!   conditions, not constructed, and its running time is not modelled.
//!
//! The test `the_view_is_simulated_under_the_mask_maps` runs the maps of those theorems together
//! at one run's coins: a second witness with the same statement, under the random
//! choices the maps assign, has the same view except the root and the opening's internals, and
//! the opening's three queries have the same weights and values on the two messages.
//! `zk_views_have_the_same_bucket_statistics` compares the opening's revealed symbols (and the
//! rest of the view) of two tables statistically.
//!
//! # The table regions are not checked to be lifted words, and need not be
//!
//! Nothing in the commitment forces the data and mask regions to hold `GF(2^64)` words: a prover
//! may commit any `GF(2^320)` symbols there. The ring switch already constrains them. Its rows are
//! 64-bit words (`ring_query_at` packs lane bits into a `u64`), so the region's query is a
//! polynomial identity in `alpha` whose coefficients are those rows on one side and the committed
//! symbols' rows `sum_y [bit_k eq(z_hi, y)] P(y)` on the other. Unless the two agree, at most 319
//! of the `2^320` values of `alpha` pass (per region; `zk_pcs` checks the three queries as one
//! `beta`-combination, which adds its own `2 / 2^320`). If they agree, every row of the symbols is in `GF(2^64)`,
//! and the lanes are those of the table `E(u, y)` = bit `u` of limb 0 of `P(y)`
//! (Lean `Dsig.Crypto.RingSwitchSubfield.ring_switch_sound`). That table is fixed at
//! commitment and binary by construction, and it is the table every claim of the bridge is about.
//! Falsifiers: `regression_table_symbols_outside_the_subfield_are_rejected` and
//! `ring_switch_certifies_the_limb_zero_table`.
//!
//! # What it proves, and on which commitment
//!
//! The bridge owns its commitment: it proves an `Ext5` claim on bits that it commits itself, in
//! the oracle of step 2. It does not return a claim on a table committed elsewhere, as the plain
//! bridge does ([`super::prove`] returns one `GF(2^320)` claim for the caller's `BinPcs` opening).
//! The data region is opened at one point, the leaf reduction's: a second claim on it would be a
//! second exposure of its blinding half (`dsig_binfield::zk_bitpcs`, one claim per commitment).
//! A hiding claim on bits that a binary-field protocol also reads therefore needs either that
//! protocol's claims reduced in the same leaf sumcheck, or [`crate::prove_ring_switch`], which
//! opens one `Fp61` commitment at an `Ext5` and a `GF(2^320)` point together.
//!
//! # Measured
//!
//! `examples/bench_bitz_zk_components` and `examples/bench_bitz_vs_whir_seam` at commit 81612d4,
//! on a 16-thread build box with `-C target-cpu=native`; prove is one run, verify the median of
//! five. Committed codewords of this bridge are two `zk_pcs` codewords of `2^(vars + 1 + 2)`
//! symbols. "HVZK design" for the WHIR route means zero knowledge by construction, with no
//! theorem for the whole protocol.
//!
//! | log_n | route | committed codewords | prove | verify | proof |
//! |---|---|---|---|---|---|
//! | 13 | zero-knowledge BitZ bridge | 5120 KiB | 407 ms | 14.6 ms | 543 KiB |
//! | 13 | `Fp61` WHIR ring switch (HVZK design) | 2560 KiB | 629 ms | 17.6 ms | 502 KiB |
//! | 13 | plain BitZ bridge (not hiding) | 12 KiB | 121 ms | 6.9 ms | 61 KiB |
//! | 16 | zero-knowledge BitZ bridge | 5120 KiB | 772 ms | 13.9 ms | 562 KiB |
//! | 16 | `Fp61` WHIR ring switch (HVZK design) | 4096 KiB | 3327 ms | 18.9 ms | 849 KiB |
//! | 18 | zero-knowledge BitZ bridge | 10240 KiB | 1750 ms | 17.0 ms | 644 KiB |
//! | 18 | `Fp61` WHIR ring switch (HVZK design) | 12288 KiB | 3992 ms | 20.8 ms | 993 KiB |
//! | 20 | zero-knowledge BitZ bridge | 40960 KiB | 3659 ms | 49.5 ms | 834 KiB |
//! | 20 | `Fp61` WHIR ring switch (HVZK design) | 40960 KiB | 10795 ms | 24.0 ms | 1132 KiB |
//! | 22 | zero-knowledge BitZ bridge | 163840 KiB | 9302 ms | 79.4 ms | 1065 KiB |
//! | 22 | `Fp61` WHIR ring switch (HVZK design) | 147456 KiB | 15583 ms | 30.9 ms | 1296 KiB |
//! | 22 | plain BitZ bridge (not hiding) | 2304 KiB | 5136 ms | 30.7 ms | 716 KiB |
//!
//! Against the WHIR route: the proof is 8% larger at 13 and 34%, 35%, 26% and 18% smaller at 16
//! to 22 (the one opening is 86 to 90% of it); the prover is 1.5x to 4.3x faster at every size;
//! the committed codewords are about the same size; the verifier is slightly faster up to 18 and
//! about 2x and 2.6x slower at 20 and 22. The verifier of that commit folded three dense weight
//! tables over the whole oracle. `zk_pcs::verify_structured` replaced it afterwards, and its times
//! are not in this table.
//!
//! # Components
//!
//! | component | implementation | simulator theorem |
//! |---|---|---|
//! | masked integer round | [`super::masked_round`] | `BitzMaskedRound.bitz_masked_round_abort_distance` |
//! | characteristic-2 sumcheck mask | `dsig_binfield::zk_sumcheck` | `ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection`; closed forms `maskPoly_cube_sum`, `maskPoly_round` |
//! | GKR layer masks | [`crate::bitz_gkr::prove_zk`] | `BitzZkGkrCompose.gkr_zk_composition`, from `BitzZkGkr.layer_mask_bijection` and the sumcheck bijection; the union bound over the layers' excluded coins is prose |
//! | leaf reduction with blinding cells | [`super::zk_leaf`] | `BitzZkLeaf.weighted_coordinate_keeps_zero_slice`, `BitzZkLeaf.leaf_zk_simulator` |
//! | hiding opening of a `GF(2^320)`-valued oracle | `dsig_binfield::zk_pcs` | `ZkBaseFold.basefold_simulator_bijection`, given \[Dia25, Lemma 4.4\] |
//! | lane blinding of a bit table | `dsig_binfield::zk_bitpcs` | `ZkBitPcs.zk_bitpcs_simulator` |
//! | the composed bridge | [`commit_and_open_zk`] / [`verify_opening_zk`] | `BitzZkBridge.bridge_zk_composition`, `BitzZkHvzk.bridge_hvzk` |
//!
//! # References
//!
//! * \[BitZ\] ePrint 2026/2141.
//! * \[XZZPS19\] Xie, Zhang, Zhang, Papamanthou, Song. Libra: Succinct zero-knowledge proofs with
//!   optimal prover computation. CRYPTO 2019.
//! * \[DP24\] Diamond, Posen. Polylogarithmic proofs for multilinears over binary towers. ePrint
//!   2024/504.
//! * \[Dia25\] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
//! * \[ZCF24\] Zeilberger, Chen, Fisch. BaseFold. CRYPTO 2024.
//! * \[Binius64\] Irreducible. Binius64 blueprint, §6.3 and §7.2.

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::zk_bitpcs::{LANE_VARS, blinding_spans, check_lanes, lanes, ring_query_weight};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery, sumcheck_queries};
use dsig_binfield::zk_pcs::{self, Query, Weight, ZkCommitment, ZkPcsParams, ZkPcsProof};
use dsig_binfield::zk_sumcheck::Char2Mask;
use dsig_binfield::pcs::BinPcsError;
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinDigest, BinExt, BinTranscript, GF2_64};
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use dsig_field::Ext5;

use super::sparse_gkr;
use super::zk_leaf::{self, LeafClaims, LeafShape, LeafWitness, ZkLeafError, ZkLeafProof};
use super::{
    BitzParams, COORDS, K_VARS, Public, T_VARS, U256, absorb_integers, bind, correction_outputs, g_pow_u64,
    hat_outputs, integer_round_value, mask_words, masked_round_with, sigma_powers,
};
#[cfg(test)]
use super::{correction_leaves, hat_leaves};
use crate::bitz_gkr::{self, ZkGkrLayout, ZkGkrMasks, ZkGrandProductProof, lde_query, zk_gkr_layout, zk_gkr_queries};

const ZK_PROTOCOL: &[u8] = b"dsig-rs/bitz-zk-opening/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkBitzError {
    CommitmentMismatch,
    Params,
    Shape,
    Range,
    IntegerRound,
    HatProducts,
    CorrectionProducts,
    Leaf(ZkLeafError),
    /// A table claim point does not hide its lanes (`zk_bitpcs::blinding_spans`).
    Blinding,
    /// The lanes do not give the table claim.
    Lanes,
    Pcs(BinPcsError),
}

impl From<ZkLeafError> for ZkBitzError {
    fn from(e: ZkLeafError) -> Self {
        ZkBitzError::Leaf(e)
    }
}

impl From<BinPcsError> for ZkBitzError {
    fn from(e: BinPcsError) -> Self {
        ZkBitzError::Pcs(e)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBitzProof {
    pub hat: Vec<U256>,
    pub correction: [U256; COORDS],
    pub commitment: ZkCommitment,
    pub hat_gkr: ZkGrandProductProof,
    pub correction_gkr: ZkGrandProductProof,
    pub leaf: ZkLeafProof,
    pub data_lanes: [BinExt; 64],
    pub mask_lanes: [BinExt; 64],
    pub opening: ZkPcsProof,
}

impl ZkBitzProof {
    pub fn byte_len(&self) -> usize {
        32 * (self.hat.len() + self.correction.len())
            + BIN_DIGEST_BYTES
            + self.hat_gkr.byte_len()
            + self.correction_gkr.byte_len()
            + self.leaf.byte_len()
            + 2 * 64 * BIN_EXT_BYTES
            + self.opening.byte_len()
    }
}

/// Where everything lives in the shared oracle; both parties derive it from the parameters.
#[derive(Clone, Debug)]
pub struct ZkLayout {
    pub shape: LeafShape,
    pub hat_vars: (usize, usize),
    pub corr_vars: (usize, usize),
    /// Symbols of the data and mask regions (one per packed word); the data region starts at 0.
    pub data_len: usize,
    pub mask_len: usize,
    /// First symbol of the mask bank.
    pub bank_at: usize,
    pub hat: ZkGkrLayout,
    pub corr: ZkGkrLayout,
    pub leaf: MaskLayout,
    pub bank_len: usize,
    pub pcs: ZkPcsParams,
}

impl ZkLayout {
    pub fn new(params: &BitzParams) -> Result<Self, ZkBitzError> {
        let shape = LeafShape::new(params)?;
        let hat_vars = (K_VARS + params.l2_vars, params.l1_vars + 1);
        let corr_vars = (K_VARS, params.mask_vars());
        let (data_len, mask_len) = (1usize << (shape.data_vars() - 6), 1usize << (shape.mask_vars() - 6));
        let (hat, next) = zk_gkr_layout(0, hat_vars.0, hat_vars.1);
        let (corr, next) = zk_gkr_layout(next, corr_vars.0, corr_vars.1);
        let (leaf, bank_len) = MaskLayout::at(next, &shape.degrees());
        let bank_at = data_len + mask_len;
        let mut vars = (bank_at + bank_len).next_power_of_two().trailing_zeros() as usize;
        let pcs = loop {
            match ZkPcsParams::qrom_128(vars) {
                Ok(p) => break p,
                Err(_) if vars < 40 => vars += 1,
                Err(_) => return Err(ZkBitzError::Params),
            }
        };
        Ok(Self { shape, hat_vars, corr_vars, data_len, mask_len, bank_at, hat, corr, leaf, bank_len, pcs })
    }

    fn descriptor(&self) -> Vec<u8> {
        let mut out = b"bitz-zk/layout".to_vec();
        for x in [self.data_len, self.mask_len, self.bank_at, self.bank_len] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.pcs.descriptor());
        out
    }

    fn size(&self) -> usize {
        1 << self.pcs.vars
    }
}

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn lift(words: &[u64]) -> impl Iterator<Item = BinExt> + '_ {
    words.iter().map(|&w| BinExt::from_gf64(GF2_64(w)))
}

/// Every revealed mask value as a sparse query on the bank.
fn bank_queries(
    layout: &ZkLayout,
    hat_q: &bitz_gkr::ZkGkrQueries,
    corr_q: &bitz_gkr::ZkGkrQueries,
    leaf: &LeafClaims,
) -> Vec<SparseQuery> {
    let (r0, r1) = leaf.r01;
    let mut out = zk_gkr_queries(&layout.hat, hat_q);
    out.extend(zk_gkr_queries(&layout.corr, corr_q));
    out.push(lde_query(&layout.hat, layout.hat_vars.1 - 1, r0, r1, leaf.r_a));
    out.push(lde_query(&layout.corr, layout.corr_vars.1 - 1, r0, r1, leaf.r_c));
    out.extend(sumcheck_queries(&layout.leaf, &leaf.mask_queries));
    out
}

/// The three linear queries of the one opening: the bank queries combined under `gamma`, then
/// the two ring-switch queries at their regions.
fn opening_queries(
    layout: &ZkLayout,
    bank: &[SparseQuery],
    leaf: &LeafClaims,
    data_lanes: &[BinExt; 64],
    mask_lanes: &[BinExt; 64],
    t: &mut BinTranscript,
) -> Result<Vec<Query<'static>>, ZkBitzError> {
    let (z_d, v_d) = &leaf.data;
    let (z_m, v_m) = &leaf.mask;
    if !blinding_spans(z_d) || !blinding_spans(z_m) {
        return Err(ZkBitzError::Blinding);
    }
    if !check_lanes(&z_d[..LANE_VARS], data_lanes, *v_d) || !check_lanes(&z_m[..LANE_VARS], mask_lanes, *v_m) {
        return Err(ZkBitzError::Lanes);
    }
    let mut out = Vec::with_capacity(3);
    let values: Vec<BinExt> = bank.iter().map(|q| q.value).collect();
    t.absorb_ext(b"bitz-zk/bank-values", &values);
    let gamma = t.challenge_ext();
    let (mut terms, mut value, mut pow) = (Vec::new(), BinExt::ZERO, BinExt::ONE);
    for q in bank {
        for &(slot, c) in &q.terms {
            if slot >= layout.bank_len {
                return Err(ZkBitzError::Shape);
            }
            terms.push((layout.bank_at + slot, pow * c));
        }
        value += pow * q.value;
        pow *= gamma;
    }
    out.push((Weight::sparse(terms), value));
    for ((z, lanes_), (at, len)) in [(z_d, data_lanes), (z_m, mask_lanes)].into_iter().zip([(0, layout.data_len), (layout.data_len, layout.mask_len)]) {
        if z.len() < LANE_VARS || 1usize << (z.len() - LANE_VARS) != len {
            return Err(ZkBitzError::Shape);
        }
        out.push(ring_query_weight(z, lanes_, at, t));
    }
    Ok(out)
}

/// Commit `words` (`2^log_n` packed bits) and prove `bits~(r_p) = v_p` over `Ext5` with the
/// zero-knowledge construction of the module doc (its whole-view simulator: Lean `bridge_hvzk`, in the sense
/// stated there). `rng` must be a cryptographic generator seeded with fresh secret entropy: it draws
/// every mask, blinding bit and pad. Returns `(v_p, proof)`.
pub fn commit_and_open_zk(
    params: &BitzParams,
    words: &[u64],
    r_p: &[Ext5],
    rng: &mut XofRng,
) -> Result<(Ext5, ZkBitzProof), ZkBitzError> {
    let layout = ZkLayout::new(params)?;
    let rand = Randomness::draw(params, &layout, rng);
    prove_inner(params, words, &Cheat::default(), &rand, r_p).map(|(v_p, proof, _)| (v_p, proof))
}

/// Every random choice of the prover, drawn before it starts. The simulator test maps one of
/// these to another (`tests::the_view_is_simulated_under_the_mask_maps`).
#[derive(Clone)]
struct Randomness {
    /// The integer round's masks and `eps`.
    masks: Vec<U256>,
    eps: [U256; COORDS],
    /// The blinding halves of the data and mask tables (`zk_leaf::blinded_table_with`).
    data_blind: Vec<u64>,
    mask_blind: Vec<u64>,
    hat_masks: ZkGkrMasks,
    corr_masks: ZkGkrMasks,
    leaf_mask: Char2Mask,
    /// Seed of the generator that draws the opening's pads and mask (`zk_pcs::commit`).
    pcs_seed: [u8; 32],
}

impl Randomness {
    /// `rng` must be a cryptographic generator seeded with fresh secret entropy.
    fn draw(params: &BitzParams, layout: &ZkLayout, rng: &mut XofRng) -> Self {
        let shape = layout.shape;
        let masks = (0..COORDS * params.l2()).map(|_| U256::random(rng, params.kb)).collect();
        let eps = core::array::from_fn(|_| U256::random(rng, params.ke));
        let data_blind = (0..layout.data_len / 2).map(|_| rng.next_u64()).collect();
        let mask_blind = (0..layout.mask_len / 2).map(|_| rng.next_u64()).collect();
        let hat_masks = ZkGkrMasks::random(layout.hat_vars.0, layout.hat_vars.1, || ext(rng));
        let corr_masks = ZkGkrMasks::random(layout.corr_vars.0, layout.corr_vars.1, || ext(rng));
        let leaf_mask = Char2Mask::random(&shape.degrees(), || ext(rng));
        let mut pcs_seed = [0u8; 32];
        pcs_seed.chunks_exact_mut(8).for_each(|c| c.copy_from_slice(&rng.next_u64().to_le_bytes()));
        Self { masks, eps, data_blind, mask_blind, hat_masks, corr_masks, leaf_mask, pcs_seed }
    }
}

/// Deviations from the honest prover: soundness falsifiers, and the fixed coins of the simulator test.
#[derive(Default)]
struct Cheat<'a> {
    /// Commit this data table instead of the bits the integer round and the GKRs use.
    committed: Option<&'a [u64]>,
    /// Run the GKRs with these masks instead of the committed ones.
    other_masks: Option<(ZkGkrMasks, ZkGkrMasks)>,
    /// Add `x` to symbol `i` of the committed oracle (a table symbol outside `GF(2^64)`).
    offset: Option<(usize, BinExt)>,
    /// Change the leaf proof after it is made (given its honest claims), then continue on the
    /// transcript of the changed proof: the leaf claims are re-derived by the verifier's
    /// `verify_leaf`, and the opening is computed honestly for them.
    adapt_leaf: Option<&'a dyn Fn(&mut ZkLeafProof, &LeafClaims)>,
    /// Absorb this root instead of the commitment's. With an ideal commitment the root is a coin
    /// like any other; the simulator test runs a second witness on the first run's coins.
    root: Option<BinDigest>,
    /// Return the committed message and the opening's three queries.
    keep_message: bool,
}

/// The committed message and the opening's queries, when `Cheat::keep_message` is set.
type Opened = Option<(Vec<BinExt>, Vec<Query<'static>>)>;

/// The prover on the random choices `rand`, with the deviations of `cheat`.
fn prove_inner(
    params: &BitzParams,
    words: &[u64],
    cheat: &Cheat,
    rand: &Randomness,
    r_p: &[Ext5],
) -> Result<(Ext5, ZkBitzProof, Opened), ZkBitzError> {
    let committed = cheat.committed.unwrap_or(words);
    if r_p.len() != params.log_n || words.len() != (1 << params.log_n) / 64 || committed.len() != words.len() {
        return Err(ZkBitzError::Shape);
    }
    let layout = ZkLayout::new(params)?;
    let shape = layout.shape;
    let public = Public::new(params, r_p);

    // 1. The masked integer round.
    let round = masked_round_with(params, &public, words, rand.masks.clone(), rand.eps);
    let v_p = integer_round_value(&public, &round.hat, &round.correction);
    let mwords = mask_words(params, &round.masks, &round.eps);

    // 2. Tables, masks and the one commitment.
    let data = zk_leaf::blinded_table_with(committed, params.log_n, shape.data_pad, &rand.data_blind);
    let mask = zk_leaf::blinded_table_with(&mwords, params.mask_vars(), shape.mask_pad, &rand.mask_blind);
    let (hat_masks, corr_masks, leaf_mask) = (&rand.hat_masks, &rand.corr_masks, &rand.leaf_mask);
    let mut bank = MaskBank::new();
    let (hl, cl, ll) = (hat_masks.push_into(&mut bank), corr_masks.push_into(&mut bank), bank.push_mask(leaf_mask));
    debug_assert_eq!((&hl, &cl, &ll, bank.values.len()), (&layout.hat, &layout.corr, &layout.leaf, layout.bank_len));
    let mut message: Vec<BinExt> = lift(&data).chain(lift(&mask)).collect();
    message.extend_from_slice(&bank.values);
    message.resize(layout.size(), BinExt::ZERO);
    if let Some((i, x)) = cheat.offset {
        message[i] += x;
    }
    let mut pcs_rng = XofRng::from_seed(rand.pcs_seed);
    let (commitment, state) = zk_pcs::commit(&layout.pcs, &message, || ext(&mut pcs_rng));
    let kept = cheat.keep_message.then_some(message);
    let (hat_masks, corr_masks) = match &cheat.other_masks {
        Some((h, c)) => (h, c),
        None => (hat_masks, corr_masks),
    };

    let mut t = BinTranscript::new(ZK_PROTOCOL);
    t.absorb_header(b"bitz-zk/layout", &layout.descriptor());
    bind(params, r_p, v_p, &mut t);
    t.absorb_digest(b"bitz-zk/root", cheat.root.as_ref().unwrap_or(&commitment.root));
    absorb_integers(&mut t, &round.hat, &round.correction);

    // 3. The two zero-knowledge GKRs (sparse streaming: never materializes dense leaf tables).
    let (hb, hp) = layout.hat_vars;
    let mut tq = t.clone();
    let hat_out = hat_outputs(params, &round.hat);
    let (_, hat_gkr, hat_claim) = sparse_gkr::prove_hat_gkr_zk(params, &public, words, &mwords, hat_out.clone(), hat_masks, &mut t);
    let (_, hat_q) = bitz_gkr::verify_zk(&hat_out, hb, hp, b"bitz/hat-gkr", &hat_gkr, &mut tq).ok_or(ZkBitzError::HatProducts)?;
    let (cb, cp) = layout.corr_vars;
    let g_m = sparse_gkr::corr_base_roots(&public);
    let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
    let corr_out = correction_outputs(&round.correction);
    let mut tq = t.clone();
    let (_, correction_gkr, corr_claim) =
        sparse_gkr::prove_corr_gkr_zk(params, &g_m, &sigma_gp, &mwords, corr_out.clone(), corr_masks, &mut t);
    let (_, corr_q) =
        bitz_gkr::verify_zk(&corr_out, cb, cp, b"bitz/correction-gkr", &correction_gkr, &mut tq).ok_or(ZkBitzError::CorrectionProducts)?;

    // 4. The leaf reduction.
    let witness = LeafWitness {
        data: &data,
        mask: &mask,
        r_a: *hat_masks.lde.last().expect("layers"),
        r_c: *corr_masks.lde.last().expect("layers"),
        sumcheck_mask: leaf_mask,
    };
    let t_leaf = t.clone();
    let (mut leaf, mut claims) =
        zk_leaf::prove_leaf_with_roots(params, &public, &g_m, &sigma_gp, &hat_claim, &corr_claim, &witness, &mut t)?;
    if let Some(adapt) = cheat.adapt_leaf {
        adapt(&mut leaf, &claims);
        t = t_leaf;
        claims = zk_leaf::verify_leaf(params, &public, &hat_claim, &corr_claim, &leaf, &mut t)?;
    }

    // 5-6. Ring switching and the one opening.
    let data_lanes = lanes(&data, &claims.data.0[LANE_VARS..]);
    let mask_lanes = lanes(&mask, &claims.mask.0[LANE_VARS..]);
    debug_assert_eq!(mle_eval_bits(&data, &claims.data.0), claims.data.1);
    let sparse = bank_queries(&layout, &hat_q, &corr_q, &claims);
    debug_assert!(cheat.other_masks.is_some() || cheat.adapt_leaf.is_some() || sparse.iter().all(|q| bank.evaluate(q) == q.value));
    let queries = opening_queries(&layout, &sparse, &claims, &data_lanes, &mask_lanes, &mut t)?;
    let opening = zk_pcs::open_structured(state, &queries, &mut t)?;
    let opened = kept.map(|m| (m, queries));
    let proof = ZkBitzProof {
        hat: round.hat,
        correction: round.correction,
        commitment,
        hat_gkr,
        correction_gkr,
        leaf,
        data_lanes,
        mask_lanes,
        opening,
    };
    Ok((v_p, proof, opened))
}

/// Verify [`commit_and_open_zk`].
pub fn verify_opening_zk(params: &BitzParams, r_p: &[Ext5], v_p: Ext5, expected_commitment: &ZkCommitment, proof: &ZkBitzProof) -> Result<(), ZkBitzError> {
    if &proof.commitment != expected_commitment {
        return Err(ZkBitzError::CommitmentMismatch);
    }
    let (l2, kb) = (params.l2(), params.kb);
    if r_p.len() != params.log_n || proof.hat.len() != COORDS * l2 {
        return Err(ZkBitzError::Shape);
    }
    if proof.hat.iter().any(|h| h.bits() > kb + 1) || proof.correction.iter().any(|r| r.bits() > params.r_bits) {
        return Err(ZkBitzError::Range);
    }
    let public = Public::new(params, r_p);
    if integer_round_value(&public, &proof.hat, &proof.correction) != v_p {
        return Err(ZkBitzError::IntegerRound);
    }
    let layout = ZkLayout::new(params)?;
    let mut t = BinTranscript::new(ZK_PROTOCOL);
    t.absorb_header(b"bitz-zk/layout", &layout.descriptor());
    bind(params, r_p, v_p, &mut t);
    t.absorb_digest(b"bitz-zk/root", &expected_commitment.root);
    absorb_integers(&mut t, &proof.hat, &proof.correction);

    let (hb, hp) = layout.hat_vars;
    let (hat_claim, hat_q) = bitz_gkr::verify_zk(&hat_outputs(params, &proof.hat), hb, hp, b"bitz/hat-gkr", &proof.hat_gkr, &mut t)
        .ok_or(ZkBitzError::HatProducts)?;
    let (cb, cp) = layout.corr_vars;
    let (corr_claim, corr_q) =
        bitz_gkr::verify_zk(&correction_outputs(&proof.correction), cb, cp, b"bitz/correction-gkr", &proof.correction_gkr, &mut t)
            .ok_or(ZkBitzError::CorrectionProducts)?;
    let claims = zk_leaf::verify_leaf(params, &public, &hat_claim, &corr_claim, &proof.leaf, &mut t)?;
    let sparse = bank_queries(&layout, &hat_q, &corr_q, &claims);
    let queries = opening_queries(&layout, &sparse, &claims, &proof.data_lanes, &proof.mask_lanes, &mut t)?;
    zk_pcs::verify_structured(&layout.pcs, expected_commitment, &queries, &proof.opening, &mut t)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn statement(log_n: usize, seed: u8) -> (BitzParams, Vec<u64>, Vec<Ext5>) {
        let params = BitzParams::new(log_n).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let words = (0..(1usize << log_n) / 64).map(|_| rng.next_u64()).collect();
        let r_p = (0..log_n).map(|_| rng.ext5()).collect();
        (params, words, r_p)
    }

    /// The honest prover's random choices from a fixed seed, and the prover on them.
    fn prove_with(params: &BitzParams, words: &[u64], cheat: &Cheat, seed: u8, r_p: &[Ext5]) -> Result<(Ext5, ZkBitzProof), ZkBitzError> {
        let rand = Randomness::draw(params, &ZkLayout::new(params).unwrap(), &mut XofRng::from_seed([seed; 32]));
        prove_inner(params, words, cheat, &rand, r_p).map(|(v_p, proof, _)| (v_p, proof))
    }

    #[test]
    fn zk_opening_roundtrip() {
        let (params, words, r_p) = statement(13, 1);
        let (v_p, proof) = commit_and_open_zk(&params, &words, &r_p, &mut XofRng::from_seed([2; 32])).unwrap();
        assert_eq!(v_p, super::super::ext5_eval(&params, &words, &r_p));
        verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof).unwrap();
        let layout = ZkLayout::new(&params).unwrap();
        assert!(layout.shape.data_vars() >= zk_leaf::MIN_TABLE_VARS && layout.shape.mask_vars() >= zk_leaf::MIN_TABLE_VARS);
    }

    #[test]
    fn regression_tampered_zk_openings_are_rejected() {
        let (params, words, r_p) = statement(13, 3);
        let (v_p, proof) = commit_and_open_zk(&params, &words, &r_p, &mut XofRng::from_seed([4; 32])).unwrap();
        let check = |f: &dyn Fn(&mut ZkBitzProof)| {
            let mut p = proof.clone();
            f(&mut p);
            verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &p)
        };
        let mut wrong_v = v_p;
        wrong_v.0[0] += dsig_field::Fp::ONE;
        assert_eq!(verify_opening_zk(&params, &r_p, wrong_v, &proof.commitment, &proof), Err(ZkBitzError::IntegerRound));
        assert_eq!(check(&|p| p.data_lanes[7] += BinExt::ONE), Err(ZkBitzError::Lanes));
        assert_eq!(check(&|p| p.mask_lanes[0] += BinExt::ONE), Err(ZkBitzError::Lanes));
        assert_eq!(check(&|p| p.leaf.values[0] += BinExt::ONE), Err(ZkBitzError::Leaf(ZkLeafError::Final)));
        assert_eq!(check(&|p| p.hat_gkr.layers[2].children[0] += BinExt::ONE), Err(ZkBitzError::HatProducts));
        assert_eq!(
            check(&|p| p.correction_gkr.layers[1].prev_lde = p.correction_gkr.layers[1].prev_lde.map(|c| c + BinExt::ONE)),
            Err(ZkBitzError::CorrectionProducts)
        );
        assert!(matches!(check(&|p| p.opening.mask_claim += BinExt::ONE), Err(ZkBitzError::Pcs(_))));
        assert_eq!(check(&|p| p.commitment.root[0] ^= 1), Err(ZkBitzError::CommitmentMismatch));
        let last = proof.hat_gkr.layers.len() - 1;
        assert_eq!(check(&|p| p.hat_gkr.layers[last].children[1] += BinExt::ONE), Err(ZkBitzError::HatProducts));
        // A lone changed leaf-mask value moves the reduced claim f(r) and fails the leaf; an
        // adaptive change that keeps f(r) is caught by the opening (zk_sumcheck's
        // regression_adaptive_cheater_is_caught_only_by_the_mask_opening).
        assert_eq!(check(&|p| p.leaf.sumcheck.mask_evals[3] += BinExt::ONE), Err(ZkBitzError::Leaf(ZkLeafError::Final)));
    }

    /// A prover that commits a data table differing in one bit from the bits its integer round
    /// and GKRs used: the leaf reduction ties the committed table to the GKR leaf claim, so the
    /// verifier rejects at the leaf.
    #[test]
    fn regression_committed_table_must_be_the_proved_bits() {
        let (params, words, r_p) = statement(13, 5);
        let mut other = words.clone();
        other[3] ^= 1 << 9;
        let (v_p, proof) = prove_with(&params, &words, &Cheat { committed: Some(&other), ..Cheat::default() }, 6, &r_p).unwrap();
        assert_eq!(verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof), Err(ZkBitzError::Leaf(ZkLeafError::Final)));
        let (v_p, proof) = prove_with(&params, &words, &Cheat::default(), 6, &r_p).unwrap();
        verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof).unwrap();
    }

    fn other_gkr_masks(params: &BitzParams) -> (ZkGkrMasks, ZkGkrMasks) {
        let layout = ZkLayout::new(params).unwrap();
        let mut rng = XofRng::from_seed([99; 32]);
        let (h, c) = (layout.hat_vars, layout.corr_vars);
        (ZkGkrMasks::random(h.0, h.1, || ext(&mut rng)), ZkGkrMasks::random(c.0, c.1, || ext(&mut rng)))
    }

    /// GKRs run with masks other than the committed ones pass every in-protocol check (the
    /// masked sumchecks, the layer equations, the leaf); only the one opening rejects them.
    #[test]
    fn regression_uncommitted_gkr_masks_are_caught_by_the_opening() {
        let (params, words, r_p) = statement(13, 7);
        let (v_p, proof) = prove_with(&params, &words, &Cheat { other_masks: Some(other_gkr_masks(&params)), ..Cheat::default() }, 8, &r_p).unwrap();
        assert!(matches!(verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof), Err(ZkBitzError::Pcs(_))));
    }

    /// The leaf's final equation is one equation in its four values. Moving `R_a(r_0, r_1)` by
    /// `delta w_c` and `R_c(r_0, r_1)` by `delta w_a` keeps it (characteristic 2), and the lanes do
    /// not read them. The prover makes that change after the leaf, continues on the transcript of
    /// the changed proof and opens honestly: the leaf passes, and only the last-layer `R` queries
    /// of the one opening reject. The same run with the change undone verifies (the control).
    #[test]
    fn regression_compensated_last_layer_values_are_caught_by_the_opening() {
        let (params, words, r_p) = statement(13, 9);
        let run = |delta: BinExt| {
            let adapt = move |leaf: &mut ZkLeafProof, claims: &LeafClaims| {
                let (wa, wc) = claims.r_weights;
                leaf.values[2] += delta * wc;
                leaf.values[3] += delta * wa;
            };
            let cheat = Cheat { adapt_leaf: Some(&adapt), ..Cheat::default() };
            let (v_p, proof) = prove_with(&params, &words, &cheat, 10, &r_p).unwrap();
            verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof)
        };
        assert_eq!(run(BinExt::ZERO), Ok(()));
        assert!(matches!(run(BinExt::ONE + BinExt::ONE.mul_gf64(GF2_64(5))), Err(ZkBitzError::Pcs(_))));
    }

    /// The leaf sumcheck's mask values enter its reduced claim only through
    /// `sum_k e_k prod_(j != k) r_j`. Moving `e_0` by `d prod_(j != 1) r_j` and `e_1` by
    /// `d prod_(j != 0) r_j` keeps that sum (characteristic 2), so the leaf passes with mask values
    /// the committed mask does not have. The prover continues on the changed transcript and opens
    /// honestly; only the leaf mask's queries in the one opening reject. Control: `d = 0` verifies.
    #[test]
    fn regression_adaptive_leaf_mask_values_are_caught_by_the_opening() {
        let (params, words, r_p) = statement(13, 17);
        let run = |d: BinExt| {
            let adapt = move |leaf: &mut ZkLeafProof, claims: &LeafClaims| {
                let r = &claims.mask_queries.point;
                let all_but = |i: usize| r.iter().enumerate().filter(|&(j, _)| j != i).fold(BinExt::ONE, |a, (_, &x)| a * x);
                leaf.sumcheck.mask_evals[0] += d * all_but(1);
                leaf.sumcheck.mask_evals[1] += d * all_but(0);
            };
            let cheat = Cheat { adapt_leaf: Some(&adapt), ..Cheat::default() };
            let (v_p, proof) = prove_with(&params, &words, &cheat, 18, &r_p).unwrap();
            verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof)
        };
        assert_eq!(run(BinExt::ZERO), Ok(()));
        assert!(matches!(run(BinExt::ONE + BinExt::ONE.mul_gf64(GF2_64(3))), Err(ZkBitzError::Pcs(_))));
    }

    /// A table symbol outside `GF(2^64)`. The prover commits the lifted word plus `Y` (limb 1) in
    /// one data-table symbol, and separately in one mask-table symbol, and runs the honest
    /// protocol on the limb-0 bits. The ring switch certifies the limb-0 table
    /// (`Dsig.Crypto.RingSwitchSubfield.ring_switch_sound`); the extra limb puts a
    /// coefficient outside `GF(2^64)` into the region's query, and the one opening rejects.
    #[test]
    fn regression_table_symbols_outside_the_subfield_are_rejected() {
        let (params, words, r_p) = statement(13, 11);
        let layout = ZkLayout::new(&params).unwrap();
        let y = BinExt([GF2_64(0), GF2_64(1), GF2_64(0), GF2_64(0), GF2_64(0)]);
        for i in [5, layout.data_len + 3] {
            let (v_p, proof) =
                prove_with(&params, &words, &Cheat { offset: Some((i, y)), ..Cheat::default() }, 12, &r_p).unwrap();
            assert!(matches!(verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof), Err(ZkBitzError::Pcs(_))), "symbol {i}");
        }
    }

    /// Reduced `GF(2)` basis of the `e_y` (as 320-bit vectors), each with its combination of the
    /// `e_y` and its pivot; elimination in insertion order keeps earlier pivots clear. Returns the
    /// basis and the first `y` whose `e_y` depends on the earlier ones, with that dependency.
    #[allow(clippy::type_complexity)]
    fn gf2_basis(e: &[BinExt]) -> (Vec<(BinExt, Vec<bool>, usize)>, Option<Vec<bool>>) {
        let mut basis: Vec<(BinExt, Vec<bool>, usize)> = Vec::new();
        for (y, &v) in e.iter().enumerate() {
            let (mut x, mut comb) = (v, vec![false; e.len()]);
            comb[y] = true;
            gf2_reduce(&basis, &mut x, &mut comb);
            match (0..320).find(|&p| x.bit(p) == 1) {
                None => return (basis, Some(comb)),
                Some(p) => basis.push((x, comb, p)),
            }
        }
        (basis, None)
    }

    fn gf2_reduce(basis: &[(BinExt, Vec<bool>, usize)], x: &mut BinExt, comb: &mut [bool]) {
        for (b, bc, p) in basis {
            if x.bit(*p) == 1 {
                *x += *b;
                comb.iter_mut().zip(bc).for_each(|(a, &q)| *a ^= q);
            }
        }
    }

    /// A nonzero `c` in `GF(2)^len` with `sum_y c_y e_y = 0` (`len > 320`).
    fn gf2_dependency(e: &[BinExt]) -> Vec<bool> {
        gf2_basis(e).1.expect("at most 320 vectors are independent")
    }

    /// `c` in `GF(2)^len` with `sum_y c_y e_y = target`, when the `e_y` span the field.
    fn gf2_solve(e: &[BinExt], target: BinExt) -> Vec<bool> {
        let mut basis = Vec::new();
        for (y, &v) in e.iter().enumerate() {
            let (mut x, mut comb) = (v, vec![false; e.len()]);
            comb[y] = true;
            gf2_reduce(&basis, &mut x, &mut comb);
            if let Some(p) = (0..320).find(|&p| x.bit(p) == 1) {
                basis.push((x, comb, p));
            }
            if basis.len() == 320 {
                break;
            }
        }
        let (mut x, mut comb) = (target, vec![false; e.len()]);
        gf2_reduce(&basis, &mut x, &mut comb);
        assert_eq!(x, BinExt::ZERO, "the eq values span the field");
        comb
    }

    /// The ring switch certifies the limb-0 table of whatever `GF(2^320)` symbols are committed
    /// (Lean `Dsig.Crypto.RingSwitchSubfield.ring_switch_sound`), and that table is binary
    /// by construction. A prover that knows the claim point before committing adds `Y a` to every
    /// symbol `y` with `c_y = 1`, where `c` is a nonzero `GF(2)` combination of the `eq(z_hi, y)`
    /// summing to zero: the symbols leave `GF(2^64)`, every row of the query stays in it, and the
    /// opening of the limb-0 table's lanes and value is accepted. Flipping one more coordinate of
    /// `c` leaves the kernel, and the same opening is rejected.
    #[test]
    fn ring_switch_certifies_the_limb_zero_table() {
        use dsig_binfield::poly::eq_table;
        use dsig_binfield::zk_bitpcs::ring_query_at;
        let n = 18;
        let pcs = ZkPcsParams::qrom_128(n - LANE_VARS).unwrap();
        let mut rng = XofRng::from_seed([13; 32]);
        let words: Vec<u64> = (0..1usize << (n - LANE_VARS)).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..n).map(|_| ext(&mut rng)).collect();
        let c = gf2_dependency(&eq_table(&z[LANE_VARS..]));
        let high = BinExt([GF2_64(0), GF2_64(rng.next_u64() | 1), GF2_64(0), GF2_64(0), GF2_64(0)]);
        let s = lanes(&words, &z[LANE_VARS..]);
        let v = mle_eval_bits(&words, &z);
        assert!(check_lanes(&z[..LANE_VARS], &s, v));
        let mut open_and_verify = |c: &[bool]| {
            let message: Vec<BinExt> = lift(&words).zip(c).map(|(m, &b)| if b { m + high } else { m }).collect();
            assert!(message.iter().zip(c).any(|(m, &b)| b && m.0[1] != GF2_64(0)));
            let (commitment, state) = zk_pcs::commit(&pcs, &message, || ext(&mut rng));
            let mut t = BinTranscript::new(b"limb-zero");
            t.absorb_digest(b"root", &commitment.root);
            let proof = zk_pcs::open(state, &[ring_query_at(&z, &s, &mut t)], &mut t).unwrap();
            let mut t = BinTranscript::new(b"limb-zero");
            t.absorb_digest(b"root", &commitment.root);
            zk_pcs::verify(&pcs, &commitment, &[ring_query_at(&z, &s, &mut t)], &proof, &mut t)
        };
        assert_eq!(open_and_verify(&c), Ok(()));
        let mut off = c.clone();
        let y0 = off.iter().position(|&b| !b).unwrap();
        off[y0] = true;
        assert!(open_and_verify(&off).is_err());
    }

    // ---- Zero knowledge: the fixed-coin simulator. ----

    /// `delta_k(X) = D_k(X) / P_k + X D_k(r_k) / P_(k+1)`, `D_k = (W_k + W'_k) / rho`: the
    /// translation of `Dsig.Crypto.ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection` that
    /// carries the masked transcript of witness rounds `w` to that of `w2` (same claim and final
    /// value), applied to `mask`.
    fn translated(mask: &Char2Mask, w: &[Vec<BinExt>], w2: &[Vec<BinExt>], rho: BinExt, point: &[BinExt]) -> Char2Mask {
        use dsig_binfield::poly::{interpolate_at, interpolate_coeffs};
        let n = point.len();
        assert!(rho != BinExt::ZERO && point[..n - 1].iter().all(|&r| r != BinExt::ZERO), "the translation needs nonzero coins");
        let rho_inv = rho.inverse();
        let mut prefix = BinExt::ONE;
        let mut polys = Vec::with_capacity(n);
        for k in 0..n {
            let diff: Vec<BinExt> = w[k].iter().zip(&w2[k]).map(|(&a, &b)| (a + b) * rho_inv).collect();
            let mut coeffs = interpolate_coeffs(&diff);
            let pinv = prefix.inverse();
            coeffs.iter_mut().for_each(|c| *c *= pinv);
            if k + 1 < n {
                coeffs[1] += interpolate_at(&diff, point[k]) * (prefix * point[k]).inverse();
            }
            polys.push(mask.polys[k].iter().zip(&coeffs).map(|(&a, &b)| a + b).collect());
            prefix *= point[k];
        }
        Char2Mask { polys }
    }

    /// `rho` of a masked sumcheck, from its first message: node 0 of round 0 is `W_0(0) + rho g_0(0)`.
    fn rho_of(first_round_at_0: BinExt, witness_at_0: BinExt, mask: &Char2Mask) -> BinExt {
        (first_round_at_0 + witness_at_0) * mask.polys[0][0].inverse()
    }

    /// Lean `BitzZkGkrCompose.shiftR` then `shiftG` for one zero-knowledge GKR at the coins of `q`:
    /// the masks under which the GKR on the `dummy` leaves (same outputs) has the view the GKR on
    /// the `real` leaves has under `masks`. The last mask's `C` is opened at `last`, the leaf
    /// reduction's `(r_0, r_1)`.
    fn map_gkr(
        real: Vec<BinExt>,
        dummy: Vec<BinExt>,
        (bv, pv): (usize, usize),
        masks: &ZkGkrMasks,
        proof: &ZkGrandProductProof,
        q: &bitz_gkr::ZkGkrQueries,
        last: (BinExt, BinExt),
    ) -> ZkGkrMasks {
        let ystar: Vec<Vec<BinExt>> = q.sumcheck.iter().map(|m| m.point.clone()).collect();
        let w = bitz_gkr::zk_layer_witness(real, bv, pv, masks, &q.points, &ystar);
        // The true children do not depend on the masks.
        let children2: Vec<[BinExt; 2]> =
            bitz_gkr::zk_layer_witness(dummy.clone(), bv, pv, masks, &q.points, &ystar).into_iter().map(|(_, c)| c).collect();
        let mut lde = masks.lde.clone();
        for m in 0..pv {
            let y = &ystar[m];
            let kappa = y[y.len() - 1] * (y[y.len() - 1] + BinExt::ONE);
            let yw = y[0];
            let (x0, xw) = if m + 1 < pv { (ystar[m + 1][0], ystar[m + 1][1]) } else { last };
            assert!(kappa != BinExt::ZERO && xw != yw, "layerShift needs kappa and x*_w - y*_w invertible");
            let ([v0, v1], [v0b, v1b]) = (w[m].1, children2[m]);
            // BitzZkGkr.layerShift, in characteristic 2.
            let (u, v) = (kappa.inverse() * (v0 + v0b), kappa.inverse() * (v1 + v1b));
            let dc = (u + (v + u) * x0) * (xw + yw).inverse();
            for (slot, d) in lde[m].iter_mut().zip([u + dc * yw, v + u, dc]) {
                *slot += d;
            }
        }
        let shifted = ZkGkrMasks { sumcheck: masks.sumcheck.clone(), lde };
        let w2 = bitz_gkr::zk_layer_witness(dummy, bv, pv, &shifted, &q.points, &ystar);
        let sumcheck = (0..pv)
            .map(|m| {
                let rho = rho_of(proof.layers[m].sumcheck.rounds[0][0], w[m].0[0][0], &masks.sumcheck[m]);
                translated(&masks.sumcheck[m], &w[m].0, &w2[m].0, rho, &ystar[m])
            })
            .collect();
        ZkGkrMasks { sumcheck, lde: shifted.lde }
    }

    /// Lean `ZkBitPcs.flip`: per lane `u`, the blinding bits `c_u` with
    /// `beta(c_u) = z_b^-1 (1 + z_b) (D_u + D'_u)` (`D` the zero slice's lane contributions at the
    /// claim point `z`), XORed into the blinding half `blind`.
    fn flipped_blind(blind: &[u64], zero: &[u64], zero2: &[u64], z: &[BinExt]) -> Vec<u64> {
        use dsig_binfield::poly::eq_table;
        let n = z.len();
        let (zb, zp) = (z[n - 1], &z[LANE_VARS..n - 1]);
        assert!(zb != BinExt::ZERO, "the flip needs z_b invertible");
        let (d, d2) = (lanes(zero, zp), lanes(zero2, zp));
        let e = eq_table(zp);
        let scale = zb.inverse() * (BinExt::ONE + zb);
        let mut out = blind.to_vec();
        for u in 0..64 {
            for (word, c) in out.iter_mut().zip(gf2_solve(&e, scale * (d[u] + d2[u]))) {
                *word ^= u64::from(c) << u;
            }
        }
        out
    }

    /// The coins of a run, read by replaying its verifier.
    struct RunCoins {
        hat_q: bitz_gkr::ZkGkrQueries,
        corr_q: bitz_gkr::ZkGkrQueries,
        hat_claim: bitz_gkr::ZkLeafClaim,
        corr_claim: bitz_gkr::ZkLeafClaim,
        alpha: BinExt,
        claims: LeafClaims,
    }

    fn replay(params: &BitzParams, r_p: &[Ext5], v_p: Ext5, proof: &ZkBitzProof) -> RunCoins {
        let layout = ZkLayout::new(params).unwrap();
        let public = Public::new(params, r_p);
        let mut t = BinTranscript::new(ZK_PROTOCOL);
        t.absorb_header(b"bitz-zk/layout", &layout.descriptor());
        bind(params, r_p, v_p, &mut t);
        t.absorb_digest(b"bitz-zk/root", &proof.commitment.root);
        absorb_integers(&mut t, &proof.hat, &proof.correction);
        let (hb, hp) = layout.hat_vars;
        let (hat_claim, hat_q) = bitz_gkr::verify_zk(&hat_outputs(params, &proof.hat), hb, hp, b"bitz/hat-gkr", &proof.hat_gkr, &mut t).unwrap();
        let (cb, cp) = layout.corr_vars;
        let (corr_claim, corr_q) =
            bitz_gkr::verify_zk(&correction_outputs(&proof.correction), cb, cp, b"bitz/correction-gkr", &proof.correction_gkr, &mut t).unwrap();
        let alpha = zk_leaf::leaf_alpha(params, &hat_claim, &corr_claim, &t);
        let claims = zk_leaf::verify_leaf(params, &public, &hat_claim, &corr_claim, &proof.leaf, &mut t).unwrap();
        RunCoins { hat_q, corr_q, hat_claim, corr_claim, alpha, claims }
    }

    /// `x + d` for a signed `d`.
    fn add_signed(x: U256, d: i128) -> U256 {
        if d >= 0 {
            return x.checked_add(U256::from_u128(d as u128)).unwrap();
        }
        let s = d.unsigned_abs();
        let (mut out, mut borrow) = (x.0, false);
        for (limb, sub) in out.iter_mut().zip([s as u64, (s >> 64) as u64, 0, 0]) {
            let (v, b1) = limb.overflowing_sub(sub);
            let (v, b2) = v.overflowing_sub(u64::from(borrow));
            *limb = v;
            borrow = b1 || b2;
        }
        assert!(!borrow, "x + d >= 0");
        U256(out)
    }

    /// **The fixed-coin simulator.** Two witnesses `w` and `w2` with the same statement
    /// `(r_p, v_p)` (the first `j` coordinate of `r_p` is 1/2, and `w2` swaps bits `(i, 2a)` and
    /// `(i, 2a + 1)` for some `a`). The real run of `w` fixes the coins (its root included: with an ideal commitment the root is one
    /// more coin). The run of `w2` on those coins, under the random choices that the Lean
    /// bijections assign to the real ones, has the same view except for the root and the
    /// opening's internals:
    /// * integer masks `b' = b + mu - mu'` and `e' = e + (sum M (mu' - mu)) / p`: the same `hat`
    ///   and `R` (the integer round is then not simulated here; its simulator is statistical,
    ///   `bitz_masked_round_abort_distance`);
    /// * GKR masks by `shiftR` / `shiftG` (`BitzZkGkrCompose.gkr_zk_composition`), both GKRs,
    ///   with the last `C` at the leaf's `(r_0, r_1)`: the same GKR transcripts and leaf claims;
    /// * blinding halves XOR the flips (`ZkBitPcs.lanes_blinding_bijection`), and the leaf
    ///   sumcheck's mask by its translation (`BitzZkLeaf.leaf_zk_simulator`): the same lanes, leaf
    ///   transcript and four values;
    /// * then the three opening queries have the same weights and values on two different
    ///   messages; the opening's own simulator is `ZkBaseFold.basefold_simulator_bijection` (given
    ///   \[Dia25, Lemma 4.4\]), not run here.
    ///
    /// Control: the same run with the leaf mask not translated gives a different leaf transcript.
    #[test]
    fn the_view_is_simulated_under_the_mask_maps() {
        use super::super::column_sums;
        let log_n = 13;
        let params = BitzParams::new(log_n).unwrap();
        let mut rng = XofRng::from_seed([31; 32]);
        let words: Vec<u64> = (0..(1usize << log_n) / 64).map(|_| rng.next_u64()).collect();
        let mut r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        // The first `j` coordinate is 1/2, so swapping bit `(i, 2a)` with bit `(i, 2a + 1)` keeps
        // `bits~(r_p)` and changes the column sums the integer round masks.
        r_p[params.l1_vars] = Ext5::from(dsig_field::Fp::new(2)).inverse();
        let wpb = params.l1() / 64;
        let mut w2 = words.clone();
        for a in (0..params.l2() / 2).step_by(3) {
            for w in 0..wpb {
                let (x, y) = (2 * a * wpb + w, (2 * a + 1) * wpb + w);
                let d = (w2[x] ^ w2[y]) & 0x0F0F_0F0F_0F0F_0F0F;
                w2[x] ^= d;
                w2[y] ^= d;
            }
        }
        assert!(w2 != words);
        assert_eq!(super::super::ext5_eval(&params, &words, &r_p), super::super::ext5_eval(&params, &w2, &r_p), "the same statement");

        let layout = ZkLayout::new(&params).unwrap();
        let shape = layout.shape;
        let public = Public::new(&params, &r_p);
        let rand = Randomness::draw(&params, &layout, &mut rng);
        let keep = Cheat { keep_message: true, ..Cheat::default() };
        let (v_p, real, opened) = prove_inner(&params, &words, &keep, &rand, &r_p).unwrap();
        verify_opening_zk(&params, &r_p, v_p, &real.commitment, &real).unwrap();
        let coins = replay(&params, &r_p, v_p, &real);
        let (r0, r1) = coins.claims.r01;

        // The integer round: the same `hat` and `R`.
        let (mu, mu2) = (column_sums(&params, &public, &words), column_sums(&params, &public, &w2));
        assert_ne!(mu, mu2, "the witnesses differ in what the round masks");
        let masks2: Vec<U256> = rand.masks.iter().zip(mu.iter().zip(&mu2)).map(|(&b, (&m, &m2))| add_signed(b, m as i128 - m2 as i128)).collect();
        let l2 = params.l2();
        let eps2: [U256; COORDS] = core::array::from_fn(|c| {
            let s: i128 = (0..l2 * COORDS)
                .map(|jk| (public.m_int[c * l2 * COORDS + jk] as i128).checked_mul(mu2[jk] as i128 - mu[jk] as i128).expect("M (mu' - mu) fits i128"))
                .try_fold(0i128, |a, x| a.checked_add(x))
                .expect("sum M (mu' - mu) fits i128");
            assert_eq!(s.rem_euclid(P as i128), 0, "sum M (mu' - mu) is a multiple of p");
            add_signed(rand.eps[c], s / P as i128)
        });
        let round = masked_round_with(&params, &public, &words, rand.masks.clone(), rand.eps);
        let round2 = masked_round_with(&params, &public, &w2, masks2.clone(), eps2);
        assert_eq!((&round.hat, &round.correction), (&round2.hat, &round2.correction));
        let (mw, mw2) = (mask_words(&params, &round.masks, &round.eps), mask_words(&params, &masks2, &eps2));

        // The GKRs.
        let bases = public.correction_bases(&params);
        let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
        let hat_masks2 = map_gkr(
            hat_leaves(&params, &public, &words, &mw),
            hat_leaves(&params, &public, &w2, &mw2),
            layout.hat_vars,
            &rand.hat_masks,
            &real.hat_gkr,
            &coins.hat_q,
            (r0, r1),
        );
        let corr_masks2 = map_gkr(
            correction_leaves(&params, &bases, &sigma_gp, &mw),
            correction_leaves(&params, &bases, &sigma_gp, &mw2),
            layout.corr_vars,
            &rand.corr_masks,
            &real.correction_gkr,
            &coins.corr_q,
            (r0, r1),
        );

        // The blinding halves and the leaf mask.
        let (zero_d, zero_d2) = (&zk_leaf::blinded_table_with(&words, log_n, shape.data_pad, &rand.data_blind)[..layout.data_len / 2], {
            let t = zk_leaf::blinded_table_with(&w2, log_n, shape.data_pad, &rand.data_blind);
            t[..layout.data_len / 2].to_vec()
        });
        let data_blind2 = flipped_blind(&rand.data_blind, zero_d, &zero_d2, &coins.claims.data.0);
        let mvars = params.mask_vars();
        let zero_m = zk_leaf::blinded_table_with(&mw, mvars, shape.mask_pad, &rand.mask_blind)[..layout.mask_len / 2].to_vec();
        let zero_m2 = zk_leaf::blinded_table_with(&mw2, mvars, shape.mask_pad, &rand.mask_blind)[..layout.mask_len / 2].to_vec();
        let mask_blind2 = flipped_blind(&rand.mask_blind, &zero_m, &zero_m2, &coins.claims.mask.0);
        let tables = |w: &[u64], mw: &[u64], db: &[u64], mb: &[u64]| {
            (zk_leaf::blinded_table_with(w, log_n, shape.data_pad, db), zk_leaf::blinded_table_with(mw, mvars, shape.mask_pad, mb))
        };
        let (d1, m1) = tables(&words, &mw, &rand.data_blind, &rand.mask_blind);
        let (d2, m2) = tables(&w2, &mw2, &data_blind2, &mask_blind2);
        let r = &coins.claims.mask_queries.point;
        let leaf_rounds = |d: &[u64], m: &[u64], hm: &ZkGkrMasks, cm: &ZkGkrMasks| {
            let lw = LeafWitness { data: d, mask: m, r_a: *hm.lde.last().unwrap(), r_c: *cm.lde.last().unwrap(), sumcheck_mask: &rand.leaf_mask };
            zk_leaf::honest_rounds(&params, &public, &coins.hat_claim, &coins.corr_claim, coins.alpha, &lw, r)
        };
        let lr1 = leaf_rounds(&d1, &m1, &rand.hat_masks, &rand.corr_masks);
        let lr2 = leaf_rounds(&d2, &m2, &hat_masks2, &corr_masks2);
        let rho = rho_of(real.leaf.sumcheck.rounds[0][0], lr1[0][0], &rand.leaf_mask);
        let leaf_mask2 = translated(&rand.leaf_mask, &lr1, &lr2, rho, r);

        let rand2 = Randomness {
            masks: masks2,
            eps: eps2,
            data_blind: data_blind2,
            mask_blind: mask_blind2,
            hat_masks: hat_masks2,
            corr_masks: corr_masks2,
            leaf_mask: leaf_mask2,
            pcs_seed: [77; 32],
        };
        let fixed = Cheat { root: Some(real.commitment.root), keep_message: true, ..Cheat::default() };
        let (v_p2, sim, opened2) = prove_inner(&params, &w2, &fixed, &rand2, &r_p).unwrap();
        assert_eq!(v_p2, v_p);
        assert_ne!(sim.commitment, real.commitment, "a different message");
        let same_but_opening = ZkBitzProof { commitment: real.commitment.clone(), opening: real.opening.clone(), ..sim.clone() };
        assert!(same_but_opening == real, "every part of the view but the opening is the real one");

        // The opening's three queries: the same weights and values, on two different messages.
        let ((msg, q), (msg2, q2)) = (opened.unwrap(), opened2.unwrap());
        assert_ne!(msg, msg2);
        assert_eq!(q, q2);
        for (w, value) in &q {
            let w = w.to_dense(msg.len().trailing_zeros() as usize);
            let ip = |m: &[BinExt]| w.iter().zip(m).fold(BinExt::ZERO, |a, (&x, &y)| a + x * y);
            assert_eq!((ip(&msg), ip(&msg2)), (*value, *value));
        }

        // Control: without the leaf mask's translation the leaf transcript differs.
        let unmapped = Randomness { leaf_mask: rand.leaf_mask.clone(), ..rand2 };
        let (_, other, _) = prove_inner(&params, &w2, &fixed, &unmapped, &r_p).unwrap();
        assert_ne!(other.leaf, real.leaf);
    }

    /// The bucket test. Real views of the all-zero table and of a random table (same `r_p`), 40
    /// runs each, bucketed by the low four bits of limb 0 of every revealed value of a kind: the
    /// lanes of both tables, the GKR children, the leaf's four values, and the opening's stage-0
    /// symbols of the message and of its mask, fold-sumcheck messages and final coefficients (the
    /// parts the simulator test above does not map). Each pair of histograms passes a two-sample
    /// chi-square at 15 degrees of freedom (99.9% quantile 37.7; the values within one proof are
    /// not independent draws, so this is a threshold, not an exact error rate). Power: the data lanes without
    /// their blinding half (the zero slice's contributions at the same point) separate the two
    /// tables by far more.
    #[test]
    fn zk_views_have_the_same_bucket_statistics() {
        let log_n = 13;
        let params = BitzParams::new(log_n).unwrap();
        let layout = ZkLayout::new(&params).unwrap();
        let mut rng = XofRng::from_seed([41; 32]);
        let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        let tables = [vec![0u64; (1 << log_n) / 64], (0..(1usize << log_n) / 64).map(|_| rng.next_u64()).collect::<Vec<u64>>()];
        const KINDS: [&str; 6] = ["lanes", "gkr children", "leaf values", "message symbols", "mask symbols", "fold and final"];
        let mut hist = [[[0u32; 16]; 7]; 2];
        let nib = |x: &BinExt| (x.0[0].0 & 0xF) as usize;
        for (class, words) in tables.iter().enumerate() {
            for _ in 0..40 {
                let (v_p, proof) = commit_and_open_zk(&params, words, &r_p, &mut rng).unwrap();
                let h = &mut hist[class];
                proof.data_lanes.iter().chain(&proof.mask_lanes).for_each(|x| h[0][nib(x)] += 1);
                for gkr in [&proof.hat_gkr, &proof.correction_gkr] {
                    gkr.layers.iter().flat_map(|l| l.children.iter()).for_each(|x| h[1][nib(x)] += 1);
                }
                proof.leaf.values.iter().for_each(|x| h[2][nib(x)] += 1);
                proof.opening.stage0.fibers1.iter().for_each(|x| h[3][nib(x)] += 1);
                proof.opening.stage0.fibers2.iter().for_each(|x| h[4][nib(x)] += 1);
                let fold = proof.opening.fold_sumcheck.iter().flatten().chain(&proof.opening.final_coeffs);
                fold.for_each(|x| h[5][nib(x)] += 1);
                // Power: the unblinded data lanes at this run's data point.
                let z = replay(&params, &r_p, v_p, &proof).claims.data.0;
                let zero = zk_leaf::blinded_table_with(words, log_n, layout.shape.data_pad, &vec![0; layout.data_len / 2]);
                lanes(&zero[..layout.data_len / 2], &z[LANE_VARS..z.len() - 1]).iter().for_each(|x| h[6][nib(x)] += 1);
            }
        }
        let chi = |a: &[u32; 16], b: &[u32; 16]| -> f64 {
            a.iter()
                .zip(b)
                .map(|(&x, &y)| {
                    let (x, y) = (x as f64, y as f64);
                    if x + y == 0.0 { 0.0 } else { (x - y).powi(2) / (x + y) }
                })
                .sum()
        };
        for (k, name) in KINDS.iter().enumerate() {
            assert!(hist[0][k].iter().sum::<u32>() >= 160, "{name}: enough samples");
            let c = chi(&hist[0][k], &hist[1][k]);
            assert!(c < 37.7, "{name}: chi-square {c:.1}");
        }
        let c = chi(&hist[0][6], &hist[1][6]);
        assert!(c > 1000.0, "unblinded lanes: chi-square {c:.1}");
    }
}
