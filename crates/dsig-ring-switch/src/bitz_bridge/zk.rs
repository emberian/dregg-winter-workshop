//! The composed zero-knowledge BitZ bridge (`crate::bitz_zk`): [`commit_and_open_zk`] commits a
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
//!    - each table's linear query (`zk_bitpcs::ring_query_at`) is placed at its region.
//! 6. Every mask value the protocol revealed is a sparse linear query on the bank: the GKR
//!    sumcheck masks, the layer triples, `R_a(r_0, r_1)`, `R_c(r_0, r_1)` and the leaf mask. These
//!    are combined with powers of a challenge `gamma`, drawn after all their values are bound,
//!    into one query. The oracle is then opened **once** with three linear queries.
//!
//! One opening of the shared oracle replaces three. That is what makes the proof smaller than
//! the WHIR route's at log_n 16 and above in `crate::bitz_zk` §6. Combining the bank queries
//! first keeps the opening to three dense weight tables, so prover memory and verifier time do
//! not grow with the number of mask values.
//!
//! # Zero knowledge
//!
//! Per component, at fixed verifier coins:
//! - the integer round: `Dsig.Crypto.BitzMaskedRound.bitz_masked_round_hvzk`, a statistical
//!   distance;
//! - the GKR views: `Dsig.Crypto.BitzZkGkrCompose.gkr_zk_composition`, a bijection;
//! - the leaf transcript and both tables' lanes: `Dsig.Crypto.BitzZkLeaf.leaf_zk_simulator`, a
//!   bijection, holding the two `R` values fixed;
//! - the opening: `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`, which takes
//!   \[Dia25, Lemma 4.4\] as a hypothesis.
//!
//! No theorem composes them. The bridge is therefore not called HVZK; `crate::bitz_zk` lists what
//! is open.
//!
//! # The table regions are not checked to be lifted words, and need not be
//!
//! Nothing in the commitment forces the data and mask regions to hold `GF(2^64)` words: a prover
//! may commit any `GF(2^320)` symbols there. The ring switch already constrains them. Its rows are
//! 64-bit words (`ring_query_at` packs lane bits into a `u64`), so the region's query is a
//! polynomial identity in `alpha` whose coefficients are those rows on one side and the committed
//! symbols' rows `sum_y [bit_k eq(z_hi, y)] P(y)` on the other. Unless the two agree, at most 319
//! of the `2^320` values of `alpha` pass. If they agree, every row of the symbols is in `GF(2^64)`,
//! and the lanes are those of the table `E(u, y)` = bit `u` of limb 0 of `P(y)`
//! (Lean `Dsig.Crypto.RingSwitchSubfield.binext_ring_switch_sound`). That table is fixed at
//! commitment and binary by construction, and it is the table every claim of the bridge is about.
//! Teeth: `tooth_table_symbols_outside_the_subfield_are_rejected` and
//! `ring_switch_certifies_the_limb_zero_table`.

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::zk_bitpcs::{LANE_VARS, blinding_spans, check_lanes, lanes, ring_query_at};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery, sumcheck_queries};
use dsig_binfield::zk_pcs::{self, LinearQuery, ZkCommitment, ZkPcsParams, ZkPcsProof};
use dsig_binfield::zk_sumcheck::Char2Mask;
use dsig_binfield::pcs::BinPcsError;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use dsig_field::Ext5;

use super::zk_leaf::{self, LeafClaims, LeafShape, LeafWitness, ZkLeafError, ZkLeafProof};
use super::{
    BitzParams, COORDS, K_VARS, Public, T_VARS, U256, absorb_integers, bind, correction_leaves, correction_outputs,
    g_pow_u64, hat_leaves, hat_outputs, integer_round_value, mask_words, masked_round_with, sigma_powers,
};
use crate::bitz_gkr::{self, ZkGkrLayout, ZkGkrMasks, ZkGrandProductProof, lde_query, zk_gkr_layout, zk_gkr_queries};

const ZK_PROTOCOL: &[u8] = b"dsig-rs/bitz-zk-opening/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkBitzError {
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
            + dsig_field::keccak::DIGEST_BYTES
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
) -> Result<Vec<LinearQuery>, ZkBitzError> {
    let (z_d, v_d) = &leaf.data;
    let (z_m, v_m) = &leaf.mask;
    if !blinding_spans(z_d) || !blinding_spans(z_m) {
        return Err(ZkBitzError::Blinding);
    }
    if !check_lanes(&z_d[..LANE_VARS], data_lanes, *v_d) || !check_lanes(&z_m[..LANE_VARS], mask_lanes, *v_m) {
        return Err(ZkBitzError::Lanes);
    }
    let size = layout.size();
    let mut out = Vec::with_capacity(3);
    let values: Vec<BinExt> = bank.iter().map(|q| q.value).collect();
    t.absorb_ext(b"bitz-zk/bank-values", &values);
    let gamma = t.challenge_ext();
    let (mut w, mut value, mut pow) = (vec![BinExt::ZERO; size], BinExt::ZERO, BinExt::ONE);
    for q in bank {
        for &(slot, c) in &q.terms {
            if slot >= layout.bank_len {
                return Err(ZkBitzError::Shape);
            }
            w[layout.bank_at + slot] += pow * c;
        }
        value += pow * q.value;
        pow *= gamma;
    }
    out.push((w, value));
    for ((z, lanes_), (at, len)) in [(z_d, data_lanes), (z_m, mask_lanes)].into_iter().zip([(0, layout.data_len), (layout.data_len, layout.mask_len)]) {
        let (rw, sigma) = ring_query_at(z, lanes_, t);
        if rw.len() != len {
            return Err(ZkBitzError::Shape);
        }
        let mut w = vec![BinExt::ZERO; size];
        w[at..at + len].copy_from_slice(&rw);
        out.push((w, sigma));
    }
    Ok(out)
}

/// Commit `words` (`2^log_n` packed bits) and prove `bits~(r_p) = v_p` over `Ext5` with the
/// zero-knowledge construction of the module doc (no composed simulator theorem). `rng` must be a cryptographic generator seeded with fresh secret entropy: it draws
/// every mask, blinding bit and pad. Returns `(v_p, proof)`.
pub fn commit_and_open_zk(
    params: &BitzParams,
    words: &[u64],
    r_p: &[Ext5],
    rng: &mut XofRng,
) -> Result<(Ext5, ZkBitzProof), ZkBitzError> {
    prove_inner(params, words, &Cheat::default(), r_p, rng)
}

/// Deviations from the honest prover, for soundness teeth.
#[derive(Default)]
struct Cheat<'a> {
    /// Commit this data table instead of the bits the integer round and the GKRs use.
    committed: Option<&'a [u64]>,
    /// Run the GKRs with masks other than the committed ones.
    other_masks: bool,
    /// Add `x` to symbol `i` of the committed oracle (a table symbol outside `GF(2^64)`).
    offset: Option<(usize, BinExt)>,
    /// Change the leaf proof after it is made (given its honest claims), then continue on the
    /// transcript of the changed proof: the leaf claims are re-derived by the verifier's
    /// `verify_leaf`, and the opening is computed honestly for them.
    adapt_leaf: Option<&'a dyn Fn(&mut ZkLeafProof, &LeafClaims)>,
}

/// The prover, with the deviations of `cheat`.
fn prove_inner(
    params: &BitzParams,
    words: &[u64],
    cheat: &Cheat,
    r_p: &[Ext5],
    rng: &mut XofRng,
) -> Result<(Ext5, ZkBitzProof), ZkBitzError> {
    let committed = cheat.committed.unwrap_or(words);
    if r_p.len() != params.log_n || words.len() != (1 << params.log_n) / 64 || committed.len() != words.len() {
        return Err(ZkBitzError::Shape);
    }
    let layout = ZkLayout::new(params)?;
    let shape = layout.shape;
    let public = Public::new(params, r_p);

    // 1. The masked integer round.
    let masks = (0..COORDS * params.l2()).map(|_| U256::random(rng, params.kb)).collect();
    let eps = core::array::from_fn(|_| U256::random(rng, params.ke));
    let round = masked_round_with(params, &public, words, masks, eps);
    let v_p = integer_round_value(&public, &round.hat, &round.correction);
    let mwords = mask_words(params, &round.masks, &round.eps);

    // 2. Tables, masks and the one commitment.
    let data = zk_leaf::blinded_table(committed, params.log_n, shape.data_pad, rng);
    let mask = zk_leaf::blinded_table(&mwords, params.mask_vars(), shape.mask_pad, rng);
    let hat_masks = ZkGkrMasks::random(layout.hat_vars.0, layout.hat_vars.1, || ext(rng));
    let corr_masks = ZkGkrMasks::random(layout.corr_vars.0, layout.corr_vars.1, || ext(rng));
    let leaf_mask = Char2Mask::random(&shape.degrees(), || ext(rng));
    let mut bank = MaskBank::new();
    let (hl, cl, ll) = (hat_masks.push_into(&mut bank), corr_masks.push_into(&mut bank), bank.push_mask(&leaf_mask));
    debug_assert_eq!((&hl, &cl, &ll, bank.values.len()), (&layout.hat, &layout.corr, &layout.leaf, layout.bank_len));
    let mut message: Vec<BinExt> = lift(&data).chain(lift(&mask)).collect();
    message.extend_from_slice(&bank.values);
    message.resize(layout.size(), BinExt::ZERO);
    if let Some((i, x)) = cheat.offset {
        message[i] += x;
    }
    let (commitment, state) = zk_pcs::commit(&layout.pcs, &message, || ext(rng));
    drop(message);
    let (hat_masks, corr_masks) = if cheat.other_masks {
        (ZkGkrMasks::random(layout.hat_vars.0, layout.hat_vars.1, || ext(rng)), ZkGkrMasks::random(layout.corr_vars.0, layout.corr_vars.1, || ext(rng)))
    } else {
        (hat_masks, corr_masks)
    };

    let mut t = BinTranscript::new(ZK_PROTOCOL);
    t.absorb(b"bitz-zk/layout", &layout.descriptor());
    bind(params, r_p, v_p, &mut t);
    t.absorb_digest(b"bitz-zk/root", &commitment.root);
    absorb_integers(&mut t, &round.hat, &round.correction);

    // 3. The two zero-knowledge GKRs. The prover replays each on a copy of the transcript to get
    // the mask queries the verifier will ask.
    let (hb, hp) = layout.hat_vars;
    let mut tq = t.clone();
    let hat_out = hat_outputs(params, &round.hat);
    let (_, hat_gkr, hat_claim) =
        bitz_gkr::prove_zk(hat_leaves(params, &public, words, &mwords), Some(hat_out.clone()), hb, hp, &hat_masks, b"bitz/hat-gkr", &mut t);
    let (_, hat_q) = bitz_gkr::verify_zk(&hat_out, hb, hp, b"bitz/hat-gkr", &hat_gkr, &mut tq).ok_or(ZkBitzError::HatProducts)?;
    let (cb, cp) = layout.corr_vars;
    let bases = public.correction_bases(params);
    let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
    let corr_out = correction_outputs(&round.correction);
    let mut tq = t.clone();
    let (_, correction_gkr, corr_claim) = bitz_gkr::prove_zk(
        correction_leaves(params, &bases, &sigma_gp, &mwords),
        Some(corr_out.clone()),
        cb,
        cp,
        &corr_masks,
        b"bitz/correction-gkr",
        &mut t,
    );
    let (_, corr_q) =
        bitz_gkr::verify_zk(&corr_out, cb, cp, b"bitz/correction-gkr", &correction_gkr, &mut tq).ok_or(ZkBitzError::CorrectionProducts)?;

    // 4. The leaf reduction.
    let witness = LeafWitness {
        data: &data,
        mask: &mask,
        r_a: *hat_masks.lde.last().expect("layers"),
        r_c: *corr_masks.lde.last().expect("layers"),
        sumcheck_mask: &leaf_mask,
    };
    let t_leaf = t.clone();
    let (mut leaf, mut claims) = zk_leaf::prove_leaf(params, &public, &hat_claim, &corr_claim, &witness, &mut t)?;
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
    debug_assert!(cheat.other_masks || cheat.adapt_leaf.is_some() || sparse.iter().all(|q| bank.evaluate(q) == q.value));
    let queries = opening_queries(&layout, &sparse, &claims, &data_lanes, &mask_lanes, &mut t)?;
    let opening = zk_pcs::open(state, &queries, &mut t)?;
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
    Ok((v_p, proof))
}

/// Verify [`commit_and_open_zk`].
pub fn verify_opening_zk(params: &BitzParams, r_p: &[Ext5], v_p: Ext5, proof: &ZkBitzProof) -> Result<(), ZkBitzError> {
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
    t.absorb(b"bitz-zk/layout", &layout.descriptor());
    bind(params, r_p, v_p, &mut t);
    t.absorb_digest(b"bitz-zk/root", &proof.commitment.root);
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
    zk_pcs::verify(&layout.pcs, &proof.commitment, &queries, &proof.opening, &mut t)?;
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

    #[test]
    fn zk_opening_roundtrip() {
        let (params, words, r_p) = statement(13, 1);
        let (v_p, proof) = commit_and_open_zk(&params, &words, &r_p, &mut XofRng::from_seed([2; 32])).unwrap();
        assert_eq!(v_p, super::super::ext5_eval(&params, &words, &r_p));
        verify_opening_zk(&params, &r_p, v_p, &proof).unwrap();
        let layout = ZkLayout::new(&params).unwrap();
        assert!(layout.shape.data_vars() >= zk_leaf::MIN_TABLE_VARS && layout.shape.mask_vars() >= zk_leaf::MIN_TABLE_VARS);
    }

    #[test]
    fn tooth_tampered_zk_openings_are_rejected() {
        let (params, words, r_p) = statement(13, 3);
        let (v_p, proof) = commit_and_open_zk(&params, &words, &r_p, &mut XofRng::from_seed([4; 32])).unwrap();
        let check = |f: &dyn Fn(&mut ZkBitzProof)| {
            let mut p = proof.clone();
            f(&mut p);
            verify_opening_zk(&params, &r_p, v_p, &p)
        };
        let mut wrong_v = v_p;
        wrong_v.0[0] += dsig_field::Fp::ONE;
        assert_eq!(verify_opening_zk(&params, &r_p, wrong_v, &proof), Err(ZkBitzError::IntegerRound));
        assert_eq!(check(&|p| p.data_lanes[7] += BinExt::ONE), Err(ZkBitzError::Lanes));
        assert_eq!(check(&|p| p.mask_lanes[0] += BinExt::ONE), Err(ZkBitzError::Lanes));
        assert_eq!(check(&|p| p.leaf.values[0] += BinExt::ONE), Err(ZkBitzError::Leaf(ZkLeafError::Final)));
        assert_eq!(check(&|p| p.hat_gkr.layers[2].children[0] += BinExt::ONE), Err(ZkBitzError::HatProducts));
        assert_eq!(
            check(&|p| p.correction_gkr.layers[1].prev_lde = p.correction_gkr.layers[1].prev_lde.map(|c| c + BinExt::ONE)),
            Err(ZkBitzError::CorrectionProducts)
        );
        assert!(matches!(check(&|p| p.opening.mask_claim += BinExt::ONE), Err(ZkBitzError::Pcs(_))));
        assert_eq!(check(&|p| p.commitment.root[0] ^= 1), Err(ZkBitzError::HatProducts));
        let last = proof.hat_gkr.layers.len() - 1;
        assert_eq!(check(&|p| p.hat_gkr.layers[last].children[1] += BinExt::ONE), Err(ZkBitzError::HatProducts));
        // A lone changed leaf-mask value moves the reduced claim f(r) and fails the leaf; an
        // adaptive change that keeps f(r) is caught by the opening (zk_sumcheck's
        // tooth_adaptive_cheater_is_caught_only_by_the_mask_opening).
        assert_eq!(check(&|p| p.leaf.sumcheck.mask_evals[3] += BinExt::ONE), Err(ZkBitzError::Leaf(ZkLeafError::Final)));
    }

    /// A prover that commits a data table differing in one bit from the bits its integer round
    /// and GKRs used: the leaf reduction ties the committed table to the GKR leaf claim, so the
    /// verifier rejects at the leaf.
    #[test]
    fn tooth_committed_table_must_be_the_proved_bits() {
        let (params, words, r_p) = statement(13, 5);
        let mut other = words.clone();
        other[3] ^= 1 << 9;
        let (v_p, proof) = prove_inner(&params, &words, &Cheat { committed: Some(&other), ..Cheat::default() }, &r_p, &mut XofRng::from_seed([6; 32])).unwrap();
        assert_eq!(verify_opening_zk(&params, &r_p, v_p, &proof), Err(ZkBitzError::Leaf(ZkLeafError::Final)));
        let (v_p, proof) = prove_inner(&params, &words, &Cheat::default(), &r_p, &mut XofRng::from_seed([6; 32])).unwrap();
        verify_opening_zk(&params, &r_p, v_p, &proof).unwrap();
    }

    /// GKRs run with masks other than the committed ones pass every in-protocol check (the
    /// masked sumchecks, the layer equations, the leaf); only the one opening rejects them.
    #[test]
    fn tooth_uncommitted_gkr_masks_are_caught_by_the_opening() {
        let (params, words, r_p) = statement(13, 7);
        let (v_p, proof) = prove_inner(&params, &words, &Cheat { other_masks: true, ..Cheat::default() }, &r_p, &mut XofRng::from_seed([8; 32])).unwrap();
        assert!(matches!(verify_opening_zk(&params, &r_p, v_p, &proof), Err(ZkBitzError::Pcs(_))));
    }

    /// The leaf's final equation is one equation in its four values. Moving `R_a(r_0, r_1)` by
    /// `delta w_c` and `R_c(r_0, r_1)` by `delta w_a` keeps it (characteristic 2), and the lanes do
    /// not read them. The prover makes that change after the leaf, continues on the transcript of
    /// the changed proof and opens honestly: the leaf passes, and only the last-layer `R` queries
    /// of the one opening reject. The same run with the change undone verifies (the control).
    #[test]
    fn tooth_compensated_last_layer_values_are_caught_by_the_opening() {
        let (params, words, r_p) = statement(13, 9);
        let run = |delta: BinExt| {
            let adapt = move |leaf: &mut ZkLeafProof, claims: &LeafClaims| {
                let (wa, wc) = claims.r_weights;
                leaf.values[2] += delta * wc;
                leaf.values[3] += delta * wa;
            };
            let cheat = Cheat { adapt_leaf: Some(&adapt), ..Cheat::default() };
            let (v_p, proof) = prove_inner(&params, &words, &cheat, &r_p, &mut XofRng::from_seed([10; 32])).unwrap();
            verify_opening_zk(&params, &r_p, v_p, &proof)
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
    fn tooth_adaptive_leaf_mask_values_are_caught_by_the_opening() {
        let (params, words, r_p) = statement(13, 17);
        let run = |d: BinExt| {
            let adapt = move |leaf: &mut ZkLeafProof, claims: &LeafClaims| {
                let r = &claims.mask_queries.point;
                let all_but = |i: usize| r.iter().enumerate().filter(|&(j, _)| j != i).fold(BinExt::ONE, |a, (_, &x)| a * x);
                leaf.sumcheck.mask_evals[0] += d * all_but(1);
                leaf.sumcheck.mask_evals[1] += d * all_but(0);
            };
            let cheat = Cheat { adapt_leaf: Some(&adapt), ..Cheat::default() };
            let (v_p, proof) = prove_inner(&params, &words, &cheat, &r_p, &mut XofRng::from_seed([18; 32])).unwrap();
            verify_opening_zk(&params, &r_p, v_p, &proof)
        };
        assert_eq!(run(BinExt::ZERO), Ok(()));
        assert!(matches!(run(BinExt::ONE + BinExt::ONE.mul_gf64(GF2_64(3))), Err(ZkBitzError::Pcs(_))));
    }

    /// A table symbol outside `GF(2^64)`. The prover commits the lifted word plus `Y` (limb 1) in
    /// one data-table symbol, and separately in one mask-table symbol, and runs the honest
    /// protocol on the limb-0 bits. The ring switch certifies the limb-0 table
    /// (`Dsig.Crypto.RingSwitchSubfield.binext_ring_switch_sound`); the extra limb puts a
    /// coefficient outside `GF(2^64)` into the region's query, and the one opening rejects.
    #[test]
    fn tooth_table_symbols_outside_the_subfield_are_rejected() {
        let (params, words, r_p) = statement(13, 11);
        let layout = ZkLayout::new(&params).unwrap();
        let y = BinExt([GF2_64(0), GF2_64(1), GF2_64(0), GF2_64(0), GF2_64(0)]);
        for i in [5, layout.data_len + 3] {
            let (v_p, proof) =
                prove_inner(&params, &words, &Cheat { offset: Some((i, y)), ..Cheat::default() }, &r_p, &mut XofRng::from_seed([12; 32])).unwrap();
            assert!(matches!(verify_opening_zk(&params, &r_p, v_p, &proof), Err(ZkBitzError::Pcs(_))), "symbol {i}");
        }
    }

    /// A nonzero `c` in `GF(2)^len` with `sum_y c_y e_y = 0`, by elimination in insertion order
    /// (each basis vector is reduced against the earlier ones, so their pivots stay clear).
    fn gf2_dependency(e: &[BinExt]) -> Vec<bool> {
        let mut basis: Vec<(BinExt, Vec<bool>, usize)> = Vec::new();
        for (y, &v) in e.iter().enumerate() {
            let (mut x, mut comb) = (v, vec![false; e.len()]);
            comb[y] = true;
            for (b, bc, p) in &basis {
                if x.bit(*p) == 1 {
                    x += *b;
                    comb.iter_mut().zip(bc).for_each(|(a, &q)| *a ^= q);
                }
            }
            match (0..320).find(|&p| x.bit(p) == 1) {
                None => return comb,
                Some(p) => basis.push((x, comb, p)),
            }
        }
        panic!("at most 320 vectors are independent");
    }

    /// The ring switch certifies the limb-0 table of whatever `GF(2^320)` symbols are committed
    /// (Lean `Dsig.Crypto.RingSwitchSubfield.binext_ring_switch_sound`), and that table is binary
    /// by construction. A prover that knows the claim point before committing adds `Y a` to every
    /// symbol `y` with `c_y = 1`, where `c` is a nonzero `GF(2)` combination of the `eq(z_hi, y)`
    /// summing to zero: the symbols leave `GF(2^64)`, every row of the query stays in it, and the
    /// opening of the limb-0 table's lanes and value is accepted. Flipping one more coordinate of
    /// `c` leaves the kernel, and the same opening is rejected.
    #[test]
    fn ring_switch_certifies_the_limb_zero_table() {
        use dsig_binfield::poly::eq_table;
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
}
