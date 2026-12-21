//! Hiding `umem` memory boundary commitments (`C_mem` over `6 + log_k + 1` bit variables) for
//! zero-knowledge Twist continuation chaining (`Init_Commit -> Final_Commit` with `0` in-circuit
//! boundary hashes and `O(log K)` verifier time) over `UniformPlan` (`BinPcs`).
//!
//! Each memory snapshot `M : {0, 1}^{log_k} -> u64` is paired with an independent uniform
//! blinding half `B : {0, 1}^{log_k} -> u64` and packed as `[M || B]` (`2 * 2^log_k` words =
//! `6 + log_k + 1` bit variables: 6 lane bits `u`, `log_k` cell address bits `k`, 1 blinding bit `b`),
//! placed alongside `2 * bv` one-time-pad `BinExt` mask slots in row 0 of a 128-bit hiding
//! `UniformPlan` (`J = 16` uniform rows + per-row pad blocks). Opening 1 or 2 boundary claims
//! (`[turn1.final_claim, turn2.init_claim]`) runs a padded degree-2 claim-batching sumcheck to a
//! single uniformly random `bv`-coordinate point `rho` and discharges `(rho, table~(rho))` plus
//! the bank's linear `WordClaim` in ONE coset `BinPcs` proof.

use dsig_binfield::pcs::uniform::{MIN_UNIFORM_ROWS_128, UniformError, UniformPlan};
use dsig_binfield::pcs::BinPcsParams;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::pcs::{
    BinCommitment, BinPcsError, BinPcsProof, BinProverState, BinTarget, WORD_CLAIM_INDEX_BITS, WordClaim,
};
use dsig_binfield::poly::{eq_eval, eq_table, mle_eval_bits};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;

use crate::params::{BoundaryClaim, LANE_VARS, TwistError, UmemRoot};
use crate::zk::boundary_blinding_rank;

const LABEL_UMEM_BATCH_ETA: &[u8] = b"dsig-twist/umem-uniform/eta";
const LABEL_UMEM_BATCH_ROUND: &[u8] = b"dsig-twist/umem-uniform/round";
const LABEL_UMEM_BATCH_VAL: &[u8] = b"dsig-twist/umem-uniform/val";
/// The label under which [`commit_umem_uniform`] rekeys the prover's generator.
const LABEL_UMEM_PROVER_RNG: &[u8] = b"dsig-twist/umem-uniform/prover-rng/v1";

/// Total bit variables of a blinded `umem` memory snapshot (`6` lane bits + `log_k` address bits + `1` blinding bit).
#[inline]
pub const fn umem_bit_vars(log_k: usize) -> usize {
    LANE_VARS + log_k + 1
}

#[inline]
const fn umem_target(profile: BinZkProfile) -> BinTarget {
    match profile {
        BinZkProfile::Everyday80 => BinTarget::Everyday80,
        BinZkProfile::Standard128 => BinTarget::Qrom128,
        BinZkProfile::Qrom148 => BinTarget::Qrom148,
    }
}

/// Resolved placement of `[M || B]` and the `2 * bv` one-time-pad bank slots inside row 0 of a
/// `UniformPlan`.
#[derive(Clone, Debug, PartialEq)]
pub struct UmemUniformLayout {
    pub plan: UniformPlan,
    pub base_word: usize,
    pub bank_word: usize,
    pub bank_slots: usize,
}

/// Resolve the smallest 128-bit hiding [`UniformPlan`] (`J = 16`) that holds `[M || B]`
/// (`2^(log_k + 1)` words) as a single aligned block plus `2 * bv` `BinExt` pad slots (`10 * bv`
/// words) inside row 0 outside the plan's pad block.
pub fn umem_uniform_plan(log_k: usize, profile: BinZkProfile, dest: Destination) -> Result<UmemUniformLayout, UmemError> {
    if !(1..=28).contains(&log_k) {
        return Err(UmemError::Shape);
    }
    let mem_words = 1usize << (log_k + 1);
    let min_bits = (umem_bit_vars(log_k) + 1).max(16);
    let target = umem_target(profile);
    for plan in (min_bits..=40).flat_map(|bv| candidate_plans(bv, target, dest)) {
        let bv = plan.params.bit_vars;
        if plan.check_shape(1, plan.params.queries).is_none() {
            continue;
        }
        let f0 = plan.params.fold_schedule[0];
        let row_words = 1usize << (plan.params.word_vars - f0);
        let pad_end = 1usize << plan.pad_bits;
        let bank_slots = 2 * bv;
        let bank_words = 5 * bank_slots;
        let base_word = pad_end.next_multiple_of(mem_words);
        let Some(bank_word) = base_word.checked_add(mem_words) else { continue };
        let Some(end_word) = bank_word.checked_add(bank_words) else { continue };
        if end_word <= row_words && ((end_word - 1) as u64).count_ones() <= WORD_CLAIM_INDEX_BITS {
            // Also verify the OR-mask of all bank word indices stays within `WORD_CLAIM_INDEX_BITS`.
            let mask = (bank_word..end_word).fold(0usize, |m, idx| m | idx);
            if mask.count_ones() <= WORD_CLAIM_INDEX_BITS {
                return Ok(UmemUniformLayout { plan, base_word, bank_word, bank_slots });
            }
        }
    }
    Err(UmemError::Shape)
}

/// The plans of `2^bv` bits a memory snapshot tries, in order: for a tier whose rows depend on the
/// destination, its hiding rows at `dest` (Lean `EverydayRows`); otherwise the slab plan of the
/// size.
fn candidate_plans(bv: usize, target: BinTarget, dest: Destination) -> Vec<UniformPlan> {
    if target.rows_by_destination() {
        dsig_binfield::pcs_plan::hiding_plans(bv, target, dest)
            .filter_map(|row| BinPcsParams::from_row(row).ok())
            .filter_map(|params| UniformPlan::from_params(params, MIN_UNIFORM_ROWS_128).ok())
            .collect()
    } else {
        UniformPlan::for_slab_128(bv, target).into_iter().collect()
    }
}

fn lift_umem_point(layout: &UmemUniformLayout, log_k: usize, point: &[BinExt]) -> Vec<BinExt> {
    let mem_bits = umem_bit_vars(log_k);
    debug_assert_eq!(point.len(), mem_bits);
    let total_bits = layout.plan.params.bit_vars;
    let hi_bits = total_bits - mem_bits;
    let block_idx = layout.base_word >> (log_k + 1);
    let mut lifted = Vec::with_capacity(total_bits);
    lifted.extend_from_slice(point);
    for j in 0..hi_bits {
        lifted.push(BinExt::from_bit(((block_idx >> j) & 1) == 1));
    }
    lifted
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UmemError {
    Shape,
    /// Two chained turns disagree on the shared boundary root (`turn1.final_root != turn2.init_root`),
    /// or a root does not match the verifier's security profile.
    BoundaryMismatch,
    /// The opened boundary claims do not satisfy the joint `GF(2)` blinding-span condition.
    BlindingSpan,
    /// The `UniformPlan` general-position coin check failed; caller should redraw and retry.
    GeneralPosition,
    Twist(TwistError),
    Pcs(BinPcsError),
}

impl From<TwistError> for UmemError {
    fn from(e: TwistError) -> Self {
        Self::Twist(e)
    }
}

impl From<BinPcsError> for UmemError {
    fn from(e: BinPcsError) -> Self {
        Self::Pcs(e)
    }
}

impl From<UniformError> for UmemError {
    fn from(e: UniformError) -> Self {
        match e {
            UniformError::Pcs(p) => Self::Pcs(p),
            UniformError::InfeasibleShape => Self::Shape,
            UniformError::GeneralPosition => Self::GeneralPosition,
        }
    }
}

/// Blinded `umem` memory image `(M(u, k), B(u, k))` of `2^log_k` 64-bit cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemMemory {
    pub log_k: usize,
    pub data: Vec<u64>,
    pub blind: Vec<u64>,
}

impl UmemMemory {
    /// Pair `data` (`2^log_k` words) with a fresh uniform blinding half drawn from `rng`.
    pub fn random(log_k: usize, data: Vec<u64>, rng: &mut XofRng) -> Result<Self, UmemError> {
        if !(1..=28).contains(&log_k) || data.len() != (1usize << log_k) {
            return Err(UmemError::Shape);
        }
        let blind: Vec<u64> = (0..data.len()).map(|_| rng.next_u64()).collect();
        Ok(Self { log_k, data, blind })
    }

    /// Packed `[data || blind]` word vector (`2 * 2^log_k` words = `6 + log_k + 1` bit variables).
    pub fn packed_words(&self) -> Vec<u64> {
        let mut words = Vec::with_capacity(self.data.len() + self.blind.len());
        words.extend_from_slice(&self.data);
        words.extend_from_slice(&self.blind);
        words
    }
}

/// Hiding boundary opening proof for a `UniformPlan` `umem` commitment: padded claim-batching
/// sumcheck rounds, the random-point evaluation `table~(rho)`, and one coset `BinPcsProof`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemOpening {
    pub rounds: Vec<[BinExt; 2]>,
    pub val: BinExt,
    pub pcs: BinPcsProof,
}

impl UmemOpening {
    const WIRE_TAG: &'static [u8; 4] = b"UMU1";

    pub fn byte_len(&self) -> usize {
        COUNT_BYTES + COUNT_BYTES + (2 * self.rounds.len() + 1) * BIN_EXT_BYTES + self.pcs.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let pcs_bytes = self.pcs.to_bytes();
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(Self::WIRE_TAG);
        w.count(self.rounds.len());
        for pair in &self.rounds {
            w.exts(pair);
        }
        w.ext(self.val);
        w.part(&pcs_bytes);
        w.finish()
    }

    /// The opening of a memory committed at `profile` (its digest width is the width of the
    /// profile's target).
    pub fn from_bytes(bytes: &[u8], profile: BinZkProfile) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        let n_rounds = r.count()?;
        if !(1..=40).contains(&n_rounds) {
            return None;
        }
        let mut rounds = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            let c0 = r.ext()?;
            let c2 = r.ext()?;
            rounds.push([c0, c2]);
        }
        let val = r.ext()?;
        let pcs = BinPcsProof::from_bytes(r.rest(), umem_target(profile).digest_width())?;
        Some(Self { rounds, val, pcs })
    }
}

fn check_boundary_claims_span(log_k: usize, claims: &[BoundaryClaim]) -> Result<(), UmemError> {
    let vars = umem_bit_vars(log_k);
    if claims.is_empty() || claims.len() > 2 {
        return Err(UmemError::Shape);
    }
    let mut pairs: Vec<(&[BinExt], &[BinExt])> = Vec::with_capacity(claims.len());
    for c in claims {
        if c.point.len() != vars {
            return Err(UmemError::Shape);
        }
        if c.point[vars - 1] == BinExt::ZERO {
            return Err(UmemError::BlindingSpan);
        }
        pairs.push((&c.point[..LANE_VARS], &c.point[LANE_VARS..LANE_VARS + log_k]));
    }
    if boundary_blinding_rank(&pairs) != 640 * claims.len() {
        return Err(UmemError::BlindingSpan);
    }
    Ok(())
}

/// Replay `bv` padded degree-2 sumcheck rounds in the linear algebra of the `2 * bv` pad slots.
///
/// Each round `k` carries `sent = [c0 ^ pad[2k], c2 ^ pad[2k+1]]` where `g(X) = c0 + (claim + c2) X + c2 X^2`,
/// so `claim' = (sent0 + pad[2k]) + (claim + sent1 + pad[2k+1] + (sent1 + pad[2k+1]) * r) * r`.
/// Returns `(rho, final_const, slot_coeffs)` such that `clear_final_claim = final_const ^ sum_s slot_coeffs[s] * bank[s]`.
fn replay_padded_batch(
    init_claim: BinExt,
    rounds: &[[BinExt; 2]],
    t: &mut BinTranscript,
) -> (Vec<BinExt>, BinExt, Vec<BinExt>) {
    let bv = rounds.len();
    let mut rho = Vec::with_capacity(bv);
    let mut c_const = init_claim;
    let mut coeffs = vec![BinExt::ZERO; 2 * bv];
    for (k, msg) in rounds.iter().enumerate() {
        t.absorb_ext(LABEL_UMEM_BATCH_ROUND, msg);
        let r = t.challenge_ext();
        let r2 = r * r;
        let r_plus_r2 = r ^ r2;
        for c in &mut coeffs[..2 * k] {
            *c = *c * r;
        }
        coeffs[2 * k] = BinExt::ONE;
        coeffs[2 * k + 1] = r_plus_r2;
        c_const = msg[0] ^ (c_const * r) ^ (msg[1] * r_plus_r2);
        rho.push(r);
    }
    (rho, c_const, coeffs)
}

fn bank_word_claim(layout: &UmemUniformLayout, slot_coeffs: &[BinExt], rhs: BinExt) -> WordClaim {
    let mut terms = Vec::with_capacity(slot_coeffs.len() * 5);
    for (slot, &coeff) in slot_coeffs.iter().enumerate() {
        if coeff == BinExt::ZERO {
            continue;
        }
        let mut w = coeff;
        for limb in 0..5 {
            terms.push((layout.bank_word + 5 * slot + limb, w));
            w = w.mul_y();
        }
    }
    WordClaim { terms, value: rhs }
}

/// Prover state for a hiding `UniformPlan` (`BinPcs`) `umem` memory commitment.
///
/// Consumed on [`open_umem_uniform`] so a commitment is opened at most once.
pub struct UmemUniformState {
    memory: UmemMemory,
    profile: BinZkProfile,
    dest: Destination,
    layout: UmemUniformLayout,
    committed_table: Vec<u64>,
    pads: Vec<BinExt>,
    root: UmemRoot,
    pcs: BinProverState,
}

impl UmemUniformState {
    #[inline]
    pub fn root(&self) -> UmemRoot {
        self.root
    }

    #[inline]
    pub fn memory(&self) -> &UmemMemory {
        &self.memory
    }

    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    /// The destination whose rows the snapshot's plan was chosen from.
    #[inline]
    pub fn dest(&self) -> Destination {
        self.dest
    }
}

/// Commit a `umem` memory snapshot `data` (`2^log_k` words) under hiding `UniformPlan` (`BinPcs`).
///
/// The generator is rekeyed first on the caller's stream and on what is committed (the size, the
/// profile, the destination and the memory's words), as the slab prover rekeys on its statement
/// and witness: a seed used for two memories gives unrelated blinding words, pads and uniform
/// words.
pub fn commit_umem_uniform(
    log_k: usize,
    data: Vec<u64>,
    profile: BinZkProfile,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<(UmemRoot, UmemUniformState), UmemError> {
    let dest_id = match dest {
        Destination::Chain => 0u8,
        Destination::Offchain => 1,
    };
    rng.rebind(LABEL_UMEM_PROVER_RNG, &[&(log_k as u64).to_le_bytes(), &[profile.id(), dest_id]], &[&data]);
    let memory = UmemMemory::random(log_k, data, rng)?;
    let layout = umem_uniform_plan(log_k, profile, dest)?;
    let packed = memory.packed_words();
    let pads: Vec<BinExt> = (0..layout.bank_slots)
        .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
        .collect();
    let mut table = vec![0u64; 1usize << layout.plan.params.word_vars];
    table[layout.base_word..layout.base_word + packed.len()].copy_from_slice(&packed);
    for (slot, pad) in pads.iter().enumerate() {
        for limb in 0..5 {
            table[layout.bank_word + 5 * slot + limb] = pad.0[limb].0;
        }
    }
    // Fill the plan's uniform words explicitly so `committed_table` matches the committed PCS codeword.
    for (i, w) in table.iter_mut().enumerate() {
        if layout.plan.is_uniform(i) {
            *w = rng.next_u64();
        }
    }
    let mut idx = 0usize;
    let (comm, pcs) = layout.plan.commit(&table, || {
        while !layout.plan.is_uniform(idx) {
            idx += 1;
        }
        let w = table[idx];
        idx += 1;
        w
    });
    let root = UmemRoot::of_digest(layout.plan.params.digest_width(), &comm.root).ok_or(UmemError::Shape)?;
    Ok((root, UmemUniformState { memory, profile, dest, layout, committed_table: table, pads, root, pcs }))
}

/// Open one or two boundary claims on a committed `umem` memory snapshot in ONE hiding
/// `UniformPlan` [`UmemOpening`]. Consumes `state` and enforces the joint blinding-span check.
pub fn open_umem_uniform(
    state: UmemUniformState,
    claims: &[BoundaryClaim],
    t: &mut BinTranscript,
) -> Result<UmemOpening, UmemError> {
    check_boundary_claims_span(state.memory.log_k, claims)?;
    let bv = state.layout.plan.params.bit_vars;
    let mem_bits = umem_bit_vars(state.memory.log_k);
    let lifted: Vec<Vec<BinExt>> = claims
        .iter()
        .map(|c| lift_umem_point(&state.layout, state.memory.log_k, &c.point))
        .collect();
    t.absorb_word(LABEL_UMEM_BATCH_ETA, claims.len() as u64);
    for (z, c) in lifted.iter().zip(claims) {
        t.absorb_ext(LABEL_UMEM_BATCH_ETA, z);
        t.absorb_ext(LABEL_UMEM_BATCH_ETA, &[c.value]);
    }
    let eta = t.challenge_ext();

    // `W(x)` is supported exclusively on the aligned `2^mem_bits` block at `base_word << 6`.
    let block_idx = state.layout.base_word >> (state.memory.log_k + 1);
    let packed = state.memory.packed_words();
    let mut m_tab: Vec<BinExt> = (0..(1usize << mem_bits))
        .map(|bit| BinExt::from_bit(((packed[bit / 64] >> (bit % 64)) & 1) == 1))
        .collect();
    let mut w_tab = vec![BinExt::ZERO; 1usize << mem_bits];
    let mut pow = BinExt::ONE;
    let mut init_claim = BinExt::ZERO;
    for c in claims {
        let eq = eq_table(&c.point);
        for (dst, &e) in w_tab.iter_mut().zip(&eq) {
            *dst ^= pow * e;
        }
        init_claim ^= pow * c.value;
        pow *= eta;
    }

    let mut rounds = Vec::with_capacity(bv);
    let mut rho = Vec::with_capacity(bv);
    // Low `mem_bits` rounds fold `(m_tab, w_tab)` over the memory subcube.
    for k in 0..mem_bits {
        let half = m_tab.len() / 2;
        let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
        for j in 0..half {
            let (m0, m1) = (m_tab[2 * j], m_tab[2 * j + 1]);
            let (w0, w1) = (w_tab[2 * j], w_tab[2 * j + 1]);
            c0 ^= m0 * w0;
            c2 ^= (m0 ^ m1) * (w0 ^ w1);
        }
        let sent = [c0 ^ state.pads[2 * k], c2 ^ state.pads[2 * k + 1]];
        t.absorb_ext(LABEL_UMEM_BATCH_ROUND, &sent);
        let r = t.challenge_ext();
        rounds.push(sent);
        rho.push(r);
        let mut next_m = Vec::with_capacity(half);
        let mut next_w = Vec::with_capacity(half);
        for j in 0..half {
            next_m.push(m_tab[2 * j] ^ (m_tab[2 * j] ^ m_tab[2 * j + 1]) * r);
            next_w.push(w_tab[2 * j] ^ (w_tab[2 * j] ^ w_tab[2 * j + 1]) * r);
        }
        m_tab = next_m;
        w_tab = next_w;
    }
    // High `bv - mem_bits` rounds: `W` is supported on the single high index `block_idx`, while
    // `table` at `rho_lo` has a nonzero value across all blocks.
    let eq_lo = eq_table(&rho);
    let hi_bits = bv - mem_bits;
    let n_blocks = 1usize << hi_bits;
    let mem_words = 1usize << (state.memory.log_k + 1);
    let mut hi_m: Vec<BinExt> = (0..n_blocks)
        .map(|blk| {
            let slice = &state.committed_table[blk * mem_words..(blk + 1) * mem_words];
            let mut acc = BinExt::ZERO;
            for (wi, &word) in slice.iter().enumerate() {
                let mut bits = word;
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    acc ^= eq_lo[(wi << 6) | b];
                    bits &= bits - 1;
                }
            }
            acc
        })
        .collect();
    let mut hi_w = vec![BinExt::ZERO; n_blocks];
    hi_w[block_idx] = w_tab[0];
    for step in 0..hi_bits {
        let k = mem_bits + step;
        let half = hi_m.len() / 2;
        let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
        for j in 0..half {
            let (m0, m1) = (hi_m[2 * j], hi_m[2 * j + 1]);
            let (w0, w1) = (hi_w[2 * j], hi_w[2 * j + 1]);
            c0 ^= m0 * w0;
            c2 ^= (m0 ^ m1) * (w0 ^ w1);
        }
        let sent = [c0 ^ state.pads[2 * k], c2 ^ state.pads[2 * k + 1]];
        t.absorb_ext(LABEL_UMEM_BATCH_ROUND, &sent);
        let r = t.challenge_ext();
        rounds.push(sent);
        rho.push(r);
        let mut next_m = Vec::with_capacity(half);
        let mut next_w = Vec::with_capacity(half);
        for j in 0..half {
            next_m.push(hi_m[2 * j] ^ (hi_m[2 * j] ^ hi_m[2 * j + 1]) * r);
            next_w.push(hi_w[2 * j] ^ (hi_w[2 * j] ^ hi_w[2 * j + 1]) * r);
        }
        hi_m = next_m;
        hi_w = next_w;
    }

    let val = hi_m[0];
    debug_assert_eq!(val, mle_eval_bits(&state.committed_table, &rho));
    t.absorb_ext(LABEL_UMEM_BATCH_VAL, &[val]);

    // Replay the linear pad recurrence to build the bank `WordClaim` identically to the verifier.
    let mut c_const = init_claim;
    let mut coeffs = vec![BinExt::ZERO; 2 * bv];
    for (k, (msg, &r)) in rounds.iter().zip(&rho).enumerate() {
        let r2 = r * r;
        let r_plus_r2 = r ^ r2;
        for c in &mut coeffs[..2 * k] {
            *c = *c * r;
        }
        coeffs[2 * k] = BinExt::ONE;
        coeffs[2 * k + 1] = r_plus_r2;
        c_const = msg[0] ^ (c_const * r) ^ (msg[1] * r_plus_r2);
    }
    let w_at_rho = hi_w[0];
    let wc = bank_word_claim(&state.layout, &coeffs, c_const ^ (val * w_at_rho));
    let pcs = state.layout.plan.open(&state.pcs, &[(rho, val)], Some(&wc), t)?;
    Ok(UmemOpening { rounds, val, pcs })
}

/// Verify a hiding `UniformPlan` boundary opening in `O(log K)` time.
pub fn verify_umem_uniform(
    log_k: usize,
    root: UmemRoot,
    claims: &[BoundaryClaim],
    proof: &UmemOpening,
    profile: BinZkProfile,
    dest: Destination,
    t: &mut BinTranscript,
) -> Result<(), UmemError> {
    let vars = umem_bit_vars(log_k);
    if claims.is_empty()
        || claims.len() > 2
        || claims.iter().any(|c| c.point.len() != vars || c.point[vars - 1] == BinExt::ZERO)
    {
        return Err(UmemError::Shape);
    }
    let layout = umem_uniform_plan(log_k, profile, dest)?;
    let Some(digest) = root.digest_at(layout.plan.params.digest_width()) else {
        return Err(UmemError::BoundaryMismatch);
    };
    if proof.rounds.len() != layout.plan.params.bit_vars {
        return Err(UmemError::Shape);
    }
    let lifted: Vec<Vec<BinExt>> = claims
        .iter()
        .map(|c| lift_umem_point(&layout, log_k, &c.point))
        .collect();
    t.absorb_word(LABEL_UMEM_BATCH_ETA, claims.len() as u64);
    for (z, c) in lifted.iter().zip(claims) {
        t.absorb_ext(LABEL_UMEM_BATCH_ETA, z);
        t.absorb_ext(LABEL_UMEM_BATCH_ETA, &[c.value]);
    }
    let eta = t.challenge_ext();
    let mut init_claim = BinExt::ZERO;
    let mut pow = BinExt::ONE;
    for c in claims {
        init_claim ^= pow * c.value;
        pow *= eta;
    }

    let (rho, c_const, coeffs) = replay_padded_batch(init_claim, &proof.rounds, t);
    t.absorb_ext(LABEL_UMEM_BATCH_VAL, &[proof.val]);

    let mut w_at_rho = BinExt::ZERO;
    let mut pow = BinExt::ONE;
    for z in &lifted {
        w_at_rho ^= pow * eq_eval(z, &rho);
        pow *= eta;
    }
    let wc = bank_word_claim(&layout, &coeffs, c_const ^ (proof.val * w_at_rho));
    let commitment = BinCommitment { root: digest };
    Ok(layout.plan.verify(&commitment, &[(rho, proof.val)], Some(&wc), &proof.pcs, t)?)
}

#[cfg(test)]
mod rekey_tests {
    use super::*;

    /// One seed, two memories: the blinding words, the pads and the uniform words of the two
    /// commitments share nothing, and the same seed with the same memory gives the same commitment.
    #[test]
    fn one_seed_with_two_memories_gives_unrelated_blinding() {
        let log_k = 4;
        let commit = |data: Vec<u64>| {
            let mut rng = XofRng::from_seed([0x5a; 32]);
            commit_umem_uniform(log_k, data, BinZkProfile::Everyday80, Destination::Offchain, &mut rng).unwrap().1
        };
        let mem: Vec<u64> = (0..1u64 << log_k).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
        let mut other = mem.clone();
        other[3] ^= 1;
        let (a, b, again) = (commit(mem.clone()), commit(other), commit(mem));
        assert_eq!(a.root, again.root);
        assert_eq!(a.committed_table, again.committed_table);
        assert_ne!(a.root, b.root);
        // The random words of a commitment: the memory's blind half, the pads, the plan's uniform words.
        let random_words = |s: &UmemUniformState| -> Vec<u64> {
            let uniform = s.committed_table.iter().enumerate().filter(|(i, _)| s.layout.plan.is_uniform(*i)).map(|(_, w)| *w);
            s.memory.blind.iter().copied().chain(s.pads.iter().flat_map(|p| p.0.map(|l| l.0))).chain(uniform).collect()
        };
        let (ra, rb) = (random_words(&a), random_words(&b));
        assert_eq!(ra.len(), rb.len());
        assert!(ra.len() > 64);
        assert_eq!(ra.iter().zip(&rb).filter(|(x, y)| x == y).count(), 0, "no random word is shared");
        // A different profile or destination is another stream too.
        let mut rng = XofRng::from_seed([0x5a; 32]);
        let chain = commit_umem_uniform(log_k, a.memory.data.clone(), BinZkProfile::Everyday80, Destination::Chain, &mut rng).unwrap().1;
        assert_ne!(chain.memory.blind, a.memory.blind);
    }
}
