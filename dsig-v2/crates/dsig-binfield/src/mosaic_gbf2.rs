// SPDX-License-Identifier: AGPL-3.0-or-later
//! Characteristic-2 `MosaicPCS` Boolean subcube packing (`2^8..2^22`, general `k_i <= nu`) and
//! `WARP` (`2025/753`) x `Pi_GBF2` (`2026/538`) commitment-free holographic deferred accumulation.
//!
//! Mirrors Lean `Dsig.Piop.MosaicGbf2Acc` byte-for-byte:
//!
//! 1. **Aligned Power-of-Two `MosaicPCS` Subcube Packing**:
//!    Heterogeneous tables `T_i : {0,1}^{k_i} -> E` of sizes `2^{k_i}` pack into disjoint
//!    `2^{k_i}`-aligned slices `[base_i, base_i + 2^{k_i})` of one binary multilinear table
//!    `G : {0,1}^nu -> E`. Because [`crate::poly::mle_eval`] folds LSB coordinates first, pinning
//!    the high `(nu - k_i)` evaluation coordinates to the Boolean representation of
//!    `prefix_i = base_i >> k_i` yields `G(r || s_i) = T_i(r)` with **zero adapter sumcheck**.
//!
//! 2. **`WARP` x `Pi_GBF2` Commitment-Free Deferred Accumulation**:
//!    Internal nodes fold `K` child claims into [`DeferredAccState`] via a commitment-free
//!    `Pi_GBF2` sumcheck (`0` internal codeword openings, `0` committed structure-matrix
//!    evaluations), while [`DeferredAccState::decide_root_flush`] flushes `claims_root = []` and
//!    rejects any invalid folded evaluation or structure equation.

use crate::ext::ChallengeField;
use crate::poly::{eq_table, mle_eval};
use crate::transcript::BinTranscript;

/// 8-byte wire magic `"MOSDESC1"` matching `Dsig.Piop.MosaicGbf2Acc.mosDescMagic`.
pub const MOSAIC_DESC_MAGIC: &[u8; 8] = b"MOSDESC1";

/// Minimum deployable Mosaic table log2 size (`2^8`).
pub const MOSAIC_MIN_DEPLOYABLE_LOG_SIZE: u32 = 8;

/// Maximum deployable Mosaic table log2 size (`2^22`).
pub const MOSAIC_MAX_DEPLOYABLE_LOG_SIZE: u32 = 22;

/// Maximum supported global multilinear variable count (`2^30` entries).
pub const MOSAIC_MAX_TOTAL_VARS: u32 = 30;

/// Errors returned by `MosaicPCS` packing, projection, and `WARP` x `Pi_GBF2` accumulation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MosaicError {
    InvalidDescriptor,
    UnknownTableId(u32),
    TableSizeMismatch { table_id: u32, expected: usize, got: usize },
    GlobalSizeMismatch { expected: usize, got: usize },
    PointDimensionMismatch { expected: usize, got: usize },
    OverlappingSubcubes { first: u32, second: u32 },
    EmptyBatch,
    SumcheckMismatch { round: usize },
    FinalClaimMismatch,
}

/// One aligned Boolean subcube slot inside a `2^{total_vars}` `MosaicPCS` multilinear commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MosaicSubcubeSlot {
    pub table_id: u32,
    pub log_size: u32,
    pub base_offset: u64,
}

impl MosaicSubcubeSlot {
    /// Number of entries `2^{log_size}` occupied by this slot.
    #[inline]
    pub const fn size(&self) -> usize {
        1usize << self.log_size
    }

    /// Prefix index `base_offset / 2^{log_size}` identifying the pinned Boolean suffix.
    #[inline]
    pub const fn prefix_idx(&self) -> u64 {
        self.base_offset >> self.log_size
    }

    /// Whether `log_size` lies in the deployable `2^8..=2^22` Mosaic band.
    #[inline]
    pub const fn in_deployable_range(&self) -> bool {
        self.log_size >= MOSAIC_MIN_DEPLOYABLE_LOG_SIZE
            && self.log_size <= MOSAIC_MAX_DEPLOYABLE_LOG_SIZE
    }

    /// Decidable alignment and bounds check inside `{0,1}^{total_vars}` (Lean `validIn`).
    #[inline]
    pub const fn valid_in(&self, total_vars: u32) -> bool {
        if self.log_size > total_vars || total_vars > MOSAIC_MAX_TOTAL_VARS {
            return false;
        }
        let sz = 1u64 << self.log_size;
        let total = 1u64 << total_vars;
        (self.base_offset & (sz - 1)) == 0
            && match self.base_offset.checked_add(sz) {
                Some(end) => end <= total,
                None => false,
            }
    }

    /// Interval disjointness against another subcube slot (Lean `MosaicSubcubeSlot.disjoint`).
    #[inline]
    pub const fn disjoint(&self, other: &Self) -> bool {
        let s_end = self.base_offset.saturating_add(1u64 << self.log_size);
        let o_end = other.base_offset.saturating_add(1u64 << other.log_size);
        s_end <= other.base_offset || o_end <= self.base_offset
    }

    /// Pinned `(total_vars - log_size)` LSB-first Boolean suffix coordinates in `E`
    /// (Lean `MosaicSubcubeSlot.suffixPoint`).
    pub fn suffix_point<E: ChallengeField>(&self, total_vars: u32) -> Vec<E> {
        debug_assert!(self.log_size <= total_vars);
        let d = (total_vars - self.log_size) as usize;
        let mut idx = self.prefix_idx();
        let mut out = Vec::with_capacity(d);
        for _ in 0..d {
            out.push(if (idx & 1) == 1 { E::ONE } else { E::ZERO });
            idx >>= 1;
        }
        out
    }
}

/// Complete `MosaicPCS` subcube layout descriptor over `{0,1}^{total_vars}`
/// (Lean `Dsig.Piop.MosaicGbf2Acc.MosaicSubcubeDesc`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MosaicSubcubeDesc {
    pub total_vars: u32,
    pub slots: Vec<MosaicSubcubeSlot>,
}

fn ceil_log2_u64(n: u64) -> u32 {
    let m = n.max(1);
    for acc in 0..=32u32 {
        if m <= (1u64 << acc) {
            return acc;
        }
    }
    32
}

impl MosaicSubcubeDesc {
    /// Canonical largest-first power-of-two subcube packer matching Lean `packMosaicLayout`:
    /// sorts `(table_id, log_size)` descending by `log_size` (ties broken ascending by `table_id`),
    /// assigns contiguous `2^{log_size}`-aligned offsets, and sets `total_vars = ceil_log2(total)`.
    pub fn pack_layout(specs: &[(u32, u32)]) -> Self {
        let mut sorted: Vec<(u32, u32)> = specs.to_vec();
        sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut slots = Vec::with_capacity(sorted.len());
        let mut off = 0u64;
        for (tid, k) in sorted {
            slots.push(MosaicSubcubeSlot {
                table_id: tid,
                log_size: k,
                base_offset: off,
            });
            off = off.saturating_add(1u64 << k);
        }
        Self {
            total_vars: ceil_log2_u64(off.max(1)),
            slots,
        }
    }

    /// Validate non-emptiness, variable cap, per-slot alignment/bounds, unique `table_id`s,
    /// and pairwise interval disjointness (Lean `MosaicSubcubeDesc.valid`).
    pub fn valid(&self) -> bool {
        if self.slots.is_empty() || self.total_vars > MOSAIC_MAX_TOTAL_VARS {
            return false;
        }
        if !self.slots.iter().all(|s| s.valid_in(self.total_vars)) {
            return false;
        }
        for (i, a) in self.slots.iter().enumerate() {
            for b in &self.slots[i + 1..] {
                if a.table_id == b.table_id || !a.disjoint(b) {
                    return false;
                }
            }
        }
        true
    }

    /// Whether every slot lies in the deployable `2^8..=2^22` Mosaic band.
    pub fn all_in_deployable_range(&self) -> bool {
        self.slots.iter().all(MosaicSubcubeSlot::in_deployable_range)
    }

    /// Find the slot assigned to `table_id`.
    pub fn find_slot(&self, table_id: u32) -> Option<&MosaicSubcubeSlot> {
        self.slots.iter().find(|s| s.table_id == table_id)
    }

    /// Canonical self-delimiting binary encoding `"MOSDESC1"` (`16 + 16 * slots.len()` bytes),
    /// bit-for-bit identical to Lean `encodeMosaicSubcubeDesc`.
    pub fn encode_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + 16 * self.slots.len());
        out.extend_from_slice(MOSAIC_DESC_MAGIC);
        out.extend_from_slice(&self.total_vars.to_le_bytes());
        out.extend_from_slice(&(self.slots.len() as u32).to_le_bytes());
        for s in &self.slots {
            out.extend_from_slice(&s.table_id.to_le_bytes());
            out.extend_from_slice(&s.log_size.to_le_bytes());
            out.extend_from_slice(&s.base_offset.to_le_bytes());
        }
        out
    }

    /// Self-delimiting prefix decoder returning `(desc, remaining_tail)`, matching
    /// Lean `decodeMosaicSubcubeDescPrefix`.
    pub fn decode_prefix(bytes: &[u8]) -> Option<(Self, &[u8])> {
        if bytes.len() < 16 || &bytes[..8] != MOSAIC_DESC_MAGIC {
            return None;
        }
        let total_vars = u32::from_le_bytes(bytes[8..12].try_into().ok()?);
        let count = u32::from_le_bytes(bytes[12..16].try_into().ok()?) as usize;
        let needed = 16usize.checked_add(count.checked_mul(16)?)?;
        if bytes.len() < needed {
            return None;
        }
        let mut slots = Vec::with_capacity(count);
        for i in 0..count {
            let base = 16 + 16 * i;
            let table_id = u32::from_le_bytes(bytes[base..base + 4].try_into().ok()?);
            let log_size = u32::from_le_bytes(bytes[base + 4..base + 8].try_into().ok()?);
            let base_offset = u64::from_le_bytes(bytes[base + 8..base + 16].try_into().ok()?);
            slots.push(MosaicSubcubeSlot {
                table_id,
                log_size,
                base_offset,
            });
        }
        Some((Self { total_vars, slots }, &bytes[needed..]))
    }

    /// Exact decoder consuming the entire slice (Lean `decodeMosaicSubcubeDesc`).
    pub fn decode_bytes(bytes: &[u8]) -> Option<Self> {
        let (desc, rest) = Self::decode_prefix(bytes)?;
        if rest.is_empty() { Some(desc) } else { None }
    }

    /// Assemble one global `2^{total_vars}` multilinear table `G` from per-table slices.
    pub fn assemble_table<E: ChallengeField>(
        &self,
        tables: &[(u32, &[E])],
    ) -> Result<Vec<E>, MosaicError> {
        if !self.valid() {
            return Err(MosaicError::InvalidDescriptor);
        }
        let mut global = vec![E::ZERO; 1usize << self.total_vars];
        for slot in &self.slots {
            let (_, slice) = tables
                .iter()
                .find(|(tid, _)| *tid == slot.table_id)
                .ok_or(MosaicError::UnknownTableId(slot.table_id))?;
            let expected = slot.size();
            if slice.len() != expected {
                return Err(MosaicError::TableSizeMismatch {
                    table_id: slot.table_id,
                    expected,
                    got: slice.len(),
                });
            }
            let start = slot.base_offset as usize;
            global[start..start + expected].copy_from_slice(slice);
        }
        Ok(global)
    }

    /// Extract the subcube slice for `table_id` from a global `2^{total_vars}` table `G`.
    pub fn extract_slice<'a, E>(
        &self,
        global: &'a [E],
        table_id: u32,
    ) -> Result<&'a [E], MosaicError> {
        if !self.valid() {
            return Err(MosaicError::InvalidDescriptor);
        }
        let expected_global = 1usize << self.total_vars;
        if global.len() != expected_global {
            return Err(MosaicError::GlobalSizeMismatch {
                expected: expected_global,
                got: global.len(),
            });
        }
        let slot = self
            .find_slot(table_id)
            .ok_or(MosaicError::UnknownTableId(table_id))?;
        let start = slot.base_offset as usize;
        Ok(&global[start..start + slot.size()])
    }

    /// Evaluate table `table_id` at `r` (`r.len() == slot.log_size`) directly through the single
    /// global multilinear commitment `G(r || s_i)` with **zero adapter sumcheck**.
    pub fn eval_subcube<E: ChallengeField>(
        &self,
        global: &[E],
        table_id: u32,
        r: &[E],
    ) -> Result<E, MosaicError> {
        if !self.valid() {
            return Err(MosaicError::InvalidDescriptor);
        }
        let expected_global = 1usize << self.total_vars;
        if global.len() != expected_global {
            return Err(MosaicError::GlobalSizeMismatch {
                expected: expected_global,
                got: global.len(),
            });
        }
        let slot = self
            .find_slot(table_id)
            .ok_or(MosaicError::UnknownTableId(table_id))?;
        let want_dim = slot.log_size as usize;
        if r.len() != want_dim {
            return Err(MosaicError::PointDimensionMismatch {
                expected: want_dim,
                got: r.len(),
            });
        }
        let suffix = slot.suffix_point::<E>(self.total_vars);
        let mut full_point = Vec::with_capacity(self.total_vars as usize);
        full_point.extend_from_slice(r);
        full_point.extend_from_slice(&suffix);
        Ok(mle_eval(global, &full_point))
    }
}

/// One link's outer claim in `WARP` (`2025/753`) x `Pi_GBF2` (`2026/538`) accumulation
/// (Lean `Dsig.Piop.MosaicGbf2Acc.OuterAccClaim`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterAccClaim<E: ChallengeField> {
    pub word_root: [u8; 32],
    pub vk_digest: [u8; 32],
    pub eval_point: Vec<E>,
    pub eval_target: E,
    pub struct_point: Vec<E>,
    pub gbf_struct_target: E,
    pub step_rbr_charge: u64,
}

/// Reduced multilinear evaluation obligations produced by [`verify_gbf2_batch_fold`] that must be
/// discharged against verified commitment / holographic-structure evaluations at `(r_eval_x, r_struct_x)`
/// before [`DeferredAccState::decide_root_flush`] can promote the folded claims
/// (Lean `Dsig.Piop.MosaicGbf2Acc.Gbf2Reduced`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingReducedFold<E: ChallengeField> {
    pub batch_len: usize,
    pub r_eval_x: Vec<E>,
    pub r_eval_k: Vec<E>,
    pub claimed_eval_val: E,
    pub r_struct_x: Vec<E>,
    pub r_struct_k: Vec<E>,
    pub claimed_struct_val: E,
}

/// Deferred accumulator state tracking `claims_root` across internal folds (`0` decider openings)
/// and flushing at the root decider (Lean `Dsig.Piop.MosaicGbf2Acc.DeferredAccState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredAccState<E: ChallengeField> {
    pub phase_count: u64,
    pub rbr_num: u64,
    pub decided: Vec<OuterAccClaim<E>>,
    pub claims_root: Vec<(E, OuterAccClaim<E>)>,
    pub pending_reduced: Vec<PendingReducedFold<E>>,
    pub folded_wit_eval: E,
    pub folded_eval_target: E,
    pub folded_wit_struct: E,
    pub folded_struct_target: E,
    pub last_decider_verdict: Option<bool>,
    pub rejected_batches: u64,
}

impl<E: ChallengeField> Default for DeferredAccState<E> {
    fn default() -> Self {
        Self::new()
    }
}

impl<E: ChallengeField> DeferredAccState<E> {
    /// Empty flushed accumulator state (`claims_root = []`).
    pub fn new() -> Self {
        Self {
            phase_count: 0,
            rbr_num: 0,
            decided: Vec::new(),
            claims_root: Vec::new(),
            pending_reduced: Vec::new(),
            folded_wit_eval: E::ZERO,
            folded_eval_target: E::ZERO,
            folded_wit_struct: E::ZERO,
            folded_struct_target: E::ZERO,
            last_decider_verdict: None,
            rejected_batches: 0,
        }
    }

    /// Whether the accumulator is currently flushed (`IsFlushedAccState`).
    pub fn is_flushed(&self) -> bool {
        self.claims_root.is_empty()
            && self.pending_reduced.is_empty()
            && self.folded_wit_eval == E::ZERO
            && self.folded_eval_target == E::ZERO
            && self.folded_wit_struct == E::ZERO
            && self.folded_struct_target == E::ZERO
    }

    /// Root decider algebraic equation check (`deciderChecksPass`), requiring every reduced
    /// [`PendingReducedFold`] obligation from [`verify_gbf2_batch_fold`] to have been discharged.
    pub fn decider_checks_pass(&self) -> bool {
        self.pending_reduced.is_empty()
            && self.folded_wit_eval == self.folded_eval_target
            && self.folded_wit_struct == self.folded_struct_target
    }

    /// Fold one child claim at challenge `gamma` with `0` codeword/structure openings
    /// (`AccOp.fold`).
    pub fn fold_step(&mut self, gamma: E, claim: OuterAccClaim<E>, eval_wit: E, struct_wit: E) {
        self.phase_count += 1;
        self.rbr_num += claim.step_rbr_charge;
        self.folded_wit_eval += gamma * eval_wit;
        self.folded_eval_target += gamma * claim.eval_target;
        self.folded_wit_struct += gamma * struct_wit;
        self.folded_struct_target += gamma * claim.gbf_struct_target;
        self.claims_root.push((gamma, claim));
    }

    /// Discharge the oldest [`PendingReducedFold`] obligation using PCS-verified witness evaluations
    /// `opened_eval_at_r[k] = T_eval_k(r_eval_x)` and verified structure evaluations
    /// `opened_struct_at_r[k] = T_struct_k(r_struct_x)` (Lean `AccOp.discharge`,
    /// `Gbf2Reduced.dischargedBy`; `discharge_is_stack_eval` says what the check then gives).
    /// The state takes the openings as given: that they are openings of the claims' `word_root`
    /// and `vk_digest` is the caller's to verify before this call.
    pub fn discharge_next_reduced_fold(
        &mut self,
        opened_eval_at_r: &[E],
        opened_struct_at_r: &[E],
    ) -> Result<(), MosaicError> {
        let Some(ob) = self.pending_reduced.first() else {
            return Err(MosaicError::EmptyBatch);
        };
        if opened_eval_at_r.len() != ob.batch_len || opened_struct_at_r.len() != ob.batch_len {
            return Err(MosaicError::GlobalSizeMismatch {
                expected: ob.batch_len,
                got: opened_eval_at_r.len(),
            });
        }
        let eq_k_eval = eq_table(&ob.r_eval_k);
        let eq_k_struct = eq_table(&ob.r_struct_k);
        let mut got_eval = E::ZERO;
        let mut got_struct = E::ZERO;
        for k in 0..ob.batch_len {
            got_eval += eq_k_eval[k] * opened_eval_at_r[k];
            got_struct += eq_k_struct[k] * opened_struct_at_r[k];
        }
        if got_eval != ob.claimed_eval_val || got_struct != ob.claimed_struct_val {
            return Err(MosaicError::FinalClaimMismatch);
        }
        self.pending_reduced.remove(0);
        Ok(())
    }

    /// Execute the one-shot root decider flush (`AccOp.decideRoot`), flushing `claims_root` and
    /// `pending_reduced` to empty and promoting pending claims into `decided` strictly when
    /// `decider_checks_pass()`.
    pub fn decide_root_flush(&mut self) -> bool {
        let ok = self.decider_checks_pass();
        let pending = core::mem::take(&mut self.claims_root);
        self.pending_reduced.clear();
        self.folded_wit_eval = E::ZERO;
        self.folded_eval_target = E::ZERO;
        self.folded_wit_struct = E::ZERO;
        self.folded_struct_target = E::ZERO;
        if ok {
            self.decided.extend(pending.into_iter().map(|(_, cl)| cl));
            self.last_decider_verdict = Some(true);
        } else {
            self.rejected_batches += 1;
            self.last_decider_verdict = Some(false);
        }
        ok
    }
}

/// Commitment-free `Pi_GBF2` (`2026/538`) holographic batch-folding proof for `K` child claims
/// (`0` internal codeword openings, `0` committed structure-matrix openings).
///
/// Folds `K` multilinear evaluation claims and `K` `Pi_GBF2` holographic structure claims of common
/// arity `(eval_vars, struct_vars)` via a degree-2 `eq`-weighted sumcheck into one reduced
/// `(final_eval_point, final_eval_val)` and `(final_struct_point, final_struct_val)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gbf2BatchFoldProof<E: ChallengeField> {
    /// Per-round `(c0, c2)` degree-2 sumcheck polynomials (`c1 = claim + c0` in char 2)
    /// for the `eval_vars` witness evaluation fold.
    pub eval_sumcheck: Vec<(E, E)>,
    /// Folded witness table evaluation at `final_eval_point`.
    pub final_eval_val: E,
    /// Per-round `(c0, c2)` degree-2 sumcheck polynomials for the `struct_vars` `Pi_GBF2`
    /// commitment-free structure fold.
    pub struct_sumcheck: Vec<(E, E)>,
    /// Folded `Pi_GBF2` structure evaluation at `final_struct_point`.
    pub final_struct_val: E,
}

fn absorb_batch_header(
    tr: &mut BinTranscript,
    claim_count: usize,
    eval_vars: usize,
    struct_vars: usize,
) {
    tr.absorb_count(b"gbf2_claim_count", claim_count);
    tr.absorb_count(b"gbf2_eval_vars", eval_vars);
    tr.absorb_count(b"gbf2_struct_vars", struct_vars);
}

fn absorb_claim<E: ChallengeField>(tr: &mut BinTranscript, cl: &OuterAccClaim<E>) {
    let mut words = [0u64; 8];
    for i in 0..4 {
        words[i] = u64::from_le_bytes(cl.word_root[8 * i..8 * (i + 1)].try_into().unwrap());
        words[4 + i] = u64::from_le_bytes(cl.vk_digest[8 * i..8 * (i + 1)].try_into().unwrap());
    }
    tr.absorb_words(b"claim_roots", &words);
    tr.absorb_ext(b"eval_pt", &cl.eval_point);
    tr.absorb_ext(b"eval_tgt", core::slice::from_ref(&cl.eval_target));
    tr.absorb_ext(b"struct_pt", &cl.struct_point);
    tr.absorb_ext(b"struct_tgt", core::slice::from_ref(&cl.gbf_struct_target));
    tr.absorb_word(b"rbr_charge", cl.step_rbr_charge);
}

/// Run a degree-2 product sumcheck over characteristic-2 `sum_{x in {0,1}^n} A(x) * B(x)`
/// emitting `(c0, c2)` per round (`c0 = p(0)`, `c2 = leading coeff`, `p(1) = claim + c0`).
fn prove_deg2_sumcheck<E: ChallengeField>(
    tr: &mut BinTranscript,
    mut a: Vec<E>,
    mut b: Vec<E>,
    vars: usize,
) -> (Vec<(E, E)>, E) {
    debug_assert_eq!(a.len(), 1usize << vars);
    debug_assert_eq!(b.len(), 1usize << vars);
    let mut rounds = Vec::with_capacity(vars);
    for _ in 0..vars {
        let [c0, c2] = dsig_field::sumcheck::quadratic_message(&a, &b);
        tr.absorb_ext(b"sc_round", &[c0, c2]);
        let r: E = tr.challenge_field();
        rounds.push((c0, c2));
        // Release each input before allocating the other folded table.
        a = crate::poly::fold(&a, r);
        b = crate::poly::fold(&b, r);
    }
    tr.absorb_ext(b"sc_final", &a[..1]);
    (rounds, a[0])
}

/// Replay and verify a characteristic-2 degree-2 `(c0, c2)` sumcheck against initial `claim`.
fn verify_deg2_sumcheck<E: ChallengeField>(
    tr: &mut BinTranscript,
    mut claim: E,
    rounds: &[(E, E)],
    final_a: E,
) -> Result<(Vec<E>, E), MosaicError> {
    let mut r_out = Vec::with_capacity(rounds.len());
    for &(c0, c2) in rounds {
        tr.absorb_ext(b"sc_round", &[c0, c2]);
        let r: E = tr.challenge_field();
        // In characteristic 2: p(X) = c0 + c1*X + c2*X^2 with p(0) + p(1) = c1 + c2 = claim,
        // so c1 = claim + c2, and p(r) = c0 + (claim + c2)*r + c2*r^2.
        let c1 = claim + c2;
        claim = c0 + r * (c1 + r * c2);
        r_out.push(r);
    }
    tr.absorb_ext(b"sc_final", core::slice::from_ref(&final_a));
    Ok((r_out, claim))
}

/// Prove a commitment-free `WARP` x `Pi_GBF2` internal fold of `K` child claims (`0` internal
/// codeword openings, `0` committed structure-matrix openings).
pub fn prove_gbf2_batch_fold<E: ChallengeField>(
    tr: &mut BinTranscript,
    claims: &[OuterAccClaim<E>],
    eval_tables: &[Vec<E>],
    struct_tables: &[Vec<E>],
) -> Result<(Gbf2BatchFoldProof<E>, Vec<E>), MosaicError> {
    if claims.is_empty()
        || claims.len() != eval_tables.len()
        || claims.len() != struct_tables.len()
    {
        return Err(MosaicError::EmptyBatch);
    }
    let eval_vars = claims[0].eval_point.len();
    let struct_vars = claims[0].struct_point.len();
    let eval_len = 1usize << eval_vars;
    let struct_len = 1usize << struct_vars;

    absorb_batch_header(tr, claims.len(), eval_vars, struct_vars);
    for (i, cl) in claims.iter().enumerate() {
        if cl.eval_point.len() != eval_vars || cl.struct_point.len() != struct_vars {
            return Err(MosaicError::PointDimensionMismatch {
                expected: eval_vars,
                got: cl.eval_point.len(),
            });
        }
        if eval_tables[i].len() != eval_len || struct_tables[i].len() != struct_len {
            return Err(MosaicError::GlobalSizeMismatch {
                expected: eval_len,
                got: eval_tables[i].len(),
            });
        }
        absorb_claim(tr, cl);
    }

    let gammas: Vec<E> = tr.challenge_fields(claims.len());

    // Stack x in the low bits and the child index in the high bits. Consume
    // the evaluation stack before allocating the structure stack.
    let k_vars = ceil_log2_u64(claims.len() as u64) as usize;
    let mut prove_stack = |tables: &[Vec<E>], vars: usize, point: fn(&OuterAccClaim<E>) -> &[E]| {
        let len = 1usize << vars;
        let padded = len << k_vars;
        let mut values = Vec::with_capacity(padded);
        let mut weights = vec![E::ZERO; padded];
        for (k, cl) in claims.iter().enumerate() {
            values.extend_from_slice(&tables[k]);
            E::scale_into(gammas[k], &eq_table(point(cl)), &mut weights[k * len..(k + 1) * len]);
        }
        values.resize(padded, E::ZERO);
        prove_deg2_sumcheck(tr, values, weights, vars + k_vars)
    };
    let (eval_sumcheck, final_eval_val) = prove_stack(eval_tables, eval_vars, |c| &c.eval_point);
    let (struct_sumcheck, final_struct_val) = prove_stack(struct_tables, struct_vars, |c| &c.struct_point);

    Ok((
        Gbf2BatchFoldProof {
            eval_sumcheck,
            final_eval_val,
            struct_sumcheck,
            final_struct_val,
        },
        gammas,
    ))
}

/// Verify a commitment-free `WARP` x `Pi_GBF2` internal fold of `K` child claims and push the
/// folded claims into `state` (`0` codeword openings, `0` committed structure-matrix openings),
/// with the reduced claim its two sumchecks end at (Lean `buildVerifiedFoldOps`). Every claim
/// field, `step_rbr_charge` included, is absorbed before the first challenge; the claims get
/// one independent challenge each (Lean `gbf2IndependentBatch_badChallenges_le`).
pub fn verify_gbf2_batch_fold<E: ChallengeField>(
    tr: &mut BinTranscript,
    state: &mut DeferredAccState<E>,
    claims: &[OuterAccClaim<E>],
    proof: &Gbf2BatchFoldProof<E>,
) -> Result<Vec<E>, MosaicError> {
    if claims.is_empty() {
        return Err(MosaicError::EmptyBatch);
    }
    let eval_vars = claims[0].eval_point.len();
    let struct_vars = claims[0].struct_point.len();
    let k_vars = ceil_log2_u64(claims.len() as u64) as usize;

    if proof.eval_sumcheck.len() != eval_vars + k_vars
        || proof.struct_sumcheck.len() != struct_vars + k_vars
    {
        return Err(MosaicError::InvalidDescriptor);
    }

    absorb_batch_header(tr, claims.len(), eval_vars, struct_vars);
    for cl in claims {
        if cl.eval_point.len() != eval_vars || cl.struct_point.len() != struct_vars {
            return Err(MosaicError::PointDimensionMismatch {
                expected: eval_vars,
                got: cl.eval_point.len(),
            });
        }
        absorb_claim(tr, cl);
    }

    let gammas: Vec<E> = tr.challenge_fields(claims.len());

    let mut target_eval_sum = E::ZERO;
    let mut target_struct_sum = E::ZERO;
    for (g, cl) in gammas.iter().zip(claims.iter()) {
        target_eval_sum += *g * cl.eval_target;
        target_struct_sum += *g * cl.gbf_struct_target;
    }

    let (r_eval_all, reduced_eval_claim) =
        verify_deg2_sumcheck(tr, target_eval_sum, &proof.eval_sumcheck, proof.final_eval_val)?;
    let (r_struct_all, reduced_struct_claim) = verify_deg2_sumcheck(
        tr,
        target_struct_sum,
        &proof.struct_sumcheck,
        proof.final_struct_val,
    )?;

    // Evaluate the verifier's O(K * vars) closed-form eq kernel at the drawn points:
    let (r_eval_x, r_eval_k) = r_eval_all.split_at(eval_vars);
    let (r_struct_x, r_struct_k) = r_struct_all.split_at(struct_vars);
    let eq_k_eval = eq_table(r_eval_k);
    let eq_k_struct = eq_table(r_struct_k);

    let mut expected_eval_eq = E::ZERO;
    let mut expected_struct_eq = E::ZERO;
    for (k, cl) in claims.iter().enumerate() {
        let mut eq_ex = E::ONE;
        for (a, b) in cl.eval_point.iter().zip(r_eval_x.iter()) {
            eq_ex *= E::ONE + *a + *b;
        }
        expected_eval_eq += gammas[k] * eq_k_eval[k] * eq_ex;

        let mut eq_sx = E::ONE;
        for (a, b) in cl.struct_point.iter().zip(r_struct_x.iter()) {
            eq_sx *= E::ONE + *a + *b;
        }
        expected_struct_eq += gammas[k] * eq_k_struct[k] * eq_sx;
    }

    if proof.final_eval_val * expected_eval_eq != reduced_eval_claim
        || proof.final_struct_val * expected_struct_eq != reduced_struct_claim
    {
        return Err(MosaicError::FinalClaimMismatch);
    }

    // Record all K claims in DeferredAccState together with the reduced evaluation obligation
    // that the root decider MUST discharge against verified codeword / structure openings.
    for (g, cl) in gammas.iter().zip(claims.iter()) {
        state.fold_step(*g, cl.clone(), cl.eval_target, cl.gbf_struct_target);
    }
    state.pending_reduced.push(PendingReducedFold {
        batch_len: claims.len(),
        r_eval_x: r_eval_x.to_vec(),
        r_eval_k: r_eval_k.to_vec(),
        claimed_eval_val: proof.final_eval_val,
        r_struct_x: r_struct_x.to_vec(),
        r_struct_k: r_struct_k.to_vec(),
        claimed_struct_val: proof.final_struct_val,
    });
    Ok(gammas)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext::{BinExt, BinExt192};
    use crate::gf64::GF2_64;

    fn run_mosaic_and_gbf2_suite<E: ChallengeField>() {
        // 1. Deployable 2^8..2^22 layout packing & MOSDESC1 binary roundtrip
        let deployable = MosaicSubcubeDesc::pack_layout(&[(0, 10), (1, 14), (2, 8), (3, 12)]);
        assert!(deployable.valid());
        assert!(deployable.all_in_deployable_range());
        assert_eq!(deployable.total_vars, 15);
        let bytes = deployable.encode_bytes();
        assert_eq!(&bytes[..8], b"MOSDESC1");
        let mut with_tail = bytes.clone();
        with_tail.extend_from_slice(&[0xAA, 0xBB, 0xCC]);
        let (decoded_pref, tail) = MosaicSubcubeDesc::decode_prefix(&with_tail).unwrap();
        assert_eq!(decoded_pref, deployable);
        assert_eq!(tail, &[0xAA, 0xBB, 0xCC]);
        assert_eq!(MosaicSubcubeDesc::decode_bytes(&bytes).unwrap(), deployable);

        // 2. Zero-adapter-sumcheck heterogeneous subcube evaluation
        let small = MosaicSubcubeDesc::pack_layout(&[(10, 2), (20, 4), (30, 3)]);
        assert!(small.valid());
        assert_eq!(small.total_vars, 5); // 16 + 8 + 4 = 28 <= 32
        let t10: Vec<E> = (0..4).map(|i| E::from_gf64(GF2_64(100 + i as u64))).collect();
        let t20: Vec<E> = (0..16).map(|i| E::from_gf64(GF2_64(200 + 3 * i as u64))).collect();
        let t30: Vec<E> = (0..8).map(|i| E::from_gf64(GF2_64(300 + 7 * i as u64))).collect();

        let global = small
            .assemble_table(&[(10, &t10), (20, &t20), (30, &t30)])
            .unwrap();
        assert_eq!(global.len(), 32);
        assert_eq!(small.extract_slice(&global, 10).unwrap(), &t10[..]);
        assert_eq!(small.extract_slice(&global, 20).unwrap(), &t20[..]);
        assert_eq!(small.extract_slice(&global, 30).unwrap(), &t30[..]);

        let mut tr = BinTranscript::new(b"mosaic-subcube-test");
        let r2: Vec<E> = tr.challenge_fields(2);
        let r4: Vec<E> = tr.challenge_fields(4);
        let r3: Vec<E> = tr.challenge_fields(3);

        assert_eq!(small.eval_subcube(&global, 10, &r2).unwrap(), mle_eval(&t10, &r2));
        assert_eq!(small.eval_subcube(&global, 20, &r4).unwrap(), mle_eval(&t20, &r4));
        assert_eq!(small.eval_subcube(&global, 30, &r3).unwrap(), mle_eval(&t30, &r3));

        // 3. Overlapping subcube prefixes are rejected (#tooth)
        let overlapping = MosaicSubcubeDesc {
            total_vars: 3,
            slots: vec![
                MosaicSubcubeSlot { table_id: 0, log_size: 2, base_offset: 0 },
                MosaicSubcubeSlot { table_id: 1, log_size: 1, base_offset: 0 },
            ],
        };
        assert!(!overlapping.valid());

        // 4. WARP x Pi_GBF2 commitment-free K-claim folding & root decider flush
        let eval_tables: Vec<Vec<E>> = (0..3)
            .map(|k| (0..8).map(|i| E::from_gf64(GF2_64((50 * (k + 1) + i) as u64))).collect())
            .collect();
        let struct_tables: Vec<Vec<E>> = (0..3)
            .map(|k| (0..16).map(|i| E::from_gf64(GF2_64((90 * (k + 1) + 5 * i) as u64))).collect())
            .collect();
        let claims: Vec<OuterAccClaim<E>> = (0..3)
            .map(|k| {
                let ep: Vec<E> = tr.challenge_fields(3);
                let sp: Vec<E> = tr.challenge_fields(4);
                OuterAccClaim {
                    word_root: [k as u8 + 1; 32],
                    vk_digest: [0x55; 32],
                    eval_target: mle_eval(&eval_tables[k], &ep),
                    eval_point: ep,
                    gbf_struct_target: mle_eval(&struct_tables[k], &sp),
                    struct_point: sp,
                    step_rbr_charge: 3,
                }
            })
            .collect();

        let mut tp = BinTranscript::new(b"warp-gbf2-fold");
        let (proof, gammas_p) =
            prove_gbf2_batch_fold(&mut tp, &claims, &eval_tables, &struct_tables).unwrap();

        let mut tv = BinTranscript::new(b"warp-gbf2-fold");
        let mut acc = DeferredAccState::<E>::new();
        assert!(acc.is_flushed());
        let gammas_v = verify_gbf2_batch_fold(&mut tv, &mut acc, &claims, &proof).unwrap();
        assert_eq!(gammas_p, gammas_v);
        assert_eq!(acc.phase_count, 3);
        assert_eq!(acc.rbr_num, 9);
        assert_eq!(acc.claims_root.len(), 3);
        assert_eq!(acc.pending_reduced.len(), 1);
        assert!(acc.decided.is_empty());

        // Root decider discharges the reduced point obligation against the committed tables,
        // then flushes claims_root and promotes all 3 claims.
        let r_ex = acc.pending_reduced[0].r_eval_x.clone();
        let r_sx = acc.pending_reduced[0].r_struct_x.clone();
        let opened_evals: Vec<E> = eval_tables.iter().map(|t| mle_eval(t, &r_ex)).collect();
        let opened_structs: Vec<E> = struct_tables.iter().map(|t| mle_eval(t, &r_sx)).collect();
        acc.discharge_next_reduced_fold(&opened_evals, &opened_structs)
            .unwrap();
        assert!(acc.decide_root_flush());
        assert!(acc.is_flushed());
        assert_eq!(acc.last_decider_verdict, Some(true));
        assert_eq!(acc.decided, claims);

        // Tampered proof is rejected by verify_gbf2_batch_fold
        let mut bad_proof = proof.clone();
        bad_proof.final_struct_val += E::ONE;
        let mut tv_bad = BinTranscript::new(b"warp-gbf2-fold");
        let mut acc_bad = DeferredAccState::<E>::new();
        assert!(verify_gbf2_batch_fold(&mut tv_bad, &mut acc_bad, &claims, &bad_proof).is_err());

        // Dishonest folded witness in DeferredAccState is rejected by decide_root_flush (#tooth)
        acc_bad.fold_step(E::ONE, claims[0].clone(), claims[0].eval_target + E::ONE, claims[0].gbf_struct_target);
        assert!(!acc_bad.decide_root_flush());
        assert!(acc_bad.is_flushed());
        assert_eq!(acc_bad.last_decider_verdict, Some(false));
        assert_eq!(acc_bad.rejected_batches, 1);
        assert!(acc_bad.decided.is_empty());

        // 5. Fiat-Shamir domain separation across variable-length point arities (#tooth):
        //    Two claims with identical concatenated field-element sequences `[x0, x1, x2, x3, x4, x5, x6, x7]`
        //    split as `(eval_vars = 4, struct_vars = 2)` vs `(eval_vars = 2, struct_vars = 4)` MUST draw
        //    distinct batching challenges on BinTranscript (which absorbs no labels or slice lengths).
        let words8: Vec<E> = (1..=8).map(|i| E::from_gf64(GF2_64(0x9E37 * i))).collect();
        let cl_4_2 = OuterAccClaim {
            word_root: [0x11; 32],
            vk_digest: [0x22; 32],
            eval_point: vec![words8[0], words8[1], words8[2], words8[3]],
            eval_target: words8[4],
            struct_point: vec![words8[5], words8[6]],
            gbf_struct_target: words8[7],
            step_rbr_charge: 1,
        };
        let cl_2_4 = OuterAccClaim {
            word_root: [0x11; 32],
            vk_digest: [0x22; 32],
            eval_point: vec![words8[0], words8[1]],
            eval_target: words8[2],
            struct_point: vec![words8[3], words8[4], words8[5], words8[6]],
            gbf_struct_target: words8[7],
            step_rbr_charge: 1,
        };
        let mut t_a = BinTranscript::new(b"gbf2-arity-sep");
        absorb_batch_header(&mut t_a, 1, 4, 2);
        absorb_claim(&mut t_a, &cl_4_2);
        let g_a: E = t_a.challenge_field();

        let mut t_b = BinTranscript::new(b"gbf2-arity-sep");
        absorb_batch_header(&mut t_b, 1, 2, 4);
        absorb_claim(&mut t_b, &cl_2_4);
        let g_b: E = t_b.challenge_field();
        assert_ne!(g_a, g_b, "shifted (eval_vars, struct_vars) must not collide in BinTranscript");

        // 6. Forged OuterAccClaim proved over uncommitted fake tables CANNOT pass decide_root_flush (#tooth):
        let fake_tables: Vec<Vec<E>> = (0..3)
            .map(|k| (0..8).map(|i| E::from_gf64(GF2_64((999 * (k + 1) + i) as u64))).collect())
            .collect();
        let forged_claims: Vec<OuterAccClaim<E>> = claims
            .iter()
            .enumerate()
            .map(|(k, cl)| OuterAccClaim {
                eval_target: mle_eval(&fake_tables[k], &cl.eval_point),
                ..cl.clone()
            })
            .collect();
        let (forged_fold_proof, _) = prove_gbf2_batch_fold(
            &mut BinTranscript::new(b"warp-gbf2-forged"),
            &forged_claims,
            &fake_tables,
            &struct_tables,
        )
        .unwrap();

        // 6a. Calling decide_root_flush() without discharging reduced openings MUST reject!
        let mut acc_undischarged = DeferredAccState::<E>::new();
        verify_gbf2_batch_fold(
            &mut BinTranscript::new(b"warp-gbf2-forged"),
            &mut acc_undischarged,
            &forged_claims,
            &forged_fold_proof,
        )
        .unwrap();
        assert!(!acc_undischarged.decide_root_flush());
        assert!(acc_undischarged.decided.is_empty());
        assert_eq!(acc_undischarged.rejected_batches, 1);

        // 6b. Discharging against the real committed tables rejects the forged fold obligation!
        let mut acc_forged = DeferredAccState::<E>::new();
        verify_gbf2_batch_fold(
            &mut BinTranscript::new(b"warp-gbf2-forged"),
            &mut acc_forged,
            &forged_claims,
            &forged_fold_proof,
        )
        .unwrap();
        let r_ex_f = acc_forged.pending_reduced[0].r_eval_x.clone();
        let r_sx_f = acc_forged.pending_reduced[0].r_struct_x.clone();
        let real_evals_f: Vec<E> = eval_tables.iter().map(|t| mle_eval(t, &r_ex_f)).collect();
        let real_structs_f: Vec<E> = struct_tables.iter().map(|t| mle_eval(t, &r_sx_f)).collect();
        assert_eq!(
            acc_forged.discharge_next_reduced_fold(&real_evals_f, &real_structs_f),
            Err(MosaicError::FinalClaimMismatch)
        );
        assert!(!acc_forged.decide_root_flush());
        assert!(acc_forged.decided.is_empty());
    }

    #[test]
    fn mosaic_and_gbf2_over_k192_and_ext320() {
        run_mosaic_and_gbf2_suite::<BinExt192>();
        run_mosaic_and_gbf2_suite::<BinExt>();
    }

    /// `k` true claims on tables of `2^3` and `2^4` entries.
    fn batch<E: ChallengeField>(k: usize) -> (Vec<OuterAccClaim<E>>, Vec<Vec<E>>, Vec<Vec<E>>) {
        let mut tr = BinTranscript::new(b"gbf2-batch-tables");
        tr.absorb_count(b"k", k);
        let evals: Vec<Vec<E>> = (0..k).map(|_| tr.challenge_fields(8)).collect();
        let structs: Vec<Vec<E>> = (0..k).map(|_| tr.challenge_fields(16)).collect();
        let claims = (0..k)
            .map(|i| {
                let ep: Vec<E> = tr.challenge_fields(3);
                let sp: Vec<E> = tr.challenge_fields(4);
                OuterAccClaim {
                    word_root: [i as u8 + 1; 32],
                    vk_digest: [0x55; 32],
                    eval_target: mle_eval(&evals[i], &ep),
                    eval_point: ep,
                    gbf_struct_target: mle_eval(&structs[i], &sp),
                    struct_point: sp,
                    step_rbr_charge: 3,
                }
            })
            .collect();
        (claims, evals, structs)
    }

    /// What a commitment to `evals` and `structs` opens to at the pending reduced points.
    fn openings<E: ChallengeField>(
        acc: &DeferredAccState<E>,
        evals: &[Vec<E>],
        structs: &[Vec<E>],
    ) -> (Vec<E>, Vec<E>) {
        let ob = &acc.pending_reduced[0];
        (
            evals.iter().map(|t| mle_eval(t, &ob.r_eval_x)).collect(),
            structs.iter().map(|t| mle_eval(t, &ob.r_struct_x)).collect(),
        )
    }

    /// Batches of 1, 2, 3 and 5 claims (the last two padded to 4 and 8 children). Every field
    /// of every claim is bound by the fold's challenges, a false claim at any index is refused
    /// by the fold or by the discharge against the tables that are committed, and two claims
    /// false by the same amount do not cancel.
    fn run_batch_lengths<E: ChallengeField>() {
        let prove = |cl: &[OuterAccClaim<E>], ev: &[Vec<E>], st: &[Vec<E>]| {
            prove_gbf2_batch_fold(&mut BinTranscript::new(b"gbf2-len"), cl, ev, st).unwrap().0
        };
        let verify = |cl: &[OuterAccClaim<E>], pf: &Gbf2BatchFoldProof<E>| {
            let mut acc = DeferredAccState::<E>::new();
            verify_gbf2_batch_fold(&mut BinTranscript::new(b"gbf2-len"), &mut acc, cl, pf).map(|_| acc)
        };
        for k in [1usize, 2, 3, 5] {
            let (claims, evals, structs) = batch::<E>(k);
            let proof = prove(&claims, &evals, &structs);
            assert_eq!(proof.eval_sumcheck.len(), 3 + k.next_power_of_two().ilog2() as usize);
            assert_eq!(proof.struct_sumcheck.len(), 4 + k.next_power_of_two().ilog2() as usize);

            let mut acc = verify(&claims, &proof).unwrap();
            assert!(!acc.decider_checks_pass());
            let (oe, os) = openings(&acc, &evals, &structs);
            for j in 0..k {
                let mut bad = oe.clone();
                bad[j] += E::ONE;
                assert_eq!(acc.discharge_next_reduced_fold(&bad, &os), Err(MosaicError::FinalClaimMismatch));
                let mut bad = os.clone();
                bad[j] += E::ONE;
                assert_eq!(acc.discharge_next_reduced_fold(&oe, &bad), Err(MosaicError::FinalClaimMismatch));
                assert!(!acc.decider_checks_pass(), "k {k}: a refused discharge leaves the obligation");
            }
            acc.discharge_next_reduced_fold(&oe, &os).unwrap();
            assert!(acc.decide_root_flush());
            assert_eq!(acc.decided, claims);
            assert_eq!(acc.rbr_num, 3 * k as u64);

            // The statement changed after the proof was made.
            let changes: [fn(&mut OuterAccClaim<E>); 7] = [
                |c| c.word_root[0] ^= 1,
                |c| c.vk_digest[31] ^= 1,
                |c| c.eval_point[0] += E::ONE,
                |c| c.eval_target += E::ONE,
                |c| c.struct_point[3] += E::ONE,
                |c| c.gbf_struct_target += E::ONE,
                |c| c.step_rbr_charge += 1,
            ];
            for j in 0..k {
                for (field, change) in changes.iter().enumerate() {
                    let mut other = claims.clone();
                    change(&mut other[j]);
                    assert!(verify(&other, &proof).is_err(), "k {k}, claim {j}, field {field}");
                }
            }
            if k >= 2 {
                assert!(verify(&claims[..k - 1], &proof).is_err(), "k {k}: a claim left out");
                let mut swapped = claims.clone();
                swapped.swap(0, 1);
                assert!(verify(&swapped, &proof).is_err(), "k {k}: two claims exchanged");
            }

            // One false claim.
            for j in 0..k {
                for witness_side in [true, false] {
                    let mut lie = claims.clone();
                    let (mut fake_e, mut fake_s) = (evals.clone(), structs.clone());
                    // A table with one added to every entry has the claimed value plus one.
                    if witness_side {
                        lie[j].eval_target += E::ONE;
                        fake_e[j].iter_mut().for_each(|x| *x += E::ONE);
                    } else {
                        lie[j].gbf_struct_target += E::ONE;
                        fake_s[j].iter_mut().for_each(|x| *x += E::ONE);
                    }
                    // Proved from the committed tables, the sumcheck does not close.
                    let pf = prove(&lie, &evals, &structs);
                    assert!(verify(&lie, &pf).is_err(), "k {k}, false claim {j}");
                    // Proved from tables that have the claimed values, the fold verifies and
                    // the committed tables do not open to its reduced value.
                    let pf = prove(&lie, &fake_e, &fake_s);
                    let mut acc = verify(&lie, &pf).unwrap();
                    let (oe, os) = openings(&acc, &evals, &structs);
                    assert_eq!(
                        acc.discharge_next_reduced_fold(&oe, &os),
                        Err(MosaicError::FinalClaimMismatch),
                        "k {k}, false claim {j}"
                    );
                    assert!(!acc.decide_root_flush());
                    assert!(acc.decided.is_empty());
                    assert_eq!(acc.last_decider_verdict, Some(false));
                }
            }
            // Two claims false by the same amount: equal weights would cancel them.
            if k >= 2 {
                let mut lie = claims.clone();
                lie[0].eval_target += E::ONE;
                lie[1].eval_target += E::ONE;
                let pf = prove(&lie, &evals, &structs);
                assert!(verify(&lie, &pf).is_err(), "k {k}: equal errors");
            }
        }
    }

    #[test]
    fn gbf2_batch_lengths_bind_every_claim_and_refuse_a_false_one() {
        run_batch_lengths::<BinExt192>();
        run_batch_lengths::<BinExt>();
    }
}
