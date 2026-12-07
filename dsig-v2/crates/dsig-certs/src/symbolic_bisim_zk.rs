//! Zero-knowledge `ZkSlab` upgrade gate for symbolic 64-bit `BisimUpTo` stateful refinements
//! (`new_vk <=_f floor_spec`) with ready-exit liveness (`VC_Exit_Live`).
//!
//! Mirrors the kernel-checked Lean 4 module `Dsig.Coalgebra.SymbolicBisimUpTo`:
//! * A 1-word 64-bit floor vault (`state = [bal]`, spend cap `floor_limit`, overflow-free deposit,
//!   unconditional emergency `Exit`) is refactored into a 2-word 64-bit split vault
//!   (`state = [hot, cold]`, private cap `new_limit <= floor_limit`, coupling invariant
//!   `hot + cold == bal` with no 64-bit wraparound, internal `cold -> hot` rebalancing, and live
//!   `Exit` draining `hot + cold` to `(0, 0)`).
//! * [`prove_symbolic_upgrade_gate`] proves possession of a private upgraded policy parameter
//!   `new_limit`, refactored initial state `(init_hot, init_cold)`, ready-exit liveness flag
//!   `exit_live = 1`, 256-bit commitment salt, and stateful transition / coupling witness rows
//!   satisfying every 64-bit refinement & `VC_Exit_Live` invariant inside one hiding
//!   [`ZkSlabProver`] (`WordAndZkCo` + 12-round `TurboSHAKE12` sponge + `WiringZk`).
//! * [`verify_symbolic_upgrade_gate`] verifies the proof against the public floor specification
//!   `(floor_limit, init_old_bal, num_rows, upgrade_commit)` bound pre-challenge into the
//!   Fiat–Shamir transcript, without learning `new_limit`, `init_hot`, `init_cold`, `salt`, or any
//!   private transition row.

use dsig_binfield::BinTranscript;
use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{TurboShake12OneBlock, word_system_satisfied};
use dsig_slab::layout::Layout;
use dsig_slab::wiring::{Wiring, WiringError, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordOpsError, WordSystem};
use dsig_slab::zk::{
    ZkCoProver, ZkPcsMode, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier,
};

/// 16-byte word-aligned ASCII prefix for the 50-byte `TurboShake12` upgrade VK commitment.
pub const UPGRADE_COMMIT_DOMAIN_TAG: &[u8] = b"SYM_BISIM_UPG_V1";
/// RFC 9861 `TurboSHAKE256` domain byte for upgrade commitments.
pub const UPGRADE_COMMIT_DOMAIN_BYTE: u8 = 0x1F;
/// Salt width in bytes (`256` bits).
pub const UPGRADE_SALT_BYTES: usize = 32;
/// Commitment digest width in bytes (`400` bits = `50` bytes).
pub const UPGRADE_COMMIT_BYTES: usize = DIGEST_BYTES;

const GATE_STATEMENT_TAG: &[u8] = b"dsig-certs/symbolic-bisim-upgrade-gate/v1";
const GATE_TRANSCRIPT_TAG: &[u8] = b"dsig-certs/symbolic-bisim-upgrade-transcript/v1";
const HEADER_WORDS: usize = 8;
const ROW_STRIDE: usize = 25;

/// Operations of the 64-bit stateful vault `WordMachine` (mirroring `Dsig.Coalgebra.SymbolicBisimUpTo`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaultOp {
    /// Deposit `amt` into the vault (strictly guarded against 64-bit wraparound).
    Deposit(u64),
    /// Spend `amt` subject to `amt <= limit` and balance availability.
    Spend(u64),
    /// Move `amt` from `cold` to `hot` while preserving `hot + cold == bal`.
    Rebalance(u64),
    /// Unconditional full withdrawal draining `hot + cold` to `(0, 0)` (`VC_Exit_Live`).
    Exit,
}

/// Exact Rust mirror of `Dsig.Coalgebra.oldVaultStep`.
pub fn old_vault_step(limit: u64, bal: u64, op: VaultOp) -> Option<(u64, [u64; 3])> {
    match op {
        VaultOp::Deposit(amt) => {
            let bal_next = bal.checked_add(amt)?;
            Some((bal_next, [0, amt, bal_next]))
        }
        VaultOp::Spend(amt) => {
            if amt > limit {
                return None;
            }
            let bal_next = bal.checked_sub(amt)?;
            Some((bal_next, [1, amt, bal_next]))
        }
        VaultOp::Rebalance(_) => Some((bal, [2, 0, bal])),
        VaultOp::Exit => Some((0, [3, bal, 0])),
    }
}

/// Exact Rust mirror of `Dsig.Coalgebra.splitVaultStep`.
pub fn split_vault_step(
    limit: u64,
    hot: u64,
    cold: u64,
    op: VaultOp,
) -> Option<((u64, u64), [u64; 3])> {
    let total = hot.checked_add(cold)?;
    match op {
        VaultOp::Deposit(amt) => {
            let total_next = total.checked_add(amt)?;
            let cold_next = cold.checked_add(amt)?;
            Some(((hot, cold_next), [0, amt, total_next]))
        }
        VaultOp::Spend(amt) => {
            if amt > limit || amt > hot {
                return None;
            }
            let hot_next = hot - amt;
            let total_next = hot_next.checked_add(cold)?;
            Some(((hot_next, cold), [1, amt, total_next]))
        }
        VaultOp::Rebalance(amt) => {
            let delta = amt.min(cold);
            let hot_next = hot.checked_add(delta)?;
            let cold_next = cold - delta;
            let total_next = hot_next.checked_add(cold_next)?;
            Some(((hot_next, cold_next), [2, 0, total_next]))
        }
        VaultOp::Exit => Some(((0, 0), [3, total, 0])),
    }
}

/// Encode the canonical 80-byte preimage for the upgrade VK commitment:
/// `"SYM_BISIM_UPG_V1" || new_limit (LE) || init_hot (LE) || init_cold (LE) || exit_live (LE) || salt_256`.
pub fn encode_upgrade_commit_preimage(
    new_limit: u64,
    init_hot: u64,
    init_cold: u64,
    exit_live: bool,
    salt_256: &[u8; UPGRADE_SALT_BYTES],
) -> Vec<u8> {
    let mut buf = Vec::with_capacity(UPGRADE_COMMIT_DOMAIN_TAG.len() + 32 + UPGRADE_SALT_BYTES);
    buf.extend_from_slice(UPGRADE_COMMIT_DOMAIN_TAG);
    buf.extend_from_slice(&new_limit.to_le_bytes());
    buf.extend_from_slice(&init_hot.to_le_bytes());
    buf.extend_from_slice(&init_cold.to_le_bytes());
    buf.extend_from_slice(&u64::from(exit_live).to_le_bytes());
    buf.extend_from_slice(salt_256);
    buf
}

/// Compute the 50-byte `TurboShake12` commitment binding the private upgraded policy, refactored
/// initial state, and ready-exit liveness flag.
pub fn compute_upgrade_vk_commit(
    new_limit: u64,
    init_hot: u64,
    init_cold: u64,
    exit_live: bool,
    salt_256: &[u8; UPGRADE_SALT_BYTES],
) -> [u8; UPGRADE_COMMIT_BYTES] {
    let preimage =
        encode_upgrade_commit_preimage(new_limit, init_hot, init_cold, exit_live, salt_256);
    let mut out = [0u8; UPGRADE_COMMIT_BYTES];
    turboshake256(&preimage, UPGRADE_COMMIT_DOMAIN_BYTE, &mut out);
    out
}

/// Public Polis safety-floor specification enforced by the `ZkSlab` upgrade gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolicUpgradeFloorSpec {
    /// Public Polis spend floor cap (`new_limit <= floor_limit`).
    pub floor_limit: u64,
    /// Public initial balance of the floor specification `old` vault.
    pub init_old_bal: u64,
    /// Number of transition / coupling rows verified in the upgrade certificate (`>= 1`).
    pub num_rows: usize,
    /// When `true`, rows form a sequential stateful trace starting from `(init_hot, init_cold)`;
    /// when `false`, row `0` anchors the initial state and subsequent rows check independent
    /// symbolic boundary states.
    pub chain_rows: bool,
    /// Public 50-byte `TurboShake12` commitment to
    /// `(new_limit, init_hot, init_cold, exit_live, salt_256)`.
    pub upgrade_commit: [u8; UPGRADE_COMMIT_BYTES],
    pub profile: BinZkProfile,
    pub mode: ZkPcsMode,
}

/// One private transition / coupling witness row of the upgraded split vault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VaultTransitionWitnessRow {
    pub hot: u64,
    pub cold: u64,
    pub bal_old: u64,
    pub op: VaultOp,
    pub hot_next: u64,
    pub cold_next: u64,
    pub bal_old_next: u64,
}

impl VaultTransitionWitnessRow {
    /// Execute one coupled step on both the upgraded 2-word split vault and the 1-word floor
    /// vault, verifying exact observation parity and returning a valid witness row.
    pub fn execute_coupled(
        new_limit: u64,
        floor_limit: u64,
        hot: u64,
        cold: u64,
        op: VaultOp,
    ) -> Option<Self> {
        let bal_old = hot.checked_add(cold)?;
        let ((hot_next, cold_next), obs_new) = split_vault_step(new_limit, hot, cold, op)?;
        let (bal_old_next, obs_old) = old_vault_step(floor_limit, bal_old, op)?;
        if obs_new != obs_old || hot_next.checked_add(cold_next)? != bal_old_next {
            return None;
        }
        let canon_op = match op {
            VaultOp::Rebalance(amt) => VaultOp::Rebalance(amt.min(cold)),
            other => other,
        };
        Some(Self {
            hot,
            cold,
            bal_old,
            op: canon_op,
            hot_next,
            cold_next,
            bal_old_next,
        })
    }
}

/// Private witness proving `new_vk <=_f floor_spec` and `VC_Exit_Live` in zero knowledge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolicUpgradeWitness {
    pub new_limit: u64,
    pub init_hot: u64,
    pub init_cold: u64,
    /// Must be `true` (`VC_Exit_Live`): dead `step = none` upgrades have `exit_live = false`.
    pub exit_live: bool,
    pub salt_256: [u8; UPGRADE_SALT_BYTES],
    pub rows: Vec<VaultTransitionWitnessRow>,
}

impl SymbolicUpgradeWitness {
    /// Construct an honest chained witness by executing `ops` on the upgraded 2-word split vault
    /// against `(floor_limit, init_hot, init_cold)` with `exit_live = true`.
    pub fn simulate_chained(
        floor_limit: u64,
        new_limit: u64,
        init_hot: u64,
        init_cold: u64,
        salt_256: [u8; UPGRADE_SALT_BYTES],
        ops: &[VaultOp],
    ) -> Result<Self, SymbolicUpgradeError> {
        if new_limit > floor_limit {
            return Err(SymbolicUpgradeError::LimitEscalation);
        }
        if ops.is_empty() {
            return Err(SymbolicUpgradeError::EmptyTransitionTable);
        }
        if init_hot.checked_add(init_cold).is_none() {
            return Err(SymbolicUpgradeError::ArithmeticOverflow);
        }
        let mut hot = init_hot;
        let mut cold = init_cold;
        let mut rows = Vec::with_capacity(ops.len());
        for &op in ops {
            let row = VaultTransitionWitnessRow::execute_coupled(
                new_limit,
                floor_limit,
                hot,
                cold,
                op,
            )
            .ok_or(match op {
                VaultOp::Deposit(_) => SymbolicUpgradeError::ArithmeticOverflow,
                VaultOp::Spend(amt) if amt > new_limit || amt > floor_limit => {
                    SymbolicUpgradeError::LimitEscalation
                }
                _ => SymbolicUpgradeError::TransitionMismatch,
            })?;
            hot = row.hot_next;
            cold = row.cold_next;
            rows.push(row);
        }
        Ok(Self {
            new_limit,
            init_hot,
            init_cold,
            exit_live: true,
            salt_256,
            rows,
        })
    }
}

/// Zero-knowledge `ZkSlab` proof of a valid symbolic 64-bit upgrade certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolicUpgradeGateProof {
    pub gate_proof: WordAndZkProof,
    pub commit_sponge_proof: WordAndZkProof,
    pub wiring_proof: WiringZkProof,
    pub opening: ZkSlabOpening,
}

impl SymbolicUpgradeGateProof {
    pub fn byte_len(&self) -> usize {
        self.gate_proof.byte_len()
            + self.commit_sponge_proof.byte_len()
            + self.wiring_proof.byte_len()
            + self.opening.byte_len()
    }
}

/// Errors produced by symbolic upgrade proving or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymbolicUpgradeError {
    EmptyTransitionTable,
    RowCountMismatch,
    /// `new_limit > floor_limit` or a spend exceeds the cap.
    LimitEscalation,
    /// Dead fund-freezing upgrade (`exit_live == false`) violates `VC_Exit_Live`.
    DeadUpgradeNoExitLiveness,
    /// Initial or intermediate coupling `hot + cold == bal_old` failed.
    CouplingViolation,
    /// 64-bit unsigned addition overflow / wraparound detected.
    ArithmeticOverflow,
    /// Transition post-state or sequential state chain violated.
    TransitionMismatch,
    /// Private `(new_limit, init_hot, init_cold, exit_live, salt)` does not open `spec.upgrade_commit`.
    CommitMismatch,
    /// Internal witness check against the compiled `WordSystem` failed.
    CircuitUnsatisfied,
    WordOps(WordOpsError),
    Wiring(WiringError),
    Slab(ZkSlabError<core::convert::Infallible>),
}

/// Append exact overflow-free 64-bit addition `a + b == sum` (`a + b < 2^64`) in 2 rows.
fn push_u64_add_no_overflow(sys: &mut WordSystem, a: usize, b: usize, sum: usize) {
    let wa = WordLin::word(a);
    let wb = WordLin::word(b);
    let ws = WordLin::word(sum);
    let a_xor_s = wa.xor_with(&ws);
    let b_xor_s = wb.xor_with(&ws);
    let cin = wa.xor_with(&wb).xor_with(&ws);

    let sll1 = |lin: &WordLin| WordLin {
        terms: lin.terms.iter().map(|&(w, _)| (w, ShiftOp::Sll(1))).collect(),
        constant: lin.constant << 1,
    };
    let srl63 = |lin: &WordLin| WordLin {
        terms: lin.terms.iter().map(|&(w, _)| (w, ShiftOp::Srl(63))).collect(),
        constant: lin.constant >> 63,
    };

    // Row 1: `cin == (cout << 1)` enforces `cin_0 = 0` and ripple carries `1..64`.
    sys.push_lin(
        &sll1(&b_xor_s),
        &sll1(&a_xor_s),
        &sll1(&cin).xor_with(&cin),
    );
    // Row 2: `(cout >> 63) == 0` strictly forbids 64-bit wraparound.
    sys.push_lin(&srl63(&b_xor_s), &srl63(&a_xor_s), &srl63(&cin));
}

/// Append exact 64-bit modular (wrapping) addition `a + b == sum (mod 2^64)` without overflow guard.
#[cfg(test)]
fn push_u64_add_wrapping_only(sys: &mut WordSystem, a: usize, b: usize, sum: usize) {
    let wa = WordLin::word(a);
    let wb = WordLin::word(b);
    let ws = WordLin::word(sum);
    let a_xor_s = wa.xor_with(&ws);
    let b_xor_s = wb.xor_with(&ws);
    let cin = wa.xor_with(&wb).xor_with(&ws);

    let sll1 = |lin: &WordLin| WordLin {
        terms: lin.terms.iter().map(|&(w, _)| (w, ShiftOp::Sll(1))).collect(),
        constant: lin.constant << 1,
    };
    sys.push_lin(
        &sll1(&b_xor_s),
        &sll1(&a_xor_s),
        &sll1(&cin).xor_with(&cin),
    );
}

fn push_eq_words(sys: &mut WordSystem, x: usize, y: usize) {
    sys.push_lin(
        &WordLin::zero(),
        &WordLin::zero(),
        &WordLin::word(x).xor_with(&WordLin::word(y)),
    );
}

fn push_masked_eq(sys: &mut WordSystem, mask: usize, x: usize, y: usize) {
    sys.push_lin(
        &WordLin::word(mask),
        &WordLin::word(x).xor_with(&WordLin::word(y)),
        &WordLin::zero(),
    );
}

fn push_masked_zero(sys: &mut WordSystem, mask: usize, x: usize) {
    sys.push_lin(&WordLin::word(mask), &WordLin::word(x), &WordLin::zero());
}

fn push_bool_and_broadcast_mask(sys: &mut WordSystem, flag: usize, mask: usize) {
    // `flag & (!1) == 0` forces `flag in {0, 1}`.
    sys.push_lin(
        &WordLin::word(flag),
        &WordLin::from_const(!1u64),
        &WordLin::zero(),
    );
    // `mask ^ (mask << 1) ^ flag == 0` forces `mask == 0` if `flag == 0`, else `!0u64`.
    sys.push_lin(
        &WordLin::zero(),
        &WordLin::zero(),
        &WordLin::word(mask)
            .xor_with(&WordLin::shifted(mask, ShiftOp::Sll(1)))
            .xor_with(&WordLin::word(flag)),
    );
}

/// Build the 64-bit `WordSystem` enforcing:
/// 1. `new_limit <= floor_limit` (overflow-free),
/// 2. `init_hot + init_cold == init_old_bal` (overflow-free initial coupling),
/// 3. `exit_live == 1` (`VC_Exit_Live`) plus verified exit payout `final_hot + final_cold == final_bal_old`,
/// 4. For every transition row `r in 0..num_rows`:
///    - pre-state & post-state overflow-free coupling `hot + cold == bal_old`,
///    - one-hot operation tag `{Deposit, Spend, Rebalance, Exit}`,
///    - overflow-free deposit (`bal_old + amt < 2^64`),
///    - floor-capped spend (`amt <= new_limit <= floor_limit` and `amt <= hot`),
///    - sum-preserving rebalance (`amt <= cold`, `bal_old_next == bal_old`),
///    - live emergency exit draining `(hot, cold) -> (0, 0)` and `bal_old -> 0`,
///    - row `0` anchored to `(init_hot, init_cold, init_old_bal)` and sequential chaining when `chain_rows`.
pub fn build_upgrade_gate_system(num_rows: usize, chain_rows: bool) -> WordSystem {
    build_upgrade_gate_system_with_flags(num_rows, chain_rows, true, true, true)
}

fn build_upgrade_gate_system_with_flags(
    num_rows: usize,
    chain_rows: bool,
    enforce_limit_floor: bool,
    enforce_deposit_no_overflow: bool,
    enforce_exit_liveness: bool,
) -> WordSystem {
    let total_words = HEADER_WORDS + num_rows * ROW_STRIDE;
    let mut sys = WordSystem::new(total_words);

    let w_floor_limit = 0usize;
    let w_init_old_bal = 1usize;
    let w_new_limit = 2usize;
    let w_limit_slack = 3usize;
    let w_init_hot = 4usize;
    let w_init_cold = 5usize;
    let w_exit_live = 6usize;
    let w_final_exit_payout = 7usize;

    // 1. Policy floor cap: `new_limit + limit_slack == floor_limit` (no 64-bit overflow).
    if enforce_limit_floor {
        push_u64_add_no_overflow(&mut sys, w_new_limit, w_limit_slack, w_floor_limit);
    }

    // 2. Initial coupling invariant: `init_hot + init_cold == init_old_bal` (no 64-bit overflow).
    push_u64_add_no_overflow(&mut sys, w_init_hot, w_init_cold, w_init_old_bal);

    // 3. Ready-exit liveness (`VC_Exit_Live`): `exit_live in {0, 1}` and strictly `== 1`.
    sys.push_lin(
        &WordLin::word(w_exit_live),
        &WordLin::from_const(!1u64),
        &WordLin::zero(),
    );
    if enforce_exit_liveness {
        sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(w_exit_live).xor_with(&WordLin::from_const(1)),
        );
    }

    for r in 0..num_rows {
        let base = HEADER_WORDS + r * ROW_STRIDE;
        let w_hot = base;
        let w_cold = base + 1;
        let w_bal_old = base + 2;
        let w_amt = base + 3;
        let w_hot_next = base + 4;
        let w_cold_next = base + 5;
        let w_bal_old_next = base + 6;
        let w_is_dep = base + 7;
        let w_is_spend = base + 8;
        let w_is_rebal = base + 9;
        let w_is_exit = base + 10;
        let w_m_dep = base + 11;
        let w_m_spend = base + 12;
        let w_m_rebal = base + 13;
        let w_m_exit = base + 14;
        let w_dep_amt = base + 15;
        let w_dep_cold_next = base + 16;
        let w_dep_bal_next = base + 17;
        let w_sp_amt = base + 18;
        let w_sp_limit_slack = base + 19;
        let w_sp_hot_next = base + 20;
        let w_sp_bal_next = base + 21;
        let w_reb_amt = base + 22;
        let w_reb_cold_next = base + 23;
        let w_reb_hot_next = base + 24;

        // Row 0 starts at `(init_hot, init_cold, init_old_bal)`.
        if r == 0 {
            push_eq_words(&mut sys, w_hot, w_init_hot);
            push_eq_words(&mut sys, w_cold, w_init_cold);
            push_eq_words(&mut sys, w_bal_old, w_init_old_bal);
        } else if chain_rows {
            let prev = HEADER_WORDS + (r - 1) * ROW_STRIDE;
            push_eq_words(&mut sys, w_hot, prev + 4);
            push_eq_words(&mut sys, w_cold, prev + 5);
            push_eq_words(&mut sys, w_bal_old, prev + 6);
        }

        // Pre-state and post-state overflow-free coupling invariants.
        push_u64_add_no_overflow(&mut sys, w_hot, w_cold, w_bal_old);
        push_u64_add_no_overflow(&mut sys, w_hot_next, w_cold_next, w_bal_old_next);

        // One-hot selector `{Deposit, Spend, Rebalance, Exit}` and 64-bit broadcast masks.
        push_bool_and_broadcast_mask(&mut sys, w_is_dep, w_m_dep);
        push_bool_and_broadcast_mask(&mut sys, w_is_spend, w_m_spend);
        push_bool_and_broadcast_mask(&mut sys, w_is_rebal, w_m_rebal);
        push_bool_and_broadcast_mask(&mut sys, w_is_exit, w_m_exit);
        let flags = [w_is_dep, w_is_spend, w_is_rebal, w_is_exit];
        for i in 0..flags.len() {
            for j in (i + 1)..flags.len() {
                sys.push_lin(
                    &WordLin::word(flags[i]),
                    &WordLin::word(flags[j]),
                    &WordLin::zero(),
                );
            }
        }
        sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(w_is_dep)
                .xor_with(&WordLin::word(w_is_spend))
                .xor_with(&WordLin::word(w_is_rebal))
                .xor_with(&WordLin::word(w_is_exit))
                .xor_with(&WordLin::from_const(1)),
        );

        // Deposit branch (`is_dep == 1`).
        sys.push_lin(&WordLin::word(w_amt), &WordLin::word(w_m_dep), &WordLin::word(w_dep_amt));
        if enforce_deposit_no_overflow {
            push_u64_add_no_overflow(&mut sys, w_cold, w_dep_amt, w_dep_cold_next);
            push_u64_add_no_overflow(&mut sys, w_bal_old, w_dep_amt, w_dep_bal_next);
        } else {
            #[cfg(test)]
            {
                push_u64_add_wrapping_only(&mut sys, w_cold, w_dep_amt, w_dep_cold_next);
                push_u64_add_wrapping_only(&mut sys, w_bal_old, w_dep_amt, w_dep_bal_next);
            }
        }
        push_masked_eq(&mut sys, w_m_dep, w_hot_next, w_hot);
        push_masked_eq(&mut sys, w_m_dep, w_cold_next, w_dep_cold_next);
        push_masked_eq(&mut sys, w_m_dep, w_bal_old_next, w_dep_bal_next);

        // Spend branch (`is_spend == 1`): `amt <= new_limit <= floor_limit`, `amt <= hot`, `amt <= bal_old`.
        sys.push_lin(&WordLin::word(w_amt), &WordLin::word(w_m_spend), &WordLin::word(w_sp_amt));
        push_u64_add_no_overflow(&mut sys, w_sp_amt, w_sp_limit_slack, w_new_limit);
        push_u64_add_no_overflow(&mut sys, w_sp_amt, w_sp_hot_next, w_hot);
        push_u64_add_no_overflow(&mut sys, w_sp_amt, w_sp_bal_next, w_bal_old);
        push_masked_eq(&mut sys, w_m_spend, w_hot_next, w_sp_hot_next);
        push_masked_eq(&mut sys, w_m_spend, w_cold_next, w_cold);
        push_masked_eq(&mut sys, w_m_spend, w_bal_old_next, w_sp_bal_next);

        // Rebalance branch (`is_rebal == 1`): `amt <= cold`, `bal_old_next == bal_old`.
        sys.push_lin(&WordLin::word(w_amt), &WordLin::word(w_m_rebal), &WordLin::word(w_reb_amt));
        push_u64_add_no_overflow(&mut sys, w_reb_amt, w_reb_cold_next, w_cold);
        push_u64_add_no_overflow(&mut sys, w_hot, w_reb_amt, w_reb_hot_next);
        push_masked_eq(&mut sys, w_m_rebal, w_hot_next, w_reb_hot_next);
        push_masked_eq(&mut sys, w_m_rebal, w_cold_next, w_reb_cold_next);
        push_masked_eq(&mut sys, w_m_rebal, w_bal_old_next, w_bal_old);

        // Exit branch (`is_exit == 1`): drains `(hot, cold) -> (0, 0)`, `bal_old -> 0`, requires `exit_live == 1`.
        push_masked_zero(&mut sys, w_m_exit, w_hot_next);
        push_masked_zero(&mut sys, w_m_exit, w_cold_next);
        push_masked_zero(&mut sys, w_m_exit, w_bal_old_next);
        sys.push_lin(
            &WordLin::word(w_is_exit),
            &WordLin::word(w_exit_live).xor_with(&WordLin::from_const(1)),
            &WordLin::zero(),
        );

        // Final-state ready-exit witness: proves the reached post-state can execute `Exit`
        // paying out `final_hot_next + final_cold_next == final_bal_old_next` without overflow.
        if r + 1 == num_rows {
            push_u64_add_no_overflow(&mut sys, w_hot_next, w_cold_next, w_final_exit_payout);
            push_eq_words(&mut sys, w_final_exit_payout, w_bal_old_next);
        }
    }

    sys
}

fn pack_gate_witness(
    spec: &SymbolicUpgradeFloorSpec,
    wit: &SymbolicUpgradeWitness,
    allow_limit_escalation: bool,
    allow_deposit_wrap: bool,
    allow_dead_exit: bool,
) -> Result<Vec<u64>, SymbolicUpgradeError> {
    if spec.num_rows == 0 {
        return Err(SymbolicUpgradeError::EmptyTransitionTable);
    }
    if wit.rows.len() != spec.num_rows {
        return Err(SymbolicUpgradeError::RowCountMismatch);
    }
    if !allow_dead_exit && !wit.exit_live {
        return Err(SymbolicUpgradeError::DeadUpgradeNoExitLiveness);
    }
    let limit_slack = if allow_limit_escalation {
        spec.floor_limit.wrapping_sub(wit.new_limit)
    } else {
        spec.floor_limit
            .checked_sub(wit.new_limit)
            .ok_or(SymbolicUpgradeError::LimitEscalation)?
    };
    let init_sum = wit
        .init_hot
        .checked_add(wit.init_cold)
        .ok_or(SymbolicUpgradeError::ArithmeticOverflow)?;
    if init_sum != spec.init_old_bal {
        return Err(SymbolicUpgradeError::CouplingViolation);
    }

    let last_row = wit.rows.last().expect("num_rows > 0");
    let final_exit_payout = last_row
        .hot_next
        .checked_add(last_row.cold_next)
        .ok_or(SymbolicUpgradeError::ArithmeticOverflow)?;

    let mut words = Vec::with_capacity(HEADER_WORDS + spec.num_rows * ROW_STRIDE);
    words.push(spec.floor_limit);
    words.push(spec.init_old_bal);
    words.push(wit.new_limit);
    words.push(limit_slack);
    words.push(wit.init_hot);
    words.push(wit.init_cold);
    words.push(u64::from(wit.exit_live));
    words.push(final_exit_payout);

    for (r, row) in wit.rows.iter().enumerate() {
        if r == 0
            && (row.hot != wit.init_hot
                || row.cold != wit.init_cold
                || row.bal_old != spec.init_old_bal)
        {
            return Err(SymbolicUpgradeError::TransitionMismatch);
        }
        if r > 0 && spec.chain_rows {
            let prev = &wit.rows[r - 1];
            if row.hot != prev.hot_next
                || row.cold != prev.cold_next
                || row.bal_old != prev.bal_old_next
            {
                return Err(SymbolicUpgradeError::TransitionMismatch);
            }
        }
        if row.hot.checked_add(row.cold) != Some(row.bal_old) {
            return Err(SymbolicUpgradeError::CouplingViolation);
        }
        if row.hot_next.checked_add(row.cold_next) != Some(row.bal_old_next) {
            return Err(SymbolicUpgradeError::CouplingViolation);
        }

        let (is_dep, is_spend, is_rebal, is_exit, amt) = match row.op {
            VaultOp::Deposit(a) => (1u64, 0u64, 0u64, 0u64, a),
            VaultOp::Spend(a) => (0u64, 1u64, 0u64, 0u64, a),
            VaultOp::Rebalance(a) => (0u64, 0u64, 1u64, 0u64, a),
            VaultOp::Exit => (0u64, 0u64, 0u64, 1u64, 0),
        };
        let m_dep = if is_dep == 1 { !0u64 } else { 0u64 };
        let m_spend = if is_spend == 1 { !0u64 } else { 0u64 };
        let m_rebal = if is_rebal == 1 { !0u64 } else { 0u64 };
        let m_exit = if is_exit == 1 { !0u64 } else { 0u64 };

        let dep_amt = amt & m_dep;
        let dep_cold_next = if allow_deposit_wrap {
            row.cold.wrapping_add(dep_amt)
        } else {
            row.cold
                .checked_add(dep_amt)
                .ok_or(SymbolicUpgradeError::ArithmeticOverflow)?
        };
        let dep_bal_next = if allow_deposit_wrap {
            row.bal_old.wrapping_add(dep_amt)
        } else {
            row.bal_old
                .checked_add(dep_amt)
                .ok_or(SymbolicUpgradeError::ArithmeticOverflow)?
        };

        let sp_amt = amt & m_spend;
        let sp_limit_slack = wit
            .new_limit
            .checked_sub(sp_amt)
            .ok_or(SymbolicUpgradeError::LimitEscalation)?;
        let sp_hot_next = row
            .hot
            .checked_sub(sp_amt)
            .ok_or(SymbolicUpgradeError::TransitionMismatch)?;
        let sp_bal_next = row
            .bal_old
            .checked_sub(sp_amt)
            .ok_or(SymbolicUpgradeError::TransitionMismatch)?;

        let reb_amt = amt & m_rebal;
        let reb_cold_next = row
            .cold
            .checked_sub(reb_amt)
            .ok_or(SymbolicUpgradeError::TransitionMismatch)?;
        let reb_hot_next = row
            .hot
            .checked_add(reb_amt)
            .ok_or(SymbolicUpgradeError::ArithmeticOverflow)?;

        if is_dep == 1
            && (row.hot_next != row.hot
                || row.cold_next != dep_cold_next
                || row.bal_old_next != dep_bal_next)
        {
            return Err(SymbolicUpgradeError::TransitionMismatch);
        }
        if is_spend == 1
            && (row.hot_next != sp_hot_next
                || row.cold_next != row.cold
                || row.bal_old_next != sp_bal_next)
        {
            return Err(SymbolicUpgradeError::TransitionMismatch);
        }
        if is_rebal == 1
            && (row.hot_next != reb_hot_next
                || row.cold_next != reb_cold_next
                || row.bal_old_next != row.bal_old)
        {
            return Err(SymbolicUpgradeError::TransitionMismatch);
        }
        if is_exit == 1
            && (!wit.exit_live || row.hot_next != 0 || row.cold_next != 0 || row.bal_old_next != 0)
        {
            return Err(SymbolicUpgradeError::TransitionMismatch);
        }

        words.extend_from_slice(&[
            row.hot,
            row.cold,
            row.bal_old,
            amt,
            row.hot_next,
            row.cold_next,
            row.bal_old_next,
            is_dep,
            is_spend,
            is_rebal,
            is_exit,
            m_dep,
            m_spend,
            m_rebal,
            m_exit,
            dep_amt,
            dep_cold_next,
            dep_bal_next,
            sp_amt,
            sp_limit_slack,
            sp_hot_next,
            sp_bal_next,
            reb_amt,
            reb_cold_next,
            reb_hot_next,
        ]);
    }

    Ok(words)
}

fn build_gate_statement(spec: &SymbolicUpgradeFloorSpec, gate_sys: &WordSystem) -> Vec<u8> {
    let sys_bytes = gate_sys.to_bytes();
    let mut sys_digest = [0u8; DIGEST_BYTES];
    turboshake256(&sys_bytes, UPGRADE_COMMIT_DOMAIN_BYTE, &mut sys_digest);

    let mut stmt = Vec::with_capacity(
        GATE_STATEMENT_TAG.len() + 8 + 8 + 4 + 1 + UPGRADE_COMMIT_BYTES + DIGEST_BYTES,
    );
    stmt.extend_from_slice(GATE_STATEMENT_TAG);
    stmt.extend_from_slice(&spec.floor_limit.to_le_bytes());
    stmt.extend_from_slice(&spec.init_old_bal.to_le_bytes());
    stmt.extend_from_slice(&(spec.num_rows as u32).to_le_bytes());
    stmt.push(u8::from(spec.chain_rows));
    stmt.extend_from_slice(&spec.upgrade_commit);
    stmt.extend_from_slice(&sys_digest);
    stmt
}

fn build_gate_layout_and_wiring(
    spec: &SymbolicUpgradeFloorSpec,
    gate_sys: &WordSystem,
) -> Result<(Layout, TurboShake12OneBlock, Wiring), SymbolicUpgradeError> {
    if spec.num_rows == 0 {
        return Err(SymbolicUpgradeError::EmptyTransitionTable);
    }
    let msg_bytes = UPGRADE_COMMIT_DOMAIN_TAG.len() + 32 + UPGRADE_SALT_BYTES;
    let sponge = TurboShake12OneBlock::build(
        UPGRADE_COMMIT_DOMAIN_TAG,
        msg_bytes,
        UPGRADE_COMMIT_DOMAIN_BYTE,
    )
    .expect("80-byte upgrade preimage fits in one 136-byte TurboSHAKE12 block");

    let layout = Layout::new(&[
        ("upgrade_gate", gate_sys.segment_vars()),
        ("upgrade_commit", sponge.system.segment_vars()),
    ])
    .expect("upgrade gate and sponge segments fit in one slab");

    let gate_co =
        WordAndZkCo::new(&layout, "upgrade_gate", gate_sys).map_err(SymbolicUpgradeError::WordOps)?;
    let sponge_co = WordAndZkCo::new(&layout, "upgrade_commit", &sponge.system)
        .map_err(SymbolicUpgradeError::WordOps)?;

    let mut wiring = Wiring::default();
    // Pin public floor parameters (`floor_limit`, `init_old_bal`).
    wiring.fix_word(gate_co.bit_position(&layout, 0, 0), spec.floor_limit, 64);
    wiring.fix_word(gate_co.bit_position(&layout, 1, 0), spec.init_old_bal, 64);

    // Wire private `(new_limit, init_hot, init_cold, exit_live)` into `TurboSHAKE12` sponge
    // input bytes 16..48.
    TurboShake12OneBlock::wire_input_word(&mut wiring, &layout, &gate_co, 2, &sponge_co, 16);
    TurboShake12OneBlock::wire_input_word(&mut wiring, &layout, &gate_co, 4, &sponge_co, 24);
    TurboShake12OneBlock::wire_input_word(&mut wiring, &layout, &gate_co, 5, &sponge_co, 32);
    TurboShake12OneBlock::wire_input_word(&mut wiring, &layout, &gate_co, 6, &sponge_co, 40);

    // Pin all 400 bits (`50` bytes) of `spec.upgrade_commit`.
    TurboShake12OneBlock::pin_digest50(&mut wiring, &layout, &sponge_co, &spec.upgrade_commit);

    Ok((layout, sponge, wiring))
}

fn map_slab_err_infallible<E>(err: ZkSlabError<E>) -> ZkSlabError<core::convert::Infallible> {
    match err {
        ZkSlabError::TableSize => ZkSlabError::TableSize,
        ZkSlabError::ClaimShape => ZkSlabError::ClaimShape,
        ZkSlabError::Commitment => ZkSlabError::Commitment,
        ZkSlabError::ProfileMismatch => ZkSlabError::ProfileMismatch,
        ZkSlabError::PcsModeMismatch => ZkSlabError::PcsModeMismatch,
        ZkSlabError::BlindingReused => ZkSlabError::BlindingReused,
        ZkSlabError::Blinding => ZkSlabError::Blinding,
        ZkSlabError::Masks => ZkSlabError::Masks,
        ZkSlabError::Batch => ZkSlabError::Batch,
        ZkSlabError::Bit(e) => ZkSlabError::Bit(e),
        ZkSlabError::Pcs(e) => ZkSlabError::Pcs(e),
        ZkSlabError::Ligero(e) => ZkSlabError::Ligero(e),
        ZkSlabError::BaseFold(e) => ZkSlabError::BaseFold(e),
        ZkSlabError::Coprocessor(_) => unreachable!("handled before map_slab_err_infallible"),
    }
}

fn prove_with_system(
    spec: &SymbolicUpgradeFloorSpec,
    gate_sys: &WordSystem,
    wit: &SymbolicUpgradeWitness,
    gate_words: &[u64],
    rng: &mut XofRng,
) -> Result<SymbolicUpgradeGateProof, SymbolicUpgradeError> {
    if !word_system_satisfied(gate_sys, gate_words) {
        return Err(SymbolicUpgradeError::CircuitUnsatisfied);
    }
    let (layout, sponge, wiring) = build_gate_layout_and_wiring(spec, gate_sys)?;

    let preimage = encode_upgrade_commit_preimage(
        wit.new_limit,
        wit.init_hot,
        wit.init_cold,
        wit.exit_live,
        &wit.salt_256,
    );
    let (sponge_wit, computed_commit) =
        sponge.witness(&preimage).expect("valid 80-byte preimage");
    if computed_commit != spec.upgrade_commit {
        return Err(SymbolicUpgradeError::CommitMismatch);
    }

    let gate_co =
        WordAndZkCo::new(&layout, "upgrade_gate", gate_sys).map_err(SymbolicUpgradeError::WordOps)?;
    let sponge_co = WordAndZkCo::new(&layout, "upgrade_commit", &sponge.system)
        .map_err(SymbolicUpgradeError::WordOps)?;
    let wz = WiringZk(&wiring);

    let mut data = vec![0u64; layout.words()];
    gate_co.fill(&layout, gate_words, &mut data, rng);
    sponge_co.fill(&layout, &sponge_wit, &mut data, rng);

    let shapes = vec![
        gate_co.mask_degrees(&layout),
        sponge_co.mask_degrees(&layout),
        wz.mask_degrees(&layout),
    ];
    let stmt = build_gate_statement(spec, gate_sys);
    let mut t = BinTranscript::new(GATE_TRANSCRIPT_TAG);
    let mut prover = ZkSlabProver::commit_with_mode(
        layout,
        &data,
        &shapes,
        &stmt,
        spec.profile,
        spec.mode,
        rng,
        &mut t,
    )
    .map_err(SymbolicUpgradeError::Slab)?;

    let gate_proof = prover
        .run(&gate_co, rng, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => SymbolicUpgradeError::WordOps(we),
            other => SymbolicUpgradeError::Slab(map_slab_err_infallible(other)),
        })?;
    let commit_sponge_proof = prover
        .run(&sponge_co, rng, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => SymbolicUpgradeError::WordOps(we),
            other => SymbolicUpgradeError::Slab(map_slab_err_infallible(other)),
        })?;
    let wiring_proof = prover.run(&wz, rng, &mut t).map_err(|e| match e {
        ZkSlabError::Coprocessor(we) => SymbolicUpgradeError::Wiring(we),
        other => SymbolicUpgradeError::Slab(map_slab_err_infallible(other)),
    })?;
    let opening = prover.open_slab(&mut t).map_err(SymbolicUpgradeError::Slab)?;

    Ok(SymbolicUpgradeGateProof {
        gate_proof,
        commit_sponge_proof,
        wiring_proof,
        opening,
    })
}

/// Generate a zero-knowledge `ZkSlab` upgrade-gate proof attesting that the private refactored
/// 64-bit split vault (`new_limit`, `init_hot`, `init_cold`, `exit_live = true`, transition rows)
/// refines `spec` without escalating `floor_limit`, overflowing `u64`, or freezing exits.
pub fn prove_symbolic_upgrade_gate(
    spec: &SymbolicUpgradeFloorSpec,
    wit: &SymbolicUpgradeWitness,
    rng: &mut XofRng,
) -> Result<SymbolicUpgradeGateProof, SymbolicUpgradeError> {
    let gate_sys = build_upgrade_gate_system(spec.num_rows, spec.chain_rows);
    let gate_words = pack_gate_witness(spec, wit, false, false, false)?;
    prove_with_system(spec, &gate_sys, wit, &gate_words, rng)
}

/// Verify a zero-knowledge `ZkSlab` symbolic upgrade-gate proof against the caller-supplied floor
/// specification `spec` (never learning `new_limit`, `init_hot`, `init_cold`, `salt`, or rows).
pub fn verify_symbolic_upgrade_gate(
    spec: &SymbolicUpgradeFloorSpec,
    proof: &SymbolicUpgradeGateProof,
) -> Result<(), SymbolicUpgradeError> {
    let gate_sys = build_upgrade_gate_system(spec.num_rows, spec.chain_rows);
    let (layout, sponge, wiring) = build_gate_layout_and_wiring(spec, &gate_sys)?;

    let gate_co =
        WordAndZkCo::new(&layout, "upgrade_gate", &gate_sys).map_err(SymbolicUpgradeError::WordOps)?;
    let sponge_co = WordAndZkCo::new(&layout, "upgrade_commit", &sponge.system)
        .map_err(SymbolicUpgradeError::WordOps)?;
    let wz = WiringZk(&wiring);

    let shapes = vec![
        gate_co.mask_degrees(&layout),
        sponge_co.mask_degrees(&layout),
        wz.mask_degrees(&layout),
    ];
    let stmt = build_gate_statement(spec, &gate_sys);
    let mut t = BinTranscript::new(GATE_TRANSCRIPT_TAG);
    let mut verifier = ZkSlabVerifier::new_with_mode(
        layout,
        &shapes,
        &proof.opening,
        &stmt,
        spec.profile,
        spec.mode,
        &mut t,
    )
    .map_err(SymbolicUpgradeError::Slab)?;

    verifier
        .run(&gate_co, &proof.gate_proof, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => SymbolicUpgradeError::WordOps(we),
            other => SymbolicUpgradeError::Slab(map_slab_err_infallible(other)),
        })?;
    verifier
        .run(&sponge_co, &proof.commit_sponge_proof, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => SymbolicUpgradeError::WordOps(we),
            other => SymbolicUpgradeError::Slab(map_slab_err_infallible(other)),
        })?;
    verifier
        .run(&wz, &proof.wiring_proof, &mut t)
        .map_err(|e| match e {
            ZkSlabError::Coprocessor(we) => SymbolicUpgradeError::Wiring(we),
            other => SymbolicUpgradeError::Slab(map_slab_err_infallible(other)),
        })?;
    verifier
        .finish_slab(&proof.opening, &mut t)
        .map_err(SymbolicUpgradeError::Slab)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_salt(seed: u8) -> [u8; UPGRADE_SALT_BYTES] {
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut salt = [0u8; UPGRADE_SALT_BYTES];
        for chunk in salt.chunks_exact_mut(8) {
            chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
        }
        salt
    }

    #[test]
    fn positive_64bit_split_vault_upgrade_zk_gate_ligero_and_coset_basefold() {
        let floor_limit = 100_000u64;
        let init_hot = 400_000u64;
        let init_cold = 600_000u64;
        let init_old_bal = init_hot + init_cold;
        let new_limit = 50_000u64; // Strictly refines `floor_limit`!
        let salt = sample_salt(0x33);
        let upgrade_commit =
            compute_upgrade_vk_commit(new_limit, init_hot, init_cold, true, &salt);

        let ops = [
            VaultOp::Deposit(250_000),
            VaultOp::Rebalance(150_000),
            VaultOp::Spend(50_000),
            VaultOp::Exit,
        ];
        let wit = SymbolicUpgradeWitness::simulate_chained(
            floor_limit,
            new_limit,
            init_hot,
            init_cold,
            salt,
            &ops,
        )
        .expect("honest split-vault upgrade satisfies floor and ready-exit liveness");

        for (profile, mode) in [
            (BinZkProfile::Everyday80, ZkPcsMode::Ligero),
            (BinZkProfile::Everyday80, ZkPcsMode::CosetBaseFold),
            (BinZkProfile::Standard128, ZkPcsMode::CosetBaseFold),
        ] {
            let spec = SymbolicUpgradeFloorSpec {
                floor_limit,
                init_old_bal,
                num_rows: ops.len(),
                chain_rows: true,
                upgrade_commit,
                profile,
                mode,
            };
            let mut rng = XofRng::from_seed([0x44 ^ profile.id(); 32]);
            let proof = prove_symbolic_upgrade_gate(&spec, &wit, &mut rng)
                .expect("ZK upgrade gate prover succeeds");
            verify_symbolic_upgrade_gate(&spec, &proof)
                .expect("ZK upgrade gate verifier accepts honest upgrade");

            // Tampering with floor_limit, init_old_bal, or 400-bit upgrade_commit[49] rejects!
            let mut stricter_spec = spec;
            stricter_spec.floor_limit = 49_999;
            assert!(verify_symbolic_upgrade_gate(&stricter_spec, &proof).is_err());

            let mut flipped_commit_spec = spec;
            flipped_commit_spec.upgrade_commit[49] ^= 0x01;
            assert!(verify_symbolic_upgrade_gate(&flipped_commit_spec, &proof).is_err());
        }
    }

    #[test]
    fn escalating_limit_plus_one_upgrade_rejected() {
        let floor_limit = 1_000u64;
        let escalated_limit = floor_limit + 1;
        let init_hot = 5_000u64;
        let init_cold = 5_000u64;
        let init_old_bal = init_hot + init_cold;
        let salt = sample_salt(0x55);
        let upgrade_commit =
            compute_upgrade_vk_commit(escalated_limit, init_hot, init_cold, true, &salt);

        let spec = SymbolicUpgradeFloorSpec {
            floor_limit,
            init_old_bal,
            num_rows: 1,
            chain_rows: true,
            upgrade_commit,
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::CosetBaseFold,
        };

        // 1. Honest witness simulator refuses `new_limit = floor_limit + 1`.
        assert_eq!(
            SymbolicUpgradeWitness::simulate_chained(
                floor_limit,
                escalated_limit,
                init_hot,
                init_cold,
                salt,
                &[VaultOp::Spend(escalated_limit)],
            )
            .unwrap_err(),
            SymbolicUpgradeError::LimitEscalation
        );

        // 2. Prover refuses escalated spend witness.
        let bad_wit = SymbolicUpgradeWitness {
            new_limit: escalated_limit,
            init_hot,
            init_cold,
            exit_live: true,
            salt_256: salt,
            rows: vec![VaultTransitionWitnessRow {
                hot: init_hot,
                cold: init_cold,
                bal_old: init_old_bal,
                op: VaultOp::Spend(escalated_limit),
                hot_next: init_hot - escalated_limit,
                cold_next: init_cold,
                bal_old_next: init_old_bal - escalated_limit,
            }],
        };
        let mut rng = XofRng::from_seed([0x66; 32]);
        assert_eq!(
            prove_symbolic_upgrade_gate(&spec, &bad_wit, &mut rng).unwrap_err(),
            SymbolicUpgradeError::LimitEscalation
        );

        // 3. Even if a malicious prover builds a proof using a forged circuit that omits the
        //    `new_limit <= floor_limit` check, the real verifier cryptographically rejects it!
        let forged_sys = build_upgrade_gate_system_with_flags(1, true, false, true, true);
        let forged_words = pack_gate_witness(&spec, &bad_wit, true, false, false).unwrap();
        let forged_proof = prove_with_system(&spec, &forged_sys, &bad_wit, &forged_words, &mut rng)
            .expect("malicious prover succeeds under forged circuit without limit floor");
        assert!(
            verify_symbolic_upgrade_gate(&spec, &forged_proof).is_err(),
            "real verifier must cryptographically reject +1 limit escalation"
        );
    }

    #[test]
    fn escalating_u64_wraparound_deposit_upgrade_rejected() {
        let floor_limit = 1_000u64;
        let new_limit = 1_000u64;
        let init_hot = 0u64;
        let init_cold = u64::MAX - 10;
        let init_old_bal = init_hot + init_cold;
        let salt = sample_salt(0x77);
        let upgrade_commit =
            compute_upgrade_vk_commit(new_limit, init_hot, init_cold, true, &salt);

        let spec = SymbolicUpgradeFloorSpec {
            floor_limit,
            init_old_bal,
            num_rows: 1,
            chain_rows: true,
            upgrade_commit,
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::Ligero,
        };

        // 1. Honest simulator refuses `u64` wraparound deposit `(u64::MAX - 10) + 20`.
        assert_eq!(
            SymbolicUpgradeWitness::simulate_chained(
                floor_limit,
                new_limit,
                init_hot,
                init_cold,
                salt,
                &[VaultOp::Deposit(20)],
            )
            .unwrap_err(),
            SymbolicUpgradeError::ArithmeticOverflow
        );

        // 2. Prover refuses wrapping witness (`cold_next = 9`, `bal_old_next = 9`).
        let wrapped_cold = init_cold.wrapping_add(20);
        let wrap_wit = SymbolicUpgradeWitness {
            new_limit,
            init_hot,
            init_cold,
            exit_live: true,
            salt_256: salt,
            rows: vec![VaultTransitionWitnessRow {
                hot: init_hot,
                cold: init_cold,
                bal_old: init_old_bal,
                op: VaultOp::Deposit(20),
                hot_next: init_hot,
                cold_next: wrapped_cold,
                bal_old_next: wrapped_cold,
            }],
        };
        let mut rng = XofRng::from_seed([0x88; 32]);
        assert_eq!(
            prove_symbolic_upgrade_gate(&spec, &wrap_wit, &mut rng).unwrap_err(),
            SymbolicUpgradeError::ArithmeticOverflow
        );

        // 3. Even if a malicious prover drops the `cout_63 == 0` deposit overflow guard and proves
        //    against a forged wrapping circuit, the real verifier cryptographically rejects it!
        let forged_sys = build_upgrade_gate_system_with_flags(1, true, true, false, true);
        let forged_words = pack_gate_witness(&spec, &wrap_wit, false, true, false).unwrap();
        let forged_proof = prove_with_system(&spec, &forged_sys, &wrap_wit, &forged_words, &mut rng)
            .expect("malicious prover succeeds under forged wrapping circuit");
        assert!(
            verify_symbolic_upgrade_gate(&spec, &forged_proof).is_err(),
            "real verifier must cryptographically reject u64 wraparound deposit"
        );
    }

    #[test]
    fn dead_fund_freezing_upgrade_and_broken_coupling_rejected() {
        let floor_limit = 1_000u64;
        let new_limit = 500u64;
        let init_hot = 600u64;
        let init_cold = 400u64;
        let init_old_bal = 1_000u64;
        let salt = sample_salt(0x99);
        let dead_commit =
            compute_upgrade_vk_commit(new_limit, init_hot, init_cold, false, &salt);

        let dead_spec = SymbolicUpgradeFloorSpec {
            floor_limit,
            init_old_bal,
            num_rows: 1,
            chain_rows: true,
            upgrade_commit: dead_commit,
            profile: BinZkProfile::Everyday80,
            mode: ZkPcsMode::CosetBaseFold,
        };
        let dead_wit = SymbolicUpgradeWitness {
            new_limit,
            init_hot,
            init_cold,
            exit_live: false, // Dead / fund-freezing upgrade!
            salt_256: salt,
            rows: vec![VaultTransitionWitnessRow {
                hot: init_hot,
                cold: init_cold,
                bal_old: init_old_bal,
                op: VaultOp::Rebalance(0),
                hot_next: init_hot,
                cold_next: init_cold,
                bal_old_next: init_old_bal,
            }],
        };
        let mut rng = XofRng::from_seed([0xAA; 32]);
        assert_eq!(
            prove_symbolic_upgrade_gate(&dead_spec, &dead_wit, &mut rng).unwrap_err(),
            SymbolicUpgradeError::DeadUpgradeNoExitLiveness
        );
        // Even if a malicious prover omits the `exit_live == 1` constraint, real verifier rejects!
        let forged_dead_sys = build_upgrade_gate_system_with_flags(1, true, true, true, false);
        let forged_dead_words = pack_gate_witness(&dead_spec, &dead_wit, false, false, true).unwrap();
        let forged_dead_proof =
            prove_with_system(&dead_spec, &forged_dead_sys, &dead_wit, &forged_dead_words, &mut rng)
                .expect("malicious prover succeeds under forged circuit without VC_Exit_Live");
        assert!(
            verify_symbolic_upgrade_gate(&dead_spec, &forged_dead_proof).is_err(),
            "real verifier must cryptographically reject dead fund-freezing upgrade"
        );

        // Broken coupling invariant (`600 + 401 != 1000`) is also rejected!
        let inflated_commit = compute_upgrade_vk_commit(new_limit, 600, 401, true, &salt);
        let inflated_spec = SymbolicUpgradeFloorSpec {
            upgrade_commit: inflated_commit,
            ..dead_spec
        };
        let inflated_wit = SymbolicUpgradeWitness {
            init_cold: 401,
            exit_live: true,
            ..dead_wit
        };
        assert_eq!(
            prove_symbolic_upgrade_gate(&inflated_spec, &inflated_wit, &mut rng).unwrap_err(),
            SymbolicUpgradeError::CouplingViolation
        );
    }
}
