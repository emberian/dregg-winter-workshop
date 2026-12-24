//! A hiding proof of one joint trace of two fixed vaults: a private limit at most the public floor, and
//! `num_rows` private transitions, each a step of both machines with the same observation.
//!
//! It is called an upgrade gate and admits no upgrade. No verification key, program or class is in its
//! statement, and a finite trace on which two machines agree is no simulation. For an account the gate is
//! Lean `PanZk.ZkLean.UpgradeFloor`.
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
//!   satisfying every 64-bit refinement & `VC_Exit_Live` invariant of the gate circuit.
//! * [`verify_symbolic_upgrade_gate`] verifies the proof against the public floor specification
//!   `(floor_limit, init_old_bal, num_rows, upgrade_commit)` bound pre-challenge into the
//!   Fiat–Shamir transcript, without learning `new_limit`, `init_hot`, `init_cold`, `salt`, or any
//!   private transition row.
//!
//! The gate circuit is authored in Lean (`Dsig.Coalgebra.SymbolicBisimSlabEmit.upgradeGateCircuit`,
//! with `SlabCircuit.Sat` proved to imply the refinement conditions), pinned as `SLBC` bytes per
//! `(num_rows, chain_rows)` shape ([`pinned_gate_shapes`]) and run by `dsig_slab::slab_circuit`.
//! No constraint is written here: this module fills the witness and names the public words.

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{digest50_pub_words, salt_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};

/// 16-byte word-aligned ASCII prefix for the 50-byte `TurboShake12` upgrade VK commitment.
pub const UPGRADE_COMMIT_DOMAIN_TAG: &[u8] = b"SYM_BISIM_UPG_V1";
/// RFC 9861 `TurboSHAKE256` domain byte for upgrade commitments.
pub const UPGRADE_COMMIT_DOMAIN_BYTE: u8 = 0x1F;
/// Salt width in bytes (`256` bits).
pub const UPGRADE_SALT_BYTES: usize = 32;
/// Commitment digest width in bytes (`400` bits = `50` bytes).
pub const UPGRADE_COMMIT_BYTES: usize = DIGEST_BYTES;

const GATE_STATEMENT_TAG: &[u8] = b"dsig-certs/symbolic-bisim-upgrade-gate/v2";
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
pub type SymbolicUpgradeGateProof = SlabCircuitProof;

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
    /// No Lean-emitted gate circuit is pinned for this `(num_rows, chain_rows)`.
    UnsupportedGateShape,
    /// The witness does not satisfy the gate circuit, or the proof does not verify.
    Circuit(SlabCircuitError),
}

/// The Lean-emitted gate circuits `Dsig.Coalgebra.SymbolicBisimSlabEmit.upgradeGateCircuit
/// numRows chain`, by `(num_rows, chain_rows)`. A one-row gate has nothing to chain.
const PINNED_GATES: &[(usize, bool, &[u8])] = &[
    (1, true, include_bytes!("../descriptors/symbolic_upgrade_gate_r1_chained.slbc")),
    (2, true, include_bytes!("../descriptors/symbolic_upgrade_gate_r2_chained.slbc")),
    (4, true, include_bytes!("../descriptors/symbolic_upgrade_gate_r4_chained.slbc")),
    (8, true, include_bytes!("../descriptors/symbolic_upgrade_gate_r8_chained.slbc")),
    (2, false, include_bytes!("../descriptors/symbolic_upgrade_gate_r2_unchained.slbc")),
    (4, false, include_bytes!("../descriptors/symbolic_upgrade_gate_r4_unchained.slbc")),
];

/// `(num_rows, chain_rows)` shapes with a pinned gate circuit.
pub fn pinned_gate_shapes() -> impl Iterator<Item = (usize, bool)> {
    PINNED_GATES.iter().map(|&(rows, chain, _)| (rows, chain))
}

/// Load the pinned gate circuit enforcing, over 64-bit words:
/// 1. `new_limit <= floor_limit` (overflow-free),
/// 2. `init_hot + init_cold == init_old_bal` (overflow-free initial coupling),
/// 3. `exit_live == 1` (`VC_Exit_Live`) plus the exit payout `final_hot + final_cold == final_bal_old`,
/// 4. for every transition row: pre-state and post-state coupling `hot + cold == bal_old`, a
///    one-hot operation tag, overflow-free deposit, floor-capped spend (`amt <= new_limit` and
///    `amt <= hot`), sum-preserving rebalance (`amt <= cold`), draining exit, row `0` anchored to
///    the initial state and sequential chaining when `chain_rows`,
/// 5. the `TurboSHAKE256` commitment of `(new_limit, init_hot, init_cold, exit_live, salt)`,
///
/// with public words `[floor_limit, init_old_bal]` and the 7 commitment words.
pub fn load_upgrade_gate(num_rows: usize, chain_rows: bool) -> Result<LoadedSlabCircuit, SymbolicUpgradeError> {
    if num_rows == 0 {
        return Err(SymbolicUpgradeError::EmptyTransitionTable);
    }
    let chain = chain_rows || num_rows == 1;
    let bytes = PINNED_GATES.iter().find(|&&(rows, c, _)| rows == num_rows && c == chain);
    let (_, _, bytes) = bytes.ok_or(SymbolicUpgradeError::UnsupportedGateShape)?;
    LoadedSlabCircuit::from_slbc_bytes(bytes).map_err(SymbolicUpgradeError::Circuit)
}

/// Fill the gate circuit's first `8 + 25 * num_rows` words (header, then 25 words per transition
/// row) from the witness. The `allow_*` switches skip the corresponding honest-prover refusals so
/// tests can fill witnesses for the relaxed fixture circuits.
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

fn gate_pub_io(spec: &SymbolicUpgradeFloorSpec) -> Vec<u64> {
    [&[spec.floor_limit, spec.init_old_bal][..], &digest50_pub_words(&spec.upgrade_commit)].concat()
}

/// The shape of the certificate, bound with the circuit digest and the public words before the
/// first challenge.
fn gate_context(spec: &SymbolicUpgradeFloorSpec) -> Vec<u8> {
    let mut ctx = GATE_STATEMENT_TAG.to_vec();
    ctx.extend_from_slice(&(spec.num_rows as u32).to_le_bytes());
    ctx.push(u8::from(spec.chain_rows));
    ctx
}

fn prove_with_circuit(
    spec: &SymbolicUpgradeFloorSpec,
    gate: &LoadedSlabCircuit,
    wit: &SymbolicUpgradeWitness,
    gate_words: &[u64],
    rng: &mut XofRng,
) -> Result<SymbolicUpgradeGateProof, SymbolicUpgradeError> {
    let preimage =
        encode_upgrade_commit_preimage(wit.new_limit, wit.init_hot, wit.init_cold, wit.exit_live, &wit.salt_256);
    if compute_upgrade_vk_commit(wit.new_limit, wit.init_hot, wit.init_cold, wit.exit_live, &wit.salt_256)
        != spec.upgrade_commit
    {
        return Err(SymbolicUpgradeError::CommitMismatch);
    }
    let trace = turboshake12_commit_trace(&preimage, UPGRADE_COMMIT_DOMAIN_BYTE).expect("an 80-byte preimage is one block");
    let witness = [gate_words, &salt_words(&wit.salt_256), &trace].concat();
    prove_slab_circuit(gate, &gate_pub_io(spec), &witness, &gate_context(spec), spec.profile, dsig_binfield::Destination::Offchain, rng)
        .map_err(SymbolicUpgradeError::Circuit)
}

/// Generate a zero-knowledge `ZkSlab` upgrade-gate proof attesting that the private refactored
/// 64-bit split vault (`new_limit`, `init_hot`, `init_cold`, `exit_live = true`, transition rows)
/// refines `spec` without escalating `floor_limit`, overflowing `u64`, or freezing exits.
pub fn prove_symbolic_upgrade_gate(
    spec: &SymbolicUpgradeFloorSpec,
    wit: &SymbolicUpgradeWitness,
    rng: &mut XofRng,
) -> Result<SymbolicUpgradeGateProof, SymbolicUpgradeError> {
    let gate_words = pack_gate_witness(spec, wit, false, false, false)?;
    let gate = load_upgrade_gate(spec.num_rows, spec.chain_rows)?;
    prove_with_circuit(spec, &gate, wit, &gate_words, rng)
}

/// Verify a zero-knowledge `ZkSlab` symbolic upgrade-gate proof against the caller-supplied floor
/// specification `spec` (never learning `new_limit`, `init_hot`, `init_cold`, `salt`, or rows).
pub fn verify_symbolic_upgrade_gate(
    spec: &SymbolicUpgradeFloorSpec,
    proof: &SymbolicUpgradeGateProof,
) -> Result<(), SymbolicUpgradeError> {
    let gate = load_upgrade_gate(spec.num_rows, spec.chain_rows)?;
    verify_slab_circuit(&gate, &gate_pub_io(spec), &gate_context(spec), spec.profile, dsig_binfield::Destination::Offchain, proof)
        .map_err(SymbolicUpgradeError::Circuit)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One-row gates with one check removed, emitted by Lean as fixtures for forged-circuit tests.
    const NO_LIMIT_FLOOR: &[u8] = include_bytes!("../tests/descriptors/symbolic_upgrade_gate_r1_no_limit_floor.slbc");
    const WRAPPING_DEPOSIT: &[u8] = include_bytes!("../tests/descriptors/symbolic_upgrade_gate_r1_wrapping_deposit.slbc");
    const NO_EXIT_LIVENESS: &[u8] = include_bytes!("../tests/descriptors/symbolic_upgrade_gate_r1_no_exit_liveness.slbc");

    /// A proof made under the relaxed fixture verifies against that fixture and is rejected by
    /// the real verifier.
    fn forged_proof_is_rejected(
        fixture: &[u8],
        spec: &SymbolicUpgradeFloorSpec,
        wit: &SymbolicUpgradeWitness,
        words: &[u64],
        rng: &mut XofRng,
    ) {
        let relaxed = LoadedSlabCircuit::from_slbc_bytes(fixture).expect("relaxed fixture loads");
        let forged = prove_with_circuit(spec, &relaxed, wit, words, rng).expect("prover succeeds under the relaxed circuit");
        verify_slab_circuit(&relaxed, &gate_pub_io(spec), &gate_context(spec), spec.profile, dsig_binfield::Destination::Offchain, &forged)
            .expect("and the proof verifies against the relaxed circuit");
        assert!(verify_symbolic_upgrade_gate(spec, &forged).is_err(), "the real verifier rejects it");
        let real = load_upgrade_gate(spec.num_rows, spec.chain_rows).unwrap();
        assert!(matches!(
            prove_with_circuit(spec, &real, wit, words, rng),
            Err(SymbolicUpgradeError::Circuit(SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::AndRow(_)) }))
        ));
    }

    #[test]
    fn pinned_gates_load_with_the_packed_witness_layout() {
        for (rows, chain) in pinned_gate_shapes() {
            let gate = load_upgrade_gate(rows, chain).expect("pinned gate loads");
            assert_eq!(gate.num_words(), HEADER_WORDS + rows * ROW_STRIDE + 4 + 326, "rows={rows} chain={chain}");
            assert_eq!(gate.pub_io_len(), 9);
        }
        assert_eq!(load_upgrade_gate(3, true).unwrap_err(), SymbolicUpgradeError::UnsupportedGateShape);
        assert_eq!(load_upgrade_gate(0, true).unwrap_err(), SymbolicUpgradeError::EmptyTransitionTable);
        assert_eq!(load_upgrade_gate(1, false).unwrap().digest50(), load_upgrade_gate(1, true).unwrap().digest50());
    }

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

        for profile in [
            BinZkProfile::Everyday80,
            BinZkProfile::Standard128,
        ] {
            let spec = SymbolicUpgradeFloorSpec {
                floor_limit,
                init_old_bal,
                num_rows: ops.len(),
                chain_rows: true,
                upgrade_commit,
                profile,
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

        // 3. A proof made under the fixture circuit without the `new_limit <= floor_limit` rows
        //    is rejected by the real verifier.
        let forged_words = pack_gate_witness(&spec, &bad_wit, true, false, false).unwrap();
        forged_proof_is_rejected(NO_LIMIT_FLOOR, &spec, &bad_wit, &forged_words, &mut rng);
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

        // 3. A proof made under the fixture circuit whose deposit adders drop the `cout_63 == 0`
        //    overflow guard is rejected by the real verifier.
        let forged_words = pack_gate_witness(&spec, &wrap_wit, false, true, false).unwrap();
        forged_proof_is_rejected(WRAPPING_DEPOSIT, &spec, &wrap_wit, &forged_words, &mut rng);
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
        // A proof made under the fixture circuit without the `exit_live == 1` row is rejected.
        let forged_dead_words = pack_gate_witness(&dead_spec, &dead_wit, false, false, true).unwrap();
        forged_proof_is_rejected(NO_EXIT_LIVENESS, &dead_spec, &dead_wit, &forged_dead_words, &mut rng);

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
