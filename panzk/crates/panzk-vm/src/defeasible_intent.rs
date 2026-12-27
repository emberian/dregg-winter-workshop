//! Hardened `Obend` 3-valued defeasible `Reasons`, zero-re-sign `ShieldedIntention` renewal,
//! cryptographic `CheckedCarry` schema migration, and coalgebraic `u64` partial-fill membrane
//! (`step_fill64`), bridged into `sem_vm` (`ZKU1`) and `DRGLINK/BUS/v1`.
//!
//! Single-source Lean theorem & artifact mirror:
//! `panzk/lean/PanZk/Bushel/DefeasibleReasonsAndIntention.lean`.
//!
//! Zero handwritten Rust constraints: [`pinned_defeasible_policy_program`] loads the exact
//! Lean-emitted `SVB6` book [`DEFEASIBLE_POLICY_SEMBOOK`] (`defeasiblePolicyBook`, 545 words,
//! 542 AND rows, 5 effects, `TurboShake12` + `ArenaHashPtr`) directly via
//! [`SemVmProgram::from_lean_book_bytes`].

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use dreggference_wire::pool5::{
    DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree,
};
use dreggference_wire::pool_spend::{QuadStep, quad_node_hash};
use dsig_binfield::{BinDigest, BinZkProfile};
use dsig_field::keccak::turboshake256;

use crate::sem_vm::{
    SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof,
    SemHidingPolicy, SemProveOptions,
};

/// Lean-emitted `SVB6` bytes of `PanZk.Bushel.DefeasibleReasonsAndIntention.defeasiblePolicyBook`.
pub const DEFEASIBLE_POLICY_SEMBOOK: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/sem_vm/defeasible_policy.sembook");

/// Atom bit indices matching `PanZk.Bushel.DefeasibleReasonsAndIntention`.
pub const ATOM_KYC_TIER2: u32 = 0;
pub const ATOM_QUOTE_FRESH: u32 = 1;
pub const ATOM_HALT_SIGNAL: u32 = 2;
pub const ATOM_SANCTION_HIT: u32 = 3;
pub const ATOM_PARADOX_ENABLE: u32 = 4;
pub const ATOM_OVERRIDE_EXEMPT: u32 = 5;
pub const ATOM_CYCLE_SEED: u32 = 6;
pub const ATOM_MERKLE_ANCHOR_OK: u32 = 7;
pub const ATOM_SLIPPAGE_OK: u32 = 8;
pub const ATOM_NOT_EXPIRED: u32 = 9;
pub const ATOM_LOT_OK: u32 = 10;
pub const ATOM_ELIGIBLE: u32 = 11;
pub const ATOM_HALT_ACTIVE: u32 = 12;
pub const ATOM_SANCTION_ACTIVE: u32 = 13;
pub const ATOM_PARADOX: u32 = 14;
pub const ATOM_FILL_AUTHORIZED: u32 = 15;

/// Canonical `DRGLINK/BUS/v1` domain words and 256-bit commitment matching `PanZk.ZkLean.SemVmBook` bit-for-bit.
pub use crate::{DOM_DRGLINK_A, DOM_DRGLINK_B, bus_port_commit_256};

/// Canonical `DRGLINK/BUS/v1` schema identifier `"DFPOL1"` for defeasible policy certificates.
pub const SCHEMA_DEFEASIBLE_POLICY_V1: u64 = 0x0000_4446_504F_4C31;

/// Domain tag for immutable maker-authorized [`IntentionRef`] digests.
const INTENTION_REF_DOMAIN: &[u8] = b"DRGINT/REF/v1";

static PINNED_POLICY_PROGRAM: OnceLock<SemVmProgram> = OnceLock::new();

/// Single-bit helper `1u64 << a`.
#[inline]
pub const fn bit_of(atom: u32) -> u64 {
    1u64 << atom
}

/// Errors produced by defeasible policy execution/proving, intention renewal, or `CheckedCarry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefeasibleIntentError {
    SemVm(SemVmError),
    InvalidInput(&'static str),
    PolicyTrapped {
        outcome: SemOutcome,
        supported: u64,
        possible: u64,
    },
    BookDigestMismatch,
    SchemaMismatch,
    OutcomeNotOk(SemOutcome),
    BusCommitMismatch,
    PermanentlyBlocked(PermanentBlockReason),
    /// The world does not admit the policy the maker signed.
    PolicyNotAdmitted,
    InvalidMerkleWitness(&'static str),
    RegistryError(&'static str),
}

impl From<SemVmError> for DefeasibleIntentError {
    fn from(e: SemVmError) -> Self {
        Self::SemVm(e)
    }
}

/// Load the canonical Lean-emitted `defeasible_policy.sembook` (`SVB6`) once.
pub fn pinned_defeasible_policy_program() -> Result<&'static SemVmProgram, DefeasibleIntentError> {
    if let Some(p) = PINNED_POLICY_PROGRAM.get() {
        return Ok(p);
    }
    let parsed = SemVmProgram::from_lean_book_bytes(DEFEASIBLE_POLICY_SEMBOOK)?;
    Ok(PINNED_POLICY_PROGRAM.get_or_init(|| parsed))
}

// =================================================================================================
// 1. Van Gelder-Ross-Schlipf 3-Valued Well-Founded Semantics over `u64` Bitmasks
// =================================================================================================

/// A single propositional defeasible rule over 64 atoms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitRule {
    pub pos_mask: u64,
    pub neg_mask: u64,
    pub concl_bit: u64,
}

/// Finite 64-atom defeasible rule book (`facts` + `rules`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitProgram {
    pub facts: u64,
    pub rules: Vec<BitRule>,
}

/// 3-valued well-founded status of an atom (`Supported`, `Undefined`, `Unsupported`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WfStatus {
    Supported,
    Undefined,
    Unsupported,
}

/// Does rule `r` fire under candidate conclusion mask `i` and defeater mask `j`?
#[inline]
pub const fn fires_rule(j: u64, i: u64, r: BitRule) -> bool {
    (i & r.pos_mask) == r.pos_mask && (j & r.neg_mask) == 0
}

/// Immediate consequence operator `T_P(J, I)` over 64-bit masks.
pub fn step_t(prog: &BitProgram, j: u64, i: u64) -> u64 {
    let mut acc = prog.facts;
    for &r in &prog.rules {
        if fires_rule(j, i, r) {
            acc |= r.concl_bit;
        }
    }
    acc
}

/// Least fixpoint `Gamma_P(J)` of `T_P(J, -)` (guaranteed to stabilize within 64 steps).
pub fn gamma_bits(prog: &BitProgram, j: u64) -> u64 {
    let mut cur = 0u64;
    for _ in 0..64 {
        let next = step_t(prog, j, cur);
        if next == cur {
            return cur;
        }
        cur = next;
    }
    cur
}

/// Van Gelder-Ross-Schlipf alternating fixpoint well-founded model `(supported, possible)`.
pub fn wf_bits(prog: &BitProgram) -> (u64, u64) {
    let mut t = 0u64;
    for _ in 0..64 {
        let next = gamma_bits(prog, gamma_bits(prog, t));
        if next == t {
            return (t, gamma_bits(prog, t));
        }
        t = next;
    }
    (t, gamma_bits(prog, t))
}

/// Read the 3-valued VGRS status of atom `a < 64` from `(supported, possible)`.
#[inline]
pub const fn status_bits(model: (u64, u64), atom: u32) -> WfStatus {
    let m = bit_of(atom);
    if (model.0 & m) != 0 {
        WfStatus::Supported
    } else if (model.1 & m) != 0 {
        WfStatus::Undefined
    } else {
        WfStatus::Unsupported
    }
}

/// Fail-closed admission predicate: strictly `true` iff `status == WfStatus::Supported`.
#[inline]
pub fn admits_atom(prog: &BitProgram, atom: u32) -> bool {
    status_bits(wf_bits(prog), atom) == WfStatus::Supported
}

/// Canonical 6-rule Bushel / CoReceipt defeasible policy rules matching Lean `policyRules`.
pub fn policy_rules() -> [BitRule; 6] {
    [
        BitRule {
            pos_mask: bit_of(ATOM_KYC_TIER2)
                | bit_of(ATOM_QUOTE_FRESH)
                | bit_of(ATOM_MERKLE_ANCHOR_OK)
                | bit_of(ATOM_NOT_EXPIRED),
            neg_mask: 0,
            concl_bit: bit_of(ATOM_ELIGIBLE),
        },
        BitRule {
            pos_mask: bit_of(ATOM_HALT_SIGNAL),
            neg_mask: bit_of(ATOM_OVERRIDE_EXEMPT),
            concl_bit: bit_of(ATOM_HALT_ACTIVE),
        },
        BitRule {
            pos_mask: bit_of(ATOM_SANCTION_HIT),
            neg_mask: 0,
            concl_bit: bit_of(ATOM_SANCTION_ACTIVE),
        },
        BitRule {
            pos_mask: bit_of(ATOM_PARADOX_ENABLE),
            neg_mask: bit_of(ATOM_PARADOX),
            concl_bit: bit_of(ATOM_PARADOX),
        },
        BitRule {
            pos_mask: bit_of(ATOM_ELIGIBLE) | bit_of(ATOM_SLIPPAGE_OK) | bit_of(ATOM_LOT_OK),
            neg_mask: bit_of(ATOM_HALT_ACTIVE)
                | bit_of(ATOM_SANCTION_ACTIVE)
                | bit_of(ATOM_PARADOX),
            concl_bit: bit_of(ATOM_FILL_AUTHORIZED),
        },
        BitRule {
            pos_mask: bit_of(ATOM_FILL_AUTHORIZED) | bit_of(ATOM_CYCLE_SEED),
            neg_mask: 0,
            concl_bit: bit_of(ATOM_FILL_AUTHORIZED),
        },
    ]
}

/// Packed `arg0` input to `defeasiblePolicySrc` (`sem_packed PolicyFactInput`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyFactInput {
    pub base_facts: u8,
    pub observed_slippage_bps: u16,
    pub max_slippage_bps: u16,
    pub now_slot_low: u16,
}

impl PolicyFactInput {
    /// Pack into canonical 64-bit `arg0` with zero reserved bits `[56..64)`.
    pub const fn pack(self) -> u64 {
        (self.base_facts as u64)
            | ((self.observed_slippage_bps as u64) << 8)
            | ((self.max_slippage_bps as u64) << 24)
            | ((self.now_slot_low as u64) << 40)
    }

    /// Unpack low fields (ignoring reserved bits `[56..64)`).
    pub const fn unpack_raw(word: u64) -> Self {
        Self {
            base_facts: (word & 0xFF) as u8,
            observed_slippage_bps: ((word >> 8) & 0xFFFF) as u16,
            max_slippage_bps: ((word >> 24) & 0xFFFF) as u16,
            now_slot_low: ((word >> 40) & 0xFFFF) as u16,
        }
    }

    /// Check zero reserved padding `[56..64)`.
    pub const fn pad_ok(word: u64) -> bool {
        (word >> 56) == 0
    }
}

/// Packed `arg1` input to `defeasiblePolicySrc` (`sem_packed PolicyWindowInput`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyWindowInput {
    pub expiry_slot_low: u16,
    pub fill_amount: u16,
    pub max_fill_amount: u16,
}

impl PolicyWindowInput {
    /// Pack into canonical 64-bit `arg1` with zero reserved bits `[48..64)`.
    pub const fn pack(self) -> u64 {
        (self.expiry_slot_low as u64)
            | ((self.fill_amount as u64) << 16)
            | ((self.max_fill_amount as u64) << 32)
    }

    /// Unpack low fields (ignoring reserved bits `[48..64)`).
    pub const fn unpack_raw(word: u64) -> Self {
        Self {
            expiry_slot_low: (word & 0xFFFF) as u16,
            fill_amount: ((word >> 16) & 0xFFFF) as u16,
            max_fill_amount: ((word >> 32) & 0xFFFF) as u16,
        }
    }

    /// Check zero reserved padding `[48..64)`.
    pub const fn pad_ok(word: u64) -> bool {
        (word >> 48) == 0
    }
}

/// What whoever pins the policy settles of its public inputs. The program decides whether they authorize a fill; it cannot know whether they are
/// true, and the one who proves chooses them. So a receiver accepts only inputs that agree with the pin.
///
/// The observed slippage, the time and the fill are left to the prover. The receivers compare the fill with the amount that is traded. **They do not
/// compare the time.** The times here are the low 16 bits of slots, which come round again, and `now` is what the prover says, so an expiry in a policy
/// excludes nobody. A co-receipt may have an `expiry_era` of its own, which its receiver checks; an issuer's transfer hook has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyTerms {
    /// The base facts, all of them: a halt that is missing here may not be claimed absent by anybody else.
    pub base_facts: u8,
    pub max_slippage_bps: u16,
    pub expiry_slot_low: u16,
    pub max_fill_amount: u16,
}

impl PolicyTerms {
    /// The terms that the inputs `(facts, window)` of a policy are of.
    pub const fn of(facts: PolicyFactInput, window: PolicyWindowInput) -> Self {
        Self {
            base_facts: facts.base_facts,
            max_slippage_bps: facts.max_slippage_bps,
            expiry_slot_low: window.expiry_slot_low,
            max_fill_amount: window.max_fill_amount,
        }
    }

    pub const fn to_bytes(self) -> [u8; 7] {
        let ([a, b], [c, d], [e, f]) = (self.max_slippage_bps.to_le_bytes(), self.expiry_slot_low.to_le_bytes(), self.max_fill_amount.to_le_bytes());
        [self.base_facts, a, b, c, d, e, f]
    }

    pub const fn from_bytes([base_facts, a, b, c, d, e, f]: [u8; 7]) -> Self {
        Self {
            base_facts,
            max_slippage_bps: u16::from_le_bytes([a, b]),
            expiry_slot_low: u16::from_le_bytes([c, d]),
            max_fill_amount: u16::from_le_bytes([e, f]),
        }
    }

    /// Whether the public inputs of a certificate are of these terms.
    pub fn admit(&self, a0: u64, a1: u64) -> bool {
        PolicyFactInput::pad_ok(a0)
            && PolicyWindowInput::pad_ok(a1)
            && *self == Self::of(PolicyFactInput::unpack_raw(a0), PolicyWindowInput::unpack_raw(a1))
    }
}

/// Compute ground fact bitmask from packed `(a0, a1)` matching Lean `policyFactsMask`.
pub const fn policy_facts_mask(a0: u64, a1: u64) -> u64 {
    let f = PolicyFactInput::unpack_raw(a0);
    let w = PolicyWindowInput::unpack_raw(a1);
    let slip_bit = if f.observed_slippage_bps <= f.max_slippage_bps {
        bit_of(ATOM_SLIPPAGE_OK)
    } else {
        0
    };
    let time_bit = if f.now_slot_low <= w.expiry_slot_low {
        bit_of(ATOM_NOT_EXPIRED)
    } else {
        0
    };
    let lot_bit = if w.fill_amount > 0 && w.fill_amount <= w.max_fill_amount {
        bit_of(ATOM_LOT_OK)
    } else {
        0
    };
    (f.base_facts as u64) | slip_bit | time_bit | lot_bit
}

/// Complete 64-atom defeasible policy program derived from `(a0, a1)`.
pub fn policy_program(a0: u64, a1: u64) -> BitProgram {
    BitProgram {
        facts: policy_facts_mask(a0, a1),
        rules: policy_rules().to_vec(),
    }
}

// =================================================================================================
// 2. Salted `DRGLINK/BUS/v1` Commitment & Live `sem_vm` Uniform ZK Prover / Verifier
// =================================================================================================

/// Encode 4 little-endian `u64` words into 32 bytes for cross-protocol `DRGLINK/BUS/v1` transport.
pub fn words4_to_bytes32(words: [u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, w) in words.iter().enumerate() {
        out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Hiding `ZKU1` zero-knowledge certificate for `defeasiblePolicySrc`,
/// exposing its salted 256-bit `DRGLINK/BUS/v1` bus-port commitment in `statement.settled_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefeasiblePolicyCert {
    pub profile: BinZkProfile,
    pub book_digest: BinDigest,
    pub statement: SemVmStatement,
    pub proof: SemVmZkProof,
    pub bus_schema: u64,
    pub bus_commit: [u64; 4],
}

impl DefeasiblePolicyCert {
    /// 32-byte little-endian `DRGLINK/BUS/v1` port commitment (`== statement.settled_root`).
    pub fn bus_commit_bytes(&self) -> [u8; 32] {
        words4_to_bytes32(self.bus_commit)
    }

    /// Canonical 48-byte `DRGLINK/BUS/v1` lift of this certificate's in-circuit `bus_commit`.
    pub fn bus_commit48(&self) -> BinDigest {
        crate::bus_commit256_to_digest48(self.bus_schema, self.bus_commit)
    }

    /// Serialized `SVZ7` proof length in bytes.
    pub fn proof_bytes(&self) -> usize {
        self.proof.byte_len()
    }
}

/// Execute `defeasiblePolicySrc` directly on the Lean-emitted `sem_vm` book with raw `(a0, a1)`,
/// private 256-bit `bus_salt` placed at arena cells `(0, 1)`, and explicit revert `pre_root`.
pub fn execute_raw_defeasible_policy(
    a0: u64,
    a1: u64,
    bus_salt: [u64; 4],
    pre_root: [u64; 4],
) -> Result<SemExecution, DefeasibleIntentError> {
    let prog = pinned_defeasible_policy_program()?;
    let initial_arena = vec![bus_salt[0], bus_salt[1], bus_salt[2], bus_salt[3]];
    Ok(prog.execute(0, a0, a1, 16, pre_root, initial_arena)?)
}

/// Execute and prove a hiding `ZKU1` [`DefeasiblePolicyCert`] over
/// Lean-emitted `defeasible_policy.sembook` under `profile` (`Everyday80` or `Standard128`).
pub fn prove_defeasible_policy(
    fact_input: PolicyFactInput,
    window_input: PolicyWindowInput,
    bus_salt: [u64; 4],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<DefeasiblePolicyCert, DefeasibleIntentError> {
    let a0 = fact_input.pack();
    let a1 = window_input.pack();
    let prog = pinned_defeasible_policy_program()?;
    let exec = execute_raw_defeasible_policy(a0, a1, bus_salt, [0u64; 4])?;

    let (supported, possible) = wf_bits(&policy_program(a0, a1));
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(DefeasibleIntentError::PolicyTrapped {
            outcome: exec.statement.outcome,
            supported,
            possible,
        });
    }

    let expected_commit = bus_port_commit_256(
        SCHEMA_DEFEASIBLE_POLICY_V1,
        [a0, a1, supported, possible],
        bus_salt,
    );
    if exec.statement.settled_root != expected_commit {
        return Err(DefeasibleIntentError::BusCommitMismatch);
    }

    let proof = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
    Ok(DefeasiblePolicyCert {
        profile,
        book_digest: *prog.book_digest(),
        statement: exec.statement,
        proof,
        bus_schema: SCHEMA_DEFEASIBLE_POLICY_V1,
        bus_commit: expected_commit,
    })
}

/// Verify a [`DefeasiblePolicyCert`] against the pinned Lean-emitted `defeasible_policy.sembook`
/// under `ZKU1`.
pub fn verify_defeasible_policy(cert: &DefeasiblePolicyCert) -> Result<(), DefeasibleIntentError> {
    let prog = pinned_defeasible_policy_program()?;
    if cert.book_digest != *prog.book_digest() {
        return Err(DefeasibleIntentError::BookDigestMismatch);
    }
    if cert.bus_schema != SCHEMA_DEFEASIBLE_POLICY_V1 {
        return Err(DefeasibleIntentError::SchemaMismatch);
    }
    if cert.statement.entry_region != 0 {
        return Err(DefeasibleIntentError::InvalidInput("entry_region must be 0"));
    }
    if cert.statement.outcome != SemOutcome::Ok {
        return Err(DefeasibleIntentError::OutcomeNotOk(cert.statement.outcome));
    }
    if cert.statement.settled_root != cert.bus_commit {
        return Err(DefeasibleIntentError::BusCommitMismatch);
    }
    prog.verify(&cert.statement, &cert.proof, &SemHidingPolicy::new(cert.profile, dsig_binfield::Destination::Offchain))?;
    Ok(())
}

/// Cross-protocol `DRGLINK/BUS/v1` binding envelope pairing a verified [`DefeasiblePolicyCert`]
/// with a downstream Bushel / `CoReceipt` / `DRGPOOL5` consumer sharing the private `bus_salt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefeasibleBusPortLink {
    pub schema: u64,
    pub commit: [u64; 4],
    pub a0: u64,
    pub a1: u64,
    pub supported_mask: u64,
    pub possible_mask: u64,
}

impl DefeasibleBusPortLink {
    /// Verify that `cert` is a valid `ZKU1` policy proof AND that its public
    /// `DRGLINK/BUS/v1` commitment opens to `(a0, a1, supported_mask, possible_mask)` under `salt`.
    pub fn verify_with_cert(
        cert: &DefeasiblePolicyCert,
        expected_a0: u64,
        expected_a1: u64,
        salt: [u64; 4],
    ) -> Result<Self, DefeasibleIntentError> {
        verify_defeasible_policy(cert)?;
        if cert.statement.arg0 != expected_a0 || cert.statement.arg1 != expected_a1 {
            return Err(DefeasibleIntentError::InvalidInput(
                "certificate inputs do not match linked bus payload",
            ));
        }
        let (supported_mask, possible_mask) = wf_bits(&policy_program(expected_a0, expected_a1));
        if status_bits((supported_mask, possible_mask), ATOM_FILL_AUTHORIZED)
            != WfStatus::Supported
        {
            return Err(DefeasibleIntentError::PolicyTrapped {
                outcome: SemOutcome::Trap,
                supported: supported_mask,
                possible: possible_mask,
            });
        }
        let recomputed = bus_port_commit_256(
            SCHEMA_DEFEASIBLE_POLICY_V1,
            [expected_a0, expected_a1, supported_mask, possible_mask],
            salt,
        );
        if recomputed != cert.bus_commit {
            return Err(DefeasibleIntentError::BusCommitMismatch);
        }
        Ok(Self {
            schema: cert.bus_schema,
            commit: cert.bus_commit,
            a0: expected_a0,
            a1: expected_a1,
            supported_mask,
            possible_mask,
        })
    }
}

// =================================================================================================
// 3. Zero-Re-Sign `ShieldedIntention` Renewal & Permanent Block Irreversibility
// =================================================================================================

/// Reason an intention is permanently blocked across all monotonic world extensions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PermanentBlockReason {
    NullifierSpent,
    ExpiredSlot,
    CapabilityRevoked,
}

/// Immutable maker-authorized `ShieldedIntention` identity (`IntentionRef` in Lean).
///
/// Crucially independent of evolving `pool_root` and `reg_root`, so a relayer or solver can
/// refresh Merkle witnesses across arbitrary unrelated deposits without touching `sk_spend`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntentionRef {
    pub note_cm: [u8; 32],
    pub leaf_idx: u32,
    pub nullifier: [u8; 32],
    /// Digest of the policy's book ([`SemVmProgram::book_digest`]).
    pub policy_digest: BinDigest,
    pub cap_id: [u8; 32],
    pub reg_slot: usize,
    pub expiry_slot: u64,
    pub nonce: u64,
}

impl IntentionRef {
    /// Cryptographic digest authorized once by the maker (`TurboSHAKE256("DRGINT/REF/v1" || ...)`).
    pub fn maker_auth_digest(&self) -> [u8; 32] {
        let mut msg = Vec::with_capacity(INTENTION_REF_DOMAIN.len() + 32 * 3 + 48 + 8 * 4);
        msg.extend_from_slice(INTENTION_REF_DOMAIN);
        msg.extend_from_slice(&self.note_cm);
        msg.extend_from_slice(&u64::from(self.leaf_idx).to_le_bytes());
        msg.extend_from_slice(&self.nullifier);
        msg.extend_from_slice(&self.policy_digest);
        msg.extend_from_slice(&self.cap_id);
        msg.extend_from_slice(&(self.reg_slot as u64).to_le_bytes());
        msg.extend_from_slice(&self.expiry_slot.to_le_bytes());
        msg.extend_from_slice(&self.nonce.to_le_bytes());
        let mut out = [0u8; 32];
        turboshake256(&msg, 0x1F, &mut out);
        out
    }
}

/// Domain tag for capability revocation registry leaves (`vcRegLeaf` in Lean).
const VC_REG_LEAF_TAG: &[u8] = b"DRGVC/REG/v1";

/// Compute canonical capability revocation registry leaf matching Lean `vcRegLeaf`:
/// `TurboSHAKE256("DRGVC/REG/v1" || slot || cap_id || flag)` (`flag = 0` active, `1` revoked).
pub fn vc_reg_leaf(slot: u64, cap_id: &[u8; 32], flag: u64) -> [u8; 32] {
    let mut msg = [0u8; 12 + 8 + 32 + 8];
    msg[0..12].copy_from_slice(VC_REG_LEAF_TAG);
    msg[12..20].copy_from_slice(&slot.to_le_bytes());
    msg[20..52].copy_from_slice(cap_id);
    msg[52..60].copy_from_slice(&flag.to_le_bytes());
    let mut out = [0u8; 32];
    turboshake256(&msg, 0x1F, &mut out);
    out
}

/// Sparse 4-ary `TurboSHAKE256` Merkle tree (`quad_node_hash`) for the capability revocation
/// registry, producing standard `QuadStep` openings matching `PanZk.Pool.PoolSpend.climb`.
#[derive(Clone, Debug)]
pub struct RegQuadTree {
    depth: usize,
    nodes: BTreeMap<(usize, usize), [u8; 32]>,
    empty: Vec<[u8; 32]>,
}

impl RegQuadTree {
    pub fn new(depth: usize) -> Self {
        let mut empty = Vec::with_capacity(depth + 1);
        let mut cur = [0u8; 32];
        empty.push(cur);
        for _ in 0..depth {
            cur = quad_node_hash(&[cur, cur, cur, cur]);
            empty.push(cur);
        }
        Self { depth, nodes: BTreeMap::new(), empty }
    }

    pub fn capacity(&self) -> usize {
        1usize << (2 * self.depth)
    }

    fn node(&self, level: usize, idx: usize) -> [u8; 32] {
        self.nodes.get(&(level, idx)).copied().unwrap_or(self.empty[level])
    }

    pub fn root(&self) -> [u8; 32] {
        self.node(self.depth, 0)
    }

    pub fn set_leaf(&mut self, slot: usize, leaf: [u8; 32]) -> Result<(), DefeasibleIntentError> {
        if slot >= self.capacity() {
            return Err(DefeasibleIntentError::RegistryError("reg_slot out of range"));
        }
        let mut idx = slot;
        let mut cur = leaf;
        self.nodes.insert((0, idx), cur);
        for lvl in 0..self.depth {
            let group = idx >> 2;
            let children = core::array::from_fn(|i| self.node(lvl, group * 4 + i));
            cur = quad_node_hash(&children);
            idx = group;
            self.nodes.insert((lvl + 1, idx), cur);
        }
        Ok(())
    }

    pub fn path(&self, slot: usize) -> Result<Vec<QuadStep>, DefeasibleIntentError> {
        if slot >= self.capacity() {
            return Err(DefeasibleIntentError::RegistryError("reg_slot out of range"));
        }
        let mut steps = Vec::with_capacity(self.depth);
        let mut idx = slot;
        for lvl in 0..self.depth {
            let group = idx >> 2;
            let position = (idx & 3) as u8;
            let mut siblings = [[0u8; 32]; 3];
            let mut s = 0usize;
            for i in 0..4usize {
                if i != usize::from(position) {
                    siblings[s] = self.node(lvl, group * 4 + i);
                    s += 1;
                }
            }
            steps.push(QuadStep { position, siblings });
            idx = group;
        }
        Ok(steps)
    }
}

/// Mutable world anchor (`IntentionPin` in Lean) attaching fresh Merkle witnesses to an
/// immutable [`IntentionRef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntentionPin {
    pub intention_ref: IntentionRef,
    pub maker_auth_digest: [u8; 32],
    pub pool_root: [u8; 32],
    pub pool_path: Vec<QuadStep>,
    pub reg_root: [u8; 32],
    pub reg_path: Vec<QuadStep>,
    pub anchored_slot: u64,
}

/// Monotonic shielded pool + capability revocation registry world state (`WorldState` in Lean).
#[derive(Clone, Debug)]
pub struct ShieldedWorld {
    pub pool_tree: SparsePool5Tree,
    pub reg_tree: RegQuadTree,
    pub reg_cap_ids: BTreeMap<usize, ([u8; 32], bool)>,
    pub spent_nullifiers: BTreeSet<[u8; 32]>,
    /// Digests of the policy books a pin may name (`admittedPolicies` in Lean).
    pub admitted_policies: BTreeSet<BinDigest>,
    pub now_slot: u64,
}

impl ShieldedWorld {
    /// Create a fresh depth-12 `DRGPOOL5` tree and depth-`reg_depth` capability registry at `now_slot`.
    pub fn new(reg_depth: usize, now_slot: u64) -> Self {
        Self {
            pool_tree: SparsePool5Tree::new(POOL5_QUAD_DEPTH)
                .expect("POOL5_QUAD_DEPTH is valid"),
            reg_tree: RegQuadTree::new(reg_depth),
            reg_cap_ids: BTreeMap::new(),
            spent_nullifiers: BTreeSet::new(),
            admitted_policies: BTreeSet::new(),
            now_slot,
        }
    }

    /// Deposit a `DRGPOOL5` note commitment into the append-only 4-ary pool tree.
    pub fn deposit_note(&mut self, note: &DrgPool5Note) -> Result<(u32, [u8; 32]), DefeasibleIntentError> {
        let cm = note.commitment();
        self.pool_tree
            .insert(cm)
            .ok_or(DefeasibleIntentError::InvalidMerkleWitness("pool tree full or zero commitment"))
    }

    /// Register an active (`flag = 0`) capability `cap_id` at `reg_slot`.
    pub fn register_cap(
        &mut self,
        reg_slot: usize,
        cap_id: [u8; 32],
    ) -> Result<[u8; 32], DefeasibleIntentError> {
        let leaf = vc_reg_leaf(reg_slot as u64, &cap_id, 0);
        self.reg_tree
            .set_leaf(reg_slot, leaf)
            .map_err(|_| DefeasibleIntentError::RegistryError("reg_slot out of range"))?;
        self.reg_cap_ids.insert(reg_slot, (cap_id, false));
        Ok(self.reg_tree.root())
    }

    /// Monotonically revoke capability at `reg_slot` (`flag = 0 -> 1`, irreversible!).
    pub fn revoke_cap(&mut self, reg_slot: usize) -> Result<[u8; 32], DefeasibleIntentError> {
        let Some((cap_id, revoked)) = self.reg_cap_ids.get_mut(&reg_slot) else {
            return Err(DefeasibleIntentError::RegistryError("unknown reg_slot"));
        };
        *revoked = true;
        let leaf = vc_reg_leaf(reg_slot as u64, cap_id, 1);
        self.reg_tree
            .set_leaf(reg_slot, leaf)
            .map_err(|_| DefeasibleIntentError::RegistryError("reg_slot out of range"))?;
        Ok(self.reg_tree.root())
    }

    /// Admit a policy book; pins that name it can then be anchored.
    pub fn admit_policy(&mut self, book_digest: BinDigest) {
        self.admitted_policies.insert(book_digest);
    }

    /// Withdraw a policy book. Pins that name it are refused until it is admitted again.
    pub fn withdraw_policy(&mut self, book_digest: &BinDigest) {
        self.admitted_policies.remove(book_digest);
    }

    /// Monotonically record a spent nullifier (irreversible!).
    pub fn mark_nullifier_spent(&mut self, nullifier: [u8; 32]) {
        self.spent_nullifiers.insert(nullifier);
    }

    /// Monotonically advance `now_slot`.
    pub fn advance_slot(&mut self, new_slot: u64) -> Result<(), DefeasibleIntentError> {
        if new_slot < self.now_slot {
            return Err(DefeasibleIntentError::InvalidInput("world slot cannot move backwards"));
        }
        self.now_slot = new_slot;
        Ok(())
    }

    /// Check whether `r` is permanently blocked in this world state.
    pub fn permanent_block(&self, r: &IntentionRef) -> Option<PermanentBlockReason> {
        if self.spent_nullifiers.contains(&r.nullifier) {
            return Some(PermanentBlockReason::NullifierSpent);
        }
        if self.now_slot > r.expiry_slot {
            return Some(PermanentBlockReason::ExpiredSlot);
        }
        if let Some(&(cap_id, revoked)) = self.reg_cap_ids.get(&r.reg_slot) {
            if cap_id == r.cap_id && revoked {
                return Some(PermanentBlockReason::CapabilityRevoked);
            }
        }
        None
    }

    /// Anchor an initial [`IntentionPin`] for a maker's immutable [`IntentionRef`].
    pub fn anchor_pin(&self, r: IntentionRef) -> Result<IntentionPin, DefeasibleIntentError> {
        let digest = r.maker_auth_digest();
        let pin = IntentionPin {
            intention_ref: r,
            maker_auth_digest: digest,
            pool_root: [0u8; 32],
            pool_path: Vec::new(),
            reg_root: [0u8; 32],
            reg_path: Vec::new(),
            anchored_slot: self.now_slot,
        };
        renew_pin(self, &pin)
    }
}

/// Climb a 4-ary `DRGPOOL5` Merkle path and verify both computed root and leaf index.
pub fn verify_pool5_quad_path(
    leaf_cm: [u8; 32],
    leaf_idx: u32,
    path: &[QuadStep],
    expected_root: [u8; 32],
) -> bool {
    if path.len() != POOL5_QUAD_DEPTH {
        return false;
    }
    let mut cur = leaf_cm;
    let mut derived_idx = 0u32;
    for (lvl, step) in path.iter().enumerate() {
        if step.position >= 4 {
            return false;
        }
        derived_idx |= u32::from(step.position) << (2 * lvl);
        let mut children = [[0u8; 32]; 4];
        let mut s = 0usize;
        for slot in 0..4usize {
            if slot == usize::from(step.position) {
                children[slot] = cur;
            } else {
                children[slot] = step.siblings[s];
                s += 1;
            }
        }
        cur = quad_node_hash(&children);
    }
    derived_idx == leaf_idx && cur == expected_root
}

/// Climb a 4-ary capability registry `QuadStep` path and verify root + leaf slot.
pub fn verify_reg_quad_path(
    leaf: [u8; 32],
    reg_slot: usize,
    path: &[QuadStep],
    expected_root: [u8; 32],
) -> bool {
    let mut cur = leaf;
    let mut derived_slot = 0usize;
    for (lvl, step) in path.iter().enumerate() {
        if step.position >= 4 {
            return false;
        }
        derived_slot |= usize::from(step.position) << (2 * lvl);
        let mut children = [[0u8; 32]; 4];
        let mut s = 0usize;
        for slot in 0..4usize {
            if slot == usize::from(step.position) {
                children[slot] = cur;
            } else {
                children[slot] = step.siblings[s];
                s += 1;
            }
        }
        cur = quad_node_hash(&children);
    }
    derived_slot == reg_slot && cur == expected_root
}

/// **Zero-Re-Sign Support Recapture (`renew_pin`):**
/// Re-anchors `pin` to `world`'s updated `pool_root` and `reg_root` WITHOUT touching `sk_spend`
/// or altering `pin.intention_ref` / `pin.maker_auth_digest`!
/// Strictly refuses permanently blocked intentions (`NullifierSpent`, `ExpiredSlot`, `CapabilityRevoked`).
pub fn renew_pin(
    world: &ShieldedWorld,
    pin: &IntentionPin,
) -> Result<IntentionPin, DefeasibleIntentError> {
    if pin.maker_auth_digest != pin.intention_ref.maker_auth_digest() {
        return Err(DefeasibleIntentError::InvalidInput("maker_auth_digest mismatch"));
    }
    if let Some(reason) = world.permanent_block(&pin.intention_ref) {
        return Err(DefeasibleIntentError::PermanentlyBlocked(reason));
    }
    let (pool_path, pool_root) = world
        .pool_tree
        .opening(pin.intention_ref.leaf_idx)
        .ok_or(DefeasibleIntentError::InvalidMerkleWitness("leaf_idx not in pool tree"))?;
    let reg_path = world
        .reg_tree
        .path(pin.intention_ref.reg_slot)
        .map_err(|_| DefeasibleIntentError::InvalidMerkleWitness("reg_slot not in registry"))?;
    let reg_root = world.reg_tree.root();

    let renewed = IntentionPin {
        intention_ref: pin.intention_ref.clone(),
        maker_auth_digest: pin.maker_auth_digest,
        pool_root,
        pool_path,
        reg_root,
        reg_path,
        anchored_slot: world.now_slot,
    };
    verify_pin_admissible(world, &renewed)?;
    Ok(renewed)
}

/// Verify that `pin` is admissible against `world`:
/// unspent, unexpired, signed under an admitted policy, valid `DRGPOOL5` leaf Merkle opening to `world.pool_tree.root()`,
/// and valid active (`flag = 0`) capability non-revocation opening to `world.reg_tree.root()`.
pub fn verify_pin_admissible(
    world: &ShieldedWorld,
    pin: &IntentionPin,
) -> Result<(), DefeasibleIntentError> {
    if pin.maker_auth_digest != pin.intention_ref.maker_auth_digest() {
        return Err(DefeasibleIntentError::InvalidInput("maker_auth_digest mismatch"));
    }
    if let Some(reason) = world.permanent_block(&pin.intention_ref) {
        return Err(DefeasibleIntentError::PermanentlyBlocked(reason));
    }
    if !world.admitted_policies.contains(&pin.intention_ref.policy_digest) {
        return Err(DefeasibleIntentError::PolicyNotAdmitted);
    }
    let live_pool_root = world.pool_tree.root();
    if pin.pool_root != live_pool_root
        || !verify_pool5_quad_path(
            pin.intention_ref.note_cm,
            pin.intention_ref.leaf_idx,
            &pin.pool_path,
            live_pool_root,
        )
    {
        return Err(DefeasibleIntentError::InvalidMerkleWitness(
            "pool Merkle path does not open note_cm at current pool_root",
        ));
    }
    let live_reg_root = world.reg_tree.root();
    let active_leaf = vc_reg_leaf(pin.intention_ref.reg_slot as u64, &pin.intention_ref.cap_id, 0);
    if pin.reg_root != live_reg_root
        || !verify_reg_quad_path(
            active_leaf,
            pin.intention_ref.reg_slot,
            &pin.reg_path,
            live_reg_root,
        )
    {
        return Err(DefeasibleIntentError::InvalidMerkleWitness(
            "capability non-revocation path invalid or revoked",
        ));
    }
    Ok(())
}

// =================================================================================================
// 4. Cryptographic `CheckedCarry` Schema-Safe Title Migration & Shared-Origin Admission
// =================================================================================================

/// Checked 64-bit vault document (`VatDoc64` in Lean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VatDoc64 {
    pub tax_bps: u64,
    pub fee_bps: u64,
}

/// Semantic vault field edit (`VatEdit64` in Lean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VatEdit64 {
    pub slot: u64,
    pub value: u64,
}

/// Schema V1 edit semantics: slot `3` = `tax_bps`, slot `8` = `fee_bps`.
pub const fn old_edit_step64(doc: VatDoc64, edit: VatEdit64) -> Option<VatDoc64> {
    if edit.slot == 3 {
        Some(VatDoc64 { tax_bps: edit.value, ..doc })
    } else if edit.slot == 8 {
        Some(VatDoc64 { fee_bps: edit.value, ..doc })
    } else {
        None
    }
}

/// Schema V2 edit semantics: slot `7` = `tax_bps`, slot `3` = `fee_bps` (`3` was reassigned!).
pub const fn next_edit_step64(doc: VatDoc64, edit: VatEdit64) -> Option<VatDoc64> {
    if edit.slot == 7 {
        Some(VatDoc64 { tax_bps: edit.value, ..doc })
    } else if edit.slot == 3 {
        Some(VatDoc64 { fee_bps: edit.value, ..doc })
    } else {
        None
    }
}

/// `CheckedCarry` schema-safe edit translator (`V1 -> V2`: `3 -> 7`, `8 -> 3`).
pub const fn translate_edit64(edit: VatEdit64) -> Option<VatEdit64> {
    if edit.slot == 3 {
        Some(VatEdit64 { slot: 7, value: edit.value })
    } else if edit.slot == 8 {
        Some(VatEdit64 { slot: 3, value: edit.value })
    } else {
        None
    }
}

/// Cryptographic shared-origin identity (`CryptoOrigin` in Lean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CryptoOrigin {
    pub domain: [u8; 32],
    pub genesis: [u8; 32],
    pub tx_digest: [u8; 32],
    pub effect_index: u64,
}

/// Recorded shared-origin receipt in a [`CryptoCarryJournal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CryptoReceipt {
    pub origin: CryptoOrigin,
    pub meaning: [u8; 32],
    pub outcome: [u8; 32],
}

/// Result of admitting a cryptographic `CheckedCarry` request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CarryAdmitResult {
    Accepted([u8; 32]),
    Replayed([u8; 32]),
    Refused,
}

/// Cryptographic shared-origin recovery journal (`admitCryptoCarry` in Lean).
#[derive(Clone, Debug, Default)]
pub struct CryptoCarryJournal {
    receipts: Vec<CryptoReceipt>,
}

impl CryptoCarryJournal {
    pub fn new() -> Self {
        Self { receipts: Vec::new() }
    }

    /// Admit `(origin, meaning, outcome)` against `reg_root` and a capability non-revocation path:
    /// * same `origin` + same `meaning` => idempotent `Replayed(recorded_outcome)`;
    /// * same `origin` + different `meaning` => strictly `Refused`;
    /// * fresh `origin` => `Accepted` iff `reg_path` opens active `vc_reg_leaf(reg_slot, cap_id, 0)`
    ///   to `reg_root`, else `Refused`!
    pub fn admit(
        &mut self,
        reg_root: [u8; 32],
        origin: CryptoOrigin,
        meaning: [u8; 32],
        outcome: [u8; 32],
        reg_slot: usize,
        cap_id: [u8; 32],
        reg_path: &[QuadStep],
    ) -> CarryAdmitResult {
        for r in &self.receipts {
            if r.origin == origin {
                return if r.meaning == meaning {
                    CarryAdmitResult::Replayed(r.outcome)
                } else {
                    CarryAdmitResult::Refused
                };
            }
        }
        let active_leaf = vc_reg_leaf(reg_slot as u64, &cap_id, 0);
        if verify_reg_quad_path(active_leaf, reg_slot, reg_path, reg_root) {
            self.receipts.push(CryptoReceipt { origin, meaning, outcome });
            CarryAdmitResult::Accepted(outcome)
        } else {
            CarryAdmitResult::Refused
        }
    }
}

// =================================================================================================
// 5. Coalgebraic Checked `u64` Partial-Fill Membrane (`step_fill64`, `run_fill_chain64`)
// =================================================================================================

/// Coalgebraic checked `u64` partial-fill form (`PartialFillForm64` in Lean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartialFillForm64 {
    pub sell_asset: [u8; 32],
    pub buy_asset: [u8; 32],
    pub total_sell: u64,
    pub total_min_buy: u64,
    pub rem_sell: u64,
    pub min_lot: u64,
    pub expiry_slot: u64,
    pub cum_sold: u64,
    pub cum_buy_rcvd: u64,
}

impl PartialFillForm64 {
    /// Construct a fresh open partial-fill form (`rem_sell = total_sell`, `cum_* = 0`).
    pub const fn open(
        sell_asset: [u8; 32],
        buy_asset: [u8; 32],
        total_sell: u64,
        total_min_buy: u64,
        min_lot: u64,
        expiry_slot: u64,
    ) -> Option<Self> {
        if total_sell == 0 {
            return None;
        }
        Some(Self {
            sell_asset,
            buy_asset,
            total_sell,
            total_min_buy,
            rem_sell: total_sell,
            min_lot,
            expiry_slot,
            cum_sold: 0,
            cum_buy_rcvd: 0,
        })
    }

    /// Exact coalgebraic invariant (`PartialFillForm64.Inv` in Lean).
    pub const fn invariant(&self) -> bool {
        self.total_sell > 0
            && (self.cum_sold as u128) + (self.rem_sell as u128) == (self.total_sell as u128)
            && (self.cum_sold as u128) * (self.total_min_buy as u128)
                <= (self.cum_buy_rcvd as u128) * (self.total_sell as u128)
    }
}

/// One proposed partial fill step (`FillStep64` in Lean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FillStep64 {
    pub sold: u64,
    pub buy_delivered: u64,
    pub now_slot: u64,
}

/// Certified output turn emitted by an accepted [`step_fill64`] transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FillTurn64 {
    pub sell_asset: [u8; 32],
    pub buy_asset: [u8; 32],
    pub sold: u64,
    pub buy_delivered: u64,
    pub rem_after: u64,
}

/// Rejection reasons for [`step_fill64`] / [`run_fill_chain64`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FillErr64 {
    Expired,
    ZeroFill,
    Overfill,
    BelowMinLot,
    UnderpaidProRata,
    Overflow64,
}

/// Single coalgebraic checked `u64` partial-fill transition (`stepFill64` in Lean).
pub fn step_fill64(
    form: PartialFillForm64,
    step: FillStep64,
) -> Result<(FillTurn64, Option<PartialFillForm64>), FillErr64> {
    if step.now_slot > form.expiry_slot {
        return Err(FillErr64::Expired);
    }
    if step.sold == 0 {
        return Err(FillErr64::ZeroFill);
    }
    let Some(rem_after) = form.rem_sell.checked_sub(step.sold) else {
        return Err(FillErr64::Overfill);
    };
    if rem_after != 0 && step.sold < form.min_lot {
        return Err(FillErr64::BelowMinLot);
    }
    if u128::from(step.sold) * u128::from(form.total_min_buy)
        > u128::from(step.buy_delivered) * u128::from(form.total_sell)
    {
        return Err(FillErr64::UnderpaidProRata);
    }
    let Some(cum_sold) = form.cum_sold.checked_add(step.sold) else {
        return Err(FillErr64::Overflow64);
    };
    let Some(cum_buy_rcvd) = form.cum_buy_rcvd.checked_add(step.buy_delivered) else {
        return Err(FillErr64::Overflow64);
    };
    let turn = FillTurn64 {
        sell_asset: form.sell_asset,
        buy_asset: form.buy_asset,
        sold: step.sold,
        buy_delivered: step.buy_delivered,
        rem_after,
    };
    if rem_after == 0 {
        Ok((turn, None))
    } else {
        Ok((
            turn,
            Some(PartialFillForm64 {
                rem_sell: rem_after,
                cum_sold,
                cum_buy_rcvd,
                ..form
            }),
        ))
    }
}

/// Execute a multi-step coalgebraic partial-fill chain (`runFillChain64` in Lean).
pub fn run_fill_chain64(
    mut form: PartialFillForm64,
    steps: &[FillStep64],
) -> Result<(Vec<FillTurn64>, Option<PartialFillForm64>), FillErr64> {
    let mut turns = Vec::with_capacity(steps.len());
    for (idx, &step) in steps.iter().enumerate() {
        let (turn, next) = step_fill64(form, step)?;
        turns.push(turn);
        match next {
            None => {
                if idx + 1 == steps.len() {
                    return Ok((turns, None));
                } else {
                    return Err(FillErr64::Overfill);
                }
            }
            Some(next_form) => form = next_form,
        }
    }
    Ok((turns, Some(form)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::{
        APP_TAG_STANDARD, pool5_nullifier, pool5_owner_root, pool5_pk_prf,
    };
    use std::time::Instant;

    fn valid_baseline_fact(extra_base: u8) -> PolicyFactInput {
        PolicyFactInput {
            base_facts: (bit_of(ATOM_KYC_TIER2)
                | bit_of(ATOM_QUOTE_FRESH)
                | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8
                | extra_base,
            observed_slippage_bps: 30,
            max_slippage_bps: 50,
            now_slot_low: 100,
        }
    }

    fn valid_baseline_window() -> PolicyWindowInput {
        PolicyWindowInput {
            expiry_slot_low: 200,
            fill_amount: 100,
            max_fill_amount: 500,
        }
    }

    #[test]
    fn vgrs_three_valued_laws_match_lean() {
        // 1. Pure positive cycle without facts: unsupported!
        let pos_cycle = BitProgram {
            facts: 0,
            rules: vec![BitRule {
                pos_mask: bit_of(ATOM_FILL_AUTHORIZED),
                neg_mask: 0,
                concl_bit: bit_of(ATOM_FILL_AUTHORIZED),
            }],
        };
        assert_eq!(status_bits(wf_bits(&pos_cycle), ATOM_FILL_AUTHORIZED), WfStatus::Unsupported);
        assert!(!admits_atom(&pos_cycle, ATOM_FILL_AUTHORIZED));

        // 2. Self-defeating paradox `p :- not p`: strictly `.undefined` and fails closed!
        let paradox = BitProgram {
            facts: 0,
            rules: vec![BitRule {
                pos_mask: 0,
                neg_mask: bit_of(ATOM_PARADOX),
                concl_bit: bit_of(ATOM_PARADOX),
            }],
        };
        assert_eq!(status_bits(wf_bits(&paradox), ATOM_PARADOX), WfStatus::Undefined);
        assert!(!admits_atom(&paradox, ATOM_PARADOX));

        // 3. Governance override defeats HALT_SIGNAL in 2 alternating rounds -> Supported!
        let f_override = valid_baseline_fact(
            (bit_of(ATOM_HALT_SIGNAL) | bit_of(ATOM_OVERRIDE_EXEMPT)) as u8,
        );
        let p_override = policy_program(f_override.pack(), valid_baseline_window().pack());
        assert_eq!(status_bits(wf_bits(&p_override), ATOM_HALT_ACTIVE), WfStatus::Unsupported);
        assert_eq!(status_bits(wf_bits(&p_override), ATOM_FILL_AUTHORIZED), WfStatus::Supported);
        assert!(admits_atom(&p_override, ATOM_FILL_AUTHORIZED));

        // 4. SANCTION_HIT is un-overridable even with OVERRIDE_EXEMPT!
        let f_sanction = valid_baseline_fact(
            (bit_of(ATOM_SANCTION_HIT) | bit_of(ATOM_OVERRIDE_EXEMPT)) as u8,
        );
        let p_sanction = policy_program(f_sanction.pack(), valid_baseline_window().pack());
        assert_eq!(status_bits(wf_bits(&p_sanction), ATOM_SANCTION_ACTIVE), WfStatus::Supported);
        assert_eq!(status_bits(wf_bits(&p_sanction), ATOM_FILL_AUTHORIZED), WfStatus::Unsupported);

        // 5. PARADOX_ENABLE forces FILL_AUTHORIZED to `.undefined` and fails closed!
        let f_paradox = valid_baseline_fact(bit_of(ATOM_PARADOX_ENABLE) as u8);
        let p_paradox = policy_program(f_paradox.pack(), valid_baseline_window().pack());
        assert_eq!(status_bits(wf_bits(&p_paradox), ATOM_PARADOX), WfStatus::Undefined);
        assert_eq!(status_bits(wf_bits(&p_paradox), ATOM_FILL_AUTHORIZED), WfStatus::Undefined);
        assert!(!admits_atom(&p_paradox, ATOM_FILL_AUTHORIZED));
    }

    #[test]
    fn defeasible_policy_sem_vm_uniform_everyday80_and_standard128() {
        let salt = [
            0x1122_3344_5566_7788u64,
            0x99AA_BBCC_DDEE_FF00,
            0xCAFE_BABE_DEAD_BEEF,
            0x0123_4567_89AB_CDEF,
        ];
        // Case A: Baseline valid policy under Everyday80 (`ZKU1`).
        let fact_a = valid_baseline_fact(0);
        let win_a = valid_baseline_window();
        let t0 = Instant::now();
        let cert_ev80 =
            prove_defeasible_policy(fact_a, win_a, salt, BinZkProfile::Everyday80, [0x42; 32])
                .expect("valid baseline policy must prove under Everyday80");
        let prove_ev80_ms = t0.elapsed().as_secs_f64() * 1e3;
        let tv0 = Instant::now();
        verify_defeasible_policy(&cert_ev80).expect("Everyday80 policy proof must verify");
        let verify_ev80_ms = tv0.elapsed().as_secs_f64() * 1e3;

        // Cross-link via DRGLINK/BUS/v1!
        let link = DefeasibleBusPortLink::verify_with_cert(
            &cert_ev80,
            fact_a.pack(),
            win_a.pack(),
            salt,
        )
        .expect("DRGLINK/BUS/v1 binding must succeed with matching salt");
        assert_eq!(link.commit, cert_ev80.bus_commit);

        // Wrong salt must fail DRGLINK/BUS/v1 opening!
        let mut bad_salt = salt;
        bad_salt[0] ^= 1;
        assert!(matches!(
            DefeasibleBusPortLink::verify_with_cert(&cert_ev80, fact_a.pack(), win_a.pack(), bad_salt),
            Err(DefeasibleIntentError::BusCommitMismatch)
        ));

        // Tampered bus_commit / settled_root must fail verification!
        let mut tampered = cert_ev80.clone();
        tampered.statement.settled_root[0] ^= 1;
        tampered.bus_commit[0] ^= 1;
        assert!(verify_defeasible_policy(&tampered).is_err());

        // Case B: Governance override defeating active circuit-breaker halt under Standard128 (`ZKU1`)!
        let fact_b = valid_baseline_fact(
            (bit_of(ATOM_HALT_SIGNAL) | bit_of(ATOM_OVERRIDE_EXEMPT)) as u8,
        );
        let t1 = Instant::now();
        let cert_s128 =
            prove_defeasible_policy(fact_b, win_a, salt, BinZkProfile::Standard128, [0x77; 32])
                .expect("governance-overridden halt must prove under Standard128");
        let prove_s128_ms = t1.elapsed().as_secs_f64() * 1e3;
        let tv1 = Instant::now();
        verify_defeasible_policy(&cert_s128).expect("Standard128 policy proof must verify");
        let verify_s128_ms = tv1.elapsed().as_secs_f64() * 1e3;

        println!(
            "defeasible_policy sem_vm Uniform: Everyday80 prove={prove_ev80_ms:.1}ms verify={verify_ev80_ms:.1}ms bytes={} | Standard128 prove={prove_s128_ms:.1}ms verify={verify_s128_ms:.1}ms bytes={}",
            cert_ev80.proof_bytes(),
            cert_s128.proof_bytes(),
        );
    }

    #[test]
    fn defeasible_policy_live_defeaters_paradox_cycle_and_padding_trap() {
        let salt = [0xAA, 0xBB, 0xCC, 0xDD];
        let pre_root = [0xDEAD_0001, 0xDEAD_0002, 0xDEAD_0003, 0xDEAD_0004];
        let win = valid_baseline_window();

        let trapping_cases: Vec<(&str, u64, u64)> = vec![
            (
                "active_circuit_breaker_halt",
                valid_baseline_fact(bit_of(ATOM_HALT_SIGNAL) as u8).pack(),
                win.pack(),
            ),
            (
                "sanction_overrides_governance_exempt",
                valid_baseline_fact(
                    (bit_of(ATOM_SANCTION_HIT) | bit_of(ATOM_OVERRIDE_EXEMPT)) as u8,
                )
                .pack(),
                win.pack(),
            ),
            (
                "paradox_undefined_fails_closed",
                valid_baseline_fact(bit_of(ATOM_PARADOX_ENABLE) as u8).pack(),
                win.pack(),
            ),
            (
                "positive_cycle_without_kyc",
                PolicyFactInput {
                    base_facts: (bit_of(ATOM_QUOTE_FRESH)
                        | bit_of(ATOM_MERKLE_ANCHOR_OK)
                        | bit_of(ATOM_CYCLE_SEED)) as u8,
                    observed_slippage_bps: 10,
                    max_slippage_bps: 50,
                    now_slot_low: 100,
                }
                .pack(),
                win.pack(),
            ),
            (
                "slippage_exceeded",
                PolicyFactInput {
                    observed_slippage_bps: 51,
                    ..valid_baseline_fact(0)
                }
                .pack(),
                win.pack(),
            ),
            (
                "expired_slot",
                PolicyFactInput {
                    now_slot_low: 201,
                    ..valid_baseline_fact(0)
                }
                .pack(),
                win.pack(),
            ),
            (
                "zero_fill_lot",
                valid_baseline_fact(0).pack(),
                PolicyWindowInput { fill_amount: 0, ..win }.pack(),
            ),
            (
                "over_max_fill_lot",
                valid_baseline_fact(0).pack(),
                PolicyWindowInput { fill_amount: 501, ..win }.pack(),
            ),
            (
                "bad_arg0_reserved_padding",
                valid_baseline_fact(0).pack() | (1u64 << 56),
                win.pack(),
            ),
            (
                "bad_arg1_reserved_padding",
                valid_baseline_fact(0).pack(),
                win.pack() | (1u64 << 48),
            ),
        ];

        for (label, a0, a1) in trapping_cases {
            let exec = execute_raw_defeasible_policy(a0, a1, salt, pre_root)
                .expect("sem_vm execution should complete cleanly in Trap state");
            assert_eq!(
                exec.statement.outcome,
                SemOutcome::Trap,
                "case '{label}' must trap on defeasiblePolicySrc"
            );
            assert_eq!(
                exec.statement.settled_root, pre_root,
                "case '{label}' must atomically revert settled_root to pre_root on Trap"
            );
        }
    }

    #[test]
    fn zero_resign_merkle_renewal_across_1000_pool5_deposits_and_zk_policy_link() {
        let mut world = ShieldedWorld::new(4, 100);
        let sk_spend = [0x33u8; 32];
        let pk_prf = pool5_pk_prf(&sk_spend);
        let owner_root = pool5_owner_root(&pk_prf, &[0u8; 32]);
        let maker_note = DrgPool5Note {
            asset_id: [0xA1u8; 32],
            amount: 50_000,
            owner_root,
            app_tag: APP_TAG_STANDARD,
            salt: [0x11u8; 24],
        };
        let (leaf_idx, root0) = world.deposit_note(&maker_note).unwrap();
        let note_cm = maker_note.commitment();
        let nullifier = pool5_nullifier(&sk_spend, &note_cm, u64::from(leaf_idx), &[0x09u8; 32]);
        let cap_id = [0xC4u8; 32];
        let reg_slot = 7usize;
        world.register_cap(reg_slot, cap_id).unwrap();

        let policy_digest = *pinned_defeasible_policy_program().unwrap().book_digest();
        world.admit_policy(policy_digest);
        // Maker authorizes `IntentionRef` ONCE at slot 100 (root0).
        let intention_ref = IntentionRef {
            note_cm,
            leaf_idx,
            nullifier,
            policy_digest,
            cap_id,
            reg_slot,
            expiry_slot: 500,
            nonce: 1,
        };
        let pin0 = world.anchor_pin(intention_ref).expect("initial anchor must succeed");
        assert_eq!(pin0.pool_root, root0);
        verify_pin_admissible(&world, &pin0).unwrap();

        // Now 1,024 unrelated DRGPOOL5 deposits advance `pool_root_0 -> pool_root_1` and advance slot to 180!
        for i in 0u32..1024 {
            let mut salt = [0u8; 24];
            salt[..4].copy_from_slice(&i.to_le_bytes());
            let other = DrgPool5Note {
                asset_id: [0xB2u8; 32],
                amount: 1_000 + u64::from(i),
                owner_root: [((i & 0xFF) as u8).wrapping_add(1); 32],
                app_tag: APP_TAG_STANDARD,
                salt,
            };
            world.deposit_note(&other).unwrap();
        }
        world.advance_slot(180).unwrap();
        let root1 = world.pool_tree.root();
        assert_ne!(root0, root1, "1,024 deposits must advance pool_root");

        // Old pin0 is stale at root1!
        assert!(matches!(
            verify_pin_admissible(&world, &pin0),
            Err(DefeasibleIntentError::InvalidMerkleWitness(_))
        ));

        // Relayer re-anchors `pin0 -> pin1` WITHOUT touching `sk_spend` or re-signing!
        let pin1 = renew_pin(&world, &pin0).expect("zero-re-sign renewal must succeed");
        assert_eq!(pin1.intention_ref, pin0.intention_ref);
        assert_eq!(pin1.maker_auth_digest, pin0.maker_auth_digest);
        assert_eq!(pin1.pool_root, root1);
        verify_pin_admissible(&world, &pin1).expect("renewed pin must verify at root1");

        // Link renewed anchor to a live `defeasiblePolicySrc` ZK proof under Everyday80!
        let fact = PolicyFactInput {
            base_facts: (bit_of(ATOM_KYC_TIER2)
                | bit_of(ATOM_QUOTE_FRESH)
                | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
            observed_slippage_bps: 15,
            max_slippage_bps: 40,
            now_slot_low: world.now_slot as u16,
        };
        let win = PolicyWindowInput {
            expiry_slot_low: pin1.intention_ref.expiry_slot as u16,
            fill_amount: 1_000,
            max_fill_amount: 5_000,
        };
        let salt = [0xFE01, 0xFE02, 0xFE03, 0xFE04];
        let cert = prove_defeasible_policy(fact, win, salt, BinZkProfile::Everyday80, [0x88; 32])
            .expect("renewed policy must prove cleanly");
        DefeasibleBusPortLink::verify_with_cert(&cert, fact.pack(), win.pack(), salt)
            .expect("renewed DRGLINK/BUS/v1 certificate must link cleanly");
    }

    /// Each input here authorizes the fill by the policy, and only those that keep the maker's terms are for this pin.
    #[test]
    fn a_prover_does_not_choose_the_makers_terms() {
        let facts = PolicyFactInput {
            base_facts: (bit_of(ATOM_KYC_TIER2) | bit_of(ATOM_QUOTE_FRESH) | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
            observed_slippage_bps: 15,
            max_slippage_bps: 40,
            now_slot_low: 100,
        };
        let window = PolicyWindowInput { expiry_slot_low: 200, fill_amount: 10, max_fill_amount: 50 };
        let authorized = |f: PolicyFactInput, w: PolicyWindowInput| admits_atom(&policy_program(f.pack(), w.pack()), ATOM_FILL_AUTHORIZED);
        let terms = PolicyTerms::of(facts, window);
        assert_eq!(PolicyTerms::from_bytes(terms.to_bytes()), terms);
        for (f, w) in [
            (facts, window),
            (PolicyFactInput { observed_slippage_bps: 40, now_slot_low: 200, ..facts }, PolicyWindowInput { fill_amount: 50, ..window }),
        ] {
            assert!(authorized(f, w) && terms.admit(f.pack(), w.pack()));
        }
        for (f, w) in [
            (PolicyFactInput { observed_slippage_bps: 9_000, max_slippage_bps: 9_000, ..facts }, window),
            (PolicyFactInput { now_slot_low: 300, ..facts }, PolicyWindowInput { expiry_slot_low: 300, ..window }),
            (facts, PolicyWindowInput { fill_amount: 60, max_fill_amount: 60, ..window }),
        ] {
            assert!(authorized(f, w) && !terms.admit(f.pack(), w.pack()));
        }
        // The maker said that there is a halt. The same inputs without it are authorized, and are not the maker's.
        let halted = PolicyFactInput { base_facts: facts.base_facts | bit_of(ATOM_HALT_SIGNAL) as u8, ..facts };
        assert!(!authorized(halted, window) && !PolicyTerms::of(halted, window).admit(facts.pack(), window.pack()));
        assert!(!terms.admit(facts.pack() | 1 << 60, window.pack()));
    }

    #[test]
    fn permanent_block_irreversible_spent_expired_revoked() {
        let mut base_world = ShieldedWorld::new(4, 100);
        let note = DrgPool5Note {
            asset_id: [0xA1u8; 32],
            amount: 10_000,
            owner_root: [0x22u8; 32],
            app_tag: APP_TAG_STANDARD,
            salt: [0x44u8; 24],
        };
        let (leaf_idx, _) = base_world.deposit_note(&note).unwrap();
        let cap_id = [0x99u8; 32];
        base_world.register_cap(3, cap_id).unwrap();
        let intention_ref = IntentionRef {
            note_cm: note.commitment(),
            leaf_idx,
            nullifier: [0x77u8; 32],
            policy_digest: [0x66u8; 48],
            cap_id,
            reg_slot: 3,
            expiry_slot: 200,
            nonce: 9,
        };
        assert_eq!(
            base_world.anchor_pin(intention_ref.clone()),
            Err(DefeasibleIntentError::PolicyNotAdmitted)
        );
        base_world.admit_policy(intention_ref.policy_digest);
        let pin = base_world.anchor_pin(intention_ref).unwrap();

        // Withdrawing the policy refuses the pin, and admitting it again restores it.
        let mut w_pol = base_world.clone();
        w_pol.withdraw_policy(&pin.intention_ref.policy_digest);
        assert_eq!(verify_pin_admissible(&w_pol, &pin), Err(DefeasibleIntentError::PolicyNotAdmitted));
        assert_eq!(renew_pin(&w_pol, &pin), Err(DefeasibleIntentError::PolicyNotAdmitted));
        w_pol.admit_policy(pin.intention_ref.policy_digest);
        verify_pin_admissible(&w_pol, &pin).unwrap();

        // 1. Spent nullifier is permanently irreversible even after new deposits!
        let mut w_spent = base_world.clone();
        w_spent.mark_nullifier_spent(pin.intention_ref.nullifier);
        assert_eq!(
            renew_pin(&w_spent, &pin),
            Err(DefeasibleIntentError::PermanentlyBlocked(
                PermanentBlockReason::NullifierSpent
            ))
        );

        // 2. Expired slot is permanently irreversible!
        let mut w_exp = base_world.clone();
        w_exp.advance_slot(201).unwrap();
        assert_eq!(
            renew_pin(&w_exp, &pin),
            Err(DefeasibleIntentError::PermanentlyBlocked(
                PermanentBlockReason::ExpiredSlot
            ))
        );

        // 3. Revoked cap_id in registry Merkle tree is permanently irreversible!
        let mut w_rev = base_world.clone();
        w_rev.revoke_cap(3).unwrap();
        assert_eq!(
            renew_pin(&w_rev, &pin),
            Err(DefeasibleIntentError::PermanentlyBlocked(
                PermanentBlockReason::CapabilityRevoked
            ))
        );
    }

    #[test]
    fn checked_carry_schema_migration_and_origin_recovery() {
        let doc = VatDoc64 { tax_bps: 10, fee_bps: 20 };

        // Blindly copying slot 3 into V2 mutates fee_bps instead of tax_bps (noNewMeaning violation!).
        let copied = next_edit_step64(doc, VatEdit64 { slot: 3, value: 99 }).unwrap();
        assert_eq!(copied, VatDoc64 { tax_bps: 10, fee_bps: 99 });

        // Translated edit preserves exact V1 semantics across all slots!
        for edit in [
            VatEdit64 { slot: 3, value: 99 },
            VatEdit64 { slot: 8, value: 42 },
            VatEdit64 { slot: 12, value: 7 },
        ] {
            let migrated = translate_edit64(edit).and_then(|e2| next_edit_step64(doc, e2));
            assert_eq!(migrated, old_edit_step64(doc, edit));
        }

        // Shared-origin idempotent replay + changed-meaning refusal + revoked-cap refusal:
        let mut reg = RegQuadTree::new(3);
        let cap_id = [0xABu8; 32];
        reg.set_leaf(2, vc_reg_leaf(2, &cap_id, 0)).unwrap();
        let active_root = reg.root();
        let active_path = reg.path(2).unwrap();

        let mut journal = CryptoCarryJournal::new();
        let origin = CryptoOrigin {
            domain: [1u8; 32],
            genesis: [2u8; 32],
            tx_digest: [3u8; 32],
            effect_index: 0,
        };
        let meaning1 = [0x11u8; 32];
        let meaning2 = [0x22u8; 32];
        let outcome = [0xEEu8; 32];

        assert_eq!(
            journal.admit(active_root, origin, meaning1, outcome, 2, cap_id, &active_path),
            CarryAdmitResult::Accepted(outcome)
        );
        // Same origin + same meaning => idempotent replay!
        assert_eq!(
            journal.admit(active_root, origin, meaning1, [0xFFu8; 32], 2, cap_id, &active_path),
            CarryAdmitResult::Replayed(outcome)
        );
        // Same origin + changed meaning => strictly refused!
        assert_eq!(
            journal.admit(active_root, origin, meaning2, outcome, 2, cap_id, &active_path),
            CarryAdmitResult::Refused
        );

        // Revoked capability refuses any fresh origin!
        reg.set_leaf(2, vc_reg_leaf(2, &cap_id, 1)).unwrap();
        let revoked_root = reg.root();
        let revoked_path = reg.path(2).unwrap();
        let fresh_origin = CryptoOrigin { effect_index: 1, ..origin };
        assert_eq!(
            journal.admit(revoked_root, fresh_origin, meaning1, outcome, 2, cap_id, &revoked_path),
            CarryAdmitResult::Refused
        );
    }

    #[test]
    fn coalgebraic_step_fill64_conservation_overflow_and_underpay() {
        let form = PartialFillForm64::open([1u8; 32], [2u8; 32], 1_000, 3_334, 100, 500).unwrap();
        assert!(form.invariant());

        // Multi-step partial fills: 333 + 333 + 334 = 1000, each satisfying ceiling pro-rata!
        // 333 * 3334 / 1000 = 1110.222 -> ceiling 1111
        // 334 * 3334 / 1000 = 1113.556 -> ceiling 1114
        let steps = [
            FillStep64 { sold: 333, buy_delivered: 1_111, now_slot: 100 },
            FillStep64 { sold: 333, buy_delivered: 1_111, now_slot: 200 },
            FillStep64 { sold: 334, buy_delivered: 1_114, now_slot: 300 },
        ];
        let (turns, rem) = run_fill_chain64(form, &steps).expect("valid partial-fill chain must succeed");
        assert!(rem.is_none());
        let sum_sold: u64 = turns.iter().map(|t| t.sold).sum();
        let sum_buy: u64 = turns.iter().map(|t| t.buy_delivered).sum();
        assert_eq!(sum_sold, 1_000);
        assert!(sum_buy >= 3_334);

        // Negative tooth 1: floor pro-rata underpayment (1 * 10 / 3 = 3 < 3.333...) is rejected!
        let f_under = PartialFillForm64::open([1u8; 32], [2u8; 32], 3, 10, 1, 500).unwrap();
        assert_eq!(
            step_fill64(f_under, FillStep64 { sold: 1, buy_delivered: 3, now_slot: 10 }),
            Err(FillErr64::UnderpaidProRata)
        );
        assert!(step_fill64(f_under, FillStep64 { sold: 1, buy_delivered: 4, now_slot: 10 }).is_ok());

        // Negative tooth 2: 64-bit cumulative buy overflow rejected!
        let f_ovf = PartialFillForm64 {
            sell_asset: [1u8; 32],
            buy_asset: [2u8; 32],
            total_sell: 100,
            total_min_buy: 100,
            rem_sell: 50,
            min_lot: 1,
            expiry_slot: 500,
            cum_sold: 50,
            cum_buy_rcvd: u64::MAX,
        };
        assert_eq!(
            step_fill64(f_ovf, FillStep64 { sold: 10, buy_delivered: 10, now_slot: 100 }),
            Err(FillErr64::Overflow64)
        );

        // Negative tooth 3: dust below min_lot rejected unless closing remaining balance!
        assert_eq!(
            step_fill64(form, FillStep64 { sold: 50, buy_delivered: 200, now_slot: 100 }),
            Err(FillErr64::BelowMinLot)
        );

        // Negative tooth 4: expired slot rejected!
        assert_eq!(
            step_fill64(form, FillStep64 { sold: 100, buy_delivered: 400, now_slot: 501 }),
            Err(FillErr64::Expired)
        );
    }
}
