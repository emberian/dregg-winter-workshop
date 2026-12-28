// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pinned child receivers for `SolanaSquaredDirectoryLeg` (`editPin` and `gatePin`):
//! - `CredentialGateChild` (`PanZk.Zkvm.CredentialGateChild`, `StateAbi ⟨4, 0⟩`, entry 9):
//!   opens `standing`, checks every `CredentialGate.Admits` clause, proves `scopeTag` absent
//!   from `revokedRoot`, and verifies the hiding `UniformBlindVc` child (`verifier/credential`).
//! - `DirectoryEditChild` (`PanZk.Zkvm.DirectoryEditChild`, `StateAbi ⟨4, 0⟩`, entry 0, 20 regions):
//!   authenticates both 397-byte `DRGDIR/STATE/v3` preimages against the pinned
//!   `(toprfKey, home, treasury, leasePrice, maxTerm, graceSlots, receiptRoster)` authority,
//!   ties `DirectoryMeta` directly to the preimage's `gapRoot`/`recRoot`/`nfRoot`, verifies
//!   constant-shape depth-32 gap/record/queue + 256-bit nullifier + rolling receipt transitions,
//!   lease term/grace renewal/post-grace replacement/atomic StepBook lease payment, and
//!   `DRGDIR/{REGISTER,UPDATE,CLOCK}` + `DRGDIR/EDIT/v1` digests, and proves FIPS 204 ML-DSA-44
//!   authorization, 1,312-byte `pk` pin/key binding, and `DRGCER04` threshold TOPRF issuance
//!   certificates (`2 <= t <= N <= 10`) inside the book.

use std::sync::OnceLock;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use dsig_field::keccak::{Digest as Digest50, digest50_to_words, keccak_p12};

use super::{Binding, Doors, Frame, Pins};
use crate::mldsa_book;
use crate::mldsa44_book::{SIG44_CELLS, lay44};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::credentials::{
    Credential, CredentialPolicy, PORT_SCHEMA, UNLINKABLE_TRADE_SCOPE, door,
};
use crate::solana_squared::oblivious_directory_account::{
    Action, Directory, GLOBAL_REGISTER_CONTEXT, LeasePolicy, MAX_RECEIPT_SEATS, Mode,
    RECEIPT_SIGN_CONTEXT, ReceiptRoster, SPUB_REGISTER_CONTEXT, SSEC_REGISTER_CONTEXT,
    UPDATE_CONTEXT,
};
use crate::solana_squared::step::{
    FUEL, Root, StepError, ZERO, chain, chain_from,
    closed::directory::Replay,
    h, short,
    last_wire::{LastOpening, LastWireProof, hiding},
};
use crate::uniform_blind_vc::{
    UniformBlindVcCircuit, UniformBlindVcStatement, UniformBlindVcWitness, UniformBusLink,
    issuer_pk_digest,
};
use crate::verifier_machine::Descriptor;

pub const DIR_DEPTH: usize = 32;

const ROOTS_CELL: usize = 1288;
const MLDSA_CELL: usize = ROOTS_CELL + 128; // 1416
const PK_BUF_CELL: usize = MLDSA_CELL + SIG44_CELLS; // 20456
const PK_OUT_CELL: usize = PK_BUF_CELL + 94; // 20550
const RCPT_ARENA_CELL: usize = PK_OUT_CELL + 121; // 20671
pub(super) const RCPT_STRIDE: usize = SIG44_CELLS + 110; // 19150
pub(super) const EDIT_BASE_ARENA_CELLS: usize = RCPT_ARENA_CELL; // 20671

fn words32(b: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn bytes32(r: Root) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, w) in r.into_iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

pub fn commit_d50(d: &Digest50) -> Root {
    let w = digest50_to_words(d);
    h([w[0], w[1], w[2], w[3]], [w[4], w[5], w[6], 0])
}

fn gate_child_program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let bytes = include_bytes!("../../../../../../panzk-zkvm/artifacts/polytope_margin/credential_gate_child.semstate").as_slice();
        let b = SemVmProgram::from_lean_state_book_bytes(bytes).expect("credential_gate_child state book");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 0 }));
        b
    })
}

pub(super) fn edit_child_program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let bytes = include_bytes!("../../../../../../panzk-zkvm/artifacts/polytope_margin/directory_edit_child.semstate").as_slice();
        let b = SemVmProgram::from_lean_state_book_bytes(bytes).expect("directory_edit_child state book");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 0 }));
        b
    })
}

pub(super) fn is_edit_child_proof(proof: &LastWireProof) -> bool {
    std::ptr::eq(proof.program, edit_child_program())
}

/// Room budget for `CredentialGateChild` (`TransparentMachine` + gate entry region 9).
pub fn gate_child_room() -> SemTileCounts {
    let mut room = crate::solana_squared::step::fold::root_room();
    room.activations.truncate(10);
    room
}

/// Opening shape for `DirectoryEditChild` and outer `directory_edit`: `Common128`,
/// rate `2^-6`, 24-bit grinding (36 queries instead of `FOLD_OPENING`'s 55), keeping both
/// prover RAM and the emitted `directory_edit` verifier descriptor well inside `root_room()`
/// and `ProgramCall::MAX_BYTES`.
pub const EDIT_OPENING: LastOpening = LastOpening::paths(crate::sem_vm::TableOpening {
    log_inv_rate: 6,
    final_vars: 7,
    grinding: 24,
    first_fold: 6,
    fold: 5,
});

/// Room budget for the 20-region `DirectoryEditChild` (`entry 0` + `MlDsa44Book` `1..16` +
/// `ts12Sponge` `17` + `pkShiftMatch` `18` + `receiptLoop` `19`), sized to fit the worst-case
/// `t = N = 10` `DRGCER04` `GlobalHandle` authenticated registration (`1 + 10 = 11` FIPS 204
/// ML-DSA-44 verifications + 11-block `receiptMsg` + `10 × 10`-block seat `pk` hashes).
pub fn edit_child_room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![
            1,      // 0: editEntrySrc (1)
            1_287,  // 1: spongeSrc (11 * (10 pk + 2 mu + 7 w1 + 2 ball + 16*6 ExpandA))
            255,    // 2: zetaSrc (shared 256-root NTT table built once)
            146_432,// 3: nttSrc (11 * 13 * 8 * 128)
            143,    // 4: ntts44Src (11 * 13)
            1_408,  // 5: range44Src (11 * 4 * 32)
            1_408,  // 6: chalSrc (11 * 128)
            176,    // 7: unpackSrc (11 * 4 * 4)
            5_632,  // 8: fieldSrc (11 * 4 * 4 * 32)
            176,    // 9: expand44Src (11 * 16)
            1_056,  // 10: blockSrc (11 * 16 * 6 max SHAKE128 blocks)
            59_136, // 11: rejectSrc (11 * 16 * 6 * 56 max candidates)
            2_904,  // 12: ballSrc (11 * 264 max SampleInBall bytes)
            5_632,  // 13: hint44Src (11 * 4 * 128)
            44,     // 14: row44Src (11 * 4)
            56_320, // 15: mult44Src (11 * 4 * 128 * 10)
            11,     // 16: sig44Src (1 primary + up to 10 seat receipts)
            112,    // 17: ts12SpongeSrc (10 primary pk + 1 receiptMsg + 10 * 10 seat pk = 111)
            82,     // 18: pkShiftMatchSrc (1312 / 16 = 82 cells)
            10,     // 19: receiptLoopSrc (fixed 10-seat roster scan)
            144,    // 20: climbSrc (9 paths of 32 levels, two a lane)
            256,    // 21: spendSrc (one pair of 256)
            32,     // 22: emptySrc (32 levels)
            3_861,  // 23: roundsSrc (three a permutation of region 1)
        ],
        arena_words: 524_288,
        hash_ops: 4_096,
    }
}

/// The entry of the book that proves an edit alone (Lean `DirectoryEditDirect.entryId`).
pub(super) const NAME_ENTRY: u64 = 24;

/// The room of an edit's one proof with at most `signatures`, an owner's and the receipts': what the edit child's has for eleven.
pub fn name_room(signatures: usize) -> SemTileCounts {
    let mut room = name_child_room(signatures);
    room.activations.push(1);
    room.arena_words += 256;
    room
}

/// The same for the run of the edit child alone, as whoever takes the edit into a batch has it.
pub fn name_child_room(signatures: usize) -> SemTileCounts {
    let mut room = edit_child_room();
    for n in room.activations.iter_mut().skip(1).filter(|n| **n % 11 == 0) {
        *n = *n / 11 * signatures;
    }
    // A polynomial of the key's matrix has its 256 coefficients out of the 280 candidates of five blocks, one in a thousand of
    // which is no coefficient, and a challenge its 39 places out of 96 bytes. The room for eleven has six blocks and 264 bytes.
    room.activations[10] = 16 * 5 * signatures;
    room.activations[11] = 16 * 5 * 56 * signatures;
    room.activations[12] = 96 * signatures;
    let seats = signatures - 1;
    room.activations[17] = 12 + 10 * seats;
    // Beside the witness, what the regions write: 25 cells of the rounds for each permutation, and the rest.
    room.arena_words = 2 * (EDIT_BASE_ARENA_CELLS + seats * RCPT_STRIDE + 25 * room.activations[1]) + 8_192;
    room
}

/// Build the account's `Pins::authority` root pinning both the directory authority
/// commitment and the hiding credential verifier descriptor (`sem_vm/verifier/credential`).
pub fn authority_root(dir_authority: Root, cred_hiding_shape: Root) -> Root {
    chain(&[dir_authority, cred_hiding_shape])
}

/// Compute `dirAuthority` from an already-computed `receipt_roster` commitment root
/// (`chain [commitD50 toprfKey, commitD50 home, treasury, [price, maxTerm, graceSlots, 0], receiptRoster]`).
pub fn dir_authority_with_roster_digest(
    toprf_key_commit: &Digest50,
    home: &Digest50,
    lease: LeasePolicy,
    receipt_roster: Root,
) -> Root {
    chain(&[
        commit_d50(toprf_key_commit),
        commit_d50(home),
        lease.treasury,
        [lease.price, lease.max_term, lease.grace_slots, 0],
        receipt_roster,
    ])
}

/// Compute `dirAuthority = chain [commitD50 toprfKey, commitD50 home, treasury,
/// [price, maxTerm, graceSlots, 0], roster.commitment()]` (`DirectoryEditChild.lean`).
pub fn dir_authority(
    toprf_key_commit: &Digest50,
    home: &Digest50,
    lease: LeasePolicy,
    roster: &ReceiptRoster,
) -> Root {
    dir_authority_with_roster_digest(toprf_key_commit, home, lease, roster.commitment())
}

/// Exact `StepBook` L1 exit digest `owed(&[Crossing::value(treasury, price)])`
/// (`DirectoryEditChild/Trees.lean::leaseExitOwed`).
pub fn lease_exit_owed(treasury: Root, price: u64) -> Root {
    h(treasury, h(ZERO, h([8, price, 0, 0], ZERO)))
}

/// Exact `StepBook` transaction salt `H (commitD50 stmt) paySaltSeed` binding an atomic
/// 2-leg `[payerKey, dirKey]` + 1-exit lease payment to one directory statement.
pub fn lease_pay_salt(stmt: &Digest50, pay_salt_seed: Root) -> Root {
    h(commit_d50(stmt), pay_salt_seed)
}

/// Exact `StepBook` transaction digest for a paid global-handle registration, forced enqueue,
/// or grace renewal (`DirectoryEditChild/Trees.lean::leasePaidTx`).
pub fn lease_paid_tx(
    stmt: &Digest50,
    lease: LeasePolicy,
    payer_key: Root,
    dir_key: Root,
    pay_salt_seed: Root,
) -> Root {
    let exit_owed = lease_exit_owed(lease.treasury, lease.price);
    let pay_salt = lease_pay_salt(stmt, pay_salt_seed);
    h(h(h(ZERO, h(pay_salt, exit_owed)), payer_key), dir_key)
}

/* =========================== CredentialGateChild (`gatePin`) =========================== */

/// Opened credential door policy and era standing committed in `Doors::standing`
/// (matches `CredentialGateChild.lean` `sBlock 0..9`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GateStanding {
    pub issuer_pk_digest: Root,
    pub cap_root_digest: Root,
    pub cred_root: Root,
    pub reg_root: Root,
    pub revoked_root: Root,
    pub schema_id: u64,
    pub issuer_epoch: u64,
    pub must_show: u64,
    pub port_flag: u64,
    pub shown: [u64; 6],
    pub range_lo: u64,
    pub range_hi: u64,
    pub policy_digest: Digest50,
}

impl GateStanding {
    pub fn from_policy(
        policy: &CredentialPolicy,
        cap_root_digest: [u8; 32],
        cred_root: [u8; 32],
        reg_root: [u8; 32],
        revoked_root: Root,
        issuer_epoch: u64,
    ) -> Self {
        Self {
            issuer_pk_digest: words32(&issuer_pk_digest(&policy.issuer)),
            cap_root_digest: words32(&cap_root_digest),
            cred_root: words32(&cred_root),
            reg_root: words32(&reg_root),
            revoked_root,
            schema_id: policy.schema_id,
            issuer_epoch,
            must_show: policy.must_show,
            port_flag: u64::from(policy.association.is_some()),
            shown: policy.shown,
            range_lo: policy.range.0,
            range_hi: policy.range.1,
            policy_digest: policy.digest(),
        }
    }

    pub fn blocks(&self) -> [Root; 10] {
        let p = digest50_to_words(&self.policy_digest);
        [
            self.issuer_pk_digest,
            self.cap_root_digest,
            self.cred_root,
            self.reg_root,
            self.revoked_root,
            [self.schema_id, self.issuer_epoch, self.must_show, self.port_flag],
            [self.shown[0], self.shown[1], self.shown[2], self.shown[3]],
            [self.shown[4], self.shown[5], self.range_lo, self.range_hi],
            [p[0], p[1], p[2], p[3]],
            [p[4], p[5], p[6], 0],
        ]
    }

    pub fn commitment(&self) -> Root {
        chain(&self.blocks())
    }

    /// 32-byte hiding proof context binding passed to `UniformBlindVcCircuit::prove_machine_slab`
    /// (`chain [policyLo, policyHi, scope, subject]`, matching `CredentialGateChild.lean`).
    pub fn binding(&self, scope: Root, subject: Root) -> [u8; 32] {
        let b = self.blocks();
        bytes32(chain(&[b[8], b[9], scope, subject]))
    }

    /// Prove the hiding `UniformBlindVc` machine slab bound to `(self, scope, subject)`
    /// and return its `(statement, hiding_streams)` ready for [`Self::prove_child`].
    pub fn prove_hiding(
        &self,
        policy: &CredentialPolicy,
        cred: &Credential,
        scope: &[u8; 32],
        subject: &[u8; 32],
        port: Option<[u8; 32]>,
        seed: [u8; 32],
    ) -> Result<(UniformBlindVcStatement, [Vec<u64>; 4]), StepError> {
        let d = door(&policy.venue);
        let wit = UniformBlindVcWitness {
            schema_id: cred.schema_id,
            issuer_epoch: cred.attestation.issuer_epoch,
            issuer_pk_digest: issuer_pk_digest(&cred.attestation.issuer_vk),
            attrs: cred.attrs,
            holder_blind: cred.blind,
            cred_leaf_idx: cred.slot,
            cred_path: cred.path.clone(),
            cred_root: cred.attestation.cred_root,
            disclose_mask: policy.must_show,
            range_lo: policy.range.0,
            range_hi: policy.range.1,
            scope: (*scope != UNLINKABLE_TRADE_SCOPE).then_some(*scope),
            root_cap: d.cap,
            cap_hops: Vec::new(),
            bus_link: port.map(|bus_salt| UniformBusLink { bus_schema: PORT_SCHEMA, bus_salt }),
        };
        let circuit = UniformBlindVcCircuit::load().map_err(|_| StepError::Refused)?;
        let binding = self.binding(words32(scope), words32(subject));
        let (st, proof) = circuit
            .prove_machine_slab(&wit, &d.registry, &binding, seed)
            .map_err(|_| StepError::Refused)?;
        let ctx = UniformBlindVcCircuit::machine_context(&binding);
        let streams = hiding::streams(circuit.circuit(), &st.pub_io(), &ctx, &proof)
            .map_err(|_| StepError::Refused)?;
        Ok((st, streams))
    }

    /// Execute and prove the pinned `CredentialGateChild` receiver (`StateAbi ⟨4, 0⟩`),
    /// embedding the hiding `UniformBlindVc` proof streams under `cred_desc`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_child(
        &self,
        pins: Pins,
        dir_auth: Root,
        cred_desc: &Descriptor,
        binding: Binding,
        before: Frame,
        after: Frame,
        doors: Doors,
        scoped: bool,
        statement: &UniformBlindVcStatement,
        subject: Root,
        revoked_path: &[Root; 256],
        hiding_streams: &[Vec<u64>; 4],
        seed: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        let cred_shape = cred_desc.digest();
        if pins.authority != authority_root(dir_auth, cred_shape)
            || before.config != pins.config()
            || doors.standing != self.commitment()
            || doors.commitment() != before.doors
        {
            return Err(StepError::Refused);
        }
        let code = if scoped { 2u64 } else { 3u64 };
        let pre_req = chain_from(
            before.commitment(),
            &[binding.instance, binding.tx, binding.account, [binding.nonce, binding.slot, code, 0]],
        );
        let mut pub_words = statement.pub_io();
        pub_words.push(0);
        pub_words.extend(subject);
        let fact = chain_from(chain(&[super::credential_key(), doors.standing]), pub_words.as_chunks::<4>().0);
        let expected_settled = h(after.commitment(), fact);

        let mut arena = Vec::with_capacity(1184 + 1024);
        for blk in [
            binding.tx,
            binding.account,
            [binding.nonce, binding.slot, 0, code],
            pins.authority,
            pins.edit,
            pins.gate,
            pins.studio,
            before.directory,
            before.studio,
            before.doors,
            doors.standing,
            doors.history,
            binding.instance,
            dir_auth,
            cred_shape,
            doors.tags,
            after.commitment(),
        ] {
            arena.extend_from_slice(&blk);
        }
        for blk in self.blocks() {
            arena.extend_from_slice(&blk);
        }
        arena.extend_from_slice(&pub_words);
        arena.extend_from_slice(revoked_path.as_flattened());
        debug_assert_eq!(arena.len(), 1184);
        arena[10] = cred_desc
            .append_main_block(&mut arena, hiding_streams)
            .map_err(|_| StepError::Refused)?;

        let prog = gate_child_program();
        let exec: SemExecution = prog.execute_with_args(9, 0, 0, &pins.config(), FUEL, pre_req, arena)?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != expected_settled {
            return Err(StepError::Refused);
        }
        let room = gate_child_room();
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("credential gate child exceeds its room"));
        }
        LastWireProof::of(prog, exec, LastOpening::ROOM, &room, seed).map_err(|_| StepError::Refused)
    }
}

/* =========================== DirectoryEditChild (`editPin`) ============================ */

/// Opened directory metadata committed inside `Frame::directory_leaf(dir, meta)`
/// (matches `DirectoryEditChild.lean` `DirectoryMeta`). Under E3, every root comes
/// directly from [`Directory`] — there is no separate sidecar tree representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectoryMeta {
    pub gap_root: Digest50,
    pub next_free: u64,
    pub rec_root: Digest50,
    pub live_count: u64,
    pub nf_root: Root,
    pub meta_slot: u64,
    pub mail_count: u64,
    pub mail_root: Root,
    pub v2_chain: Root,
}

impl DirectoryMeta {
    /// Construct canonical metadata directly from a live [`Directory`].
    pub fn of_directory(dir: &Directory, mail_count: u64, mail_root: Root, v2_chain: Root) -> Self {
        Self {
            gap_root: dir.gap_root(),
            next_free: dir.len() as u64 + 1,
            rec_root: dir.record_root(),
            live_count: dir.len() as u64,
            nf_root: short(&dir.nullifier_root()),
            meta_slot: dir.slot(),
            mail_count,
            mail_root,
            v2_chain,
        }
    }

    pub fn blocks(&self) -> [Root; 8] {
        let g = digest50_to_words(&self.gap_root);
        let r = digest50_to_words(&self.rec_root);
        [
            [g[0], g[1], g[2], g[3]],
            [g[4], g[5], g[6], self.next_free],
            [r[0], r[1], r[2], r[3]],
            [r[4], r[5], r[6], self.live_count],
            self.nf_root,
            [self.meta_slot, self.mail_count, 0, 0],
            self.mail_root,
            self.v2_chain,
        ]
    }

    pub fn commitment(&self) -> Root {
        chain(&self.blocks())
    }

    pub fn words(&self) -> [u64; 32] {
        let g = digest50_to_words(&self.gap_root);
        let r = digest50_to_words(&self.rec_root);
        let mut out = [0u64; 32];
        out[0..7].copy_from_slice(&g);
        out[7] = self.next_free;
        out[8..15].copy_from_slice(&r);
        out[15] = self.live_count;
        out[16..20].copy_from_slice(&self.nf_root);
        out[20] = self.meta_slot;
        out[21] = self.mail_count;
        out[24..28].copy_from_slice(&self.mail_root);
        out[28..32].copy_from_slice(&self.v2_chain);
        out
    }
}

/// Complete E1–E5 + F1/F3/F6 witness for one directory action executed by `DirectoryEditChild`.
#[derive(Clone, Debug)]
pub struct EditWitness {
    // ActionW (60 words)
    pub name_key: Digest50,
    pub mode: u64,
    pub owner_pin: [u8; 32],
    pub ct_dig: [u8; 32],
    pub blob_dig: [u8; 32],
    pub lease_exp: u64,
    pub fee_nf: [u8; 32],
    pub pay_dig: [u8; 32],
    pub enq_slot: u64,
    pub lo: Digest50,
    pub hi: Digest50,
    pub gap_idx: u64,
    pub old_mode: u64,
    pub old_seq: u64,
    pub old_owner_pin: [u8; 32],
    pub old_ct_dig: [u8; 32],
    pub old_blob_dig: [u8; 32],
    pub old_lease_exp: u64,
    // QueueW (40 words)
    pub q_root0: Digest50,
    pub q_head: u64,
    pub q_tail: u64,
    pub q_oldest: u64,
    pub next_enq_slot: u64,
    pub next_name_key: Digest50,
    pub next_mode: u64,
    pub next_fee_nf: [u8; 32],
    pub next_owner_pin: [u8; 32],
    pub next_ct_dig: [u8; 32],
    pub next_blob_dig: [u8; 32],
    pub next_lease_exp: u64,
    pub next_pay_dig: [u8; 32],
    // Authority, ScopedPublic path, pinned lease policy, pinned receipt roster, and atomic payment witness
    pub home: Digest50,
    pub spub_path: Digest50,
    pub lease: LeasePolicy,
    pub roster: ReceiptRoster,
    pub payer_key: Root,
    pub pay_salt_seed: Root,
    // DRGCER04 certificate fields and per-seat ML-DSA-44 + TurboSHAKE12 arenas (each 2 * RCPT_STRIDE words)
    pub rcpt_q: u16,
    pub rcpt_digest: [u8; 32],
    pub rcpt_arenas: Vec<Vec<u64>>,
    // Merkle paths
    pub gap_path: [Digest50; DIR_DEPTH],
    pub free_path: [Digest50; DIR_DEPTH],
    pub rec_path: [Digest50; DIR_DEPTH],
    pub q_path: [Digest50; DIR_DEPTH],
    pub q_next_path: [Digest50; DIR_DEPTH],
    pub nf_sib: Box<[Root; 256]>,
    // E1 ML-DSA-44 arena + PK TurboSHAKE12 buffers
    pub roots: [u64; 256],
    pub mldsa_arena: Vec<u64>,
    pub pk_buf: Vec<u64>,
    pub pk_out: Vec<u64>,
}

fn build_pk_sponge_buffers(prefix: &[u8], pk: &[u8], suffix: &[u8], n_blocks: usize) -> (Vec<u64>, Vec<u64>) {
    let mut padded = vec![0u8; 136 * n_blocks];
    padded[..prefix.len()].copy_from_slice(prefix);
    let pk_end = prefix.len() + pk.len();
    padded[prefix.len()..pk_end].copy_from_slice(pk);
    let suf_end = pk_end + suffix.len();
    padded[pk_end..suf_end].copy_from_slice(suffix);
    debug_assert!(suf_end < 136 * n_blocks - 1);
    padded[suf_end] = 0x1F;
    padded[136 * n_blocks - 1] = 0x80;

    let mut pk_buf = vec![0u64; 94 * 2];
    for (i, chunk) in padded.chunks_exact(8).enumerate() {
        pk_buf[i] = u64::from_le_bytes(chunk.try_into().unwrap());
    }

    let mut pk_out = vec![0u64; 121 * 2];
    let mut st = [0u64; 25];
    for blk in 0..n_blocks {
        for j in 0..17 {
            st[j] ^= pk_buf[17 * blk + j];
        }
        keccak_p12(&mut st);
        pk_out[22 * blk..22 * blk + 21].copy_from_slice(&st[..21]);
    }
    (pk_buf, pk_out)
}

/// Compute the 10-block (`110`-cell = `220`-word) TurboSHAKE12 output trace of a 1,312-byte seat
/// ML-DSA-44 public key hashed in-place from `seat_arena[0..170]` (`[pk, 0x1F, 0, 0, 0, 0, 0x8000...]`).
fn build_seat_pk_sponge_out(seat_arena: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; 110 * 2];
    let mut st = [0u64; 25];
    for blk in 0..10 {
        for j in 0..17 {
            st[j] ^= seat_arena[17 * blk + j];
        }
        keccak_p12(&mut st);
        out[22 * blk..22 * blk + 21].copy_from_slice(&st[..21]);
    }
    out
}

fn principal_key_prefix() -> Vec<u8> {
    let label = b"bushel.id.principal.key.v1";
    let mut out = Vec::with_capacity(8 + label.len() + 8);
    out.extend_from_slice(&(label.len() as u64).to_le_bytes());
    out.extend_from_slice(label);
    out.extend_from_slice(&(MLDSA44_PK_LEN as u64).to_le_bytes());
    out
}

fn parse_notaryless_payload(payload: &[u8]) -> Result<(u8, &[u8], &[u8], Digest50, &[u8]), StepError> {
    let (&mode, rest) = payload.split_first().ok_or(StepError::Refused)?;
    let (pk, tail) = rest.split_at_checked(MLDSA44_PK_LEN).ok_or(StepError::Refused)?;
    let (sig, extra) = tail.split_at_checked(MLDSA44_SIG_LEN).ok_or(StepError::Refused)?;
    match mode {
        0 if extra.is_empty() => Ok((0, pk, sig, [0u8; 50], &[])),
        1 if extra.len() == 50 => Ok((1, pk, sig, extra.try_into().unwrap(), &[])),
        2 => Ok((2, pk, sig, [0u8; 50], extra)),
        _ => Err(StepError::Refused),
    }
}

impl EditWitness {
    /// Build the complete E1–E5 + F1/F3/F6 + `DRGCER04` witness directly from
    /// `(before, after, action, home, lease, roster, payer_key, pay_salt_seed)`.
    #[allow(clippy::too_many_arguments)]
    pub fn from_action(
        before: &Directory,
        after: &Directory,
        action: &Action,
        home: Digest50,
        lease: LeasePolicy,
        roster: ReceiptRoster,
        payer_key: Root,
        pay_salt_seed: Root,
    ) -> Result<Self, StepError> {
        let roots = mldsa_book::roots();
        let (q_head, q_tail) = before.queue_indices();
        let q_oldest = before.queue().next().map_or(0, |f| f.enqueued_slot);
        let q_root0 = before.queue_tree_root();
        let zero_gap = before.gap_leaf(0);
        let next_free = before.len() as u64 + 1;

        let mut w = Self {
            name_key: [0u8; 50],
            mode: 0,
            owner_pin: [0u8; 32],
            ct_dig: [0u8; 32],
            blob_dig: [0u8; 32],
            lease_exp: 0,
            fee_nf: [0u8; 32],
            pay_dig: [0u8; 32],
            enq_slot: 0,
            lo: zero_gap.lo,
            hi: zero_gap.hi,
            gap_idx: 0,
            old_mode: 0,
            old_seq: 0,
            old_owner_pin: [0u8; 32],
            old_ct_dig: [0u8; 32],
            old_blob_dig: [0u8; 32],
            old_lease_exp: 0,
            q_root0,
            q_head,
            q_tail,
            q_oldest,
            next_enq_slot: 0,
            next_name_key: [0u8; 50],
            next_mode: 0,
            next_fee_nf: [0u8; 32],
            next_owner_pin: [0u8; 32],
            next_ct_dig: [0u8; 32],
            next_blob_dig: [0u8; 32],
            next_lease_exp: 0,
            next_pay_dig: [0u8; 32],
            home,
            spub_path: [0u8; 50],
            lease,
            roster,
            payer_key,
            pay_salt_seed,
            rcpt_q: 0,
            rcpt_digest: [0u8; 32],
            rcpt_arenas: Vec::new(),
            gap_path: before.gap_path(0),
            free_path: before.gap_path(next_free),
            rec_path: before.rec_path(0),
            q_path: before.queue_path(q_head),
            q_next_path: before.queue_path(q_head.saturating_add(1)),
            nf_sib: before.nf_path(&[0u8; 32]).1,
            roots,
            mldsa_arena: vec![0u64; 2 * SIG44_CELLS],
            pk_buf: vec![0u64; 94 * 2],
            pk_out: vec![0u64; 121 * 2],
        };

        let fill_reg_auth = |w: &mut Self, r: &crate::solana_squared::oblivious_directory_account::Registration, payload: &[u8]| -> Result<(), StepError> {
            let (p_mode, pk, sig, spub_path, cert) = parse_notaryless_payload(payload)?;
            if p_mode != r.mode as u8 || p_mode >= 3 {
                return Err(StepError::Refused);
            }
            w.spub_path = spub_path;
            let stmt = r.statement(&home, before.top());
            let (ctx, prefix, suffix, n_blocks): (&[u8], Vec<u8>, Vec<u8>, usize) = match r.mode {
                Mode::ScopedSecret => (SSEC_REGISTER_CONTEXT, b"DRGNAME/SSEC/KEY/v3".to_vec(), Vec::new(), 10),
                Mode::ScopedPublic => (SPUB_REGISTER_CONTEXT, principal_key_prefix(), Vec::new(), 10),
                Mode::GlobalHandle => {
                    if !w.roster.is_valid() {
                        return Err(StepError::Refused);
                    }
                    let (q, digest, replies) = ReceiptRoster::parse_cert(cert).ok_or(StepError::Refused)?;
                    let n_seats = w.roster.keys.len();
                    if (q >> n_seats) != 0 || q.count_ones() < u32::from(w.roster.threshold) {
                        return Err(StepError::Refused);
                    }
                    if replies.len() != q.count_ones() as usize * MLDSA44_SIG_LEN {
                        return Err(StepError::Refused);
                    }
                    w.rcpt_q = q;
                    w.rcpt_digest = digest;
                    let rcpt_msg = ReceiptRoster::receipt_message(before.top(), q, &r.name_key, pk, &digest);
                    let mut arenas = Vec::with_capacity(q.count_ones() as usize);
                    for ((_, seat_pk), seat_sig) in w
                        .roster
                        .keys
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| q & (1 << i) != 0)
                        .zip(replies.chunks_exact(MLDSA44_SIG_LEN))
                    {
                        let (mut seat_arena, seat_n_mu) =
                            lay44(seat_pk, &rcpt_msg, RECEIPT_SIGN_CONTEXT, seat_sig, &roots)
                                .ok_or(StepError::Refused)?;
                        if seat_n_mu != 1 {
                            return Err(StepError::Refused);
                        }
                        seat_arena.extend_from_slice(&build_seat_pk_sponge_out(&seat_arena));
                        debug_assert_eq!(seat_arena.len(), 2 * RCPT_STRIDE);
                        arenas.push(seat_arena);
                    }
                    w.rcpt_arenas = arenas;
                    let mut p = Vec::with_capacity(120);
                    p.extend_from_slice(RECEIPT_SIGN_CONTEXT);
                    p.extend_from_slice(before.top());
                    p.extend_from_slice(&q.to_le_bytes());
                    p.extend_from_slice(&r.name_key);
                    debug_assert_eq!(p.len(), 120);
                    (GLOBAL_REGISTER_CONTEXT, p, digest.to_vec(), 11)
                }
                Mode::WebAttested => return Err(StepError::Refused),
            };
            let (arena, n_mu) = lay44(pk, &stmt, ctx, sig, &roots).ok_or(StepError::Refused)?;
            if n_mu != 2 {
                return Err(StepError::Refused);
            }
            w.mldsa_arena = arena;
            let (pk_buf, pk_out) = build_pk_sponge_buffers(&prefix, pk, &suffix, n_blocks);
            w.pk_buf = pk_buf;
            w.pk_out = pk_out;
            Ok(())
        };

        let fill_existing_slot = |w: &mut Self, idx: u64, key: &Digest50| -> Result<(), StepError> {
            let old = before.entry_raw(key).ok_or(StepError::Refused)?;
            let g = before.gap_leaf(idx);
            w.gap_idx = idx;
            w.lo = g.lo;
            w.hi = g.hi;
            w.old_mode = old.mode as u64;
            w.old_seq = old.seq;
            w.old_owner_pin = old.owner_pin;
            w.old_ct_dig = old.ciphertext_digest;
            w.old_blob_dig = old.blob_digest;
            w.old_lease_exp = old.lease_expiry;
            w.gap_path = before.gap_path(idx);
            w.rec_path = before.rec_path(idx);
            Ok(())
        };

        match action {
            Action::Register(r, payload, _) => {
                w.name_key = r.name_key;
                w.mode = r.mode as u64;
                w.owner_pin = r.owner_pin;
                w.ct_dig = r.ciphertext_digest;
                w.blob_dig = r.blob_digest;
                w.lease_exp = r.lease_expiry;
                w.fee_nf = r.fee_nullifier;
                w.nf_sib = before.nf_path(&r.fee_nullifier).1;
                if let Some(idx) = before.slot_of(&r.name_key) {
                    // F6(b) post-grace in-place replacement of a lapsed global handle.
                    fill_existing_slot(&mut w, idx, &r.name_key)?;
                } else {
                    let (gap_idx, old_gap) = before.find_containing_gap(&r.name_key).ok_or(StepError::Refused)?;
                    w.gap_idx = gap_idx;
                    w.lo = old_gap.lo;
                    w.hi = old_gap.hi;
                    w.gap_path = before.gap_path(gap_idx);
                    w.free_path = after.gap_path(next_free);
                    w.rec_path = before.rec_path(next_free);
                }
                fill_reg_auth(&mut w, r, payload)?;
            }
            Action::EnqueueForced(f, payload, _) => {
                let r = &f.of;
                w.name_key = r.name_key;
                w.mode = r.mode as u64;
                w.owner_pin = r.owner_pin;
                w.ct_dig = r.ciphertext_digest;
                w.blob_dig = r.blob_digest;
                w.lease_exp = r.lease_expiry;
                w.fee_nf = r.fee_nullifier;
                w.pay_dig = f.payload_digest;
                w.enq_slot = f.enqueued_slot;
                w.q_path = before.queue_path(q_tail);
                // F1: authenticate ML-DSA-44 signature and pk binding at enqueue time.
                fill_reg_auth(&mut w, r, payload)?;
            }
            Action::DrainForced(payload) => {
                let f = before.queue().next().ok_or(StepError::Refused)?;
                let r = &f.of;
                w.name_key = r.name_key;
                w.mode = r.mode as u64;
                w.owner_pin = r.owner_pin;
                w.ct_dig = r.ciphertext_digest;
                w.blob_dig = r.blob_digest;
                w.lease_exp = r.lease_expiry;
                w.fee_nf = r.fee_nullifier;
                w.pay_dig = f.payload_digest;
                w.enq_slot = f.enqueued_slot;
                w.q_path = before.queue_path(q_head);
                if let Some(next_item) = before.queue().nth(1) {
                    w.next_enq_slot = next_item.enqueued_slot;
                    w.next_name_key = next_item.of.name_key;
                    w.next_mode = next_item.of.mode as u64;
                    w.next_fee_nf = next_item.of.fee_nullifier;
                    w.next_owner_pin = next_item.of.owner_pin;
                    w.next_ct_dig = next_item.of.ciphertext_digest;
                    w.next_blob_dig = next_item.of.blob_digest;
                    w.next_lease_exp = next_item.of.lease_expiry;
                    w.next_pay_dig = next_item.payload_digest;
                    w.q_next_path = after.queue_path(q_head + 1);
                }
                w.nf_sib = before.nf_path(&r.fee_nullifier).1;
                if let Some(idx) = before.slot_of(&r.name_key) {
                    // Covers in-place replacement (branch 14), KeyTaken (refusal 3), and
                    // FeeSpent / LeaseOver (refusals 4/5) on a lapsed global handle.
                    fill_existing_slot(&mut w, idx, &r.name_key)?;
                } else if let Some((gap_idx, old_gap)) = before.find_containing_gap(&r.name_key) {
                    // Fresh add or absent-key FeeSpent / LeaseOver refusal.
                    w.gap_idx = gap_idx;
                    w.lo = old_gap.lo;
                    w.hi = old_gap.hi;
                    w.gap_path = before.gap_path(gap_idx);
                    w.free_path = after.gap_path(next_free);
                    w.rec_path = before.rec_path(next_free);
                } else {
                    return Err(StepError::Refused);
                }
                fill_reg_auth(&mut w, r, payload)?;
            }
            Action::Update(u, shown, _) => {
                let idx = before.slot_of(&u.name_key).ok_or(StepError::Refused)?;
                fill_existing_slot(&mut w, idx, &u.name_key)?;
                w.name_key = u.name_key;
                w.mode = w.old_mode;
                w.owner_pin = u.owner_pin;
                w.ct_dig = u.ciphertext_digest;
                w.blob_dig = u.blob_digest;
                w.lease_exp = u.lease_expiry;
                let (pk, sig) = shown.split_at_checked(MLDSA44_PK_LEN).ok_or(StepError::Refused)?;
                if sig.len() != MLDSA44_SIG_LEN {
                    return Err(StepError::Refused);
                }
                let stmt = u.digest(&home);
                let (arena, n_mu) = lay44(pk, &stmt, UPDATE_CONTEXT, sig, &roots).ok_or(StepError::Refused)?;
                if n_mu != 1 {
                    return Err(StepError::Refused);
                }
                w.mldsa_arena = arena;
                let (pk_buf, pk_out) = build_pk_sponge_buffers(&principal_key_prefix(), pk, &[], 10);
                w.pk_buf = pk_buf;
                w.pk_out = pk_out;
            }
            Action::AdvanceClock(_) => {}
            Action::SealBatch(_) => return Err(StepError::Refused),
        }
        Ok(w)
    }
}

/// Build the verified `(pre_req, expected_settled, arena)` inputs for the 20-region pinned
/// `DirectoryEditChild` receiver (`StateAbi ⟨4, 0⟩`, entry 0).
#[allow(clippy::too_many_arguments)]
pub fn build_edit_child_arena(
    pins: Pins,
    dir_auth: Root,
    cred_hiding_shape: Root,
    binding: Binding,
    before: Frame,
    after: Frame,
    meta0: &DirectoryMeta,
    meta1: &DirectoryMeta,
    replay: &Replay,
    witness: &EditWitness,
) -> Result<(Root, Root, Vec<u64>), StepError> {
    if pins.authority != authority_root(dir_auth, cred_hiding_shape)
        || before.config != pins.config()
        || replay.witness.len() < 120
        || witness.rcpt_arenas.len() > MAX_RECEIPT_SEATS
    {
        return Err(StepError::Refused);
    }
    let (venue, opening) = replay.opening().map_err(|_| StepError::Refused)?;
    if venue != crate::solana_squared::step::closed::mosaic::Venue::DirectoryEdit || opening.len() != 28 {
        return Err(StepError::Refused);
    }
    let a: Root = opening[20..24].try_into().unwrap();
    let b: Root = opening[24..28].try_into().unwrap();
    let m0 = meta0.commitment();
    let m1 = meta1.commitment();
    let pre_req = chain_from(
        before.commitment(),
        &[binding.instance, binding.tx, binding.account, [binding.nonce, binding.slot, 1, 0]],
    );
    let fact = chain_from(
        chain(&[venue.registration().step_key(), a, b, m0, m1]),
        opening[..20].as_chunks::<4>().0,
    );
    let expected_settled = h(after.commitment(), fact);

    let mut arena = Vec::with_capacity(2 * (EDIT_BASE_ARENA_CELLS + witness.rcpt_arenas.len() * RCPT_STRIDE));
    // Cells 0..32 (64 words = block 0..15)
    for blk in [
        binding.tx,
        binding.account,
        // The last word is the clock of the state before, with which the edit begins here.
        [binding.nonce, binding.slot, 0, replay.witness[1]],
        pins.authority,
        pins.edit,
        pins.gate,
        pins.studio,
        before.directory,
        before.studio,
        before.doors,
        m0,
        m1,
        binding.instance,
        dir_auth,
        cred_hiding_shape,
        after.commitment(),
    ] {
        arena.extend_from_slice(&blk);
    }
    // Cells 32..92 (120 words = e[0..120])
    arena.extend_from_slice(&replay.witness[..120]);
    // Cells 92..124 (64 words = meta0, meta1)
    arena.extend_from_slice(&meta0.words());
    arena.extend_from_slice(&meta1.words());
    // Cells 124..192 (136 words = ActionW 60 + QueueW 40 + home 7 + spubPath 7 + ptrs 4 + lease 7 + pay 8 + pad 3)
    arena.extend_from_slice(&digest50_to_words(&witness.name_key)); // 0..7
    arena.push(witness.mode); // 7
    arena.extend_from_slice(&words32(&witness.owner_pin)); // 8..12
    arena.extend_from_slice(&words32(&witness.ct_dig)); // 12..16
    arena.extend_from_slice(&words32(&witness.blob_dig)); // 16..20
    arena.push(witness.lease_exp); // 20
    arena.extend_from_slice(&words32(&witness.fee_nf)); // 21..25
    arena.extend_from_slice(&words32(&witness.pay_dig)); // 25..29
    arena.push(witness.enq_slot); // 29
    arena.extend_from_slice(&digest50_to_words(&witness.lo)); // 30..37
    arena.extend_from_slice(&digest50_to_words(&witness.hi)); // 37..44
    arena.push(witness.gap_idx); // 44
    arena.push(witness.old_mode); // 45
    arena.push(witness.old_seq); // 46
    arena.extend_from_slice(&words32(&witness.old_owner_pin)); // 47..51
    arena.extend_from_slice(&words32(&witness.old_ct_dig)); // 51..55
    arena.extend_from_slice(&words32(&witness.old_blob_dig)); // 55..59
    arena.push(witness.old_lease_exp); // 59
    // QueueW (60..100)
    arena.extend_from_slice(&digest50_to_words(&witness.q_root0)); // 60..67
    arena.push(witness.q_head); // 67
    arena.push(witness.q_tail); // 68
    arena.push(witness.q_oldest); // 69
    arena.push(witness.next_enq_slot); // 70
    arena.extend_from_slice(&digest50_to_words(&witness.next_name_key)); // 71..78
    arena.push(witness.next_mode); // 78
    arena.extend_from_slice(&words32(&witness.next_fee_nf)); // 79..83
    arena.extend_from_slice(&words32(&witness.next_owner_pin)); // 83..87
    arena.extend_from_slice(&words32(&witness.next_ct_dig)); // 87..91
    arena.extend_from_slice(&words32(&witness.next_blob_dig)); // 91..95
    arena.push(witness.next_lease_exp); // 95
    arena.extend_from_slice(&words32(&witness.next_pay_dig)); // 96..100
    // home (100..107), spubPath (107..114), ptrs (114..118)
    arena.extend_from_slice(&digest50_to_words(&witness.home));
    arena.extend_from_slice(&digest50_to_words(&witness.spub_path));
    arena.extend_from_slice(&[ROOTS_CELL as u64, MLDSA_CELL as u64, PK_BUF_CELL as u64, PK_OUT_CELL as u64]);
    // leaseCfg (118..125): treasury (4), leasePrice, maxTerm, graceSlots
    arena.extend_from_slice(&witness.lease.treasury);
    arena.extend_from_slice(&[witness.lease.price, witness.lease.max_term, witness.lease.grace_slots]);
    // pay (125..133): payerKey (4), paySaltSeed (4); pad (133..136)
    arena.extend_from_slice(&witness.payer_key);
    arena.extend_from_slice(&witness.pay_salt_seed);
    arena.extend_from_slice(&[0, 0, 0]);
    debug_assert_eq!(arena.len(), 2 * 192);
    // Cells 192..216 (48 words = rk[0..9], threshold, totalSeats, rcptQ, rcptArenaBase, rcptDigest)
    let rk_hashes = witness.roster.key_hashes();
    for rk in &rk_hashes {
        arena.extend_from_slice(rk);
    }
    arena.extend_from_slice(&[
        u64::from(witness.roster.threshold),
        witness.roster.keys.len() as u64,
        u64::from(witness.rcpt_q),
        RCPT_ARENA_CELL as u64,
    ]);
    arena.extend_from_slice(&words32(&witness.rcpt_digest));
    debug_assert_eq!(arena.len(), 2 * 216);
    // Cells 216..552 (672 words = gapPath, freePath, recPath)
    for path in [&witness.gap_path, &witness.free_path, &witness.rec_path] {
        for sib in path {
            arena.extend_from_slice(&digest50_to_words(sib));
        }
    }
    debug_assert_eq!(arena.len(), 2 * 552);
    // Cells 552..776 (448 words = qPath, qNextPath)
    for path in [&witness.q_path, &witness.q_next_path] {
        for sib in path {
            arena.extend_from_slice(&digest50_to_words(sib));
        }
    }
    debug_assert_eq!(arena.len(), 2 * 776);
    // Cells 776..1288 (1024 words = nfSib)
    arena.extend_from_slice(witness.nf_sib.as_flattened());
    debug_assert_eq!(arena.len(), 2 * ROOTS_CELL);
    // Cells 1288..1416 (256 words = NTT roots)
    arena.extend_from_slice(&witness.roots);
    debug_assert_eq!(arena.len(), 2 * MLDSA_CELL);
    // Cells 1416..20456 (38080 words = primary ML-DSA-44 arena)
    if witness.mldsa_arena.len() != 2 * SIG44_CELLS {
        return Err(StepError::Refused);
    }
    arena.extend_from_slice(&witness.mldsa_arena);
    debug_assert_eq!(arena.len(), 2 * PK_BUF_CELL);
    // Cells 20456..20550 (188 words = pkBuf)
    if witness.pk_buf.len() != 94 * 2 || witness.pk_out.len() != 121 * 2 {
        return Err(StepError::Refused);
    }
    arena.extend_from_slice(&witness.pk_buf);
    debug_assert_eq!(arena.len(), 2 * PK_OUT_CELL);
    // Cells 20550..20671 (242 words = pkOut)
    arena.extend_from_slice(&witness.pk_out);
    debug_assert_eq!(arena.len(), 2 * RCPT_ARENA_CELL);
    // Cells 20671.. (up to 10 contiguous 19150-cell receipt seat arenas)
    for seat_arena in &witness.rcpt_arenas {
        if seat_arena.len() != 2 * RCPT_STRIDE {
            return Err(StepError::Refused);
        }
        arena.extend_from_slice(seat_arena);
    }
    Ok((pre_req, expected_settled, arena))
}

/// Execute the 20-region pinned `DirectoryEditChild` receiver (`StateAbi ⟨4, 0⟩`, entry 0)
/// and return its verified `SemExecution` (for room measurement and proving).
#[allow(clippy::too_many_arguments)]
pub fn execute_edit_child(
    pins: Pins,
    dir_auth: Root,
    cred_hiding_shape: Root,
    binding: Binding,
    before: Frame,
    after: Frame,
    meta0: &DirectoryMeta,
    meta1: &DirectoryMeta,
    replay: &Replay,
    witness: &EditWitness,
) -> Result<SemExecution, StepError> {
    let (pre_req, expected_settled, arena) = build_edit_child_arena(
        pins,
        dir_auth,
        cred_hiding_shape,
        binding,
        before,
        after,
        meta0,
        meta1,
        replay,
        witness,
    )?;
    let prog = edit_child_program();
    let exec: SemExecution = prog.execute_with_args(0, 0, 0, &pins.config(), FUEL, pre_req, arena)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != expected_settled {
        return Err(StepError::Refused);
    }
    Ok(exec)
}

/// Execute and prove the 20-region pinned `DirectoryEditChild` receiver (`StateAbi ⟨4, 0⟩`, entry 0).
#[allow(clippy::too_many_arguments)]
pub fn prove_edit_child(
    pins: Pins,
    dir_auth: Root,
    cred_hiding_shape: Root,
    binding: Binding,
    before: Frame,
    after: Frame,
    meta0: &DirectoryMeta,
    meta1: &DirectoryMeta,
    replay: &Replay,
    witness: &EditWitness,
    seed: [u8; 32],
) -> Result<LastWireProof, StepError> {
    let exec = execute_edit_child(
        pins,
        dir_auth,
        cred_hiding_shape,
        binding,
        before,
        after,
        meta0,
        meta1,
        replay,
        witness,
    )?;
    let room = edit_child_room();
    if !SemTileCounts::of(&exec).fits(&room) {
        return Err(StepError::Shape("directory edit child exceeds its room"));
    }
    LastWireProof::of(
        edit_child_program(),
        exec,
        EDIT_OPENING,
        &room,
        seed,
    )
    .map_err(|_| StepError::Refused)
}
