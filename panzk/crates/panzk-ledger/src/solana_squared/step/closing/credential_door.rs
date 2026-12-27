// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two-shape bound lane-18 (`StateAbi { nargs: 4, nouts: 17 }`, `ProvenKey::bound_vk()` head 23)
//! credential door (`PanZk.Zkvm.SolanaSquared.CredentialLeg` / `CredentialDoor`):
//!
//! - Shape 0 (`credential_word.semstate`, `verifier/credential_word/verifier.desc`, 1 region):
//!   Issuer-cosigned `(era, cred_root, faucet_scope)` update (`port_salt` pattern with pinned
//!   `issuer_acct`), preserving `(claims_count, tally_root, claims_root, tags_root)`.
//! - Shape 1 (`uniform_vc_leg.semstate`, `verifier/credential_leg/verifier.desc`, 10 regions):
//!   Verifies the `TransparentMachine` hiding child `verifier/credential/verifier.desc`
//!   (`UniformBlindVcCircuit`), enforces exact `(cred_root, issuer_pk_digest, schema_id, era,
//!   must_show, shown[0..6], range_lo, range_hi, reg_root, slot <= eff_expiry)`, mode-specific
//!   `(scope, cap_root)`, exact action binding (`inst, account, actionBind` — zero nonce/slot
//!   coupling), 256-bit nullifier-tag SMT insertion, and proved `tally[choice] += 1` (Vote) or
//!   `claims_root` chaining + `claims_count += 1` (Claim).

use std::sync::OnceLock;

use dsig_binfield::BinExt192;
use dsig_slab::slab_circuit::SlabCircuitProof;

use super::directory::TagSet;
use super::{Place, ProvenKey};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::shielded_note::{bytes, words};
use crate::solana_squared::step::{
    FUEL, Root, StepError, ZERO, chain, h,
    last_wire::{LastOpening, LastWireProof, hiding},
    tx_of,
};
use crate::uniform_blind_vc::{UniformBlindVcCircuit, UniformBlindVcStatement};
use crate::verifier_machine::Descriptor;

pub const TAG_CRED_DOOR: u64 = 0x5353_5143_444f_5231;  // "SSQCDOR1"
pub const TAG_CRED_WORD: u64 = 0x5353_5143_5752_4431;  // "SSQCWRD1"
pub const TAG_CRED_VOTE: u64 = 0x5353_5143_564f_5431;  // "SSQCVOT1"
pub const TAG_CRED_CLAIM: u64 = 0x5353_5143_434c_4d31; // "SSQCCLM1"
pub const TAG_CRED_TALLY: u64 = 0x5353_5143_544c_5931; // "SSQCTLY1"
pub const TAG_CRED_STATE: u64 = 0x5353_5143_5354_4131; // "SSQCSTA1"

pub const WORD_SHAPE: &str = "credential_word";
pub const ACT_SHAPE: &str = "credential_leg";
pub const CRED_CHILD_SHAPE: &str = "credential";

pub const WORD_ENTRY: u64 = 0;
pub const ACT_ENTRY: u64 = 9;

const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };

fn put_dw(arena: &mut [u64], cell: usize, d: Root) {
    assert_eq!(cell % 2, 0, "readD cell must be even");
    arena[2 * cell..2 * cell + 4].copy_from_slice(&d);
}

/// Immutable credential door policy & issuer terms committed in `dwAt 6`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CredentialDoorTerms {
    pub schema_id: u64,
    pub must_show: u64,
    pub range_lo: u64,
    pub range_hi: u64,
    pub num_options: u64,
    pub poll_id: u64,
    pub shown: [u64; 6],
    pub cred_desc: Root,
    pub issuer_pk: Root,
    pub issuer_acct: Root,
    pub poll_scope: Root,
    pub poll_cap_root: Root,
    pub faucet_cap_root: Root,
    pub reg_root: Root,
}

impl CredentialDoorTerms {
    pub fn valid(&self) -> bool {
        self.cred_desc != ZERO
            && self.issuer_pk != ZERO
            && self.issuer_acct != ZERO
            && self.poll_scope != ZERO
            && (2..=16).contains(&self.num_options)
            && self.range_lo <= self.range_hi
    }

    pub fn commitment(&self) -> Root {
        chain(&[
            [TAG_CRED_DOOR, self.schema_id, self.must_show, self.range_lo],
            [self.range_hi, self.num_options, self.poll_id, 0],
            [self.shown[0], self.shown[1], self.shown[2], self.shown[3]],
            [self.shown[4], self.shown[5], 0, 0],
            self.cred_desc,
            self.issuer_pk,
            self.issuer_acct,
            self.poll_scope,
            self.poll_cap_root,
            self.faucet_cap_root,
            self.reg_root,
        ])
    }

    /// Two-shape bound key (`shapes = [word_shape, act_shape]`, `asset = 0`, head `23`).
    pub fn proven_key(&self, word_shape: Root, act_shape: Root) -> ProvenKey {
        ProvenKey { terms: self.commitment(), shapes: vec![word_shape, act_shape], asset: 0 }
    }
}

/// 16-option poll tally commitment (`tallyCommit`).
pub fn tally_commitment(tally: &[u64; 16]) -> Root {
    chain(&[
        [TAG_CRED_TALLY, 0, 0, 0],
        [tally[0], tally[1], tally[2], tally[3]],
        [tally[4], tally[5], tally[6], tally[7]],
        [tally[8], tally[9], tally[10], tally[11]],
        [tally[12], tally[13], tally[14], tally[15]],
    ])
}

/// Deterministic salt signed by `issuer_acct` in a 2-leg `credential_word` step transaction.
/// Binds only old and new `(era, cred_root, faucet_scope)` and `account` so concurrent votes/claims
/// never invalidate an in-flight issuer word (replay is prevented by `issuer_acct`'s one-time nonce).
pub fn word_salt(
    account: Root,
    old_era: u64,
    new_era: u64,
    old_cred_root: Root,
    old_faucet_scope: Root,
    new_cred_root: Root,
    new_faucet_scope: Root,
) -> Root {
    chain(&[
        [TAG_CRED_WORD, old_era, new_era, 0],
        account,
        old_cred_root,
        old_faucet_scope,
        new_cred_root,
        new_faucet_scope,
    ])
}

/// Exact 2-leg transaction digest expected by `credential_word`: `[account, issuer_acct]`.
pub fn word_tx(account: Root, issuer_acct: Root, salt: Root) -> Root {
    tx_of(&salt, &[], [account, issuer_acct].into_iter())
}

/// Exact 32-byte `UniformBlindVcCircuit::machine_context` binding for a poll vote.
pub fn vote_binding(inst: Root, account: Root, poll_id: u64, choice: u64, poll_scope: Root) -> Root {
    let action_bind = chain(&[[TAG_CRED_VOTE, poll_id, choice, 0], poll_scope]);
    chain(&[inst, account, action_bind])
}

/// Exact 32-byte `UniformBlindVcCircuit::machine_context` binding for a faucet claim.
pub fn claim_binding(inst: Root, account: Root, era: u64, claim_to: Root, faucet_scope: Root) -> Root {
    let action_bind = chain(&[[TAG_CRED_CLAIM, era, 0, 0], claim_to, faucet_scope]);
    chain(&[inst, account, action_bind])
}

/// Committed state of the two-shape credential door account (`dwAt 2` / `settled_root`).
#[derive(Clone)]
pub struct CredentialDoorState {
    pub terms: CredentialDoorTerms,
    pub era: u64,
    pub claims_count: u64,
    pub cred_root: Root,
    pub faucet_scope: Root,
    pub tally: [u64; 16],
    pub claims_root: Root,
    pub tags: TagSet,
}

impl CredentialDoorState {
    /// Genesis state at `era = 0` with `cred_root = ZERO` (blocks acts until Word 0)
    /// and `faucet_scope = faucet_scope(0)` (permits same-era Word 0 in era-0 tests).
    pub fn genesis(terms: CredentialDoorTerms, genesis_faucet_scope: Root) -> Self {
        Self {
            terms,
            era: 0,
            claims_count: 0,
            cred_root: ZERO,
            faucet_scope: genesis_faucet_scope,
            tally: [0; 16],
            claims_root: ZERO,
            tags: TagSet::default(),
        }
    }

    pub fn tally_root(&self) -> Root {
        tally_commitment(&self.tally)
    }

    pub fn commitment(&self) -> Root {
        chain(&[
            [TAG_CRED_STATE, self.era, self.claims_count, 0],
            self.cred_root,
            self.faucet_scope,
            self.tally_root(),
            self.claims_root,
            self.tags.root(),
        ])
    }
}

/// Shape-0 candidate (`credential_word.semstate`): issuer-cosigned `(era, cred_root, faucet_scope)` update.
pub struct CredentialWordCandidate {
    pub before: CredentialDoorState,
    pub after: CredentialDoorState,
    pub place: Place,
    pub salt: Root,
    pub arena: Vec<u64>,
}

impl CredentialWordCandidate {
    pub fn prepare(
        before: &CredentialDoorState,
        account: Root,
        inst: Root,
        nonce: u64,
        slot: u64,
        new_era: u64,
        new_cred_root: Root,
        new_faucet_scope: Root,
    ) -> Result<Self, StepError> {
        let t = &before.terms;
        if !t.valid()
            || new_era < before.era
            || new_cred_root == ZERO
            || new_faucet_scope == ZERO
            || new_faucet_scope == t.poll_scope
            || (new_era == before.era && new_faucet_scope != before.faucet_scope)
        {
            return Err(StepError::Refused);
        }
        let after = CredentialDoorState {
            era: new_era,
            cred_root: new_cred_root,
            faucet_scope: new_faucet_scope,
            ..before.clone()
        };
        let salt = word_salt(
            account,
            before.era,
            new_era,
            before.cred_root,
            before.faucet_scope,
            new_cred_root,
            new_faucet_scope,
        );
        let tx = word_tx(account, t.issuer_acct, salt);
        let place = Place { tx, nonce, slot, key: account, inst };

        let mut arena = vec![0u64; 46 * 2];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        arena[2 * 7] = before.era;
        arena[2 * 7 + 1] = new_era;
        arena[2 * 8] = before.claims_count;
        arena[2 * 8 + 1] = t.num_options;
        arena[2 * 9] = t.schema_id;
        arena[2 * 9 + 1] = t.must_show;
        arena[2 * 10] = t.range_lo;
        arena[2 * 10 + 1] = t.range_hi;
        arena[2 * 11] = t.poll_id;
        arena[2 * 11 + 1] = 0;
        put_dw(&mut arena, 12, [t.shown[0], t.shown[1], t.shown[2], t.shown[3]]);
        put_dw(&mut arena, 14, [t.shown[4], t.shown[5], 0, 0]);
        put_dw(&mut arena, 16, t.cred_desc);
        put_dw(&mut arena, 18, t.issuer_pk);
        put_dw(&mut arena, 20, t.issuer_acct);
        put_dw(&mut arena, 22, t.poll_scope);
        put_dw(&mut arena, 24, t.poll_cap_root);
        put_dw(&mut arena, 26, t.faucet_cap_root);
        put_dw(&mut arena, 28, t.reg_root);
        put_dw(&mut arena, 30, before.cred_root);
        put_dw(&mut arena, 32, before.faucet_scope);
        put_dw(&mut arena, 34, before.tally_root());
        put_dw(&mut arena, 36, before.claims_root);
        put_dw(&mut arena, 38, before.tags.root());
        put_dw(&mut arena, 40, new_cred_root);
        put_dw(&mut arena, 42, new_faucet_scope);
        put_dw(&mut arena, 44, salt);

        Ok(Self { before: before.clone(), after, place, salt, arena })
    }

    pub fn expected_outs(&self) -> [u64; 17] {
        let mut out = [0u64; 17];
        out[3..].copy_from_slice(&self.place.outs());
        out
    }

    pub fn execute(&self, program: &SemVmProgram) -> Result<SemExecution, StepError> {
        let exec = program.execute_with_args(
            WORD_ENTRY,
            0,
            0,
            &self.before.terms.commitment(),
            FUEL,
            self.before.commitment(),
            self.arena.clone(),
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok
            || s.settled_root != self.after.commitment()
            || s.outs != self.expected_outs()
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn room() -> SemTileCounts {
        SemTileCounts { activations: vec![1], arena_words: 4096, hash_ops: 64 }
    }

    pub fn prove(&self, program: &'static SemVmProgram, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        let room = Self::room();
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("credential_word exceeds its room"));
        }
        Ok(LastWireProof::of(program, exec, LastOpening::ROOM, &room, seed)?)
    }
}

/// Action kind for Shape 1 (`uniform_vc_leg.semstate` / `actBook`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CredentialDoorMove {
    Vote { choice: u64 },
    Claim { to: Root },
}

/// Shape-1 candidate (`uniform_vc_leg.semstate`): L1-proved Vote or Faucet Claim.
pub struct CredentialActCandidate {
    pub before: CredentialDoorState,
    pub after: CredentialDoorState,
    pub place: Place,
    pub action: CredentialDoorMove,
    pub arena: Vec<u64>,
}

impl CredentialActCandidate {
    pub fn prepare(
        before: &CredentialDoorState,
        place: Place,
        action: CredentialDoorMove,
        circuit: &UniformBlindVcCircuit,
        statement: &UniformBlindVcStatement,
        proof: &SlabCircuitProof<BinExt192>,
        cred_desc: &Descriptor,
    ) -> Result<Self, StepError> {
        let t = &before.terms;
        if !t.valid()
            || cred_desc.digest() != t.cred_desc
            || before.cred_root == ZERO
            || words(&statement.cred_root) != before.cred_root
            || words(&statement.issuer_pk_digest) != t.issuer_pk
            || statement.schema_id != t.schema_id
            || statement.issuer_epoch != before.era
            || statement.disclose_mask != t.must_show
            || statement.disclosed_attrs != t.shown
            || statement.range_lo != t.range_lo
            || statement.range_hi != t.range_hi
            || words(&statement.reg_root) != t.reg_root
            || statement.eff_expiry < place.slot
        {
            return Err(StepError::Refused);
        }

        let (move_kind, choice, claim_to, expected_scope, expected_cap, binding) = match action {
            CredentialDoorMove::Vote { choice } => {
                if choice >= t.num_options {
                    return Err(StepError::Refused);
                }
                let b = vote_binding(place.inst, place.key, t.poll_id, choice, t.poll_scope);
                (1u64, choice, ZERO, t.poll_scope, t.poll_cap_root, b)
            }
            CredentialDoorMove::Claim { to } => {
                if to == ZERO || before.faucet_scope == ZERO {
                    return Err(StepError::Refused);
                }
                let b = claim_binding(place.inst, place.key, before.era, to, before.faucet_scope);
                (2u64, 0u64, to, before.faucet_scope, t.faucet_cap_root, b)
            }
        };

        let scope_w = words(&statement.scope);
        let tag_w = words(&statement.scope_tag);
        if scope_w != expected_scope || words(&statement.cap_root_digest) != expected_cap {
            return Err(StepError::Refused);
        }

        let ctx = UniformBlindVcCircuit::machine_context(&bytes(&binding));
        let pub_words = statement.pub_io();
        let streams = hiding::streams(circuit.circuit(), &pub_words, &ctx, proof)?;
        let (tags_after, path) = before.tags.insert(scope_w, tag_w)?;

        let mut after = before.clone();
        after.tags = tags_after;
        match action {
            CredentialDoorMove::Vote { choice } => {
                let slot_ref = &mut after.tally[choice as usize];
                *slot_ref = slot_ref.checked_add(1).ok_or(StepError::Refused)?;
            }
            CredentialDoorMove::Claim { to } => {
                after.claims_count = after.claims_count.checked_add(1).ok_or(StepError::Refused)?;
                let entry = chain(&[[TAG_CRED_CLAIM, before.era, 0, 0], to, tag_w]);
                after.claims_root = h(before.claims_root, entry);
            }
        }

        let mut arena = vec![0u64; (50 + 512) * 2];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        arena[2 * 7 + 1] = move_kind;
        arena[2 * 8] = before.era;
        arena[2 * 8 + 1] = before.claims_count;
        arena[2 * 9] = t.num_options;
        arena[2 * 9 + 1] = t.poll_id;
        arena[2 * 10] = t.schema_id;
        arena[2 * 10 + 1] = t.must_show;
        arena[2 * 11] = t.range_lo;
        arena[2 * 11 + 1] = t.range_hi;
        put_dw(&mut arena, 12, [t.shown[0], t.shown[1], t.shown[2], t.shown[3]]);
        put_dw(&mut arena, 14, [t.shown[4], t.shown[5], 0, 0]);
        put_dw(&mut arena, 16, t.cred_desc);
        put_dw(&mut arena, 18, t.issuer_pk);
        put_dw(&mut arena, 20, t.issuer_acct);
        put_dw(&mut arena, 22, t.poll_scope);
        put_dw(&mut arena, 24, t.poll_cap_root);
        put_dw(&mut arena, 26, t.faucet_cap_root);
        put_dw(&mut arena, 28, t.reg_root);
        put_dw(&mut arena, 30, before.cred_root);
        put_dw(&mut arena, 32, before.faucet_scope);
        put_dw(&mut arena, 34, before.claims_root);
        put_dw(&mut arena, 36, before.tags.root());
        put_dw(&mut arena, 38, [before.tally[0], before.tally[1], before.tally[2], before.tally[3]]);
        put_dw(&mut arena, 40, [before.tally[4], before.tally[5], before.tally[6], before.tally[7]]);
        put_dw(&mut arena, 42, [before.tally[8], before.tally[9], before.tally[10], before.tally[11]]);
        put_dw(&mut arena, 44, [before.tally[12], before.tally[13], before.tally[14], before.tally[15]]);
        arena[2 * 46] = choice;
        arena[2 * 46 + 1] = 0;
        arena[2 * 47] = 0;
        arena[2 * 47 + 1] = 0;
        put_dw(&mut arena, 48, claim_to);
        for (i, sib) in path.iter().enumerate() {
            put_dw(&mut arena, 50 + 2 * i, *sib);
        }
        let child_base = cred_desc.append_main_block(&mut arena, &streams)?;
        arena[2 * 7] = child_base;

        Ok(Self { before: before.clone(), after, place, action, arena })
    }

    pub fn expected_outs(&self) -> [u64; 17] {
        let mut out = [0u64; 17];
        out[3..].copy_from_slice(&self.place.outs());
        out
    }

    pub fn execute(&self, program: &SemVmProgram) -> Result<SemExecution, StepError> {
        let exec = program.execute_with_args(
            ACT_ENTRY,
            0,
            0,
            &self.before.terms.commitment(),
            FUEL,
            self.before.commitment(),
            self.arena.clone(),
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok
            || s.settled_root != self.after.commitment()
            || s.outs != self.expected_outs()
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn room() -> SemTileCounts {
        SemTileCounts {
            activations: vec![1, 15_360, 256, 640, 4, 6_144, 114_688, 256, 4, 1],
            arena_words: 5 << 18,
            hash_ops: 1_024,
        }
    }

    pub fn prove(&self, program: &'static SemVmProgram, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        let room = Self::room();
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("credential_act exceeds its room"));
        }
        Ok(LastWireProof::of(program, exec, LastOpening::ROOM, &room, seed)?)
    }
}

pub fn credential_word_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|_| StepError::Shape("credential_word book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("credential_word ABI"));
    }
    Ok(p)
}

pub fn credential_act_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|_| StepError::Shape("uniform_vc_leg book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("uniform_vc_leg ABI"));
    }
    Ok(p)
}

pub fn credential_word_program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        credential_word_program_from_bytes(include_bytes!(
            "../../../../../panzk-zkvm/artifacts/sem_vm/credential_word.semstate"
        ))
        .expect("credential_word state book")
    })
}

pub fn credential_act_program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        credential_act_program_from_bytes(include_bytes!(
            "../../../../../panzk-zkvm/artifacts/sem_vm/uniform_vc_leg.semstate"
        ))
        .expect("uniform_vc_leg state book")
    })
}

/// Record the `TransparentMachine` descriptor shape files for `credential_word.semstate`.
pub fn word_shape_files(verifier_dir: &std::path::Path) -> Result<Vec<(&'static str, String)>, StepError> {
    let cred_desc = super::descriptor(verifier_dir, CRED_CHILD_SHAPE)
        .map_err(|_| StepError::Shape("missing credential descriptor"))?;
    let terms = CredentialDoorTerms {
        schema_id: 0x5351_4944_0000_0001,
        must_show: 0b100,
        range_lo: 18,
        range_hi: 150,
        num_options: 2,
        poll_id: 1,
        shown: [0, 0, 1, 0, 0, 0],
        cred_desc: cred_desc.digest(),
        issuer_pk: [1, 2, 3, 4],
        issuer_acct: [5, 6, 7, 8],
        poll_scope: [9, 10, 11, 12],
        poll_cap_root: [13, 14, 15, 16],
        faucet_cap_root: [17, 18, 19, 20],
        reg_root: [21, 22, 23, 24],
    };
    let state = CredentialDoorState::genesis(terms, [40, 41, 42, 43]);
    let cand = CredentialWordCandidate::prepare(
        &state,
        [55, 66, 77, 88],
        [11, 22, 33, 44],
        0,
        1,
        20_000,
        [31, 32, 33, 34],
        [41, 42, 43, 44],
    )?;
    let proof = cand.prove(credential_word_program(), [35; 32])?;
    Ok(proof.files()?)
}

/// Record the `TransparentMachine` descriptor shape files for `uniform_vc_leg.semstate` (`actBook`).
pub fn act_shape_files(verifier_dir: &std::path::Path) -> Result<Vec<(&'static str, String)>, StepError> {
    use crate::solana_squared::credentials::{door, no_grants, scope_id};
    use crate::tab::TabSigner;
    use crate::uniform_blind_vc::{
        QuadMerkleTree, UNIFORM_CRED_DEPTH, UniformBlindVcWitness, issuer_pk_digest, vc_held_leaf, vc_hold,
    };

    let cred_desc = super::descriptor(verifier_dir, CRED_CHILD_SHAPE)
        .map_err(|_| StepError::Shape("missing credential descriptor"))?;
    let circuit = UniformBlindVcCircuit::load().map_err(|_| StepError::Refused)?;
    let issuer = TabSigner::mldsa44([0x11; 32]);
    let pk_dig = issuer_pk_digest(&issuer.verifier_key());
    let schema_id = 0x5351_4944_0000_0001u64;
    let era = 20_000u64;
    let attrs = [34u64, 756, 1, 0, era, 99];
    let holder_blind = [0xA1B2_C3D4_E5F6_0718u64, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF];
    let attr_leaf = vc_held_leaf(schema_id, era, &pk_dig, &attrs, &vc_hold(&holder_blind));
    let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    cred_tree.set_leaf(0, attr_leaf).map_err(|_| StepError::Refused)?;

    let poll_venue = [0x42u8; 32];
    let faucet_venue = [0x43u8; 32];
    let poll_door = door(&poll_venue);
    let faucet_door = door(&faucet_venue);
    let poll_scope = scope_id(&poll_venue, b"poll", 1);
    let faucet_scope = scope_id(&faucet_venue, b"faucet", era);
    let terms = CredentialDoorTerms {
        schema_id,
        must_show: 0b100,
        range_lo: 18,
        range_hi: 150,
        num_options: 2,
        poll_id: 1,
        shown: [0, 0, 1, 0, 0, 0],
        cred_desc: cred_desc.digest(),
        issuer_pk: words(&pk_dig),
        issuer_acct: [5, 6, 7, 8],
        poll_scope: words(&poll_scope),
        poll_cap_root: words(&poll_door.cap.cap_id()),
        faucet_cap_root: words(&faucet_door.cap.cap_id()),
        reg_root: words(&no_grants()),
    };
    let mut state = CredentialDoorState::genesis(terms, words(&scope_id(&faucet_venue, b"faucet", 0)));
    state.era = era;
    state.cred_root = words(&cred_tree.root());
    state.faucet_scope = words(&faucet_scope);

    let inst = [11, 22, 33, 44];
    let acct = [55, 66, 77, 88];
    let binding = vote_binding(inst, acct, 1, 0, terms.poll_scope);
    let wit = UniformBlindVcWitness {
        schema_id,
        issuer_epoch: era,
        issuer_pk_digest: pk_dig,
        attrs,
        holder_blind,
        cred_leaf_idx: 0,
        cred_path: cred_tree.path(0).map_err(|_| StepError::Refused)?,
        cred_root: cred_tree.root(),
        disclose_mask: 0b100,
        range_lo: 18,
        range_hi: 150,
        scope: Some(poll_scope),
        root_cap: poll_door.cap,
        cap_hops: vec![],
        bus_link: None,
    };
    let (st, slab) = circuit
        .prove_machine_slab(&wit, &poll_door.registry, &bytes(&binding), [33; 32])
        .map_err(|_| StepError::Refused)?;
    let tx = tx_of(&[88, 0, 0, 0], &[], std::iter::once(acct));
    let place = Place { tx, nonce: 1, slot: 10, key: acct, inst };
    let cand = CredentialActCandidate::prepare(
        &state,
        place,
        CredentialDoorMove::Vote { choice: 0 },
        &circuit,
        &st,
        &slab,
        &cred_desc,
    )?;
    let proof = cand.prove(credential_act_program(), [34; 32])?;
    Ok(proof.files()?)
}

#[cfg(test)]
mod controls;
