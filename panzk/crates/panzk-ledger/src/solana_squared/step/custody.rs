// SPDX-License-Identifier: AGPL-3.0-or-later
//! A closed batch and the statement that the seven-instruction vault settles it by, in one run (Lean `SolanaSquaredBook/SettleV3*`).
//!
//! The vault (`SolanaLift.Vault.Clean`) takes a batch on a receipt whose 32 words are a [`SettleStatementV3`]: its own key, the ledger's roots, the root of a
//! Keccak-256 tree of exits, the chain of its inbox at the last entry taken. A proof of the closed step book names the entries and the exits by chains of the
//! ledger's own hash. The [`custody_book`] has the closed book's regions and an entry that calls them and then walks the inbox's records and the exits: each record
//! goes on the vault's chain and, as the crossing it enters as, on the chain that has to end in the step's digest; each exit likewise, and into the tree. So the
//! run's public words are the vault's key, the two roots, and the other twenty words of the statement, and a proof of it is a proof of that statement.
//!
//! * [`crossing_of`]: what a record enters the ledger as (Lean `EntersAs`): lamports for its recipient, whatever its kind and whatever it brings, or tokens that go
//!   back. Every record the vault can hold enters, so none stops the queue.
//! * [`leaf_of`]: the vault's leaf of an exit (Lean `exitLeaf`).
//! * [`Custody::statement`] is the statement as [`dsig_solana_wire::bridge_vault`] computes it; [`Custody::run`] refuses a run whose words are not that.
//! * The committee of such a vault is a key of several of the ledger's own ([`Approval`]): [`Custody::signs`] is what its members sign.

use dsig_solana_wire::bridge_vault::{self as vault, ExitV3, InboxRecordV3, SettleStatementV3};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{self as wire, carried};

use super::*;
use crate::solana_squared::solana_key;
pub use crate::solana_squared::step::approval::Approval;
use crate::solana_squared::step::approval::settlement_word;
use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof};

#[path = "custody_answered.rs"]
pub mod answered;
#[path = "custody_decision.rs"]
pub mod decision;

const CUSTODY_SEMSTATE: &[u8] = include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_custody.semstate");

/// The program, as Lean emits it (`custodyBook`).
pub fn custody_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(CUSTODY_SEMSTATE).expect("the emitted custody book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 20 }));
        b
    })
}

/// Lean `settlerKey`, as a key of the ledger.
fn settler() -> Root {
    dg(&vault::SETTLER)
}

/// The key of the ledger that 32 bytes of Solana are.
fn key(b: &[u8; 32]) -> Root {
    dg(b)
}

fn bytes(x: &Root) -> [u8; 32] {
    wire::bytes(x)
}

// Scalar exports of CustodyInputC.lean, signature-checked by build.rs.
// SettleV3Kernel.custody_next proves their joint effect on the queue.
unsafe extern "C" {
    fn dww_custody_kind(a: u64, b: u64, c: u64, d: u64, decimals: u64) -> u64;
    fn dww_custody_in_order(expected: u64, seq: u64, posted: u64, reference: u64) -> u8;
}

/// The crossing a record enters the ledger as (Lean `custodyCrossing`).
pub fn crossing_of(r: &InboxRecordV3) -> Crossing {
    let mint = key(&r.mint);
    // SAFETY: pure, unboxed Lean export with no pointers or initialization.
    let kind = unsafe { dww_custody_kind(mint[0], mint[1], mint[2], mint[3], r.decimals.into()) };
    Crossing { to: key(&r.l2_recipient), n: r.amount, kind, data: carried(&key(&r.refund_to), &mint) }
}

/// The vault's leaf of an exit (Lean `exitLeaf`): tokens with their mint and decimals; a call with the digest of what it calls; anything else lamports, for whoever
/// settles where the exit names them.
pub fn leaf_of(x: &Crossing) -> ExitV3 {
    if x.is_token() {
        ExitV3 { mint: bytes(&x.data), amount: x.n, decimals: x.kind >> 8, recipient: bytes(&x.to), call_hash: [0; 32] }
    } else if x.kind == wire::CALL {
        ExitV3 { mint: [0; 32], amount: x.n, decimals: 0, recipient: bytes(&x.to), call_hash: bytes(&x.data) }
    } else {
        let recipient = if x.to == settler() && x.kind == wire::VALUE { vault::SETTLER_SENTINEL_V3 } else { bytes(&x.to) };
        ExitV3 { mint: [0; 32], amount: x.n, decimals: 0, recipient, call_hash: [0; 32] }
    }
}

/// How an instance of a custody vault is opened: its identity is the vault's key.
pub fn opening(vault: &[u8; 32], chain: Digest) -> Opening {
    Opening { id: solana_key(vault), chain }
}

/// A closed batch of a custody vault's ledger, with the records of the vault's inbox that it takes in.
#[derive(Clone)]
pub struct Custody {
    closed: Closed,
    vault: [u8; 32],
    records: Vec<InboxRecordV3>,
    /// The inbox's chain before the first record.
    prev: [u8; 32],
    l1_ref_slot: u64,
    rotation: [u8; 32],
    /// The committee's word, and the root of the data that the batch publishes, which it signed with the statement.
    approval: Option<(Approval, [u8; 32])>,
}

impl Custody {
    /// `closed` is a batch of the instance of `vault` ([`opening`]) that takes in `records`, in order, and nothing else of the queue; `prev` is the inbox's
    /// chain before them, and none of them was posted after `l1_ref_slot`. Without a committee's word, which [`Self::approved`] adds: such a batch settles
    /// through the force window, and the program takes it only if it has no action but its entries.
    pub fn new(closed: Closed, vault: [u8; 32], records: Vec<InboxRecordV3>, prev: [u8; 32], l1_ref_slot: u64) -> Result<Self, String> {
        if closed.names.id != solana_key(&vault) {
            return Err("a batch of another vault's instance".into());
        }
        let b = &closed.batch;
        if b.deposits != records.iter().map(crossing_of).collect::<Vec<_>>() {
            return Err("the batch's entries are not these records".into());
        }
        let end = b.ledger.inbox;
        let first = end.checked_sub(b.deposits.len() as u64).ok_or("more deposits than consumed entries")?;
        // SAFETY: only unboxed integers cross the ABI. The deposit comparison above
        // makes the length of first..end equal to the number of records.
        if records.iter().zip(first..end).any(|(r, i)| unsafe { dww_custody_in_order(i, r.seq, r.posted_slot, l1_ref_slot) == 0 }) {
            return Err("a record out of its place, or posted after the slot".into());
        }
        if b.exits.len() > vault::MAX_EXITS_V3 {
            return Err("more exits than a settlement's tree holds".into());
        }
        Ok(Custody { closed, vault, records, prev, l1_ref_slot, rotation: [0; 32], approval: None })
    }

    /// With the committee's word `approval` for this settlement, the root `data` of what the batch publishes, which that word names and the vault does not
    /// see, and the successor's commitment `rotation` (zero for none).
    pub fn approved(mut self, rotation: [u8; 32], data: [u8; 32], approval: Approval) -> Result<Self, String> {
        approval.root().filter(|r| *r != [0; 32]).ok_or("no key of several")?;
        (self.rotation, self.approval) = (rotation, Some((approval, data)));
        Ok(self)
    }

    pub fn closed(&self) -> &Closed {
        &self.closed
    }

    pub fn ledger(&self) -> &Ledger {
        self.closed.ledger()
    }

    fn leaves(&self) -> Vec<ExitV3> {
        self.closed.batch.exits.iter().map(leaf_of).collect()
    }

    /// The statement, for the committee whose root is `committee` (zero for none), as the vault's own functions make it.
    fn statement_for(&self, committee: [u8; 32]) -> SettleStatementV3 {
        let h = &HostKeccak256;
        let b = &self.closed.batch;
        let leaves = self.leaves();
        let chain = self.records.iter().fold(self.prev, |c, r| {
            vault::inbox_chain_link_v3(h, &c, r.seq, r.posted_slot, &r.mint, r.amount, &r.refund_to, &r.l2_recipient, r.kind, r.decimals, &r.payload_hash)
        });
        SettleStatementV3 {
            instance_id: self.vault,
            pre_root: bytes(&b.pre),
            post_root: bytes(&b.ledger.root()),
            next_committee_or_enc_update: self.rotation,
            exits_merkle_root: vault::exit_v3_root(h, &self.vault, &leaves),
            exits_count: leaves.len() as u32,
            exits_sol_total: leaves.iter().filter(|x| x.mint == [0; 32]).map(|x| x.amount).sum(),
            proved_committee_root: committee,
            consumed_inbox_chain: if self.records.is_empty() { [0; 32] } else { chain },
            consumed_to: b.ledger.inbox,
            l1_ref_slot: self.l1_ref_slot,
        }
    }

    /// The statement that the vault settles this batch by (`SettleStatementV3`).
    pub fn statement(&self) -> SettleStatementV3 {
        self.statement_for(self.approval.as_ref().and_then(|(a, _)| a.root()).unwrap_or([0; 32]))
    }

    /// What the members of a committee sign of this settlement ([`settlement_word`]), each with its one-time key number `nonce`, for the successor's
    /// commitment `rotation` and the root `data` of what the batch publishes.
    pub fn signs(&self, rotation: [u8; 32], data: &[u8; 32], nonce: u64) -> Root {
        let mut with = self.clone();
        with.rotation = rotation;
        settlement_word(&with.statement_for([0; 32]), data, nonce, &self.closed.batch.inst)
    }

    /// The arena: the closed batch's, with the nine cells of this entry after the instance's opening, and then the records, the exits and the committee's lanes.
    pub fn arena(&self) -> Vec<u64> {
        const HEAD: usize = 18;
        let mut a = self.closed.arena_with(&[0; HEAD]);
        let head = 2 * (a[NAMES_AT] as usize + 10);
        a.resize(a.len().next_multiple_of(4), 0);
        let cell = |a: &Vec<u64>| a.len() as u64 / 2;
        let b = &self.closed.batch;
        let s = self.statement();
        let rtape = cell(&a);
        for r in &self.records {
            a.extend([r.seq, r.posted_slot]);
            a.extend(key(&r.mint));
            a.extend([r.amount, InboxRecordV3::kind_and_decimals_u64(r.kind, r.decimals)]);
            a.extend([key(&r.refund_to), key(&r.l2_recipient), key(&r.payload_hash)].concat());
        }
        let xtape = cell(&a);
        for x in &b.exits {
            a.extend([x.to, x.data].concat());
            a.extend([x.n, x.kind]);
        }
        a.resize(a.len().next_multiple_of(4), 0);
        let ctape = cell(&a);
        if let Some((p, data)) = &self.approval {
            a.extend([p.nonce, 0, p.threshold, p.members.len() as u64]);
            a.extend(key(data));
            let mut lanes = Lanes::default();
            lanes.members(p.threshold, &p.members);
            lanes.tape.extend([END, 0, 0, 0]);
            let at = a.len();
            a.extend(&lanes.tape);
            let far = cell(&a);
            lanes.refs.iter().for_each(|i| a[at + i] = far + 2 * a[at + i]);
            a.extend(lanes.far.as_flattened());
        }
        let words = [
            vec![self.records.len() as u64, b.exits.len() as u64, self.l1_ref_slot, rtape, xtape, ctape],
            key(&self.prev).to_vec(),
            key(&s.proved_committee_root).to_vec(),
            key(&self.rotation).to_vec(),
        ]
        .concat();
        a[head..head + HEAD].copy_from_slice(&words);
        a
    }

    /// Run the program: the closed step, and the vault's statement of it. A run whose public words are not [`Self::statement`] is refused.
    pub fn run(&self) -> Result<SemExecution, StepError> {
        Self::run_input(&self.statement(), self.arena())
    }

    /// The same of an arena that somebody else made ([`Self::arena`]), for the statement that its run has to say.
    pub fn run_input(statement: &SettleStatementV3, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        Self::check_statement(custody_book(), statement, arena)
    }

    fn check_statement(book: &SemVmProgram, statement: &SettleStatementV3, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let exec = book.execute_with_args(0, 0, 0, &key(&statement.instance_id), FUEL, key(&statement.pre_root), arena)?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        let words = statement.to_words();
        if s.args[..] != words[..4] || s.pre_root[..] != words[4..8] || s.settled_root[..] != words[8..12] || s.outs[..] != words[12..] {
            return Err(StepError::Shape("a run that does not say the vault's statement"));
        }
        Ok(exec)
    }

    /// Close the batch with a proof for the last proof, in a room of the counts `room`, and the ledger after it.
    pub fn prove_last_wire(self, opening: LastOpening, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(LastWireProof, Ledger), StepError> {
        Ok((LastWireProof::of(custody_book(), self.run()?, opening, room, entropy)?, self.closed.batch.ledger))
    }
}

#[cfg(test)]
#[path = "custody_tests.rs"]
mod tests;
