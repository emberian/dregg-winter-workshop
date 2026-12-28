// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host side of the bound finality SemVM books (`BOOKS`), with 44 state words and asset 0.
//! Pin both its VK and the account derived from the initial state. A VK
//! alone would allow an unrelated checkpoint in a different account.

use super::{Anchor, Nodes, Word, leg::{self, State}};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::verifier_machine::Descriptor;
use crate::solana_squared::step::{
    Auth, Batch, Moves, Root, StepLeg, Transaction, tx_of, claims::Claim, closing::{Place, ProgramCall, ProvenKey, ProvenLeg},
    last_wire::{LastOpening, LastWireProof},
    home_of, span::recursive::mosaic::{commitment, rv_cfg::RvCfgRegistration},
};

pub const BOOKS: [&str;5] = ["ssq_eth_header","ssq_base_anchor","ssq_orbit","ssq_slot0","ssq_base_outcome"];
pub const TERMS: Root = [u64::from_le_bytes(*b"SSQBASE1"),1,8453,4663];

pub enum Action<'a> {
    Ethereum(&'a [u8]),
    Rollup(&'a Anchor),
    Slot0 { account: &'a Nodes, storage: &'a Nodes },
    /// Prove the storage read and the entire payout vector in a single
    /// transaction when the window is already open.
    SettleSlot0 { account: &'a Nodes, storage: &'a Nodes },
    Resolve,
    Unwind,
}

struct Writer(Vec<u64>);
impl Writer {
    fn raw(&mut self, data: &[u8]) {
        for part in data.chunks(8) {
            let mut b = [0; 8];
            b[..part.len()].copy_from_slice(part);
            self.0.push(u64::from_le_bytes(b));
        }
    }

    fn blob(&mut self, data: &[u8]) -> Result<(), String> {
        if data.len() > 4096 || self.0.len() + 1 + data.len().div_ceil(8) > leg::MAX_WORDS {
            return Err("oversize finality input".into());
        }
        self.0.push(data.len() as u64);
        self.raw(data);
        Ok(())
    }

    fn path(&mut self, nodes: &Nodes) -> Result<(), String> {
        if nodes.len() > 65 { return Err("oversize trie path".into()); }
        self.0.push(nodes.len() as u64);
        for b in nodes { self.blob(b)?; }
        Ok(())
    }
}

/// Canonical private input for rv-cfg-wit --steps. The ABI header is
/// authenticated by the port book, even when the guest uses only its clock.
#[derive(Clone)]
pub struct Transition {
    vk: Root,
    input: Vec<u64>,
    place: Place,
    after: State,
}

/// Pin the checkpoint against the network's configured Ethereum mainnet
/// checkpoints before deriving the address. The first eight words of every
/// successor state are the same as in this opening.
pub struct Market {
    initial: State,
    key: Root,
    vk: Root,
}

/// Read the height for routing only. The book also checks the header
/// against its rollup proof and the requested height before updating state.
pub fn base_height(a: &super::OpStackAnchorProof) -> Result<u64,String> {
    Ok(super::header(&a.header,&a.block_hash)?.number)
}

impl Market {
    pub fn open<'a>(vk: Root, checkpoints: impl Iterator<Item=&'a Word>, checkpoint: Word, height: u64, now: u64, opens: u64, deadline: u64) -> Result<Self, String> {
        if !checkpoints.into_iter().any(|h| *h == checkpoint) {
            return Err("untrusted Ethereum checkpoint".into());
        }
        Self::resume(vk, checkpoint, height, now, opens, deadline)
    }

    /// Reconstruct an existing address. Trust comes from matching this
    /// address, the installed key and the commitment in the ledger.
    pub fn resume(vk: Root, checkpoint: Word, height: u64, now: u64, opens: u64, deadline: u64) -> Result<Self, String> {
        let initial = leg::open(checkpoint, height, now, opens, deadline)?;
        Ok(Self { key: home_of(&vk, None, &commitment(&initial), 0), initial, vk })
    }

    /// Register the bound key, then open exactly the pinned empty account.
    pub fn create(&self, batch: &mut Batch) -> Result<(), String> {
        batch.try_append(|b| {
            if !b.ledger().is_registered(&self.vk) {
                b.register(self.vk).map_err(|e| format!("register finality: {e:?}"))?;
            }
            let address = b.create(self.vk, None, commitment(&self.initial), 0)
                .map_err(|e| format!("open finality: {e:?}"))?;
            if address != self.key { return Err("another finality opening".into()); }
            Ok(())
        })
    }

    pub fn key(&self) -> Root { self.key }
    pub fn initial(&self) -> &State { &self.initial }

    /// The caller obtains the current commitment and Place from the ledger.
    pub fn transition(&self, before: &State, current: Root, place: Place, action: Action<'_>) -> Result<Transition, String> {
        if before[..8] != self.initial[..8] || self.key != place.key || commitment(before) != current {
            return Err("another finality account or state".into());
        }
        let input = Self::input(before, place, action)?;
        let after = leg::execute(&input)?;
        Ok(Transition { vk: self.vk, input, place, after })
    }

    /// The book must reject invalid anchors even if the host check is skipped.
    /// Keep the encoding separate so controls can present exactly those tapes.
    pub(super) fn input(before: &State, place: Place, action: Action<'_>) -> Result<Vec<u64>, String> {
        let mut w = Writer(before.to_vec());
        w.0.extend(place.outs());
        match action {
            Action::Ethereum(header) => {
                w.0.push(leg::ETH);
                w.blob(header)?;
            }
            Action::Rollup(Anchor::OpStack(p)) => {
                let [logic] = p.logic.as_slice() else { return Err("expected Base proxy path".into()) };
                w.0.push(leg::OP);
                w.path(&p.account)?;
                w.path(logic)?;
                w.path(&p.anchor)?;
                w.blob(&p.parent_header)?;
                w.path(&p.game)?;
                w.blob(&p.code)?;
                for digest in [&p.state_root, &p.message_passer_root, &p.block_hash] { w.raw(digest); }
                w.blob(&p.header)?;
                for nodes in &p.validity { w.path(nodes)?; }
            }
            Action::Rollup(Anchor::Orbit(p)) => {
                let [a, b] = p.logic.as_slice() else { return Err("expected both Nitro proxy paths".into()) };
                w.0.push(leg::ORBIT);
                for nodes in [&p.account, a, b, &p.confirmed] { w.path(nodes)?; }
                for digest in [&p.parent_assertion, &p.block_hash, &p.send_root] { w.raw(digest); }
                w.0.extend([p.inbox_position, p.position_in_message]);
                w.raw(&p.end_history_root);
                w.raw(&p.inbox_acc);
                w.blob(&p.header)?;
            }
            Action::Slot0 { account, storage } => {
                w.0.push(leg::SHOWN);
                w.path(account)?;
                w.path(storage)?;
            }
            Action::SettleSlot0 { account, storage } => {
                w.0.push(leg::SETTLE);
                w.path(account)?;
                w.path(storage)?;
            }
            Action::Resolve => w.0.push(leg::PAID),
            Action::Unwind => w.0.push(leg::UNWIND),
        }
        Ok(w.0)
    }

}

impl Transition {
    pub fn bytes(&self) -> Vec<u8> {
        self.input.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    pub fn after(&self) -> &State { &self.after }

    pub fn claim(&self) -> Claim {
        let Place { tx, key, nonce, slot, .. } = self.place;
        Claim::Leg { tx, key, nonce, slot, vk: self.vk, before: commitment(&self.input[..leg::STATES]),
            commitment: commitment(&self.after), moves: Moves::lamports(0) }
    }

    /// Append only the verified zero-flow call, with an exact match to the
    /// claim emitted by the batch. A stale opening leaves the batch untouched.
    pub fn append(&self, batch: &mut Batch, salt: Root, call: &ProgramCall) -> Result<(), String> {
        let key = self.place.key;
        if self.place.tx != tx_of(&salt, &[], [key].into_iter()) {
            return Err("another finality transaction".into());
        }
        let claim = self.claim();
        call.check_node(batch.instance(), &claim)?;
        let leg = StepLeg { key, commitment: commitment(&self.after), moves: Moves::lamports(0), auth: Auth::Claimed };
        let tx = Transaction { salt, legs: vec![leg], ..Transaction::default() };
        batch.try_append(|b| {
            let start = b.claims().len();
            b.transaction(&tx).map_err(|e| format!("append finality: {e:?}"))?;
            if b.claims()[start..] != [claim] { return Err("another finality claim".into()); }
            Ok(())
        })
    }

    pub(super) fn tape(&self) -> Vec<u64> {
        Self::pad(self.input.clone())
    }

    pub(super) fn pad(mut tape: Vec<u64>) -> Vec<u64> {
        if tape[leg::STATES + 14] == leg::ETH {
            tape.push(tape[5] / 100_000_000);
        }
        // The variable-length sponge reads up to the next 136-byte boundary.
        tape.resize(tape.len().next_multiple_of(2) + 18, 0);
        tape
    }

    /// Evaluate an emitted CanonicalBaseLeg specialization on exactly the
    /// guest tape. Check its complete public statement before proving.
    pub fn execute(&self, book: &SemVmProgram, terms: Root) -> Result<SemExecution, String> {
        if book.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
            return Err("expected a bound finality book".into());
        }
        let tape = self.tape();
        let pre = commitment(&self.input[..leg::STATES]);
        let e = book.execute_with_args(0, 0, 0, &terms, 1 << 32, pre, tape)
            .map_err(|e| format!("finality execution: {e:?}"))?;
        let s = &e.statement;
        if s.outcome != SemOutcome::Ok || s.pre_root != pre || s.settled_root != commitment(&self.after)
            || s.args != terms || s.outs.len() != 17 || s.outs[..3] != [0; 3] || s.outs[3..] != self.place.outs() {
            return Err("finality book and guest disagree".into());
        }
        Ok(e)
    }

    /// One fixed verifier shape per entry. Proving a smaller trie at its
    /// exact activation counts would change the key registered at creation.
    fn bounds(&self) -> (SemTileCounts,LastOpening) {
        use crate::sem_vm::TableOpening;
        // Keep the verifier transcript small enough to share the closing
        // arena with the batch, under the standard Common128 policy.
        const TRIE: LastOpening = LastOpening::paths(TableOpening {
            log_inv_rate: 6, final_vars: 7, grinding: 24, first_fold: 6, fold: 5,
        });
        // Entry, permutations, absorb blocks, header fields, branches,
        // compact nibbles, nodes, storage slots, accounts. The last five
        // are only in trie books. An entry opens the same slots and accounts
        // on every tape, so the last two are its own counts.
        let (activations, arena_words, opening) = match self.input[leg::STATES+14] {
            leg::ETH => (vec![1,8,8,32], 2048, LastOpening::ROOM),
            leg::OP => (vec![1,256,256,64,128,1280,160,13,4], 32768, TRIE),
            leg::ORBIT => (vec![1,128,128,32,64,320,80,3,1], 16384, TRIE),
            leg::SHOWN | leg::SETTLE => (vec![1,64,64,0,32,128,40,1,1], 8192, TRIE),
            _ => (vec![1], 1024, LastOpening::ROOM),
        };
        (SemTileCounts { activations, arena_words, hash_ops: 64 }, opening)
    }

    /// Check room membership independently of proving and registration.
    pub fn room(&self, book: &SemVmProgram, exec: &SemExecution) -> Result<(SemTileCounts, LastOpening),String> {
        let (mut room,opening) = self.bounds();
        if !SemTileCounts::of(exec).fits(&room) {
            return Err(format!("finality exceeds room: {:?} vs {room:?}",SemTileCounts::of(exec)));
        }
        loop {
            let shape = book.shape_in_room(&room);
            let layout = book.build_plain_layout(&shape).map_err(|e| format!("finality layout: {e:?}"))?;
            if layout.committed_vars() >= 6 + opening.shape.first_fold + opening.shape.final_vars {
                return Ok((room,opening));
            }
            room.hash_ops = room.hash_ops.checked_mul(2).ok_or("finality room overflow")?;
        }
    }

    /// Record the entry's fixed shape under the opening of its room.
    pub fn record(&self, book: &'static SemVmProgram, terms: Root, seed: [u8; 32]) -> Result<LastWireProof, String> {
        let exec = self.execute(book, terms)?;
        let (room,opening) = self.room(book,&exec)?;
        let proof = LastWireProof::of(book, exec, opening, &room, seed).map_err(|e| format!("finality proof: {e:?}"))?;
        proof.verify().map_err(|e| format!("finality verification: {e:?}"))?;
        Ok(proof)
    }

    /// Use a locally registered descriptor. Wire verification checks the
    /// actual proof and its Place against the claim, including the instance.
    pub fn prove_book(&self, book: &'static SemVmProgram, key: &ProvenKey, shape: &Descriptor, claim: &Claim,
        seed: [u8; 32]) -> Result<ProvenLeg, String> {
        self.registration(key, shape, claim)?;
        let proof = self.record(book, key.terms, seed)?;
        self.check_wire(ProvenLeg { proof, key: key.clone(), shape: shape.clone() }, claim)
    }

    fn registration(&self, key: &ProvenKey, shape: &Descriptor, claim: &Claim) -> Result<(), String> {
        if key.asset != 0 || self.vk != key.bound_vk() || self.claim() != *claim || !key.shapes.contains(&shape.digest()) {
            return Err("another finality leg".into());
        }
        Ok(())
    }

    fn check_wire(&self, leg: ProvenLeg, claim: &Claim) -> Result<ProvenLeg, String> {
        let encoded = leg.node_bytes().map_err(|e| format!("finality wire: {e:?}"))?;
        ProgramCall::from_node_bytes(&encoded)?.check_node(&self.place.inst, claim)?;
        Ok(leg)
    }

    /// The caller supplies the installed registration and the ledger claim.
    /// Refuse a substituted witness before proving, then check both the
    /// guest proof and its transmitted representation against the claim.
    pub fn prove(&self, reg: &RvCfgRegistration, key: &ProvenKey, claim: &Claim, witness: &[u8], room: &SemTileCounts,
        seed: [u8; 32]) -> Result<ProvenLeg, String> {
        self.registration(key, reg.descriptor(), claim)?;
        if !reg.is_bound() || reg.key().asset != 0 || reg.key().terms != key.terms {
            return Err("another finality leg".into());
        }
        let bytes = self.bytes();
        // RVCFGW01, mosvk, step count and memory operation count.
        if witness.get(56..64) != Some(&(bytes.len() as u64).to_le_bytes()[..]) ||
            witness.get(64..64+bytes.len()) != Some(&bytes) {
            return Err("another finality witness".into());
        }
        let mut leg = reg.leg(reg.vk(), witness, room, seed).map_err(|e| format!("finality proof: {e:?}"))?;
        leg.proof.verify().map_err(|e| format!("guest verification: {e:?}"))?;
        leg.key = key.clone();
        self.check_wire(leg, claim)
    }
}
