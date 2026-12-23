// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch settled by a last proof: the statement and the proof are written to L1, the program of the last proof checks them in several calls, and the vault's program
//! makes a check of what it says (`dsig_solana_wire::semvm::last_proof`), from which the batch settles as from any other.
//!
//! The work is in three accounts at addresses that the payer and the vault determine: the statement and proof, the state of the other program, and the check.
//! The transaction that makes the check closes the first two, so a settlement that stopped has either those or the check.
//!
//! This is behind the feature `last-proof`, here and in the vault's program. An accepted last proof does not yet say that the binary proof is good; what it does say is
//! in that module.

use dsig_lastproof::circuit::Circuit;
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired;
use dsig_solana_wire::semvm::last_proof::{self, CHECKED, P_STATEMENT, PROOF_CLOSE, PROOF_OPEN, PROOF_WRITE, S_DIGEST, S_NAME, S_OPENER, S_PROOF, S_WORK, TAKE};
use sha2::{Digest as _, Sha256};
use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};

use super::settling::{Settling, words};
use super::*;

/// The calls of the other program: the first of its check, and the one that closes. The state of a check that is not done says which call is next.
const FIRST: u8 = 0;
const CLOSE: u8 = 2;

/// Who makes last proofs of one circuit, and the program on L1 that checks them. It takes as much memory as the circuit's table times its code: 33 GB for `2^17` rows.
pub struct LastProver {
    key: wired::Key,
    program: Address,
    /// Bytes of that program's state account.
    state: usize,
}

/// A statement with its last proof, as [`L1Action::SettleLastProof`] has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LastProof {
    pub program: Address,
    pub circuit: Address,
    pub state: usize,
    /// The statement's words, then the proof.
    pub bytes: Vec<u8>,
}

impl LastProver {
    /// Of the plan and the rows in the files Lean writes them to (`wired-<k>.plan`, `lastproof.rows`), for the program at `program`.
    pub fn new(plan: &str, rows: &[u8], program: Address) -> Result<Self, String> {
        let circuit = Circuit::read(rows)?;
        // The third line says in how many calls the check is made, and what its state takes.
        let state = plan.lines().nth(2).and_then(|l| l.split(' ').nth(3)?.parse().ok()).ok_or("a plan whose check is in one call and not in several")?;
        Ok(LastProver { key: wired::Key::new(Plan::read(plan).ok_or("not a plan")?, circuit)?, program, state })
    }

    /// The commitment to the circuit, which the program is written for.
    pub fn commitment(&self) -> Vec<u8> {
        self.key.cap()
    }

    /// Prove that the circuit's rows hold on `streams`, which has a batch's statement.
    pub fn prove(&self, streams: &[Vec<u64>]) -> Result<LastProof, String> {
        let (table, statement) = self.key.circuit.fill(streams)?;
        let bytes = [wired::statement_bytes(&statement), wired::prove(&self.key, &table, &statement)].concat();
        Ok(LastProof { program: self.program, circuit: self.key.name, state: self.state, bytes })
    }
}

impl LastProof {
    fn statement(&self) -> Result<[u64; machine::STATEMENT_WORDS], String> {
        let b = self.bytes.get(..8 * machine::STATEMENT_WORDS).ok_or("a last proof without its statement")?;
        Ok(words(b).try_into().expect("32 words"))
    }

    /// The key of the check it makes, which a vault that settles by it names: its manifest's `room` is `<room>:<this in hex>`.
    pub fn key(&self) -> Result<[u8; 32], String> {
        Ok(last_proof::key(&HostKeccak256, &self.program, &self.circuit, &self.statement()?))
    }

    fn program(&self) -> Pubkey {
        Pubkey::new_from_array(self.program)
    }

    fn chunks(&self) -> impl Iterator<Item = (usize, &[u8])> {
        self.bytes.chunks(CHUNK).enumerate().map(|(i, c)| (i * CHUNK, c))
    }
}

/// The accounts of the work.
pub(super) struct At {
    proof: (Pubkey, String),
    state: (Pubkey, String),
    check: (Pubkey, String),
}

/// What is in them now, those that are there.
pub(super) struct Held {
    proof: Option<Vec<u8>>,
    state: Option<Vec<u8>>,
    check: Option<Vec<u8>>,
}

impl Held {
    pub fn any(&self) -> bool {
        self.proof.is_some() || self.state.is_some() || self.check.is_some()
    }
}

impl<R: L1Rpc> Settling<'_, R> {
    fn last_at(&self, p: &LastProof) -> Result<At, String> {
        let (me, seed) = (self.l1.payer()?.pubkey(), hex::encode(&self.l1.vault_address[..15]) + "lp");
        let at = |program: &Pubkey| Pubkey::create_with_seed(&me, &seed, program).map_err(|e| format!("the address of a last proof: {e:?}"));
        Ok(At { proof: (at(&self.l1.program())?, seed.clone()), state: (at(&p.program())?, seed.clone()), check: self.l1.check_address()? })
    }

    pub(super) fn last_held(&self, p: &LastProof) -> Result<Held, String> {
        let (at, ours) = (self.last_at(p)?, self.l1.program_id);
        let mut found = self.l1.rpc.accounts(&[at.proof.0, at.state.0, at.check.0])?.into_iter();
        let mut of = |owner: Address| found.next().flatten().filter(|a| a.owner == owner).map(|a| a.data);
        Ok(Held { proof: of(ours), state: of(p.program), check: of(ours) })
    }

    /// Whether what is there is the work of this proof for this batch, as far as it went. An account that is still written takes any bytes.
    pub(super) fn last_fits(&self, p: &LastProof) -> Result<bool, String> {
        let (at, held, h) = (self.last_at(p)?, self.last_held(p)?, self.h);
        if let Some(check) = &held.check {
            let mut w = words(check);
            if w.len() != last_proof::CHECK_WORDS || held.proof.is_some() || held.state.is_some() {
                return Ok(false);
            }
            let of_this = machine::bytes(&w[machine::c::KEY..machine::c::PHASE]) == p.key()? && w[machine::c::LEN..][..machine::STATEMENT_WORDS] == p.statement()?;
            let b = settle::batch(&mut w).ok_or("a check shorter than its layout")?;
            return Ok(of_this && (b.told().is_none() || (settle::digest(&b.vault), b.seq) == (h.instance, h.seq)));
        }
        let Some(proof) = &held.proof else { return Ok(false) };
        if proof.len() != P_STATEMENT + p.bytes.len() {
            return Ok(false);
        }
        let Some(state) = &held.state else { return Ok(true) };
        let me = self.l1.payer()?.pubkey();
        Ok(state.len() == p.state
            && proof[P_STATEMENT..] == p.bytes[..]
            && u64_at(state, 0)? != FIRST as u64
            && state[S_NAME..S_PROOF] == p.circuit
            && state[S_PROOF..S_DIGEST] == *at.proof.0.as_ref()
            && state[S_DIGEST..S_OPENER] == Sha256::digest(&p.bytes)[..]
            && state[S_OPENER..last_proof::S_STATEMENT] == *me.as_ref())
    }

    /// The instructions that make an account of `space` bytes for `program`, at an address of the payer's, who pays what its rent lacks.
    fn made(&self, (at, seed): &(Pubkey, String), space: usize, program: &Pubkey) -> Result<Vec<Instruction>, String> {
        let me = self.l1.payer()?.pubkey();
        let missing = self.l1.rpc.rent_exempt_minimum(space)?.saturating_sub(self.l1.balance(&at.to_bytes())?);
        Ok(vec![transfer(&me, at, missing), allocate_with_seed(at, &me, seed, space as u64, program), assign_with_seed(at, &me, seed, program)])
    }

    /// [`Settling::step`] of a transaction that makes `account`.
    fn begin(&mut self, account: Pubkey, instructions: &[Instruction], units: u32) -> Result<bool, String> {
        let took = self.sent(instructions, &[self.l1.payer()?], units)?;
        if !took && self.l1.account(&account)?.is_some_and(|a| !a.data.is_empty()) {
            return Err(format!("the work of batch {} moved on under this attempt", self.h.seq));
        }
        Ok(took)
    }

    fn closed(&self, p: &LastProof, at: &At, held: &Held) -> Result<Vec<Instruction>, String> {
        let (l1, payer) = (self.l1, self.l1.payer()?);
        let mut out = Vec::new();
        if held.state.is_some() {
            let accounts = vec![AccountMeta::new_readonly(payer.pubkey(), true), rw(at.state.0), rw(payer.pubkey())];
            out.push(Instruction { program_id: p.program(), accounts, data: vec![CLOSE] });
        }
        if held.proof.is_some() {
            out.push(l1.ix(vec![signer(payer), rw(at.proof.0)], vec![PROOF_CLOSE]));
        }
        Ok(out)
    }

    /// Close whatever of the three accounts is there.
    pub(super) fn last_clear(&mut self, p: &LastProof) -> Result<bool, String> {
        let (at, held, payer) = (self.last_at(p)?, self.last_held(p)?, self.l1.payer()?);
        let mut all = self.closed(p, &at, &held)?;
        if held.check.is_some() {
            all.push(self.l1.ix(vec![signer(payer), rw(at.check.0)], vec![vault::CHECK_CLOSE]));
        }
        self.sent(&all, &[payer], CALL_UNITS)
    }

    /// Make the account of the statement and proof.
    pub(super) fn last_make(&mut self, p: &LastProof) -> Result<bool, String> {
        let (at, l1, payer) = (self.last_at(p)?, self.l1, self.l1.payer()?);
        let mut all = self.made(&at.proof, P_STATEMENT + p.bytes.len(), &l1.program())?;
        all.push(l1.ix(vec![signer(payer), rw(at.proof.0)], vec![PROOF_OPEN]));
        self.sent(&all, &[payer], CALL_UNITS)
    }

    /// Write what is not there, have it checked, make a check of it, and tell what the batch took in and paid.
    pub(super) fn last(&mut self, p: &LastProof, flows: [&[Crossing]; 2]) -> Result<bool, String> {
        let (at, l1, payer) = (self.last_at(p)?, self.l1, self.l1.payer()?);
        let mut held = self.last_held(p)?;
        if held.check.is_none() {
            let mut there = held.proof.clone().ok_or("the proof's account is gone")?;
            for (from, c) in p.chunks() {
                let here = P_STATEMENT + from..P_STATEMENT + from + c.len();
                if there[here.clone()] == *c {
                    continue;
                }
                let data = [&[PROOF_WRITE][..], &(from as u32).to_le_bytes(), c].concat();
                if !self.step(at.proof.0, &there, &[l1.ix(vec![signer(payer), rw(at.proof.0)], data)], CALL_UNITS)? {
                    return Ok(false);
                }
                there[here].copy_from_slice(c);
            }
            let call = |part: u8, more: Vec<AccountMeta>| Instruction {
                program_id: p.program(),
                accounts: [vec![ro(at.proof.0), rw(at.state.0)], more].concat(),
                data: vec![part],
            };
            if held.state.as_ref().map_or(Ok(0), |s| u64_at(s, 0))? == FIRST as u64 {
                let mut first = self.made(&at.state, p.state, &p.program())?;
                first.push(call(FIRST, vec![AccountMeta::new_readonly(payer.pubkey(), true)]));
                if !self.begin(at.state.0, &first, HEAVY_UNITS)? {
                    return Ok(false);
                }
            }
            loop {
                let seen = l1.rpc.data_prefix(&at.state.0, S_WORK)?.ok_or("the state of the last proof's check is gone")?;
                let next = u64_at(&seen, 0)?;
                if next == CHECKED {
                    break;
                }
                let part = u8::try_from(next).map_err(|_| "the state of the last proof's check names no call")?;
                if !self.step(at.state.0, &seen, &[call(part, vec![])], HEAVY_UNITS)? {
                    return Ok(false);
                }
            }
            held = self.last_held(p)?;
            let mut taken = self.made(&at.check, 8 * last_proof::CHECK_WORDS, &l1.program())?;
            taken.push(l1.ix(vec![signer(payer), ro(at.state.0), rw(at.check.0)], vec![TAKE]));
            taken.extend(self.closed(p, &at, &held)?);
            if !self.begin(at.check.0, &taken, CALL_UNITS)? {
                return Ok(false);
            }
            held = self.last_held(p)?;
        }
        let check = held.check.ok_or("the check's account is gone")?;
        if u64_at(&check, 8 * machine::c::PHASE)? == machine::SETTLED {
            return Ok(true);
        }
        self.tell(at.check.0, check, flows, &p.key()?)
    }
}
