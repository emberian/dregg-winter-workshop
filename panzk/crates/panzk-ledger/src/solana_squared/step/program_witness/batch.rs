// SPDX-License-Identifier: AGPL-3.0-or-later
//! The programs needed to replay one batch of posted messages. Determine them
//! before replay, without trusting a list supplied by the maker of the batch.

use std::collections::{BTreeMap, BTreeSet};

use dsig_solana_wire::{claim_run::dg, crossing::System, ledger_run::{Counters, bytes}};

use super::check_program;
use crate::solana_slot::partial_zk::{SYSTEM_PROGRAM_ID, parse_solana_message};
use crate::solana_squared::{
    Account,
    evidence::{Address, BRIDGE_PROGRAM, Chain, Proof, ledger_accounts},
    step::{Ledger, ProvingTape, Root, claims::{Claim, EvItem}, closed, settle::Opening},
};

/// One per distinct address, in increasing key order. The two records have
/// the existing encodings of [Account::to_bytes] and [Opening::to_bytes].
#[derive(Clone, Debug)]
pub struct Witness {
    pub key: Root,
    pub account: Vec<u8>,
    pub opening: Vec<u8>,
    pub elf: Vec<u8>,
}

/// Checked input for re-execution and for the evidence book. The actual run
/// must still be compared to its claim, and the step proof to its statement.
#[derive(Debug)]
pub struct Programs {
    chain: Chain,
    pre: Root,
    roots: [Root; 3],
    counters: [u64; 5],
    records: BTreeMap<Root, (Account, Opening)>,
}

impl Programs {
    /// A single paid pair calls one program in the receiver's genesis chain.
    /// Replay both instructions and compare the whole atomic step before
    /// proving it. The custody span separately binds the actual inbox records.
    pub fn pair(genesis: &Chain, tape: &ProvingTape, proofs: &[Proof]) -> Result<(Self, crate::solana_squared::step::sbpf_evidence_book::PostedRun), String> {
        use crate::solana_squared::step::{FUEL, batch_statement, chain, sbpf_evidence_book::PostedRun};
        use dsig_solana_wire::ledger_run::{BACK, CALL};

        let (roots, counters) = initial(genesis, tape)?;
        let ([claim @ Claim::Evidence { slot, .. }], [Proof::Solana(p)]) = (tape.claims.as_slice(), proofs)
            else { return Err("expected exactly one paid pair".into()) };
        if !p.signatures.is_empty() || p.steps.is_some() || !p.runs.is_empty() {
            return Err("expected just the posted message and its input images".into());
        }
        let run = PostedRun::reexecute_pair(genesis, &p.message, &p.before, &p.aside)?;
        let payer = p.before.first().ok_or("missing paying wallet")?;
        let mut calls = tape.deposits.iter().filter(|d| d.kind == CALL);
        let d = calls.next().ok_or("no crossing for the paid pair")?;
        if calls.next().is_some() || d.to != dg(&payer.pubkey) || d.n == 0 || d.n > payer.lamports
            || tape.exits.iter().any(|x| x.kind == BACK) || run.claim(*slot) != *claim
        {
            return Err("the posted pair does not match its claim and payment".into());
        }
        let s = tape.run().map_err(|e| format!("pair tape: {e:?}"))?.statement;
        let digest = claim.digest(&tape.inst).ok_or("invalid pair claim")?;
        if s != batch_statement(&tape.inst, &tape.pre, &tape.post, tape.acts, &chain(&[digest]),
            [&tape.deposits, &tape.exits], [FUEL, s.ret0, s.fuel_out])
        {
            return Err("the step does not make the supplied pair claim".into());
        }
        Ok((Self { chain: genesis.clone(), pre: tape.pre, roots, counters, records: BTreeMap::new() }, run))
    }

    /// The only program of a failed call must be in the receiver's chain.
    /// Its wallet opens at the BACK step, not at the beginning of the tape.
    /// Verify the step outputs before using any of the supplied claim or flow
    /// metadata to locate the crossing.
    pub fn refund(genesis: &Chain, tape: &ProvingTape, proofs: &[Proof]) -> Result<(Self, crate::solana_squared::step::sbpf_evidence_book::PostedRun), String> {
        use crate::solana_squared::step::{FUEL, batch_statement, chain, sbpf_evidence_book::PostedRun};
        use dsig_solana_wire::ledger_run::{BACK, CALL, Crossing, carried};

        let (roots, counters) = initial(genesis, tape)?;
        let ([claim @ Claim::Stuck { to, what, lamports, kind: CALL, .. }], [Proof::Stuck(proof)]) =
            (tape.claims.as_slice(), proofs) else { return Err("expected one posted refund".into()) };
        let (seq, run) = PostedRun::replay_refund(genesis, claim, proof)?;
        let mut calls = tape.deposits.iter().enumerate().filter(|(_, d)| d.kind == CALL);
        let mut backs = tape.exits.iter().filter(|x| x.kind == BACK);
        let (Some((i, d)), Some(x)) = (calls.next(), backs.next()) else { return Err("missing refunded crossing".into()) };
        if calls.next().is_some() || backs.next().is_some() || counters[2].checked_add(i as u64) != Some(seq)
            || *x != Crossing::given_back(x.to, *lamports, seq) || d.to != *to || d.n != *lamports || d.data != carried(&x.to, what)
        {
            return Err("the refund does not match the posted crossing".into());
        }
        let s = tape.run().map_err(|e| format!("refund tape: {e:?}"))?.statement;
        let digest = claim.digest(&tape.inst).ok_or("invalid refund claim")?;
        if s != batch_statement(&tape.inst, &tape.pre, &tape.post, tape.acts, &chain(&[digest]),
            [&tape.deposits, &tape.exits], [FUEL, s.ret0, s.fuel_out])
        {
            return Err("the step does not make the supplied refund".into());
        }
        Ok((Self { chain: genesis.clone(), pre: tape.pre, roots, counters, records: BTreeMap::new() }, run))
    }

    pub fn chain(&self) -> &Chain {
        &self.chain
    }

    pub fn root(&self) -> Root {
        self.pre
    }

    /// Accounts, completed transactions and registry, as in [super::super::Batch::new].
    pub fn roots(&self) -> [Root; 3] {
        self.roots
    }

    /// Vault, fees, inbox, slot and bond pool, in tape order.
    pub fn counters(&self) -> [u64; 5] {
        self.counters
    }

    pub fn get(&self, key: &Root) -> Option<(&Account, &Opening)> {
        self.records.get(key).map(|(account, opening)| (account, opening))
    }
}

// Read the initial state even for a batch that uses only genesis programs.
// Checking just the individual openings would leave the rest of the header unchecked.
fn initial(genesis: &Chain, tape: &ProvingTape) -> Result<([Root; 3], [u64; 5]), String> {
    if !genesis.programs.reserved.native.is_empty() || genesis.programs.deployed.iter().any(|(_, p)| p.is_native()) {
        return Err("expected the genesis programs alone".into());
    }
    let names = closed::Opening { id: genesis.id, chain: genesis.digest() };
    if names.instance() != tape.inst {
        return Err("a proving tape of another instance".into());
    }
    let h = tape.tape.first_chunk::<20>().ok_or("a short step tape")?;
    if h[17..] != [10, 0, 0] {
        return Err("invalid start of the step tape".into());
    }
    let roots = std::array::from_fn(|i| std::array::from_fn(|j| h[4 * i + j]));
    let counters = std::array::from_fn(|i| h[12 + i]);
    let mut state = Counters::default();
    [state.acc, state.done, state.reg] = roots;
    [state.vault, state.fees, state.inbox, state.slot, state.bond] = counters;
    if state.root() != tape.pre {
        return Err("the initial state on the tape does not open its pre-root".into());
    }
    Ok((roots, counters))
}

// A posted run writes every non-program key, in message order. In particular
// the executable accounts passed to an instruction also need openings. System
// Assign instead names its new owner in the instruction data.
fn required(genesis: &Chain, tape: &ProvingTape, proofs: &[Proof]) -> Result<BTreeSet<Root>, String> {
    if proofs.len() != tape.claims.len() {
        return Err("expected one execution per claim".into());
    }
    let named = |k: &Address| genesis.programs.deployed.iter().any(|p| p.0 == *k);
    let mut keys = BTreeSet::new();
    for (claim, proof) in tape.claims.iter().zip(proofs) {
        let (Claim::Evidence { items, .. }, Proof::Solana(p)) = (claim, proof) else {
            return Err("expected a posted Solana execution".into());
        };
        let [EvItem::Posted, writes @ ..] = items.as_slice() else { return Err("expected a posted claim".into()) };
        if writes.len() != p.before.len() || !writes.iter().zip(&p.before).all(|(w, a)| matches!(w, EvItem::Write { key, .. } if *key == dg(&a.pubkey))) {
            return Err("the before-images differ from the claim's accounts".into());
        }
        if !genesis.names(&p.message) {
            return Err("invalid message or another chain".into());
        }
        let m = parse_solana_message(&p.message)?;
        let [ix] = m.instructions.as_slice() else { return Err("expected one posted instruction".into()) };
        let program = m.static_keys.get(ix.program_idx as usize).ok_or("invalid program index")?;
        if *program == SYSTEM_PROGRAM_ID {
            let Some(System::Assign(to)) = System::read(ix.data) else { return Err("expected System Assign".into()) };
            if ix.data.len() != 36 || m.static_keys.len() != 2 || ix.accounts != [0] || named(to) {
                return Err("expected assignment to a deployed program".into());
            }
            keys.insert(dg(to));
        } else if !named(program) {
            keys.insert(dg(program));
        }
        for k in m.static_keys.iter() {
            if ![SYSTEM_PROGRAM_ID, BRIDGE_PROGRAM].contains(k) && !named(k) && !p.before.iter().any(|a| a.pubkey == *k) {
                keys.insert(dg(k));
            }
        }
    }
    Ok(keys)
}

/// On the maker, look up files only at the referenced addresses. Both the
/// accounts and their paths must come from the state before this batch.
pub fn collect<'a>(
    genesis: &Chain, first: &Ledger, tape: &ProvingTape, proofs: &[Proof], mut file: impl FnMut(&Address) -> Option<&'a [u8]>,
) -> Result<Vec<Witness>, String> {
    initial(genesis, tape)?;
    if first.root() != tape.pre {
        return Err("expected the ledger at the beginning of this batch".into());
    }
    required(genesis, tape, proofs)?.into_iter().map(|key| {
        let account = first.get(&key).ok_or("program absent at the beginning of this batch")?;
        let opening = first.open(&key);
        let elf = file(&bytes(&key)).ok_or("missing program file")?;
        check_program(&key, elf, account, &opening, &tape.pre)?;
        Ok(Witness { key, account: account.to_bytes(), opening: opening.to_bytes(), elf: elf.to_vec() })
    }).collect()
}

/// On the prover, use its own manifest and the exact tape to be proved. Each
/// opening is checked against this batch's pre-root, never a prior batch's or
/// the state after a deployment in this batch.
pub fn check(genesis: &Chain, tape: &ProvingTape, proofs: &[Proof], witnesses: &[Witness]) -> Result<Programs, String> {
    let (roots, counters) = initial(genesis, tape)?;
    let keys = required(genesis, tape, proofs)?;
    if !keys.into_iter().eq(witnesses.iter().map(|w| w.key)) {
        return Err("expected exactly one witness per referenced deployment in key order".into());
    }
    let mut records = BTreeMap::new();
    let mut programs = Vec::new();
    for w in witnesses {
        let mut input = w.account.as_slice();
        let account = Account::read(&mut input).filter(|_| input.is_empty()).ok_or("invalid program record")?;
        let opening = Opening::from_bytes(&w.opening).ok_or("invalid program opening")?;
        let checked = check_program(&w.key, &w.elf, &account, &opening, &tape.pre)?;
        programs.push((bytes(&w.key), checked.program));
        records.insert(w.key, (account, opening));
    }
    let chain = genesis.with_deployed(programs.into_iter());
    if chain.digest() != genesis.digest() {
        return Err("deployment changed the chain name".into());
    }
    for proof in proofs {
        let Proof::Solana(p) = proof else { return Err("expected a Solana execution".into()) };
        if !ledger_accounts(&chain, &p.message, &[])?.into_iter().eq(p.before.iter().map(|a| a.pubkey)) {
            return Err("the program and account addresses disagree".into());
        }
    }
    Ok(Programs { chain, pre: tape.pre, roots, counters, records })
}

#[cfg(test)]
mod tests;
