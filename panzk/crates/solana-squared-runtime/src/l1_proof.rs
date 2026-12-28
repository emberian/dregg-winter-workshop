// SPDX-License-Identifier: AGPL-3.0-or-later
//! What L1 will say of a batch's proof, said on this machine.
//!
//! A prover is not trusted, and L1 charges for a proof before it refuses it: tens of transactions of upload, and then the
//! batch waits while the same words are sent again. So the sequencer runs the vault program's own check ([`machine`], [`settle`]) on a proof
//! before it keeps it, against the header the proof is to settle.

use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::claim_run;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{Crossing, wide};
use dsig_solana_wire::semvm::machine::{self, CHECK_MAGIC, PROGRAM, Refused, c, k};
use dsig_solana_wire::semvm::settle::{self, DEPOSIT, EXIT};
use panzk_zkvm::checked;
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::batch::Place;

use crate::config::{L1ExecutionKind, NetworkManifest};
use crate::l1::{execution_name, sealed_key_digest};
use crate::l1_shown::{ReplayCtx, Shown};

/// More than a check of any room takes, and a bound on how long one call goes on.
const BUDGET: u64 = 1 << 32;
const CALLS: usize = 1 << 10;

/// The words of a proof for L1: its key, the rows of the circuits the key runs over, and the proof.
#[derive(Clone, Copy)]
pub struct Words<'a> {
    pub key: &'a [u64],
    pub book: &'a [u64],
    pub proof: &'a [u64],
}

/// What a vault takes proofs by: its name, and the digests of its keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Takes {
    name: [u8; 32],
    keys: Vec<u8>,
    progs: Vec<Vec<u64>>,
    step_key: Option<[Vec<u64>; 2]>,
}

impl Takes {
    pub fn of(m: &NetworkManifest) -> Result<Self, String> {
        let keys = m.execution.keys()?.concat();
        if keys.is_empty() {
            return Err("this vault settles by no proof".into());
        }
        let progs = m
            .solana_chain()?
            .map(|c| panzk_zkvm::solana_squared::step::l1_claims::programs(&c))
            .unwrap_or_default();
        let step_key = if progs.is_empty() {
            None
        } else {
            let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
            Some(crate::core::room_key(m.bin_profile(), crate::l1::room_name(room))?)
        };
        Ok(Takes { name: execution_name(m)?, keys, progs, step_key })
    }

    fn replay_ctx(&self) -> ReplayCtx<'_> {
        ReplayCtx {
            progs: &self.progs,
            vault_exec: self.name,
            step_key: self.step_key.as_ref().map(|[k, b]| (k.as_slice(), b.as_slice())),
        }
    }
}

/// The batch a proof is to settle, or the last of some.
#[derive(Clone, Copy)]
pub struct Claimed<'a> {
    pub header: &'a Header,
    /// Where the vault is before it, or before the first of them, and how many deposits it has taken in.
    pub place: &'a Place,
    pub pre: &'a Digest,
    pub inbox: u64,
    /// What it took in and paid, or all of them.
    pub deposits: &'a [Crossing],
    pub exits: &'a [Crossing],
    /// What L1 is shown beside the proof, if any claims are left.
    pub shown: Option<&'a Shown>,
}

/// Whether the vault that takes proofs by `t` would settle `of` by the proof `w`; why not, if it would not. A check is some hundred milliseconds of work: a proof is checked once, and beside whoever
/// defers its checks ([`checked`]).
pub fn check(t: &Takes, w: Words<'_>, of: &Claimed<'_>) -> Result<(), String> {
    let list = |l: &[Crossing]| l.iter().flat_map(Crossing::to_bytes).collect::<Vec<u8>>();
    let ctx = t.replay_ctx();
    let shown = of.shown.map(|s| s.whole_with(&of.header.instance, &ctx)).transpose()?;
    let p = of.place;
    let at = [&p.epoch.to_le_bytes()[..], &p.seq.to_le_bytes(), &of.inbox.to_le_bytes(), &p.inbox_chain, of.pre].concat();
    let key = checked::key("a proof for L1", &[
        &t.name, &t.keys, machine::bytes(w.key), machine::bytes(w.book), machine::bytes(w.proof), &of.header.to_bytes(), &at, &list(of.deposits), &list(of.exits), &[u8::from(shown.is_some())],
        shown.as_deref().map_or(&[][..], machine::bytes),
    ]);
    checked::once(key, || settles(t, w, of, shown.as_deref()), || {
        let (t, header, place, pre, inbox) = (t.clone(), *of.header, *of.place, *of.pre, of.inbox);
        let [key, book, proof] = [w.key, w.book, w.proof].map(<[u64]>::to_vec);
        let [deposits, exits] = [of.deposits, of.exits].map(<[Crossing]>::to_vec);
        let shown = shown.clone();
        Box::new(move || {
            let of = Claimed { header: &header, place: &place, pre: &pre, inbox, deposits: &deposits, exits: &exits, shown: None };
            settles(&t, Words { key: &key, book: &book, proof: &proof }, &of, shown.as_deref())
        })
    })
}

fn settles(t: &Takes, w: Words<'_>, of: &Claimed<'_>, claims: Option<&[u64]>) -> Result<(), String> {
    let h = HostKeccak256;
    // The key first: the rest is read as the key says, and an honest one says nothing that takes long.
    let named = sealed_key_digest(w.key);
    if !t.keys.as_chunks::<32>().0.contains(&named) {
        return Err("a proof under another key than the vault's".into());
    }
    let state = machine::state_words(w.key).ok_or("the vault's key is none")?;
    if sealed_key_digest(w.book)[..] != *machine::bytes(&w.key[k::BOOK..][..4]) {
        return Err("other circuits than the key's".into());
    }
    let mut check = vec![0u64; state + w.proof.len()];
    (check[c::PHASE], check[c::PROOF], check[c::ABSORBED], check[c::MAGIC]) = (PROGRAM, w.proof.len() as u64, w.key[k::ABSORBED], CHECK_MAGIC);
    check[state..].copy_from_slice(w.proof);
    let refused = |e: Refused| format!("L1 would refuse the proof: {e:?}");
    let mut done = false;
    for _ in 0..CALLS {
        done = machine::crank(&h, w.key, w.book, &mut check, BUDGET, w.proof.len() as u64).map_err(refused)?;
        if done {
            break;
        }
    }
    if !done {
        return Err("a check that does not end".into());
    }

    // It proves something; now whether that is this batch, as `CHECK_FLOWS`, `CHECK_SETTLE` and `SETTLE` read it.
    let b = settle::batch(&mut check).ok_or("a check without a statement")?;
    b.begin(&of.header.instance, of.place.seq, of.inbox, &of.place.inbox_chain);
    for (kind, list) in [(DEPOSIT, of.deposits), (EXIT, of.exits)] {
        let told: Vec<u8> = list.iter().flat_map(Crossing::to_bytes).collect();
        b.flows(&h, kind, &told).map_err(refused)?;
    }
    let key: [u64; 4] = std::array::from_fn(|i| u64::from_le_bytes(named[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    let head = claims.map(|c| claim_run::head(machine::bytes(c)).ok_or("an account of claims shorter than its head")).transpose()?;
    b.is_whole(&h, &t.name, &key, &t.keys, head).map_err(refused)?;
    let x = of.header;
    let alone = x.seq == of.place.seq;
    if wide(&b.pre) != *of.pre
        || wide(&b.post) != x.post_state
        || (b.inbox, settle::digest(&b.inbox_chain)) != (x.inbox, x.inbox_chain)
        || alone && (x.prev_state, b.exits_total, b.exits_root(&h)) != (*of.pre, x.exits_total, x.exits_root)
    {
        return Err("a proof of another batch".into());
    }
    Ok(())
}

#[cfg(test)]
mod shared_book;
