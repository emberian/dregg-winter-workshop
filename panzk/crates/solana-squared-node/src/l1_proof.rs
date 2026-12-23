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
use panzk_zkvm::solana_squared::batch::Place;

use crate::config::{L1ExecutionKind, NetworkManifest};
use crate::l1::{execution_name, sealed_key_digest};
use crate::l1_shown::Shown;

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

/// The batch a proof is to settle.
#[derive(Clone, Copy)]
pub struct Claimed<'a> {
    pub header: &'a Header,
    /// Where the vault is before it, and how many deposits it has taken in.
    pub place: &'a Place,
    pub inbox: u64,
    pub deposits: &'a [Crossing],
    pub exits: &'a [Crossing],
    /// What L1 is shown beside the proof, if the batch leaves claims.
    pub shown: Option<&'a Shown>,
}

/// Whether the vault of `m` would settle the batch by the proof `w`; why not, if it would not.
pub fn check(m: &NetworkManifest, w: Words<'_>, of: &Claimed<'_>) -> Result<(), String> {
    let h = HostKeccak256;
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else { return Err("this vault settles by no proof".into()) };
    let (_, named) = room.split_once(':').ok_or("the manifest's room does not name its sealed key")?;
    let named: [u8; 32] = crate::config::decode_hex_exact("execution.room key digest", named)?;
    // The key first: the rest is read as the key says, and an honest one says nothing that takes long.
    if sealed_key_digest(w.key) != named {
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
    b.begin(&of.header.instance, of.header.seq, of.inbox, &of.place.inbox_chain);
    for (kind, list) in [(DEPOSIT, of.deposits), (EXIT, of.exits)] {
        let told: Vec<u8> = list.iter().flat_map(Crossing::to_bytes).collect();
        b.flows(&h, kind, &told).map_err(refused)?;
    }
    let key: [u64; 4] = std::array::from_fn(|i| u64::from_le_bytes(named[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    let claims = of.shown.map(|s| s.whole(&of.header.instance)).transpose()?;
    let head = claims.as_deref().map(|c| claim_run::head(machine::bytes(c)).ok_or("an account of claims shorter than its head")).transpose()?;
    b.is_whole(&h, &execution_name(m)?, &key, &named, head).map_err(refused)?;
    let x = of.header;
    if wide(&b.pre) != x.prev_state
        || wide(&b.post) != x.post_state
        || (b.inbox, settle::digest(&b.inbox_chain)) != (x.inbox, x.inbox_chain)
        || (b.exits_total, b.exits_root(&h)) != (x.exits_total, x.exits_root)
    {
        return Err("a proof of another batch".into());
    }
    Ok(())
}
