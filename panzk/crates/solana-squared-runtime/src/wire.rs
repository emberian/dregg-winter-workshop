// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical binary & JSON wire codecs for `SolanaSquared` networked nodes:
//! - Peer-to-peer consensus (`Registration`, `PublishedTicketKey`, `BlindBatch`, `Vote`, `Certificate`,
//!   `TicketRelease`, `Settled`, ZODA `Availability` & DA strips),
//! - Authenticated Mempool / Desk submissions (plain transfers, `pqtr-sched` blind orders, `ProofFission`
//!   AMM orders, `ShieldedAmm` Pool5 swap/exit intents, `.zolean` treasury upgrades),
//! - Horizontal Prover Worker queue (`ProverJob` single-batch & `GF(2^192)` `BatchSpan`, `ProverOutput`),
//! - Watchtower gossip (`Preconf`) and `Solana² Cipherclerk` / Web Desk light-client RPC payloads.
// Two kinds of one number: the second would be read as the first.
#![deny(unreachable_patterns)]

use dsig_solana_wire::ledger_run::Crossing;
use std::sync::Arc;
use std::collections::BTreeMap;
use dreggference_wire::pool5::DrgPool5Note;
use dsig_realcrypto::mlkem_diversified::CT_BYTES;
use dsig_slab::slab_circuit::SlabCircuitProof;
use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
use panzk_zkvm::sem_vm::SemVmZkProof;
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_squared::slbc_upgrade::{self, FloorLeg, FloorTerms, Ident};
use panzk_zkvm::solana_squared::atomic::wire::Wire as _;
use panzk_zkvm::solana_squared::atomic::panel::PanelLeg;
use panzk_zkvm::solana_squared::atomic::{BookLeg, LaneLeg};
use panzk_zkvm::solana_squared::agent;
use panzk_zkvm::solana_squared::blind_seq::{self, BlindBatch};
use panzk_zkvm::solana_squared::collection::{CollectionKey, CollectionLeg};
use panzk_zkvm::solana_squared::agile;
use panzk_zkvm::solana_squared::dark_ladder::DarkLadderKey;
use panzk_zkvm::solana_squared::evm_vk_account;
use panzk_zkvm::solana_squared::note_box::NoteBox;
use panzk_zkvm::solana_squared::reverse_order::ReverseLeg;
use panzk_zkvm::solana_squared::scoring_dealer::DealerKey;
use panzk_zkvm::solana_squared::bounty;
use panzk_zkvm::solana_squared::evidence::{Aside, Exit, Proof, SolanaProof, StepProof, VkDesc};
use panzk_zkvm::solana_squared::fission::{Ask, Filled, Order as FissionOrder, Pool, PoolLeg};
use panzk_zkvm::solana_squared::guarded_wallet::{Approval as WalletApproval, Devices as WalletDevices, Formula as WalletFormula, Move as WalletMove, Policy as WalletPolicy, Request as WalletRequest, Slot as WalletSlot, State as WalletState, WalletLeg};
use panzk_zkvm::solana_squared::global_nullifiers::{global_spend_from_bytes, global_spend_to_bytes};
use panzk_zkvm::solana_squared::shielded_amm::{Consolidation, FlowBatch, FlowSelfSettle, HidingKey, HidingLeg, Op as ShieldedOp, Opening as TxOpening, PayWordSettlement, Routed, ShieldedLeg, Spend, View as ShieldedView};
use panzk_zkvm::solana_squared::step::stuck::StuckProof;
use panzk_zkvm::solana_squared::fission_child::ProvedPool;
use panzk_zkvm::solana_squared::step::child::{ChildLeg, Code, Settles};
use panzk_zkvm::solana_squared::step::orders::{Filled as OrderFilled, Order as ProvedOrder};
use panzk_zkvm::solana_squared::step::claims::{ClaimBundle};
use panzk_zkvm::solana_squared::step::fold::Told;
use panzk_zkvm::solana_squared::step::{Root, Signature};
use panzk_zkvm::solana_squared::vault::{VaultProof};
use panzk_zkvm::solana_squared::{Deposit};
use pqtr_core::Slot as EventSlot;
use pqtr_sched::{Kind as EventKind, PublishedTicketKey, Release as SchedRelease, Tag as EventTag, TicketRelease};
use serde::{Deserialize, Serialize};

use crate::l1_shown::Shown;

pub use solana_squared_wire::wire::*;
pub(crate) mod packed;

fn write_kernel_leg(w: &mut BinWriter, l: &bounty::KernelLeg) {
    write_kernel_bounty_terms(w, &l.terms);
    write_kernel_contract(w, &l.before);
    match &l.action {
        bounty::KernelMove::Fund { principal, bounty } => {
            w.u8(0);
            w.u64(*principal);
            w.u64(*bounty);
        }
        bounty::KernelMove::Pay { lamports } => {
            w.u8(1);
            w.u64(*lamports);
        }
        bounty::KernelMove::Improve { slbc, slrn, certificate, finder } => {
            w.u8(2);
            w.bytes(slbc);
            w.bytes(slrn);
            w.bytes(certificate);
            w.fixed(finder);
        }
        bounty::KernelMove::Refund { lamports } => {
            w.u8(3);
            w.u64(*lamports);
        }
    }
    w.root(&l.salt);
    match l.payout {
        bounty::KernelPayout::Above => w.u8(0),
        bounty::KernelPayout::Here(to) => {
            w.u8(1);
            w.root(&to);
        }
    }
    w.opt(l.signature.as_ref(), |w, s| w.fixed(s));
}

fn read_kernel_leg(r: &mut BinReader<'_>) -> Option<bounty::KernelLeg> {
    Some(bounty::KernelLeg {
        terms: read_kernel_bounty_terms(r)?,
        before: read_kernel_contract(r)?,
        action: match r.u8()? {
            0 => bounty::KernelMove::Fund { principal: r.u64()?, bounty: r.u64()? },
            1 => bounty::KernelMove::Pay { lamports: r.u64()? },
            2 => bounty::KernelMove::Improve {
                slbc: r.vec(MOST_KERNEL)?,
                slrn: r.vec(MOST_KERNEL)?,
                certificate: r.vec(MOST_KERNEL)?,
                finder: r.fixed()?,
            },
            3 => bounty::KernelMove::Refund { lamports: r.u64()? },
            _ => return None,
        },
        salt: r.root()?,
        payout: match r.u8()? {
            0 => bounty::KernelPayout::Above,
            1 => bounty::KernelPayout::Here(r.root()?),
            _ => return None,
        },
        signature: r.opt(|r| r.fixed::<64>())?,
    })
}

fn read_ident(r: &mut BinReader<'_>) -> Option<Ident> {
    Ident::from_bytes(r.slice(slbc_upgrade::MOST_IDENT)?)
}

pub fn write_vk_desc(w: &mut BinWriter, d: &VkDesc) -> Result<(), String> {
    match d {
        VkDesc::Signer(pk) => {
            w.u8(0);
            w.fixed(pk);
        }
        VkDesc::Program { prog, circuit, owner } => {
            w.u8(1);
            w.fixed(prog);
            w.fixed(circuit);
            w.fixed(owner);
        }
        VkDesc::Vault { floor, circuit, owner } => {
            w.u8(2);
            w.fixed(floor);
            w.fixed(circuit);
            w.fixed(owner);
        }
        VkDesc::Step(chain) => {
            w.u8(3);
            w.fixed(chain);
        }
        VkDesc::FissionedPool(pk) => {
            w.u8(4);
            write_pool_key(w, pk);
        }
        VkDesc::HidingShielded(key) => {
            w.u8(33);
            w.u64(key.asset);
            w.u64(key.epoch_slots);
        }
        VkDesc::Shielded(sk) => {
            w.u8(5);
            write_shielded_key(w, sk);
        }
        VkDesc::Collection(key) => {
            w.u8(20);
            w.bytes(key.name.as_bytes());
            key.pieces.iter().for_each(|d| w.fixed(d));
            w.fixed(&key.moving);
        }
        VkDesc::Child(code) => {
            w.u8(23);
            w.root(&code.tree);
        }
        VkDesc::Agile(t) => {
            w.u8(22);
            let mut b = Vec::new();
            t.write(&mut b);
            w.bytes(&b);
        }
        VkDesc::NoteBox => w.u8(30),
        VkDesc::ReverseOrder => w.u8(34),
        VkDesc::KernelBounty(t) => {
            w.u8(24);
            write_kernel_bounty_terms(w, t);
        }
        VkDesc::KernelFloor(t) => {
            w.u8(35);
            write_kernel_bounty_terms(w, &t.kernel);
            w.bytes(&t.ident.to_bytes());
        }
        VkDesc::ScoringDealer(k) => {
            w.u8(26);
            w.bytes(&k.to_bytes());
        }
        VkDesc::DarkLadder(k) => {
            w.u8(27);
            w.fixed(&k.to_bytes());
        }
        VkDesc::AutopoieticVenue(k) => {
            w.u8(29);
            w.bytes(&k.to_bytes());
        }
        VkDesc::EvmAccount(t) => {
            w.u8(25);
            w.bytes(&t.to_bytes());
        }
        VkDesc::Bounty(t) => {
            w.u8(7);
            write_bounty_terms(w, t);
        }
        VkDesc::Agent(t, mind, shape) => {
            w.u8(31);
            w.bytes(&t.to_bytes());
            w.bytes(&mind.to_bytes());
            w.opt(shape.as_ref(), |w, s| w.root(s));
        }
        VkDesc::WalletAuthority(k) => { w.u8(60); w.fixed(k); }
        VkDesc::WalletBook(book) => {
            w.u8(28);
            w.fixed(book);
        }
        other => return Err(format!("unsupported VkDesc wire variant: {other:?}")),
    }
    Ok(())
}

pub fn read_vk_desc(r: &mut BinReader<'_>) -> Option<VkDesc> {
    Some(match r.u8()? {
        0 => VkDesc::Signer(r.fixed::<32>()?),
        1 => VkDesc::Program {
            prog: r.fixed::<50>()?,
            circuit: r.fixed::<50>()?,
            owner: r.fixed::<32>()?,
        },
        2 => VkDesc::Vault {
            floor: r.fixed::<50>()?,
            circuit: r.fixed::<50>()?,
            owner: r.fixed::<32>()?,
        },
        3 => VkDesc::Step(r.fixed::<50>()?),
        4 => VkDesc::FissionedPool(read_pool_key(r)?),
        33 => VkDesc::HidingShielded(HidingKey { asset: r.u64()?, epoch_slots: r.u64()? }),
        5 => VkDesc::Shielded(read_shielded_key(r)?),
        23 => VkDesc::Child(Code { tree: r.root()? }),
        20 => VkDesc::Collection(CollectionKey { name: String::from_utf8(r.vec(64)?).ok()?, pieces: [r.fixed()?, r.fixed()?, r.fixed()?], moving: r.fixed()? }),
        31 => VkDesc::Agent(agent::Terms::from_bytes(r.slice(agent::MOST_TERMS)?)?, agent::Mind::from_bytes(r.slice(agent::MOST_MIND)?)?, r.opt(BinReader::root)?),
        30 => VkDesc::NoteBox,
        34 => VkDesc::ReverseOrder,
        24 => VkDesc::KernelBounty(read_kernel_bounty_terms(r)?),
        35 => VkDesc::KernelFloor(Box::new(FloorTerms { kernel: read_kernel_bounty_terms(r)?, ident: read_ident(r)? })),
        25 => VkDesc::EvmAccount(Box::new(evm_vk_account::Terms::from_bytes(r.slice(512)?)?)),
        26 => VkDesc::ScoringDealer(DealerKey::from_bytes(r.slice(256)?)?),
        27 => VkDesc::DarkLadder(DarkLadderKey::from_bytes(&r.fixed::<24>()?)?),
        29 => VkDesc::AutopoieticVenue(Box::new(panzk_zkvm::solana_squared::autopoietic_venue::VenueKey::from_bytes(r.slice(1 << 20)?)?)),
        7 => VkDesc::Bounty(read_bounty_terms(r)?),
        22 => {
            let mut b = r.slice(1 << 14)?;
            VkDesc::Agile(Box::new(agile::Terms::read(&mut b).filter(|_| b.is_empty())?))
        }
        60 => VkDesc::WalletAuthority(r.fixed()?),
        28 => VkDesc::WalletBook(r.fixed::<32>()?),
        _ => return None,
    })
}

pub fn write_tx_opening(w: &mut BinWriter, o: &TxOpening) {
    w.u32(o.exits.len() as u32);
    o.exits.iter().for_each(|x| w.fixed(&x.to_bytes()));
    w.u32(o.keys.len() as u32);
    for k in &o.keys {
        w.root(k);
    }
}

pub fn read_tx_opening(r: &mut BinReader<'_>) -> Option<TxOpening> {
    let ne = r.u32()? as usize;
    if ne > 1024 {
        return None;
    }
    let exits = (0..ne).map(|_| Some(Crossing::from_bytes(&r.fixed()?))).collect::<Option<Vec<_>>>()?;
    let nk = r.u32()? as usize;
    if nk > 1024 {
        return None;
    }
    let keys = (0..nk).map(|_| r.root()).collect::<Option<Vec<_>>>()?;
    Some(TxOpening { exits, keys })
}

/// Calls of one batch that do not run: each is an entry of L1's queue, of which a batch takes so many (`core::sequencer::MOST_DEPOSITS`).
const MOST_STUCK: usize = 64;
/// The most bytes that are mostly zeros here: sixteen accounts as large as they come, with room.
const MOST_SPARSE: usize = 1 << 28;
const BLOCK: usize = 1 << 10;

/// Bytes that are mostly zeros, as the accounts of a message are with the room they may grow by: the blocks that are not.
fn write_sparse(w: &mut BinWriter, b: &[u8]) {
    let some: Vec<_> = b.chunks(BLOCK).enumerate().filter(|(_, c)| c.iter().any(|x| *x != 0)).collect();
    w.u32(b.len() as u32);
    w.u32(some.len() as u32);
    for (i, c) in some {
        w.u32(i as u32);
        w.bytes(c);
    }
}

fn read_sparse(r: &mut BinReader<'_>) -> Option<Vec<u8>> {
    let len = Some(r.u32()? as usize).filter(|n| *n <= MOST_SPARSE)?;
    // As they are written, and no other way: each that is not all zeros once, in their order.
    let (mut some, mut next) = (vec![], 0);
    for _ in 0..r.u32()? {
        let i = r.u32()? as usize;
        let c = r.slice(BLOCK)?;
        let at = i.checked_mul(BLOCK).filter(|at| i >= next && *at < len)?;
        if c.len() != BLOCK.min(len - at) || c.iter().all(|x| *x == 0) {
            return None;
        }
        some.push((at, c));
        next = i + 1;
    }
    let mut b = vec![0; len];
    some.into_iter().for_each(|(at, c)| b[at..at + c.len()].copy_from_slice(c));
    Some(b)
}

/// What shows the claims of a batch. One that shows that a call does not run says in a few bytes how much room its accounts take, so they are counted.
fn read_claim_proofs(r: &mut BinReader<'_>, n: usize) -> Option<Vec<Proof>> {
    let (mut all, mut stuck) = (vec![], 0);
    for _ in 0..n {
        stuck += usize::from(r.0.first() == Some(&STUCK));
        if stuck > MOST_STUCK {
            return None;
        }
        all.push(read_claim_proof(r)?);
    }
    Some(all)
}

#[test]
fn room_for_accounts_is_taken_for_so_many_calls_and_written_one_way() {
    let stuck = |accounts: Vec<u8>| Proof::Stuck(Box::new(StuckProof { data: vec![], message: vec![], accounts, paths: vec![], input: 0 }));
    let one = encode_claim_proof(&stuck(vec![0; 3 * BLOCK])).unwrap();
    let read = |n: usize| read_claim_proofs(&mut BinReader::new(&one.repeat(n)), n).map(|l| l.len());
    assert_eq!((read(MOST_STUCK), read(MOST_STUCK + 1)), (Some(MOST_STUCK), None));
    let mut b = vec![0; 2 * BLOCK + 5];
    (b[1], b[2 * BLOCK]) = (1, 2);
    let said = |len: usize, blocks: &[(u32, &[u8])]| {
        let mut w = BinWriter::new();
        w.u32(len as u32);
        w.u32(blocks.len() as u32);
        blocks.iter().for_each(|(i, c)| { w.u32(*i); w.bytes(c) });
        read_sparse(&mut BinReader::new(&w.finish()))
    };
    let (first, last, none) = (&b[..BLOCK], &b[2 * BLOCK..], &[0; BLOCK][..]);
    assert_eq!(said(b.len(), &[(0, first), (2, last)]), Some(b.clone()));
    for other in [&[(2, last), (0, first)][..], &[(0, first), (0, first), (2, last)], &[(0, first), (1, none), (2, last)], &[(0, first), (3, last)], &[(0, last)]] {
        assert_eq!(said(b.len(), other), None);
    }
}

/// The tag of a message's evidence, and of what is written before one that brings accounts up out of a child.
const MESSAGE: u8 = 7;
/// The tag of the leg of a ledger below.
const CHILD: u8 = 41;
/// The tags of the leg of a pool whose proof a batch's proof takes in, and of the leg of one of its orders.
const PROVED_POOL: u8 = 42;
const ORDERED: u8 = 43;
const ROOT_PAYMENT: u8 = 54;
const ROOT_CLEARING: u8 = 55;
use panzk_zkvm::solana_squared::step::rights_proof::{Changes as RightChanges, CELLS as RIGHT_CELLS};
const ISSUED: u8 = 56;
const ISSUED_CELLS: u8 = 71;
const ISSUE_PART: u8 = 57;
const BROUGHT: u8 = 14;
const PANEL: u8 = 44;
const MOSAIC: u8 = 45;
const PROVEN: u8 = 46;
const DOOR: u8 = 59;
/// A leg of the doors with what its program read: the header, and the four streams of a hiding proof.
const MOST_DOOR: usize = 4 << 20;
const DIRECTORY_WORK: u8 = 61;
/// What a directory's or a studio's leg is proved from: its arena, and the streams of the drawing or the arena of the edit.
const MOST_DIRECTORY_WORK: usize = 32 << 20;
const STEP_L1: u8 = 47;
const PROVED_AGENT: u8 = 58;
use panzk_zkvm::solana_squared::step::closing::ProgramCall;
/// The tag of what shows that a call does not run.
const STUCK: u8 = 8;

pub fn write_claim_proof(w: &mut BinWriter, p: &Proof) -> Result<(), String> {
    match p {
        Proof::Signed { desc, signature } => {
            w.u8(0);
            write_vk_desc(w, desc)?;
            w.fixed(signature);
        }
        Proof::Vault(vp) => {
            w.u8(1);
            w.fixed(&vp.floor);
            w.fixed(&vp.circuit);
            w.fixed(&vp.owner);
            w.u64(vp.before);
            w.u64(vp.after);
            w.bytes(&vp.proof.to_bytes());
            w.fixed(&vp.signature);
        }
        Proof::Floor { desc, admission } => {
            w.u8(2);
            write_vk_desc(w, desc)?;
            w.opt(admission.as_ref(), |w, (stmt, cert)| {
                w.u64_slice(stmt);
                w.bytes(cert);
            });
        }
        Proof::FissionedPool(pl) => {
            w.u8(3);
            write_pool_key(w, &pl.key);
            [pl.pool.lamports, pl.pool.tokens, pl.pool.fees, pl.pool.withheld].iter().for_each(|n| w.u64(*n));
            w.u64(pl.orders);
            w.root(&pl.fills);
            w.u64(pl.ret0);
            w.u64(pl.fuel_out);
            w.bytes(&pl.proof.to_bytes());
        }
        Proof::Filled(fl) => {
            w.u8(4);
            w.fixed(&fl.signer);
            w.fixed(&fl.order.pool);
            w.u64(fl.order.asset);
            w.bool(fl.order.ask.sell);
            w.u64(fl.order.ask.amount);
            w.u64(fl.order.ask.least);
            w.u64(fl.order.fee);
            w.u64(fl.order.until);
            w.fixed(&fl.signature);
            w.u64(fl.paid);
        }
        Proof::HidingShielded(leg) => {
            w.u8(33);
            w.bytes(&leg.to_bytes());
        }
        Proof::Shielded(sl) => {
            w.u8(5);
            write_shielded_key(w, &sl.key);
            // Of the notes before it no more than the next one's path: a batch is as long as what it does, however many notes there are.
            w.bytes(&sl.before.to_bytes());
            w.u32(sl.routed.len() as u32);
            for x in &sl.routed {
                w.bytes(&global_spend_to_bytes(x));
            }
            match &sl.op {
                ShieldedOp::Shield { notes, nonce, opening } => {
                    w.u8(0);
                    w.u32(notes.len() as u32);
                    for n in notes {
                        w.fixed(&n.asset_id);
                        w.u64(n.amount);
                        w.fixed(&n.owner_root);
                        w.fixed(&n.app_tag);
                        w.fixed(&n.salt);
                    }
                    w.u64(*nonce);
                    write_tx_opening(w, opening);
                }
                // Standalone clearing proofs have no network encoding. Nodes exchange sealed flow orders.
                ShieldedOp::Swap(_) | ShieldedOp::MaspSwap(_) => return Err("standalone swaps cannot be sent to a node".into()),
                ShieldedOp::Flow(f) => {
                    w.u8(6);
                    w.bytes(&f.to_bytes());
                }
                ShieldedOp::FlowSelfSettle(s) => {
                    w.u8(7);
                    w.bytes(&s.to_bytes());
                }
                ShieldedOp::Exit { spend, to, lamports, fee, salt } => {
                    w.u8(3);
                    w.bytes(&spend.to_bytes());
                    w.root(to);
                    w.u64(*lamports);
                    w.u64(*fee);
                    w.root(salt);
                }
                ShieldedOp::Pay { spend, out, salt, opening } => {
                    w.u8(5);
                    w.bytes(&spend.to_bytes());
                    w.u64(*out);
                    w.root(salt);
                    write_tx_opening(w, opening);
                }
                ShieldedOp::Renew { spend, salt } => {
                    w.u8(4);
                    w.bytes(&spend.to_bytes());
                    w.root(salt);
                }
                ShieldedOp::Consolidate { consolidation, salt } => {
                    w.u8(8);
                    w.bytes(&consolidation.to_bytes());
                    w.root(salt);
                }
                ShieldedOp::PayWordSettle { settlement, salt } => {
                    w.u8(9);
                    w.bytes(&settlement.to_bytes());
                    w.root(salt);
                }
            }
        }
        // A message with its accounts as they were: whoever reads this runs it. First what comes up out of a child by it, if anything does.
        Proof::Solana(p) if p.steps.is_none() && p.runs.is_empty() => {
            if !p.aside.brought.is_empty() {
                w.u8(BROUGHT);
                w.u32(p.aside.brought.len() as u32);
                for (k, (owner, data)) in &p.aside.brought {
                    w.fixed(k);
                    w.fixed(owner);
                    w.bytes(data);
                }
            }
            w.u8(MESSAGE);
            w.bytes(&p.message);
            w.bytes(p.signatures.as_flattened());
            w.u32(p.before.len() as u32);
            for a in &p.before {
                w.fixed(&a.pubkey);
                w.u64(a.lamports);
                w.fixed(&a.owner);
                w.bool(a.executable);
                w.bytes(&a.data);
                w.opt(p.aside.marks.get(&a.pubkey), |w, m| w.u64(*m));
            }
        }
        Proof::Collection(l) => {
            w.u8(20);
            w.bytes(&l.to_bytes());
        }
        Proof::Lane(l) => {
            w.u8(11);
            w.bytes(&l.to_bytes());
        }
        Proof::Panel(l) => {
            w.u8(PANEL);
            w.bytes(&l.to_bytes());
        }
        Proof::Book(l) => {
            w.u8(12);
            w.bytes(&l.to_bytes());
        }
        Proof::Stuck(p) => {
            w.u8(STUCK);
            [&p.data, &p.message].into_iter().for_each(|b| w.bytes(b));
            write_sparse(w, &p.accounts);
            w.u32(p.paths.len() as u32);
            p.paths.iter().for_each(|b| w.bytes(b));
            w.u32(p.input as u32);
        }
        Proof::Agile(l) => {
            w.u8(22);
            w.bytes(&l.to_bytes());
        }
        Proof::AgileFirst(l) => {
            w.u8(23);
            w.bytes(&l.to_bytes());
        }
        Proof::Child(l) => {
            w.u8(CHILD);
            write_child_leg(w, l);
        }
        Proof::ProvedPool(l) => {
            w.u8(PROVED_POOL);
            write_pool_key(w, &l.key);
            w.root(&l.shape);
            w.u64(l.orders);
            w.root(&l.fills);
            w.u64(l.ret0);
            w.u64(l.fuel_out);
            w.bytes(&l.proof);
        }
        Proof::RootPayment(signature) => {
            w.u8(ROOT_PAYMENT);
            w.bytes(&signature.to_bytes());
        }
        Proof::RootClearing(report) => {
            w.u8(ROOT_CLEARING);
            w.u64_slice(report.to_words());
        }
        Proof::Ordered(f) => {
            w.u8(ORDERED);
            write_ordered(w, f);
        }
        Proof::Step(p) => {
            w.u8(if p.l1_proof.is_some() { STEP_L1 } else { 13 });
            w.fixed(&p.chain);
            w.bytes(&p.message);
            w.u32(p.called.len() as u32);
            p.called.iter().for_each(|k| w.root(k));
            write_batch_zk(w, &p.batch);
            if p.claims.pq.is_some() {
                return Err("a child's batch with stripped legs".into());
            }
            w.u32(p.claims.proofs.len() as u32);
            for c in &p.claims.proofs {
                // The child's claims are of its messages alone, so there is nothing of a child in them.
                if !matches!(c, Proof::Solana(_)) {
                    return Err("a child's claim that is no message's".into());
                }
                write_claim_proof(w, c)?;
            }
            if let Some(words) = &p.l1_proof {
                w.u64_slice(words);
            }
        }
        Proof::NoteBox(b) => {
            w.u8(30);
            w.fixed(&b.to_bytes());
        }
        Proof::ReverseOrder(l) => {
            w.u8(34);
            w.bytes(&l.to_bytes());
        }
        Proof::Issued(i) => {
            match &i.changes {
                RightChanges::Single { kind, units } => {
                    w.u8(ISSUED);
                    w.u64(i.number);
                    w.u64(*kind);
                    w.u64(*units as u64);
                }
                RightChanges::Cells(book) => {
                    if !(2..=RIGHT_CELLS).contains(&book.0.len()) { return Err("wrong cell count".into()); }
                    w.u8(ISSUED_CELLS);
                    w.u64(i.number);
                    w.u8(book.0.len() as u8);
                    for (cell, delta) in &book.0 {
                        w.root(&cell.home);
                        w.u64(cell.kind);
                        w.root(&cell.owner);
                        w.u64(*delta as u64);
                    }
                }
            }
            w.u64(i.signed.until);
            w.bytes(&i.signed.by.to_bytes());
            w.bytes(&i.program.node_bytes());
        }
        Proof::IssuePart => w.u8(ISSUE_PART),
        Proof::Proven(t) => {
            w.u8(PROVEN);
            w.bytes(&t.node_bytes());
        }
        Proof::Door(l) => {
            w.u8(DOOR);
            w.bytes(&l.to_bytes());
        }
        Proof::Directory(l) => {
            w.u8(DIRECTORY_WORK);
            w.bytes(&l.to_bytes());
        }
        Proof::Mosaic(t) => {
            w.u8(MOSAIC);
            w.bytes(&t.node_bytes()?);
        }
        Proof::KernelBounty(l) => {
            w.u8(24);
            write_kernel_leg(w, l);
        }
        Proof::KernelFloor(l) => {
            w.u8(35);
            w.bytes(&l.ident.to_bytes());
            write_kernel_leg(w, &l.leg);
        }
        Proof::EvmAccount(l) => {
            w.u8(25);
            w.bytes(&l.to_bytes());
        }
        Proof::Bounty(l) => {
            w.u8(9);
            write_bounty_terms(w, &l.terms);
            write_contract(w, &l.before);
            match &l.action {
                bounty::Move::Fund { principal, bounty } => {
                    w.u8(0);
                    w.u64(*principal);
                    w.u64(*bounty);
                }
                bounty::Move::Pay { lamports, wires, signature } => {
                    w.u8(1);
                    w.u64(*lamports);
                    w.bytes(wires);
                    w.fixed(signature);
                }
                bounty::Move::Improve { next, cert } => {
                    w.u8(2);
                    w.bytes(&next.code());
                    w.bytes(cert);
                }
            }
        }
        Proof::Agent(l) => {
            w.u8(10);
            w.bytes(&l.to_bytes());
        }
        Proof::ProvedAgent(l) => {
            w.u8(PROVED_AGENT);
            w.bytes(&l.to_bytes());
        }
        Proof::WalletAuthority(turn) => { w.u8(60); w.bytes(turn); }
        Proof::WalletBook(l) => {
            w.u8(28);
            write_wallet_leg(w, l);
        }
        // The accounts of the other venues.
        other => {
            w.u8(40);
            if !crate::markets::write_proof(w, other) {
                return Err(format!("unsupported Proof wire variant: {other:?}"));
            }
        }
    }
    Ok(())
}

/// Bytes of a leg of a step across instances, at most: it has lines of other instances' statements.
const MOST_ACROSS: usize = 32 << 20;

fn write_wallet_devices(w: &mut BinWriter, d: &WalletDevices) {
    w.u8(d.need);
    w.u8(d.freeze);
    w.u32(d.keys.len() as u32);
    for k in &d.keys {
        w.fixed(k);
    }
}

fn read_wallet_devices(r: &mut BinReader<'_>) -> Option<WalletDevices> {
    let (need, freeze, n) = (r.u8()?, r.u8()?, r.u32()? as usize);
    if n > 64 {
        return None;
    }
    let keys = (0..n).map(|_| r.fixed::<50>()).collect::<Option<_>>()?;
    Some(WalletDevices { keys, need, freeze })
}

fn write_wallet_formula(w: &mut BinWriter, f: &WalletFormula) {
    match f {
        WalletFormula::Guardian(i) => {
            w.u8(0);
            w.u32(*i);
        }
        WalletFormula::After(t) => {
            w.u8(1);
            w.u64(*t);
        }
        WalletFormula::Threshold(k, l) => {
            w.u8(2);
            w.u32(*k);
            w.u32(l.len() as u32);
            l.iter().for_each(|sub| write_wallet_formula(w, sub));
        }
    }
}

fn read_wallet_formula(r: &mut BinReader<'_>, depth: usize) -> Option<WalletFormula> {
    if depth > 32 {
        return None;
    }
    Some(match r.u8()? {
        0 => WalletFormula::Guardian(r.u32()?),
        1 => WalletFormula::After(r.u64()?),
        2 => {
            let (k, n) = (r.u32()?, r.u32()? as usize);
            if n > 64 {
                return None;
            }
            let subs = (0..n).map(|_| read_wallet_formula(r, depth + 1)).collect::<Option<_>>()?;
            WalletFormula::Threshold(k, subs)
        }
        _ => return None,
    })
}

fn write_wallet_leg(w: &mut BinWriter, l: &WalletLeg) {
    w.u32(l.policy.guardians.len() as u32);
    l.policy.guardians.iter().for_each(|g| write_commitment(w, g));
    w.u32(l.policy.posters.len() as u32);
    l.policy.posters.iter().for_each(|p| w.fixed(p));
    write_wallet_formula(w, &l.policy.recovery);
    w.u64(l.policy.delay);

    write_wallet_devices(w, &l.before.devices);
    w.u64(l.before.keyset_epoch);
    w.u64(l.before.freeze_epoch);
    w.bool(l.before.frozen);
    w.u32(l.before.slots.len() as u32);
    for s in &l.before.slots {
        w.u64(s.count);
        w.opt(s.request.as_ref(), |w, req| {
            w.u64(req.lane);
            write_wallet_devices(w, &req.devices);
            w.u64(req.posted_at);
        });
    }

    match &l.action {
        WalletMove::Spend => w.u8(0),
        WalletMove::Freeze => w.u8(1),
        WalletMove::Unfreeze => w.u8(2),
        WalletMove::Rotate(d) => {
            w.u8(3);
            write_wallet_devices(w, d);
        }
        WalletMove::Cancel => w.u8(4),
        WalletMove::Post(i, d) => {
            w.u8(5);
            w.u32(*i);
            write_wallet_devices(w, d);
        }
        WalletMove::Finish(i, rels) => {
            w.u8(6);
            w.u32(*i);
            w.u32(rels.len() as u32);
            for (g, rel) in rels {
                w.u32(*g);
                w.u32(rel.member);
                w.u8(rel.tag.kind as u8);
                w.u64(rel.tag.slot.chain_id);
                w.u64(rel.tag.slot.epoch);
                w.u64(rel.tag.slot.round);
                w.u32(rel.tag.slot.outcome);
                w.fixed(&rel.seed);
                w.fixed(&rel.key_hash);
                write_merkle_path(w, &rel.path);
            }
        }
    }

    match &l.approval {
        WalletApproval::Signed(sigs) => {
            w.u8(0);
            w.u32(sigs.len() as u32);
            for (i, s) in sigs {
                w.u8(*i);
                w.bytes(s);
            }
        }
        WalletApproval::Stripped(items) => {
            w.u8(1);
            w.u32(items.len() as u32);
            for (i, h) in items {
                w.u8(*i);
                w.fixed(h);
            }
        }
    }
}

fn read_wallet_leg(r: &mut BinReader<'_>) -> Option<WalletLeg> {
    let ng = r.u32()? as usize;
    if ng > 64 {
        return None;
    }
    let guardians = (0..ng).map(|_| read_commitment(r)).collect::<Option<_>>()?;
    let np = r.u32()? as usize;
    if np > 64 {
        return None;
    }
    let posters = (0..np).map(|_| r.fixed::<50>()).collect::<Option<_>>()?;
    let recovery = read_wallet_formula(r, 0)?;
    let delay = r.u64()?;
    let policy = WalletPolicy { guardians, posters, recovery, delay };

    let devices = read_wallet_devices(r)?;
    let (keyset_epoch, freeze_epoch, frozen) = (r.u64()?, r.u64()?, r.bool()?);
    let ns = r.u32()? as usize;
    if ns > 64 {
        return None;
    }
    let slots = (0..ns)
        .map(|_| {
            let count = r.u64()?;
            let request = r.opt(|r| {
                Some(WalletRequest {
                    lane: r.u64()?,
                    devices: read_wallet_devices(r)?,
                    posted_at: r.u64()?,
                })
            })?;
            Some(WalletSlot { count, request })
        })
        .collect::<Option<_>>()?;
    let before = WalletState { devices, keyset_epoch, freeze_epoch, frozen, slots };

    let action = match r.u8()? {
        0 => WalletMove::Spend,
        1 => WalletMove::Freeze,
        2 => WalletMove::Unfreeze,
        3 => WalletMove::Rotate(read_wallet_devices(r)?),
        4 => WalletMove::Cancel,
        5 => WalletMove::Post(r.u32()?, read_wallet_devices(r)?),
        6 => {
            let (slot_idx, nr) = (r.u32()?, r.u32()? as usize);
            if nr > 64 {
                return None;
            }
            let rels = (0..nr)
                .map(|_| {
                    let g = r.u32()?;
                    let member = r.u32()?;
                    let kind = EventKind::from_u8(r.u8()?)?;
                    let slot = EventSlot { chain_id: r.u64()?, epoch: r.u64()?, round: r.u64()?, outcome: r.u32()? };
                    let seed = r.fixed::<64>()?;
                    let key_hash = r.fixed::<32>()?;
                    let path = read_merkle_path(r)?;
                    Some((g, SchedRelease { member, tag: EventTag::new(kind, slot), seed, key_hash, path }))
                })
                .collect::<Option<_>>()?;
            WalletMove::Finish(slot_idx, rels)
        }
        _ => return None,
    };

    let approval = match r.u8()? {
        0 => {
            let n = r.u32()? as usize;
            if n > 64 {
                return None;
            }
            let sigs = (0..n).map(|_| Some((r.u8()?, r.vec(8_192)?))).collect::<Option<_>>()?;
            WalletApproval::Signed(sigs)
        }
        1 => {
            let n = r.u32()? as usize;
            if n > 64 {
                return None;
            }
            let items = (0..n).map(|_| Some((r.u8()?, r.fixed::<48>()?))).collect::<Option<_>>()?;
            WalletApproval::Stripped(items)
        }
        _ => return None,
    };

    Some(WalletLeg { policy, before, action, approval })
}

/// A leg of [`MempoolAction::AcrossInstances`]: what becomes of an account, and what shows that it may.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AcrossLeg {
    pub account: Root,
    pub commitment: Root,
    pub lamports: i64,
    pub asset: u64,
    pub amount: i64,
    pub shown: AcrossProof,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AcrossProof {
    /// Hex of ProvenLeg::node_bytes(). Requires a network that settles roots.
    Proven(String),
    /// A move of a contract with a bounty (`step::contract`): its opening (`Opening::to_bytes`), which everybody reads, and the proof of it as in [`Self::Proven`].
    Contract { opening_hex: String, proof_hex: String },
    /// Hex of a public venue order (`Transition::node_bytes`). The batch proof checks its circuit.
    Mosaic(String),
    /// A one-time payment, optionally valid through a named slot.
    OneTime(String),
    /// An account of an Ed25519 key, and its signature of the leg.
    Signed { signer_pubkey_hex: String, signature_hex: String },
    /// `atomic::LaneLeg::to_bytes`.
    Lane(String),
    /// `atomic::panel::PanelLeg::to_bytes`.
    Panel(String),
    /// `atomic::BookLeg::to_bytes`.
    Book(String),
    /// A `DRGPOOL5` shielded note payment (`shielded_amm::Op::Pay`) participating atomically in this transaction.
    ShieldedPay(crate::markets::NotePays),
    /// The leg of the network's doors: somebody with a credential approves this transaction until the slot `until` (`credentials::Admission`, without a tag).
    /// A program that finds the doors' account among the accounts of its transaction has let nobody in who has no credential.
    Pass { until: u64, admission_hex: String },
}

impl AcrossLeg {
    pub fn proof(&self) -> Result<Proof, String> {
        let bytes = |s: &str| crate::book::unhex("a leg", s);
        Ok(match &self.shown {
            AcrossProof::Signed { signer_pubkey_hex, signature_hex } => Proof::Signed {
                desc: VkDesc::Signer(crate::config::decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?),
                signature: crate::config::decode_hex_exact("signature_hex", signature_hex)?,
            },
            AcrossProof::Proven(b) | AcrossProof::Contract { proof_hex: b, .. } => Proof::Proven(Box::new(ProgramCall::from_node_bytes(&bytes(b)?)?)),
            AcrossProof::Mosaic(b) => Proof::Mosaic(Box::new(panzk_zkvm::solana_squared::step::closed::mosaic::Transition::from_node_bytes(&bytes(b)?)?)),
            AcrossProof::OneTime(_) => return Err("the step book checks this signature directly".into()),
            AcrossProof::Lane(b) => Proof::Lane(Box::new(LaneLeg::from_bytes(&bytes(b)?).ok_or("not a leg of a step's account")?)),
            AcrossProof::Panel(b) => Proof::Panel(Box::new(PanelLeg::from_bytes(&bytes(b)?).ok_or("not a leg of a panel's account")?)),
            AcrossProof::Book(b) => Proof::Book(Box::new(BookLeg::from_bytes(&bytes(b)?).ok_or("not an entry of a book")?)),
            AcrossProof::ShieldedPay(_) => return Err("shielded payments are checked against the note tree".into()),
            AcrossProof::Pass { .. } => return Err("a pass is checked against the issuer's list".into()),
        })
    }
}

/// The leg of a ledger below ([`crate::below`]). What shows its claims are signatures, and legs of the ledgers inside it.
fn write_child_leg(w: &mut BinWriter, l: &ChildLeg) {
    w.root(&l.code.tree);
    let s = &l.settles;
    w.root(&s.key);
    w.u64(s.number);
    w.u32(s.touched.len() as u32);
    s.touched.iter().for_each(|k| w.root(k));
    for x in [&s.deposits, &s.exits] {
        w.u32(x.len() as u32);
        x.iter().for_each(|x| w.fixed(&x.to_bytes()));
    }
    w.u64(l.acts);
    w.bytes(&l.span);
}

/// The most bytes of the proof of what a ledger inside did.
pub(crate) const MOST_SPAN: usize = 1 << 20;

fn read_child_leg(r: &mut BinReader<'_>) -> Option<ChildLeg> {
    fn all<'a, T>(r: &mut BinReader<'a>, most: u32, mut one: impl FnMut(&mut BinReader<'a>) -> Option<T>) -> Option<Vec<T>> {
        (0..r.u32().filter(|n| *n <= most)?).map(|_| one(r)).collect()
    }
    let crossing = |r: &mut BinReader<'_>| Some(Crossing::from_bytes(&r.fixed()?));
    Some(ChildLeg {
        code: Code { tree: r.root()? },
        settles: Settles { key: r.root()?, number: r.u64()?, touched: all(r, 16, BinReader::root)?, deposits: all(r, 64, crossing)?, exits: all(r, 64, crossing)? },
        acts: r.u64()?,
        span: Arc::new(r.vec(MOST_SPAN)?),
    })
}

/// An order that a one-time key signed, and what it was paid.
fn write_ordered(w: &mut BinWriter, f: &OrderFilled) {
    [&f.key, &f.commitment, &f.vk, &f.order.market].into_iter().for_each(|k| w.root(k));
    // Preserve the unbounded byte encoding. Bit one introduces two price words.
    w.u8(u8::from(f.order.sell) | (u8::from(f.limit.is_some()) << 1));
    if let Some(price) = f.limit {
        w.u64(price as u64);
        w.u64((price >> 64) as u64);
    }
    [f.order.asset, f.order.amount, f.order.least, f.order.fee, f.order.last, f.paid, f.slot].into_iter().for_each(|n| w.u64(n));
    w.bytes(&f.signature.to_bytes());
}

fn read_ordered(r: &mut BinReader<'_>) -> Option<OrderFilled> {
    let (key, commitment, vk, market, how) = (r.root()?, r.root()?, r.root()?, r.root()?, r.u8()?);
    let sell = how & 1 != 0;
    let limit = match how {
        0 | 1 => None,
        2 | 3 => Some(u128::from(r.u64()?) | (u128::from(r.u64()?) << 64)),
        _ => return None,
    };
    let order = ProvedOrder { market, sell, asset: r.u64()?, amount: r.u64()?, least: r.u64()?, fee: r.u64()?, last: r.u64()? };
    Some(OrderFilled { key, commitment, vk, order, limit, paid: r.u64()?, slot: r.u64()?, signature: Signature::from_bytes(r.slice(1 << 16)?)? })
}

#[test]
fn hiding_account_wire_keeps_the_clear_tag() {
    use panzk_zkvm::solana_squared::shielded_amm::ShieldedKey;
    use panzk_zkvm::solana_squared::routed_nullifiers::hiding::routed_note;
    let clear = ShieldedKey { asset: 7, pool: [3; 50], slack: [0; 2], floor: 1, epoch_slots: 10, out: None };
    let hidden = clear.hiding().unwrap();
    for (tag, desc) in [(5, VkDesc::Shielded(clear)), (33, VkDesc::HidingShielded(hidden))] {
        let mut w = BinWriter::new();
        write_vk_desc(&mut w, &desc).unwrap();
        let encoded = w.finish();
        assert_eq!(encoded[0], tag);
        let mut r = BinReader::new(&encoded);
        assert_eq!(read_vk_desc(&mut r), Some(desc));
        assert!(r.is_empty());
    }
    let leg = HidingLeg::Shield { note: routed_note([0; 32], 42, [7; 32], 0, [9; 24]), payer: [11; 4], nonce: 1 };
    let proof = Proof::HidingShielded(Box::new(leg));
    let mut encoded = encode_claim_proof(&proof).unwrap();
    assert_eq!(encoded[0], 33);
    assert_eq!(encode_claim_proof(&decode_claim_proof(&encoded).unwrap()).unwrap(), encoded);
    encoded.push(0);
    assert!(decode_claim_proof(&encoded).is_none());
}

#[test]
fn shielded_wire_rejects_retired_tags_and_keeps_shield() {
    use panzk_zkvm::solana_squared::shielded_amm::{Proven, ShieldedKey};
    let key = ShieldedKey { asset: 7, pool: [3; 50], slack: [0; 2], floor: 1, epoch_slots: 10, out: None };
    let mut w = BinWriter::new();
    w.u8(5);
    write_shielded_key(&mut w, &key);
    w.bytes(&ShieldedView::new().to_bytes());
    w.u32(0);
    let prefix = w.finish();
    let mut shield = BinWriter::new();
    shield.u8(0);
    shield.u32(0);
    shield.u64(7);
    write_tx_opening(&mut shield, &TxOpening { exits: vec![], keys: vec![] });
    let frame = [prefix.clone(), shield.finish()].concat();
    assert_eq!(encode_claim_proof(&decode_claim_proof(&frame).unwrap()).unwrap(), frame);
    assert!(decode_claim_proof(&[&prefix[..], &[2, 0, 0, 0, 0]].concat()).is_none());

    // A complete old frame with no intents, so a short read cannot explain rejection.
    let mut w = BinWriter::new();
    w.u8(1);
    w.bool(false);
    for _ in 0..8 {
        w.u64(1);
    }
    w.u32(0);
    w.fixed(&[0; 32]);
    w.u32(0);
    w.bytes(&Proven::OnL1(b"SLAB".to_vec()).to_bytes());
    assert!(decode_claim_proof(&[prefix, w.finish()].concat()).is_none());
}

/// A standalone reverse leg also requires a followed block and the companion
/// refund check. Its envelope is deliberately outside generic claim admission.
const REVERSE_ORDER_LEG: u8 = 69;

pub fn encode_reverse_order_leg(leg: &panzk_zkvm::solana_squared::step::closing::ProvenLeg) -> Result<Vec<u8>, String> {
    use panzk_zkvm::solana_squared::step::closing::reverse_order::NAME;
    let shape = crate::core::installed(NAME)?.digest();
    if leg.key.shapes != [shape] || leg.shape.digest() != shape || leg.key.asset != 0 {
        return Err("unregistered reverse order leg".into());
    }
    let mut w = BinWriter::new();
    w.u8(REVERSE_ORDER_LEG);
    w.bytes(&leg.node_bytes().map_err(|e| format!("reverse order proof: {e:?}"))?);
    Ok(w.finish())
}

/// Check a standalone statement against the receiver's own view of the chain.
/// Supply the companion notes program proof exactly for a refund.
pub fn verify_reverse_order_leg(
    wire: &[u8],
    order: &ReverseLeg,
    seen: &panzk_zkvm::solana_squared::market_evidence::Seen,
    inst: &Root,
    claims: &[panzk_zkvm::solana_squared::step::claims::Claim],
    fund_salt: Option<Root>,
    notes: Option<&ProgramCall>,
) -> Result<(), String> {
    use panzk_zkvm::solana_squared::step::closing::{Place, reverse_order::{NAME, ReverseOrderLeg}};
    let mut r = BinReader::new(wire);
    let bytes = r.u8().filter(|&tag| tag == REVERSE_ORDER_LEG)
        .and_then(|_| r.slice(ProgramCall::MAX_BYTES)).filter(|_| r.is_empty())
        .ok_or("invalid reverse order envelope")?;
    let place = claims.first().and_then(|c| Place::of(inst, c)).ok_or("missing reverse order claim")?;
    let shape = crate::core::installed(NAME)?.digest();
    ReverseOrderLeg::new(shape, order, place, seen, fund_salt)?
        .check_call(&ProgramCall::from_node_bytes(bytes)?, claims, notes)
}

/// What shows a claim, by itself: as a prover's job has it.
pub fn encode_claim_proof(p: &Proof) -> Result<Vec<u8>, String> {
    let mut w = BinWriter::new();
    write_claim_proof(&mut w, p)?;
    Ok(w.finish())
}

pub fn decode_claim_proof(b: &[u8]) -> Option<Proof> {
    let mut r = BinReader::new(b);
    read_claim_proof(&mut r).filter(|_| r.is_empty())
}

pub fn read_claim_proof(r: &mut BinReader<'_>) -> Option<Proof> {
    Some(match r.u8()? {
        CHILD => Proof::Child(Box::new(read_child_leg(r)?)),
        PROVED_POOL => Proof::ProvedPool(Box::new(ProvedPool {
            key: read_pool_key(r)?,
            shape: r.root()?,
            orders: r.u64()?,
            fills: r.root()?,
            ret0: r.u64()?,
            fuel_out: r.u64()?,
            proof: Arc::new(r.vec(MOST_SPAN)?),
        })),
        ROOT_PAYMENT => Proof::RootPayment(Box::new(Signature::from_bytes(r.slice(1 << 16)?)?)),
        ROOT_CLEARING => Proof::RootClearing(Box::new(
            panzk_zkvm::solana_squared::blind_combinatorial::funded::ClearingReport::from_words(&r.u64_vec(1 << 15)?).ok()?,
        )),
        ORDERED => Proof::Ordered(Box::new(read_ordered(r)?)),
        tag @ (13 | STEP_L1) => {
            let (chain, message) = (r.fixed()?, r.vec(65_536)?);
            let called = (0..r.u32().filter(|n| *n <= 64)?).map(|_| r.root()).collect::<Option<_>>()?;
            let batch = read_batch_zk(r)?;
            // A message's evidence alone, so that nothing nests.
            let one = |r: &mut BinReader<'_>| if r.0.first() == Some(&MESSAGE) { read_claim_proof(r) } else { None };
            let proofs = (0..r.u32().filter(|n| *n <= 4_096)?).map(|_| one(r)).collect::<Option<_>>()?;
            let l1_proof = if tag == STEP_L1 { Some(r.u64_vec(1 << 20)?) } else { None };
            Proof::Step(Box::new(StepProof { chain, message, called, batch, claims: ClaimBundle { proofs, pq: None }, l1_proof }))
        }
        11 => Proof::Lane(Box::new(LaneLeg::from_bytes(r.slice(MOST_ACROSS)?)?)),
        12 => Proof::Book(Box::new(BookLeg::from_bytes(r.slice(MOST_ACROSS)?)?)),
        tag @ (ISSUED | ISSUED_CELLS) => {
            use panzk_zkvm::solana_squared::step::{StepRightsBook, OwingPort, rights_proof::{Issue, Signed}};
            let number = r.u64()?;
            let changes = if tag == ISSUED {
                RightChanges::Single { kind: r.u64()?, units: r.u64()? as i64 }
            } else {
                let n = usize::from(r.u8()?);
                if !(2..=RIGHT_CELLS).contains(&n) { return None; }
                let mut cells = StepRightsBook::default();
                for _ in 0..n {
                    cells.0.push((OwingPort { home: r.root()?, kind: r.u64()?, owner: r.root()? }, r.u64()? as i64));
                }
                RightChanges::Cells(cells)
            };
            let until = r.u64()?;
            let signed = Signed { by: Signature::from_bytes(r.slice(1 << 16)?)?, until };
            let program = ProgramCall::from_node_bytes(r.slice(ProgramCall::MAX_BYTES)?).ok()?;
            Proof::Issued(Box::new(Issue { program, number, changes, signed }))
        }
        ISSUE_PART => Proof::IssuePart,
        PROVEN => Proof::Proven(Box::new(ProgramCall::from_node_bytes(r.slice(ProgramCall::MAX_BYTES)?).ok()?)),
        DOOR => Proof::Door(Box::new(panzk_zkvm::solana_squared::step::closing::credential_door::DoorWork::from_bytes(r.slice(MOST_DOOR)?)?)),
        DIRECTORY_WORK => Proof::Directory(Box::new(panzk_zkvm::solana_squared::step::closing::directory::DirectoryWork::from_bytes(r.slice(MOST_DIRECTORY_WORK)?)?)),
        MOSAIC => Proof::Mosaic(Box::new(panzk_zkvm::solana_squared::step::closed::mosaic::Transition::from_node_bytes(r.slice(1024)?).ok()?)),
        PANEL => Proof::Panel(Box::new(PanelLeg::from_bytes(r.slice(1 << 17)?)?)),
        0 => Proof::Signed {
            desc: read_vk_desc(r)?,
            signature: r.fixed::<64>()?,
        },
        1 => Proof::Vault(Box::new(VaultProof {
            floor: r.fixed::<50>()?,
            circuit: r.fixed::<50>()?,
            owner: r.fixed::<32>()?,
            before: r.u64()?,
            after: r.u64()?,
            proof: SlabCircuitProof::from_bytes(r.slice(16 << 20)?)?,
            signature: r.fixed::<64>()?,
        })),
        2 => Proof::Floor {
            desc: read_vk_desc(r)?,
            admission: r.opt(|r| Some((r.u64_vec(65_536)?, r.vec(16 << 20)?)))?,
        },
        3 => Proof::FissionedPool(Box::new(PoolLeg {
            key: read_pool_key(r)?,
            pool: Pool { lamports: r.u64()?, tokens: r.u64()?, fees: r.u64()?, withheld: r.u64()? },
            orders: r.u64()?,
            fills: r.root()?,
            ret0: r.u64()?,
            fuel_out: r.u64()?,
            proof: SemVmZkProof::from_bytes(r.slice(32 << 20)?)?,
        })),
        4 => Proof::Filled(Box::new(Filled {
            signer: r.fixed::<32>()?,
            order: FissionOrder {
                pool: r.fixed::<50>()?,
                asset: r.u64()?,
                ask: Ask {
                    sell: r.bool()?,
                    amount: r.u64()?,
                    least: r.u64()?,
                },
                fee: r.u64()?,
                until: r.u64()?,
            },
            signature: r.fixed::<64>()?,
            paid: r.u64()?,
        })),
        33 => Proof::HidingShielded(Box::new(HidingLeg::from_bytes(r.slice(32 << 20)?)?)),
        5 => {
            let key = read_shielded_key(r)?;
            let before = ShieldedView::from_bytes(r.slice(16 << 20)?)?;
            let n_routed = r.u32()? as usize;
            if n_routed > 128 {
                return None;
            }
            let routed = (0..n_routed)
                .map(|_| global_spend_from_bytes(r.slice(16 << 20)?))
                .collect::<Option<Vec<_>>>()?;
            let op = match r.u8()? {
                0 => {
                    let nn = r.u32()? as usize;
                    if nn > 256 {
                        return None;
                    }
                    let mut created = Vec::with_capacity(nn);
                    for _ in 0..nn {
                        created.push(DrgPool5Note {
                            asset_id: r.fixed::<32>()?,
                            amount: r.u64()?,
                            owner_root: r.fixed::<32>()?,
                            app_tag: r.fixed::<32>()?,
                            salt: r.fixed::<24>()?,
                        });
                    }
                    ShieldedOp::Shield {
                        notes: created,
                        nonce: r.u64()?,
                        opening: read_tx_opening(r)?,
                    }
                }
                // Tags 1 and 2 are retired. Keep the remaining operation numbers stable.
                3 => ShieldedOp::Exit {
                    spend: Box::new(Spend::from_bytes(r.slice(8 << 20)?)?),
                    to: r.root()?,
                    lamports: r.u64()?,
                    fee: r.u64()?,
                    salt: r.root()?,
                },
                5 => ShieldedOp::Pay { spend: Box::new(Spend::from_bytes(r.slice(8 << 20)?)?), out: r.u64()?, salt: r.root()?, opening: read_tx_opening(r)? },
                6 => ShieldedOp::Flow(Box::new(FlowBatch::from_bytes(r.slice(64 << 20)?)?)),
                7 => ShieldedOp::FlowSelfSettle(Box::new(FlowSelfSettle::from_bytes(r.slice(16 << 20)?)?)),
                4 => ShieldedOp::Renew { spend: Box::new(Spend::from_bytes(r.slice(8 << 20)?)?), salt: r.root()? },
                8 => ShieldedOp::Consolidate { consolidation: Box::new(Consolidation::from_bytes(r.slice(16 << 20)?)?), salt: r.root()? },
                9 => ShieldedOp::PayWordSettle { settlement: Box::new(PayWordSettlement::from_bytes(r.slice(16 << 20)?)?), salt: r.root()? },
                _ => return None,
            };
            Proof::Shielded(Box::new(ShieldedLeg { key, before, op, routed }))
        }
        20 => Proof::Collection(Box::new(CollectionLeg::from_bytes(r.slice(4 << 20)?)?)),
        BROUGHT => {
            let n = r.u32().filter(|n| (1..=64).contains(n))?;
            let brought: BTreeMap<_, _> = (0..n).map(|_| Some((r.fixed()?, (r.fixed()?, r.vec(16 << 20)?)))).collect::<Option<_>>()?;
            if brought.len() != n as usize || r.0.first() != Some(&MESSAGE) {
                return None;
            }
            let Proof::Solana(mut p) = read_claim_proof(r)? else { return None };
            p.aside.brought = brought;
            Proof::Solana(p)
        }
        MESSAGE => {
            let message = r.vec(1 << 16)?;
            let (signatures, rest) = r.slice(1 << 16)?.as_chunks::<64>();
            let signatures = rest.is_empty().then(|| signatures.to_vec())?;
            let (mut before, mut aside) = (Vec::new(), Aside::default());
            for _ in 0..r.u32()? {
                let a = AccountInfoSnapshot { pubkey: r.fixed()?, lamports: r.u64()?, owner: r.fixed()?, executable: r.bool()?, data: r.vec(16 << 20)? };
                aside.marks.extend(r.opt(|r| r.u64())?.map(|m| (a.pubkey, m)));
                before.push(a);
            }
            Proof::Solana(Box::new(SolanaProof { message, signatures, before, aside, runs: BTreeMap::new(), steps: None }))
        }
        10 => Proof::Agent(Box::new(agent::AgentLeg::from_bytes(r.slice(MOST_AGENT)?)?)),
        PROVED_AGENT => Proof::ProvedAgent(Box::new(agent::AgentLeg::from_bytes(r.slice(MOST_AGENT)?)?)),
        STUCK => {
            let [data, message] = [r.vec(1 << 16)?, r.vec(1 << 16)?];
            let accounts = read_sparse(r)?;
            let n = r.u32()? as usize;
            let paths = (0..n.min(64)).map(|_| r.vec(1 << 12)).collect::<Option<Vec<_>>>()?;
            if n != paths.len() {
                return None;
            }
            Proof::Stuck(Box::new(StuckProof { data, message, accounts, paths, input: Some(r.u32()? as usize).filter(|n| *n <= MOST_SPARSE)? }))
        }
        22 => Proof::Agile(Box::new(agile::AgileLeg::from_bytes(r.slice(MOST_VERIFIER)?)?)),
        23 => Proof::AgileFirst(Box::new(agile::First::from_bytes(r.slice(MOST_VERIFIER)?)?)),
        60 => Proof::WalletAuthority(r.vec(16 << 20)?),
        28 => Proof::WalletBook(Box::new(read_wallet_leg(r)?)),
        25 => Proof::EvmAccount(Box::new(evm_vk_account::EvmAccountLeg::from_bytes(r.slice(32 << 20)?)?)),
        24 => Proof::KernelBounty(Box::new(read_kernel_leg(r)?)),
        35 => Proof::KernelFloor(Box::new(FloorLeg { ident: read_ident(r)?, leg: read_kernel_leg(r)? })),
        30 => Proof::NoteBox(NoteBox::from_bytes(&r.fixed()?)),
        34 => Proof::ReverseOrder(Box::new(ReverseLeg::from_bytes(r.slice(1 << 20)?)?)),
        9 => Proof::Bounty(Box::new(bounty::BountyLeg {
            terms: read_bounty_terms(r)?,
            before: read_contract(r)?,
            action: match r.u8()? {
                0 => bounty::Move::Fund { principal: r.u64()?, bounty: r.u64()? },
                1 => bounty::Move::Pay { lamports: r.u64()?, wires: r.vec(1 << 20)?, signature: r.fixed()? },
                2 => bounty::Move::Improve { next: read_circuit(r)?, cert: r.vec(16 << 20)? },
                _ => return None,
            },
        })),
        40 => crate::markets::read_proof(r)?,
        _ => return None,
    })
}

pub fn encode_settled_step_batch(
    settled: &panzk_zkvm::solana_squared::step::settle::Settled,
) -> Result<Vec<u8>, String> {
    if settled.claims.pq.is_some() {
        return Err("Settled wire codec expects individual claim proofs without PQ aggregate".into());
    }
    let mut w = BinWriter::new();
    w.fixed(&settled.header.to_bytes());
    write_batch_zk(&mut w, &settled.batch);
    w.u32(settled.claims.proofs.len() as u32);
    for p in &settled.claims.proofs {
        write_claim_proof(&mut w, p)?;
    }
    w.u32(settled.deposits.len() as u32);
    for d in &settled.deposits {
        w.fixed(d.to_bytes().first_chunk::<138>().expect("138 bytes"));
    }
    w.u32(settled.exits.len() as u32);
    for e in &settled.exits {
        w.fixed(&e.crossing().to_bytes());
    }
    w.bytes(&settled.data);
    write_availability(&mut w, &settled.availability);
    Ok(w.finish())
}

pub fn decode_settled_step_batch(b: &[u8]) -> Option<panzk_zkvm::solana_squared::step::settle::Settled> {
    let mut r = BinReader::new(b);
    let header = Header::from_bytes(&r.fixed::<HEADER_BYTES>()?);
    let batch = read_batch_zk(&mut r)?;
    let n_proofs = r.u32()? as usize;
    if n_proofs > 65_536 {
        return None;
    }
    let proofs = read_claim_proofs(&mut r, n_proofs)?;
    let n_dep = r.u32()? as usize;
    if n_dep > 65_536 {
        return None;
    }
    let deposits = (0..n_dep)
        .map(|_| {
            Some(Deposit::from_bytes(&r.fixed()?))
        })
        .collect::<Option<Vec<_>>>()?;
    let n_ex = r.u32()? as usize;
    if n_ex > 65_536 {
        return None;
    }
    let exits = (0..n_ex)
        .map(|_| {
            Some(Exit::of(&Crossing::from_bytes(&r.fixed()?)))
        })
        .collect::<Option<Vec<_>>>()?;
    let data = r.vec(32 << 20)?;
    let availability = read_availability(&mut r)?;
    r.is_empty().then_some(panzk_zkvm::solana_squared::step::settle::Settled {
        header,
        batch,
        claims: ClaimBundle { proofs, pq: None },
        deposits,
        exits,
        data,
        availability,
    })
}

// ============================================================================
// High-Level Node Protocol, Mempool, Prover Queue & Wallet Gateway Messages
// ============================================================================

/// Published shielded note record matching `Solana² Cipherclerk` & `solana2.ts`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShieldedRecordWire {
    pub commitment_hex: String,
    pub leaf_index: u64,
    pub ciphertext_hex: String,
    pub body_hex: String,
    /// Of a swap's payout: what it was paid and what came back of the offer, for its owner to open
    /// ([`panzk_zkvm::solana_squared::shielded_note::seal_paid`]).
    #[serde(default)]
    pub sealed_hex: Option<String>,
}

/// Notes that one payment makes at most (`claim_run::shielded::MOST_NOTES`).
pub const MOST_PAID: usize = dsig_solana_wire::claim_run::shielded::MOST_NOTES;

/// A note that a public account pays for, in the clear.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PaidNote {
    pub asset: u64,
    pub amount: u64,
    pub owner_hex: String,
    pub salt_hex: String,
}

impl PaidNote {
    pub fn note(&self) -> Result<DrgPool5Note, String> {
        let (owner, salt) = (crate::config::decode_hex_exact("owner_hex", &self.owner_hex)?, crate::config::decode_hex_exact("salt_hex", &self.salt_hex)?);
        Ok(DrgPool5Note::standard(panzk_zkvm::solana_squared::shielded_amm::note_asset(self.asset), self.amount, owner, salt))
    }
}

impl ShieldedRecordWire {
    /// Whether it is as long as a record is. Every node keeps it for good and sends it on with the state, whatever is in it.
    pub fn sized(&self) -> bool {
        let is = |s: &str, bytes: usize| s.len() == 2 * bytes && s.bytes().all(|c| c.is_ascii_hexdigit());
        is(&self.commitment_hex, 32) && (is(&self.ciphertext_hex, CT_BYTES)
            || (self.ciphertext_hex.len() <= 2 * (CT_BYTES + 8500)
                && hex::decode(&self.ciphertext_hex).ok().is_some_and(|b| panzk_zkvm::solana_squared::shielded_note::sync::kem(&b).is_some()))) && is(&self.body_hex, 40) && self.sealed_hex.as_deref().is_none_or(|s| is(s, 16) || is(s, 24))
    }
}

/// A Solana message with its signatures.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignedMessage {
    pub message_hex: String,
    pub signatures_hex: Vec<String>,
}

impl SignedMessage {
    pub fn read(&self) -> Result<(Vec<u8>, Vec<[u8; 64]>), String> {
        let signatures = self.signatures_hex.iter().map(|s| crate::config::decode_hex_exact("a signature", s)).collect::<Result<_, _>>()?;
        Ok((crate::book::unhex("a message", &self.message_hex)?, signatures))
    }
}

/// Mempool submission accepted by the Sequencer / Desk over HTTP/JSON-RPC or WebSocket.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum MempoolAction {
    Launchpad { request: Box<crate::book::launchpad::Request> },
    /// A bound program whose immutable first circuit determines its floor.
    TreasuryOpen(crate::treasury::Policy),
    /// Register a verifier key and create an account under it, at the address [`panzk_zkvm::solana_squared::step::home_of`] makes of the two and `number`.
    CreateAccount {
        vk: Root,
        commitment: Root,
        #[serde(default)]
        number: u64,
        /// Optional Ed25519 pubkey when creating an Ed25519 `VkDesc::Signer` account.
        signer_pubkey_hex: Option<String>,
    },
    /// Transfer or L1 exit from a one-time-key (`step::Keys`) or Ed25519 `VkDesc::Signer` account.
    TransferOrExit {
        salt: Root,
        from: Root,
        from_new_commitment: Root,
        to: Option<Root>,
        to_new_commitment: Option<Root>,
        /// The receiver has no account: it is made first, under this key and in the state `to_new_commitment`, and `to` is the address of that.
        #[serde(default)]
        to_new_vk: Option<Root>,
        exit_recipient_hex: Option<String>,
        lamports: u64,
        asset: u64,
        token_amount: u64,
        fee: u64,
        /// Either `step::Signature::to_bytes` in hex or 64-byte Ed25519 signature hex (+ `signer_pubkey_hex`).
        auth_hex: String,
        signer_pubkey_hex: Option<String>,
    },
    /// Give the account `account` the key `next`, which its present key signed for (`step::Signature::to_bytes` of `step::Keys::changes`, in hex), and then do `then` if there is one: both in one batch, or
    /// neither. The account goes on with the first nonce of `next`'s generation, and what `then` has of it is signed by `next`.
    ChangeKey {
        account: Root,
        next: Root,
        auth_hex: String,
        #[serde(default)]
        then: Option<Box<MempoolAction>>,
    },
    /// One transaction of a step across instances (`panzk_zkvm::solana_squared::atomic`): what a party locks, confirms or takes, or an entry of this instance's book, with the
    /// legs of the accounts that go along. The accounts are made by `CreateAccount` before.
    AcrossInstances {
        salt: Root,
        legs: Vec<AcrossLeg>,
        fee: u64,
    },
    /// Reserve a `pqtr-sched` blind ticket for the next sequence number.
    ReserveBlindTicket {
        payer_hex: String,
        signature_hex: String,
    },
    /// Submit a `pqtr-sched` threshold-encrypted `SealedOrder` for `(seq, round)`.
    SubmitBlindOrder {
        lane_hex: String,
        order_wire_hex: String,
    },
    /// Submit a signed `ProofFission` public AMM swap order (`cpmmFissionBook`). With an Ed25519 signature it is for the first pool, where a committee checks its leg. With `signer_pubkey_hex`
    /// empty, `signature_hex` is the one-time signature of [`panzk_zkvm::solana_squared::step::orders::Order::said`], for the pool whose orders a batch's proof takes in ([`crate::book::ProvedPoolEnv`]).
    FissionOrder {
        owner_key: Root,
        signer_pubkey_hex: String,
        sell: bool,
        amount: u64,
        least: u64,
        fee: u64,
        until: u64,
        signature_hex: String,
    },
    /// Register a name or change what it says ([`crate::names::v2::Op::encode`]). Nothing in it says which name.
    Name { tx_hex: String },
    /// Something at a door that takes a credential: a claim, a vote, or the issuer's word.
    Door { act: crate::doors::DoorAct },
    /// Mint a generative piece in the ledger's studio, or hand one on: `collection::Given::to_bytes`.
    Piece {
        given_hex: String,
        /// The private drawing or handover proof for a registered Studio account.
        /// Lane 18 checks the same public statement as the collection proof.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        word_proof_hex: Option<String>,
    },
    /// Request devnet faucet notes to a diversified ML-KEM payment address (`Cipherclerk`).
    ShieldedFaucet {
        payment_address_hex: String,
    },
    /// Pay from a public account into notes of the shielded account. The payment in is public, and what is done with the notes after it is not.
    Shield {
        from: Root,
        from_new_commitment: Root,
        notes: Vec<PaidNote>,
        /// By which their owner finds them.
        records: Vec<ShieldedRecordWire>,
        fee: u64,
        /// As [`Self::TransferOrExit`] has them, of the transaction whose salt is `shielded_amm::shield_salt` of the notes and the account's number,
        /// as the account has it when this comes to it: a signature for a later one leaves the salt as it is.
        auth_hex: String,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// Make the note that a box holds lamports for (`note_box`): what a solver deposited for an order from another chain becomes the maker's note. Whoever has the note's opening
    /// sends it, and nobody signs: the box pays that note and `fee`, which is in its address, and nothing else.
    LandNote {
        /// Transaction salt opening the shielded leg for this invoice.
        salt: Root,
        /// Commitment to the recipient's memo. Zero opts out.
        #[serde(default)]
        memo: [u8; 32],
        note: PaidNote,
        fee: u64,
        /// By which its owner finds it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        record: Option<ShieldedRecordWire>,
    },
    /// Lock lamports of a shielded note for a payment on an EVM chain
    /// ([`reverse_order`](panzk_zkvm::solana_squared::reverse_order)). The note's owner signs nothing else: from here the order settles by what that chain's final
    /// blocks show.
    ReverseOrderFund {
        /// [`Terms::to_bytes`](panzk_zkvm::solana_squared::reverse_order::Terms::to_bytes).
        terms_hex: String,
        /// Of the transaction, whose accounts are that of the notes and the order's, in this order.
        salt: Root,
        pays: crate::markets::NotePays,
        /// For the ledger, beside what the terms lock.
        fee: u64,
    },
    /// Settle a funded order: to whoever the receipt of the payment names, or back into the refund note. Anybody may, with the evidence.
    ReverseOrderSettle {
        /// [`ReverseLeg::to_bytes`](panzk_zkvm::solana_squared::reverse_order::ReverseLeg::to_bytes).
        leg_hex: String,
        /// Of a refund: the note that the terms name, and the record by which its owner finds it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refund: Option<PaidNote>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        record: Option<ShieldedRecordWire>,
    },
    /// Submit a confidential Hint-MLWE `FlowCurve` order (`Cipherclerk` `/swap`):
    /// binds a `DRGPOOL5` escrow note spend (`spend_wire_hex`) to a Hint-MLWE `FlowOrderCiphertext`
    /// (`flow_ciphertext_wire_hex`), aggregated homomorphically across the batch and opened ONLY to
    /// `AggregateExcessDemand` via `> 2/3` `4 kB` `FlowBatchShare` partial decryptions. It is encrypted to the manifest's `flow_epoch_key_hex`.
    FlowCurveOrder {
        venue_id_hex: String,
        until: u64,
        spend_wire_hex: String,
        flow_ciphertext_wire_hex: String,
        /// Required at admission and before a committee sums this order.
        /// Decode older records without confusing this proof with a venue credential.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        flow_admit_hex: Option<String>,
        payout: ShieldedRecordWire,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        change: Option<ShieldedRecordWire>,
        /// `KeeperFillCap::to_bytes` in hex: by it the node that makes the batch pays the order in the block that clears it, and it reads the order. It goes to that node with the order,
        /// and no batch has it ([`crate::book::Draft::offer`]).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        keeper_cap_hex: Option<String>,
        /// Owner-bound privacy crowd rule (`private` default = K=3 non-public, `trade_now`, or `public_maker`).
        #[serde(default, skip_serializing_if = "crate::inputs::is_default_crowd", with = "crate::inputs::crowd_serde")]
        crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd,
    },
    /// Owner self-settlement of one cleared keeperless flow-curve escrow (`PanZk.Pool.FlowSelfSettle`):
    /// consumes `escrow_cm_hex` from `Pending` once and inserts the two payout notes `(money_record, goods_record)`.
    FlowSelfSettle {
        escrow_cm_hex: String,
        money_record: ShieldedRecordWire,
        goods_record: ShieldedRecordWire,
        proof_hex: String,
    },
    /// Submit a `2.1–2.4 kB` single-use common-matrix GGM envelope (`SingleUseTicketEnvelope::to_bytes`),
    /// carrying `CombinatorialIntent`, submitter-bound `.zolean` `(SLBC, SLRN)` supercompiler bounties,
    /// `SovereignAgent` inbox turns, or oblivious `@handle` claims — admitted via Chaumian pre-fetched
    /// `BlindTicketToken` (`0 ms` click latency) or 1-tx L1 `SEAL (84)`.
    SealedGgEnvelope {
        envelope_wire_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        payer_pubkey_hex: Option<String>,
        #[serde(default)]
        fee: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        fee_signature_hex: Option<String>,
    },
    /// Submit a `ShieldedAmm` exit to L1 (`Cipherclerk` `/exit`).
    ShieldedExit {
        to_hex: String,
        lamports: u64,
        fee: u64,
        spend_wire_hex: String,
        change: Option<ShieldedRecordWire>,
    },
    /// Register a mint of L1, so that its tokens stay with the accounts of this ledger (`step::Batch::register_bridge`). Anybody may, and nobody signs: it says nothing but what the mint's address and its
    /// decimals are, and L1 names both with every deposit.
    BridgeMint { mint_hex: String, decimals: u8 },
    /// Tokens of a registered mint leave an account for L1, which pays them to `to_hex` from the mint's reserve.
    TokensOut {
        salt: Root,
        from: Root,
        from_new_commitment: Root,
        mint_hex: String,
        decimals: u8,
        amount: u64,
        to_hex: String,
        fee: u64,
        auth_hex: String,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// The same out of a note of the shielded account, whose asset the mint's is. The spend pays the transaction of `salt` and this one exit (`Shielded::pay_right`).
    ShieldedTokensOut {
        salt: Root,
        mint_hex: String,
        decimals: u8,
        amount: u64,
        to_hex: String,
        spend_wire_hex: String,
        change: Option<ShieldedRecordWire>,
    },
    /// Spend one or two shielded notes into two new ones of the account, of which nobody sees the amounts or the owners: `kept` and `rest` are their records, and every renewal has both,
    /// so that one that pays somebody is like one that merges notes or takes back an intent.
    ShieldedRenew {
        spend_wire_hex: String,
        kept: ShieldedRecordWire,
        rest: ShieldedRecordWire,
    },
    /// Merge 2 to 8 fragmented shielded notes of the same asset into 1 fresh standard note (`Pool5Consolidate`).
    ShieldedConsolidate {
        consolidation_wire_hex: String,
        kept: ShieldedRecordWire,
    },
    /// Open a `DRGPAYW/v1` shielded PayWord streaming channel note (`made[0]`) + change (`made[1]`) via `Pool5Spend`.
    PayWordOpen {
        spend_wire_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        channel_record: Option<ShieldedRecordWire>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        change_record: Option<ShieldedRecordWire>,
    },
    /// Settle (`settle_mode = 0`, merchant ticks) or unilaterally refund after expiry (`settle_mode = 1`, `slot >= expiry_slot`)
    /// a `DRGPAYW/v1` shielded PayWord channel note (`PanZk.Pool.Pool5PayWord`).
    PayWordSettle {
        settlement_wire_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        payee_record: Option<ShieldedRecordWire>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refund_record: Option<ShieldedRecordWire>,
    },
    /// Settle a batch of a child of this ledger ([`crate::child`]), by a message here that sends accounts down to it or takes them up.
    SettleChild {
        child: u32,
        #[serde(flatten)]
        above: SignedMessage,
        /// The accounts that go down, in the message's order: the program of each, and its data.
        arrivals: Vec<[String; 2]>,
        /// The child's own messages, which run after those arrive.
        calls: Vec<SignedMessage>,
        /// The proof of the child's batch: [`write_batch_zk`].
        batch_hex: String,
        /// Optional transparent L1 batch proof words (little-endian) for `L1ZkProof` settlement (`CLAIMS_STEP`).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        l1_proof_hex: Option<String>,
    },
    /// Settle a batch of a ledger inside this one by its own proof, and with it those of the ledgers inside that ([`crate::below`]).
    SettleBelow(Box<crate::below::Settle>),
    /// Create a `.zolean` floor-protected treasury (`VaultFloor`), at the address of its key and its floor.
    TreasuryCreate {
        owner_pubkey_hex: String,
        floor_hex: String,
        circuit_code_hex: String,
        statement_words: Vec<u64>,
        zolean_cert_hex: String,
    },
    /// Pay L1 recipients out of a `.zolean` treasury under its active admitted circuit.
    TreasuryPay {
        address_hex: String,
        payouts: Vec<(String, u64)>,
        vault_proof_wire_hex: String,
        wires: Vec<u64>,
    },
    /// Self-upgrade a treasury's verifier key on a `.zolean` proof of `VaultAdmits` + owner consent.
    TreasuryUpgrade {
        address_hex: String,
        current_desc_wire_hex: String,
        next_circuit_code_hex: String,
        next_floor_hex: String,
        owner_pubkey_hex: String,
        consent_signature_hex: String,
        statement_words: Option<Vec<u64>>,
        zolean_cert_hex: Option<String>,
    },
    /// Make an account whose verifier can be replaced ([`agile`]), at the address of its terms.
    AgileCreate {
        /// [`agile::First::to_bytes`].
        first_hex: String,
    },
    /// Make a move of one. What it gains comes from the account `other`, and what it loses goes to `exits` on L1 and the rest to `other`. Of the
    /// two legs the one that gives lamports is first.
    AgileMove {
        address_hex: String,
        salt: Root,
        /// [`agile::Move::to_bytes`].
        move_hex: String,
        /// What the root before opens to ([`agile::write_words`]), of an improvement of an account whose state is not public.
        #[serde(default)]
        shown_hex: String,
        #[serde(default)]
        exits: Vec<(String, u64)>,
        #[serde(default)]
        fee: u64,
        #[serde(default)]
        other: Option<Root>,
        #[serde(default)]
        other_new_commitment: Root,
        #[serde(default)]
        auth_hex: String,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// Make a contract that pays whoever makes its circuit cheaper ([`bounty`]), at the address of its terms, on the certificate that its first
    /// circuit is admitted for the floor in them.
    BountyCreate {
        /// [`write_bounty_terms`].
        terms_hex: String,
        circuit_code_hex: String,
        statement_words: Vec<u64>,
        zolean_cert_hex: String,
    },
    /// Pay `principal` and `bounty` into a contract from the account `from`, which pays the fee too.
    BountyFund {
        address_hex: String,
        salt: Root,
        principal: u64,
        bounty: u64,
        fee: u64,
        from: Root,
        from_new_commitment: Root,
        auth_hex: String,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// The owner of a contract releases lamports of its principal to an address on L1. The node finds the circuit's wires where it is given none.
    BountyPay {
        address_hex: String,
        to_hex: String,
        lamports: u64,
        #[serde(default)]
        wires_hex: Option<String>,
        signature_hex: String,
    },
    /// Put a cheaper circuit in force in a contract, on a certificate of `Ratchets` about the one in force and it, and have the prize paid to the
    /// account `to`, whose holder signs for it.
    BountyImprove {
        address_hex: String,
        salt: Root,
        next_circuit_code_hex: String,
        zolean_cert_hex: String,
        to: Root,
        to_new_commitment: Root,
        auth_hex: String,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// Create a `(SLBC, SLRN)` 64-bit word supercompiler bounty contract ([`bounty::KernelContract`]).
    KernelBountyCreate {
        /// [`write_kernel_bounty_terms`].
        terms_hex: String,
        slbc_hex: String,
        slrn_hex: String,
    },
    /// Fund principal and/or bounty of a `(SLBC, SLRN)` kernel bounty contract.
    KernelBountyFund {
        address_hex: String,
        salt: Root,
        principal: u64,
        bounty: u64,
        fee: u64,
        from: Root,
        from_new_commitment: Root,
        auth_hex: String,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// Owner releases principal lamports of a `(SLBC, SLRN)` kernel bounty contract to an L1 address.
    KernelBountyPay {
        address_hex: String,
        to_hex: String,
        lamports: u64,
        signature_hex: String,
    },
    /// Sponsor reclaims unreachable bounty surplus of a `(SLBC, SLRN)` kernel bounty contract to an L1 address.
    KernelBountyRefund {
        address_hex: String,
        to_hex: String,
        lamports: u64,
        signature_hex: String,
    },
    /// Upgrade a `(SLBC, SLRN)` kernel bounty contract with a verified `SLPASS01` supercompiler certificate,
    /// paying the prize to `finder_hex` (via L1 exit when `to` is `None`, e.g. from a sealed GGM envelope,
    /// or to a signed L2 account belonging to `finder_hex` when `to` is `Some`).
    KernelBountyImprove {
        address_hex: String,
        salt: Root,
        slbc_hex: String,
        slrn_hex: String,
        certificate_hex: String,
        finder_hex: String,
        #[serde(default)]
        to: Option<Root>,
        #[serde(default)]
        to_new_commitment: Option<Root>,
        #[serde(default)]
        auth_hex: Option<String>,
        #[serde(default)]
        signer_pubkey_hex: Option<String>,
    },
    /// Make an agent that nobody has the key of ([`agent`]), at the address of its terms and its first mind.
    AgentCreate {
        /// [`agent::Terms::to_bytes`] and [`agent::Mind::to_bytes`].
        terms_hex: String,
        mind_hex: String,
        /// The brain that the mind is the key of, if the network does not know it yet.
        #[serde(default)]
        brain: Option<BrainWire>,
        /// Agents that are the same are told apart by it.
        #[serde(default)]
        number: u64,
    },
    /// One move of an agent. Nobody's word is asked for but that of the other account that it moves lamports of.
    AgentMove {
        address_hex: String,
        what: AgentAct,
        /// Tells apart equal moves. It is in the transaction's salt, with the move ([`agent::Move::asks`]).
        number: u64,
        #[serde(default)]
        with: Option<AgentParty>,
    },
    /// Something on the concentrated pool, an order book or the hall of baskets.
    Market { act: crate::markets::MarketAct },
    /// Run a legacy Solana message, made for this ledger (`evidence::message`), on the accounts that came down to it.
    Message {
        message_hex: String,
        /// Of the message's signers, in its order.
        signatures_hex: Vec<String>,
    },
    /// Deploy a Solana program on this ledger, for good ([`crate::book::deployments`]). `fee` is at least [`price`](panzk_zkvm::solana_squared::deployed::price) of the file, and `payer` signs for the
    /// transaction whose salt is [`salt`](panzk_zkvm::solana_squared::deployed::salt) of the address and the program's name, so for this program there and no other.
    DeployProgram {
        elf_hex: String,
        /// Tells apart two deployments of one program.
        #[serde(default)]
        number: u64,
        fee: u64,
        payer: Root,
        payer_new_commitment: Root,
        auth_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        signer_pubkey_hex: Option<String>,
        /// Of a program that has its address compiled in: the account that was made for it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        at: Option<crate::book::deployments::ReservedAddress>,
    },
    /// Native wallet leg. Public evidence contains no guardian openings.
    WalletAuthority { turn_hex: String },
    /// One leg of an account under a program's bound key that pays an address on L1, as a turn of a wallet's native port does
    /// ([`crate::book::port`]): `debit` lamports leave the account, `fee` of them for the ledger and the rest for `payee`. `proof_hex` is
    /// `ProvenLeg::node_bytes` of a proof that states this transaction, the count `nonce`, the batch's slot, the account and the ledger, so
    /// nobody signs beside it. A turn that moves nothing has no `payee`.
    PortTurn {
        account: Root,
        commitment: Root,
        nonce: u64,
        #[serde(default)]
        debit: u64,
        #[serde(default)]
        fee: u64,
        #[serde(default)]
        payee: Option<Root>,
        salt: Root,
        proof_hex: String,
    },
}

impl MempoolAction {
    /// What it does once an account has its next key.
    pub fn does(&self) -> &Self {
        match self {
            MempoolAction::ChangeKey { then: Some(a), .. } => a.does(),
            a => a,
        }
    }

    pub fn does_mut(&mut self) -> &mut Self {
        match self {
            MempoolAction::ChangeKey { then: Some(a), .. } => a.does_mut(),
            a => a,
        }
    }
}

/// What is done with an agent ([`agent::Move`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "move", rename_all = "snake_case")]
pub enum AgentAct {
    /// A letter from the other account, which pays its fee.
    Mail { words: Vec<u64>, fee: u64 },
    Fund { lamports: u64 },
    Cut,
    /// Make the episode. The other account has the reward. `opening_hex` opens the slot after the cut under the agent's beacon ([`agent::Opening::to_bytes`]); a producer to which its secrets came adds
    /// it where it is left out. Of a brain's thought `shown_hex` has the words and the proof ([`agent::Shown::to_bytes`]); a producer that has the brain
    /// adds them where they are left out.
    Crank {
        #[serde(default)]
        opening_hex: Option<String>,
        #[serde(default)]
        shown_hex: Option<String>,
    },
    /// End an episode that nobody proved in time.
    Pass,
    /// A call that the agent asked for was answered, as this shows ([`agent::call::Call::with`]). The other account made it, and is paid.
    Fulfil { receipt_hex: String },
    /// Have the payment at this place leave, for the other account if it is one here.
    Collect { place: u64 },
    Lapse { place: u64 },
    Adopt {
        mind_hex: String,
        /// The brain that the mind is the key of, if the network does not know it yet.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        brain: Option<BrainWire>,
    },
    /// Some of the assets that the agent's terms name, from the other account: `[asset, amount]` each. A leg has room for one asset beside lamports, so these are of one.
    FundVec { deltas: Vec<(u64, u64)> },
    /// Have the payment of other assets at this place leave, for the other account.
    CollectAsset { place: u64 },
    /// The named beneficiary authorizes a credit to a separate token account.
    CollectAssetInto { place: u64, receiver: AgentParty },
    LapseAsset { place: u64 },
    /// Put in a cheaper brain that does the same. The agent pays `finder_hex` for it on L1, whom the certificate names ([`agent::Move::Improve`]).
    Improve {
        brain: BrainWire,
        certificate_hex: String,
        finder_hex: String,
        /// Lamports below which the finder would rather wait.
        #[serde(default)]
        least: u64,
    },
}

/// A brain of agents ([`agent::Brain::load`]): its circuit, and the order in which a keeper runs it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BrainWire {
    pub slbc_hex: String,
    pub slrn_hex: String,
}

/// The other account of an agent's move, and its holder's word for the transaction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AgentParty {
    pub account: Root,
    pub new_commitment: Root,
    pub auth_hex: String,
    #[serde(default)]
    pub signer_pubkey_hex: Option<String>,
}

/// Pre-confirmation receipt returned by the Sequencer (`Answer::Promised` vs VaR-throttled `Answer::Sequenced`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreconfReceipt {
    pub seq: u64,
    pub promised: bool,
    pub value_at_risk: u64,
    pub desk_load_bps: u64,
    pub preconf_digest_hex: String,
    pub operator_signature_hex: Option<String>,
}

/// Binary fields in a public part or proof. Clones share the allocation.
/// Fresh JSON is lowercase hex. Equality retains legacy JSON spelling,
/// just as it did when these fields were strings. Binary serde carries
/// only the bytes. Forward signed JSON through the lossless frame codec.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct HexBytes(Arc<[u8]>, Option<Arc<str>>);

impl HexBytes {
    pub(crate) fn canonical(&self) -> bool {
        self.1.is_none()
    }

    /// Length of the spelling emitted in JSON, before any JSON escaping.
    pub(crate) fn hex_len(&self) -> usize {
        self.1.as_ref().map_or_else(|| self.len().saturating_mul(2), |s| s.len())
    }

    // Some historical consumers used hex::decode without trimming.
    pub(crate) fn strict(&self) -> Option<&[u8]> {
        if self.1.as_ref().is_some_and(|s| s.len() != 2 * self.len()) {
            None
        } else {
            Some(self)
        }
    }

    // Other public fields were read through unhex, which trims first.
    pub(crate) fn trimmed(&self) -> Result<&[u8], String> {
        if self.1.as_ref().is_some_and(|s| s.trim().len() != 2 * self.len()) {
            Err("invalid hexadecimal public field".into())
        } else {
            Ok(self)
        }
    }

    pub(crate) fn shared(&self) -> Arc<[u8]> {
        Arc::clone(&self.0)
    }
}

impl std::ops::Deref for HexBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl From<Vec<u8>> for HexBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self(bytes.into(), None)
    }
}

impl From<&[u8]> for HexBytes {
    fn from(bytes: &[u8]) -> Self {
        Self(bytes.into(), None)
    }
}

// serde_json's collect_str forwards fragments to its writer, including
// when the writer counts bytes or absorbs them into a transcript.
struct LowerHex<'a>(&'a [u8]);

impl std::fmt::Display for LowerHex<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut buf = [0; 4096];
        for chunk in self.0.chunks(buf.len() / 2) {
            let out = &mut buf[..2 * chunk.len()];
            hex::encode_to_slice(chunk, out).expect("two digits per byte");
            f.write_str(std::str::from_utf8(out).expect("ASCII hex"))?;
        }
        Ok(())
    }
}

fn serialize_bytes<S: serde::Serializer>(bytes: &[u8], s: S) -> Result<S::Ok, S::Error> {
    if s.is_human_readable() {
        s.collect_str(&LowerHex(bytes))
    } else {
        s.serialize_bytes(bytes)
    }
}

impl Serialize for HexBytes {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        // Legacy JSON accepted mixed case. Its spelling participates in a
        // lock even after openings are removed. Only noncanonical inputs
        // keep a spelling, and clones share that allocation too.
        if s.is_human_readable() && let Some(original) = &self.1 {
            return s.serialize_str(original);
        }
        serialize_bytes(self, s)
    }
}

impl<'de> Deserialize<'de> for HexBytes {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Self::read(d, false)
    }
}

impl HexBytes {
    fn read<'de, D: serde::Deserializer<'de>>(d: D, word: bool) -> Result<Self, D::Error> {
        struct Read(bool);
        impl serde::de::Visitor<'_> for Read {
            type Value = HexBytes;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a hex string")
            }
            fn visit_str<E: serde::de::Error>(self, s: &str) -> Result<HexBytes, E> {
                let digits = s.trim();
                if digits.len() % 2 != 0 {
                    if self.0 {
                        return Ok(HexBytes(Arc::default(), Some(s.into())));
                    }
                    return Err(E::custom(hex::FromHexError::OddLength));
                }
                let mut bytes = Arc::<[u8]>::from_iter(std::iter::repeat_n(0, digits.len() / 2));
                let out = Arc::get_mut(&mut bytes).expect("fresh bytes");
                // The common case is canonical lowercase. Decode and
                // check that spelling together. Keep the original spelling
                // on the slow path only, after validating every digit.
                const DIGIT: [u8; 256] = {
                    let mut table = [0xff; 256];
                    let mut n = 0;
                    while n < 16 {
                        table[b"0123456789abcdef"[n] as usize] = n as u8;
                        n += 1;
                    }
                    table
                };
                let mut seen = 0;
                for (byte, &[a, b]) in out.iter_mut().zip(digits.as_bytes().as_chunks::<2>().0) {
                    let (hi, lo) = (DIGIT[a as usize], DIGIT[b as usize]);
                    seen |= hi | lo;
                    *byte = (hi << 4) | lo;
                }
                let original = if seen == 0xff || digits.len() != s.len() {
                    if let Err(err) = hex::decode_to_slice(digits, out) {
                        if self.0 {
                            return Ok(HexBytes(Arc::default(), Some(s.into())));
                        }
                        return Err(E::custom(err));
                    }
                    Some(Arc::from(s))
                } else {
                    None
                };
                Ok(HexBytes(bytes, original))
            }
            fn visit_bytes<E: serde::de::Error>(self, bytes: &[u8]) -> Result<HexBytes, E> {
                Ok(bytes.into())
            }
        }
        if d.is_human_readable() { d.deserialize_str(Read(word)) } else { d.deserialize_bytes(Read(word)) }
    }
}

// Public parts used to parse strings before validating them in each
// consumer. Keep even invalid spellings for the lock and replay. In
// particular, ignored seat updates still occupy their place in the cap.
struct Word(HexBytes);

impl<'de> Deserialize<'de> for Word {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        HexBytes::read(d, true).map(Self)
    }
}

pub(crate) fn legacy_words<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<HexBytes>, D::Error> {
    Ok(Vec::<Word>::deserialize(d)?.into_iter().map(|w| w.0).collect())
}

pub(crate) fn legacy_indexed_words<'de, D: serde::Deserializer<'de>, I: Deserialize<'de>>(d: D) -> Result<Vec<(I, HexBytes)>, D::Error> {
    Ok(Vec::<(I, Word)>::deserialize(d)?.into_iter().map(|(e, w)| (e, w.0)).collect())
}

pub(crate) fn legacy_payment<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<HexBytes>, D::Error> {
    Ok(Option::<Word>::deserialize(d)?.map(|w| w.0))
}

/// A shared binary field. The HTTP and old peer APIs encode its bytes
/// as lowercase hex. The framed peer path reads the bytes directly.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PayloadBytes(Arc<Vec<u8>>);

impl std::ops::Deref for PayloadBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl PayloadBytes {
    pub fn as_slice(&self) -> &[u8] {
        &self.0
    }
}

impl From<Vec<u8>> for PayloadBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self(Arc::new(bytes))
    }
}

impl Serialize for PayloadBytes {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        serialize_bytes(self.as_slice(), s)
    }
}

impl<'de> Deserialize<'de> for PayloadBytes {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Read;
        impl serde::de::Visitor<'_> for Read {
            type Value = PayloadBytes;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a hex string")
            }
            fn visit_str<E: serde::de::Error>(self, s: &str) -> Result<PayloadBytes, E> {
                hex::decode(s).map(Into::into).map_err(E::custom)
            }
            fn visit_bytes<E: serde::de::Error>(self, bytes: &[u8]) -> Result<PayloadBytes, E> {
                Ok(bytes.to_vec().into())
            }
        }
        if d.is_human_readable() { d.deserialize_str(Read) } else { d.deserialize_bytes(Read) }
    }
}

/// How a batch came to be: the locked blind batch, what it did in public, and the members' keys and releases that open its orders.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Sequencing {
    pub batch_wire_hex: String,
    pub lock_cert_hex: String,
    /// `book::PublicPart::to_bytes`: the public part whose inputs the batch names ([`crate::book::PublicPart::locked`]), with what the lock opened of them.
    pub public_hex: PayloadBytes,
    /// For each ticket, every member's key.
    pub ticket_keys: Vec<(u32, Vec<String>)>,
    pub releases: Vec<String>,
    /// Of the orders under slot encryption, when there are any: `slots::encode_part`.
    #[serde(default)]
    pub slot_part_hex: Option<String>,
    /// Where the lock opened something of the batch: the signatures of a quorum of the members that gave what opens it, under its inputs, and for each envelope what opens it
    /// (`tickets::Opening::to_bytes`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seal: Option<crate::anchor::SealWire>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tickets_hex: Vec<String>,
    /// What the members sign of the state after the batch, which each of them makes itself: [`After::to_bytes`](crate::again::After::to_bytes).
    pub after_hex: String,
}

impl Sequencing {
    /// The batch and its lock.
    pub fn locked(&self) -> Result<(BlindBatch, blind_seq::Certificate), String> {
        let raw = |s: &str| hex::decode(s).map_err(|e| e.to_string());
        Ok((decode_blind_batch(&raw(&self.batch_wire_hex)?).ok_or("not a batch")?, decode_blind_cert(&raw(&self.lock_cert_hex)?).ok_or("not a certificate")?))
    }
}

/// The batch of a block that is not empty: `core::Body`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BodyWire {
    pub batch_wire_hex: String,
    pub availability_wire_hex: PayloadBytes,
    pub public_hex: PayloadBytes,
    #[serde(default)]
    pub shows: crate::inputs::Shows,
}

/// The records of the notes that a batch made, by which their owners find them.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BatchNotes {
    /// Of the shielded account.
    pub pool: Vec<ShieldedRecordWire>,
    /// Of markets of claims, each with its market.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub markets: Vec<(Root, ShieldedRecordWire)>,
}

/// What the key of the faucet or of the house signed of a payment (`book::PublicItem`). The statement names the ledger's slot, so it is good in one batch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignedPay {
    /// The number of that batch.
    pub seq: u64,
    /// The randomness of the faucet's notes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed_hex: Option<String>,
    pub paid_hex: String,
}

/// Signed wishes have no report. On entering the view the member signs
/// one immutable report as well; it subsumes the wish on retransmission.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ViewWord {
    pub number: u64,
    pub view: u64,
    pub member: u32,
    pub report: Option<ViewReport>,
    pub signature_hex: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ViewReport {
    pub tip: Root,
    pub prior: Option<(Root, String)>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ViewProof {
    pub reports: Vec<ViewWord>,
    pub signature_hex: String,
}

/// Peer-to-peer protocol messages exchanged among `NodeCore` instances.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum WireMsg {
    /// A signed root and file hash, the file on demand, and signatures
    /// over the ordered set once a batch has selected it.
    SlotRegistration { offer: crate::slots::windows::Offer },
    FetchSlotRegistration { id: u32, seat: u32 },
    SlotRegistrationFile { offer: crate::slots::windows::Offer, file: PayloadBytes },
    SlotWindowSignature { id: u32, member: u32, signature_hex: String },
    /// A member's keys of the epoch that comes, or of this one when it was late with them: [`encode_registration`].
    MemberKeys {
        registration_hex: String,
    },
    /// A member's word of its keys of the next epoch's forced windows: [`crate::forced_windows::WindowRoot`].
    WindowRoot {
        word_hex: String,
    },
    /// The windows of L1's clock, each with the seats whose columns of it whoever asks does not have, of the keys of the vault's epoch `epoch` ([`crate::forced_windows::Columns`]).
    FetchWindowColumns {
        epoch: u64,
        lacks: Vec<(u64, Vec<u32>)>,
    },
    /// A member's key of a window of L1's clock (`tickets::encode_releases`): the window is over, and the ledger has taken in every sealed entry of it. Its log has it first.
    WindowKey {
        epoch: u64,
        window: u64,
        key_hex: String,
    },
    /// The bytes of the sealed entry `index` of L1's queue, for whoever has the state that names it and not the queue any more; and those bytes. The state has their digest.
    FetchSealedEntry {
        index: u64,
    },
    SealedEntry {
        index: u64,
        payload_hex: String,
    },
    /// Members' columns of windows, each with its window (`tickets::write_column`). Whoever has them hands them on: they are checked against the members' roots.
    WindowColumns {
        epoch: u64,
        columns: Vec<(u64, String)>,
    },
    StepKey {
        /// A member's word of its one-time key for the vault's next epoch ([`crate::quorum_seat::NextKey`]).
        word_hex: String,
    },
    /// Authenticated public-board message for non-interactive subset-activating Flow key dealing / resharing
    /// (`FLOWREG1`, `FLOWDL01`, `FLOWRS02`, `FLOWCMP1`, `FLOWANS1`, `FLOWESC1`, `FLOWWIT1`, `FLOWOK01`).
    FlowBoardPost {
        attempt_hex: String,
        post_wire_hex: String,
    },
    /// A member's word of its keys of a slab of tickets: [`crate::tickets::SlabKeys`].
    SlabKeys {
        registration_hex: String,
    },
    /// Who has a seat gives it to somebody: [`crate::seats::Gift`].
    SeatGiven {
        gift_hex: String,
    },
    /// A member's signature of the entry of `epoch`, which every node makes for itself of what L1 has ([`crate::terms::next_entry`]).
    HandoffSignature {
        epoch: u64,
        member: u32,
        signature_hex: String,
    },
    /// The hand-overs to the entries of `from` and those after it.
    FetchHandoffs {
        from: u64,
    },
    /// [`crate::terms::write_steps`].
    Handoffs {
        steps_hex: String,
    },
    /// Request a committee member's published `pqtr-sched` ticket key for `(lane, ticket)`.
    FetchTicketKey {
        lane_hex: String,
        ticket: u32,
    },
    TicketKeyReply {
        member: u32,
        key_wire_hex: String,
    },
    /// Sequencer proposes a `BlindBatch` for `(seq, round)`, optionally carrying a prior `valid_polka` certificate.
    ProposeBlind {
        lane_hex: String,
        batch_wire_hex: String,
        availability_wire_hex: String,
        valid_polka_hex: Option<String>,
        /// The public part that the batch names (`book::PublicPart::to_bytes` in hex), with nothing of it open. A member reads it before it votes: no batch is locked whose orders and envelopes
        /// a quorum has not checked.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        public_hex: Option<PayloadBytes>,
    },
    WakeView { number: u64, producer: u32, signature_hex: String },
    Wish { word: ViewWord },
    FetchViewPath { number: u64, tip: Root },
    /// A producer asks for votes, where there are many: for a block of number `number` or any that goes on from there, in the round `round`. It is the slot of the block. With the prevotes of
    /// a quorum for the block it may be a later slot.
    ProposeBlock {
        number: u64,
        round: u64,
        /// `core::Block::to_bytes`.
        block_hex: String,
        /// The batch of the block, where it is not empty.
        #[serde(default)]
        body: Option<BodyWire>,
        #[serde(default)]
        polka_hex: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<ViewProof>,
    },
    FetchBody {
        batch_root_hex: String,
    },
    /// A producer that was not given what pays an order asks the others how the locked batch `seq` with this root pays those of its sum.
    FetchFlowPaid {
        seq: u64,
        batch_root_hex: String,
    },
    /// `FlowPaid::to_bytes`, of a producer that opened the batch. It has the proof that the orders are paid by the clearing of their sum, and that is checked: nobody's word is taken for it.
    FlowPaidIs {
        seq: u64,
        batch_root_hex: String,
        paid_hex: HexBytes,
    },
    BatchBody {
        body: BodyWire,
    },
    /// A producer passes on an action: nobody knows who makes the next batch.
    GossipAction {
        action: MempoolAction,
        /// Of what the faucet or the house pays, which one node has the keys of.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        signed: Option<SignedPay>,
    },
    /// A lock, where there are many producers, with the block it was voted on: all blocks from the lock's number to that one are locked.
    LockedBlock {
        lock_cert_hex: String,
        block_hex: String,
        #[serde(default)]
        body: Option<BodyWire>,
    },
    /// A locked batch with what opened its orders under slot encryption, for a light client, which checks both. The orders are public once they are open.
    OpenedBatch {
        batch_wire_hex: String,
        lock_cert_hex: String,
        /// `None` where it had no such order.
        slot_part_hex: Option<String>,
    },
    FetchOpened {
        seq: u64,
    },
    /// Secrets of a slot that is settled, for the agents that wait for its draw: a tree's number, and [`agent::Opening::to_bytes`] of its one secret ([`crate::beacon::Beacon::take`]).
    AgentSecrets {
        slot: u64,
        secrets_hex: Vec<(u32, String)>,
    },
    /// The producers' stakes under a root that L1 had when an epoch began: place, key and stake of each.
    FetchStakes {
        root: Root,
    },
    Stakes {
        places: Vec<(u32, Root, u64)>,
    },
    /// A staker's signature of the statement that a block is certified: `core::finals::Signed::to_bytes`.
    SignedStatement {
        signed_hex: String,
    },
    /// The certificates from a statement's number on, for a node that lacks them.
    FetchStatements {
        from: u64,
    },
    /// Certified statements, one after another: `core::finals::Certified::to_bytes`.
    Statements {
        certified_hex: Vec<String>,
    },
    /// Two statements of one number that a staker signed: what costs it its stake.
    TwoStatements {
        signed_hex: Vec<String>,
    },
    /// A seal of an entry of the vault's log on L1 (`AnchorSeal::to_bytes`), and who signed it: keys and signatures. A watchtower that sees another of the same number with one of the same signers takes that
    /// one's stake. Whoever makes or takes such a seal sends it there.
    AnchorSigned {
        seal_hex: String,
        signers: Vec<(String, String)>,
    },
    /// Two blocks that a producer signed for one slot, without their proofs: what costs it its stake.
    TwoBlocks {
        blocks_hex: Vec<String>,
    },
    /// What a node lacks of the chain. The first number whose lock it has not seen is `from`; `have` are the roots of some of its blocks, the last first.
    FetchChain {
        from: u64,
        have: Vec<Root>,
    },
    /// Blocks one after another, and the locks up to the last of them.
    ChainBlocks {
        blocks_hex: Vec<String>,
        #[serde(default)]
        locks_hex: Vec<String>,
        /// Nobody can show the blocks before the first any more: begin at it.
        #[serde(default)]
        begins: bool,
    },
    /// Sequencer broadcasts a gathered `Phase::Prevote` quorum certificate (`polka`) to trigger `Precommit`.
    PolkaReached {
        polka_cert_hex: String,
    },
    /// Committee member casts a signed Tendermint `Vote` (`Prevote` or `Precommit`).
    CastVote {
        vote_wire_hex: String,
    },
    /// Sequencer (or peer) presents a `Phase::Precommit` lock certificate requesting `256 B` ticket cover seeds.
    RequestTicketRelease {
        batch_wire_hex: String,
        lock_cert_hex: String,
        /// The public part that the locked batch names (`book::PublicPart::to_bytes` in hex), where it has orders of a flow curve to sum or envelopes to open and nothing of them is opened: the lock
        /// opens them. A member gives its share of that sum and its keys of those tickets to whoever shows it the lock, whether it voted for the batch or not (Lean `LockOpens`).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        public_hex: Option<PayloadBytes>,
    },
    TicketReleaseReply {
        member: u32,
        seq: u64,
        round: u8,
        release_wire_hex: Option<String>,
        /// The keys of its seats of slot encryption, for a batch with such orders: `slots::encode_slot_keys`.
        #[serde(default)]
        slot_key_hex: Option<String>,
        /// The member's signature of the batch and all it gives for it (`slots::Given::message`). An answer without one counts for nothing.
        #[serde(default)]
        signature_hex: Option<String>,
        /// All the member's consecutive Flow seats, in order. Concatenate the fixed-width
        /// `FlowBatchShare::to_bytes` rows under one `Given` signature. The proof field
        /// concatenates one `FlowShareProof::to_bytes` per row in the same order (equal
        /// width within a window). A one-seat reply keeps both original encodings.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        flow_share_hex: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        flow_proof_hex: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        tickets_hex: Option<String>,
        /// Its signature of the batch's inputs (`anchor::AnchorVote::to_bytes`), which it gives with what opens them and for one batch a number: its log has it. The stake program takes the bond of a
        /// member that signs two.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        seal_vote_hex: Option<String>,
    },
    /// Sequencer broadcasts one round of the `(t, N)` zero-depth-leak clamped clearing MPC to the active threshold roster.
    ZeroLeakClearingRound {
        seq: u64,
        batch_root_hex: String,
        roster: Vec<u16>,
        slot_idx: u32,
        round: u16,
        incoming_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        public_hex: Option<PayloadBytes>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        batch_wire_hex: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        lock_cert_hex: Option<String>,
    },
    /// Committee member returns its signed masked reply for one round of zero-depth-leak clamped clearing MPC.
    ZeroLeakClearingReply {
        seq: u64,
        batch_root_hex: String,
        roster: Vec<u16>,
        slot_idx: u32,
        member: u32,
        round: u16,
        payload_hex: String,
        signature_hex: String,
    },
    /// Sequencer/Prover submits a proved `Settled` batch to Committee members for verification & L1 header signing.
    CertifySettledBatch {
        at_instance_hex: String,
        at_epoch: u64,
        at_seq: u64,
        at_inbox_chain_hex: String,
        inbox: u64,
        pre_state_hex: String,
        settled_wire_hex: PayloadBytes,
        /// The lock of the batch and what it opened to, from which a member makes the header again.
        sequencing: std::sync::Arc<Sequencing>,
    },
    HeaderSignatureReply {
        member: u32,
        seq: u64,
        header_bytes_hex: String,
        signature_hex: String,
        /// Of what `Sequencing::after_hex` says of the state after the batch.
        after_signature_hex: String,
        /// The member's one-time signature of the batch's settlement, where a proof carries the committee's word to the vault ([`crate::quorum_seat::settlement`]).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        settlement_signature_hex: Option<String>,
    },
    /// Both endpoints are logical header numbers, inclusive. The first
    /// must be the next header at the member's observed vault state.
    AskSpan {
        first: u64,
        last: u64,
    },
    SpanSigned {
        member: u32,
        first: u64,
        last: u64,
        signature_hex: String,
    },
    /// Sequencer publishes a certified batch header + ZODA DA strip + operator signature to Committee, Light Clients, and Watchtowers.
    PublishDaStrip {
        seq: u64,
        header_bytes_hex: String,
        cert_wire_hex: String,
        data_hex: PayloadBytes,
        availability_wire_hex: PayloadBytes,
        operator_sig_hex: String,
        /// [`After::to_bytes`](crate::again::After::to_bytes), which the members sign with the header, and their signatures.
        after_hex: String,
        after_cert_hex: String,
        /// Of the notes that the batch made.
        records: BatchNotes,
        /// [`Script::to_bytes`](crate::again::Script::to_bytes): what makes the state after the batch from the one before it. A member that has let go of it leaves it out.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        script_hex: Option<PayloadBytes>,
        /// What shows L1 the claims it leaves ([`crate::l1_shown::Shown`]).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        shown: Option<Shown>,
    },
    /// Light Client or permissionless Backup Prover samples DA for `seq` from a Committee member.
    SampleDa {
        seq: u64,
        include_full_data: bool,
    },
    DaSampleReply {
        seq: u64,
        header_bytes_hex: String,
        cert_wire_hex: String,
        availability_wire_hex: String,
        operator_sig_hex: String,
    },
    /// A node that cannot go on from the state it has asks for a batch past `above` whose state may be had whole ([`crate::again`]). It is answered with the published batch.
    FetchWhole {
        above: u64,
    },
    /// A part of the state before batch `seq`.
    FetchStatePart {
        seq: u64,
        part: u64,
    },
    /// The part, and the digests that show it under the root that the members signed.
    StatePart {
        seq: u64,
        part: u64,
        bytes_hex: String,
        path_hex: Vec<String>,
    },
    /// A member that caught up by a state asks for the certificate that a circuit in it was admitted by.
    FetchAdmission {
        floor_hex: String,
        circuit_hex: String,
    },
    AdmissionReply {
        statement_words: Vec<u64>,
        zolean_cert_hex: String,
    },
    /// Pre-confirmation promise gossip observed by Watchtowers.
    PreconfGossip {
        instance_hex: String,
        slot: u64,
        seq: u64,
        digest_hex: String,
        signature_hex: String,
    },
    /// A prover asks for something to prove. With `within`, for a proof of batches between those two.
    PollProverJob {
        prover_id: u32,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        within: Option<(u64, u64)>,
    },
    /// A prover that is at a long proof asks for one that a batch's members wait for, to make beside it. They sign nothing before that proof, and it takes a second where a name's takes minutes.
    PollBatchProof {
        prover_id: u32,
    },
    /// The prover is still at the job that the sequencer gave it last, so nobody else needs to make that proof.
    AtProverJob {
        prover_id: u32,
    },
    ProverJobAssigned {
        job: Option<ProverJob>,
    },
    /// A producer has the proof by which L1 settles the batches `first` to `last` at once, and settles them when L1 has come to the first. The other producers leave them to it for a while
    /// ([`crate::core`], `settlers`). It says so once more when L1 has `begun` to check the proof, which it may while it is at the batches before.
    Settles {
        first: u64,
        last: u64,
        #[serde(default)]
        begun: bool,
    },
    /// A producer has settled, and L1 waits for the batch `next` now. Whoever settles that one looks there at once. It goes by what it sees there and not by this.
    Settled {
        next: u64,
    },
    /// Prover Worker delivers a finished `BatchZk` or `L1Proof` back to Sequencer.
    SubmitProverOutput {
        output: ProverOutput,
    },
    /// What a member was given to have in a batch (`FocilInclusionList::to_bytes` in hex), with the actions; or a list that another member signed ([`crate::inclusion`]).
    InclusionList {
        list_hex: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        actions: Vec<MempoolAction>,
    },
    /// A member's key of a ticket that is used once ([`crate::tickets`]), with its path to the root of its slab. Whoever has it may show it: the root says whose it is. `of`: the seat
    /// whose key is asked for, where that is not who is asked. A member that is asked for another's key gives it if it has it, and asks that seat for it otherwise. So a maker of batches
    /// that a seat does not answer learns whether the members are answered, and they have asked before they vote on its word that the seat is silent
    /// ([`crate::book::PublicPart::tickets_without`]).
    FetchTicketColumn {
        #[serde(default)]
        slab: u32,
        ticket: u32,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        of: Option<u32>,
    },
    TicketColumn {
        #[serde(default)]
        slab: u32,
        ticket: u32,
        column_hex: String,
    },
    /// Who makes batches asks a member to sign that a ticket is the key `owner_hex`'s, for whoever asked for a ticket under that key ([`crate::tickets::Keys::give_to`]). A member signs
    /// for one key a ticket.
    LeaseTicket {
        #[serde(default)]
        slab: u32,
        ticket: u32,
        owner_hex: String,
    },
    /// A member's word that the seat `seat` has not sent it its key of the ticket ([`crate::tickets::silent_word`]), for a maker of batches that asked it for that key.
    SeatSilent {
        slab: u32,
        ticket: u32,
        seat: u32,
        member: u32,
        signature_hex: String,
    },
    /// The member's signature of that ([`panzk_zkvm::solana_squared::slot_encrypt::TicketName::lease_word`]).
    TicketLeased {
        #[serde(default)]
        slab: u32,
        ticket: u32,
        member: u32,
        owner_hex: String,
        signature_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        active_hex: Option<String>,
    },
    /// Sequencer/producer requests each committee member's erasure-free Gaussian preprocessing package for `pool`.
    TibePrepRequest {
        pool: u64,
    },
    /// Committee member returns its erasure-free `DealerPoolPackage` (`tibe::encode_prep_package`) for `pool`.
    TibePrep {
        member: u32,
        pool: u64,
        package_hex: String,
    },
    /// Sequencer presents the `> 2/3`-stake lock certificate + qualified preprocessing bundle to request post-lock `ω` pre-shares.
    TibeLockOmega {
        batch_wire_hex: String,
        lock_cert_hex: String,
        pool: u64,
        prep_bundle_hex: String,
    },
    /// Committee member returns signed post-lock `ω` pre-shares (`tibe::SignedOmega::to_bytes`).
    TibeOmegaReply {
        seq: u64,
        pool: u64,
        omega_wire_hex: String,
    },
    /// Sequencer broadcasts certified `ω` shares (`tibe::encode_w_cert`) to gather `Echo` quorum votes.
    TibeCertW {
        seq: u64,
        pool: u64,
        w_cert_hex: String,
    },
    /// Committee member returns signed `Echo` vote (`tibe::SignedEcho::to_bytes`) on verified challenge `w`.
    TibeEchoReply {
        seq: u64,
        pool: u64,
        echo_wire_hex: String,
    },
    /// Sequencer broadcasts `>= threshold` `Echo` quorum certificate (`tibe::encode_echo_cert`) to trigger `ζ` release.
    TibeEchoCert {
        seq: u64,
        pool: u64,
        echo_cert_hex: String,
    },
    /// Committee member returns signed `ζ` release shares (`tibe::SignedZeta::to_bytes`) after erasing the pool share.
    TibeZetaReply {
        seq: u64,
        pool: u64,
        zeta_wire_hex: String,
    },
}

impl WireMsg {
    /// A seal and its signers for the watchtowers.
    pub fn anchor_signed(seal: &dsig_solana_wire::finality::AnchorSeal, by: &[([u8; 32], [u8; 64])]) -> Self {
        WireMsg::AnchorSigned { seal_hex: hex::encode(seal.to_bytes()), signers: by.iter().map(|(k, s)| (hex::encode(k), hex::encode(s))).collect() }
    }
}

/// Horizontal Prover Worker assignment (`snark_worker` equivalent: single batch, `GF(2^192)` `BatchSpan`, or permissionless DA takeover).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ProverJob {
    /// The advice of one approved custody batch. Only its prover writes to the external verifier.
    Custody {
        job_id: u64,
        seq: u64,
        circuit: [u8; 32],
        verifier: [u8; 32],
        // Supplied exclusively by this worker's checked manifest after receipt.
        #[serde(skip)]
        local_verifiers: Vec<([u8; 32], [u8; 32])>,
        rotation: Option<crate::l1::clean::Rotation>,
        #[serde(with = "packed_bytes")]
        statement: Vec<u8>,
        #[serde(with = "packed_words")]
        arena: Vec<u64>,
        /// Where the last proof takes in the batches' own proofs: what those are made of. Then there is no arena, for it is made of them.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<crate::core::executions::Span>,
    },
    OffchainStepBatch {
        job_id: u64,
        seq: u64,
        at_instance_hex: String,
        at_epoch: u64,
        at_inbox_chain_hex: String,
        /// The chain's tip after the batch.
        at_tip_hex: String,
        /// The batches before it, as its header names them.
        at_trail_hex: String,
        /// The entries of L1's queue that the ledger had taken in before the batch, and its commitment then.
        inbox: u64,
        pre_state_hex: String,
        tape_wire_hex: String,
        /// What the batch publishes after its tape and the proof has only names of: the files of the programs that were deployed in it.
        #[serde(default)]
        beside_hex: String,
        claim_proofs_wire_hex: Vec<String>,
        deposits_wire: Vec<(String, u64)>,
        exits_wire: Vec<(String, u64)>,
    },
    L1TransparentSpan {
        job_id: u64,
        first_seq: u64,
        last_seq: u64,
        room_name: String,
        tape_wire_hex: String,
    },
    /// Prove a batch that settles with others, in a room of folds.
    Child {
        job_id: u64,
        seq: u64,
        room_name: String,
        tape_wire_hex: String,
        /// The claims that the proof takes in and does not leave, by their places, and what shows each ([`encode_claim_proof`]): the legs of ledgers inside, and those of a pool and its orders.
        #[serde(default)]
        inside: Vec<(u32, String)>,
        /// The digest of the vault's key of closings, when the batch may settle by its last closing alone. Then the answer is an [`ProverOutput::L1TransparentSpan`] under it where all fits
        /// one, and otherwise what it is without.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        closing_key: Option<String>,
    },
    /// One proof of two: of the batches from `first_seq` on, and of those from `mid_seq` to `last_seq`. It is folded further, or a root is made of it.
    Fold {
        job_id: u64,
        first_seq: u64,
        mid_seq: u64,
        last_seq: u64,
        /// Of each what it says ([`encode_told`]) and the proof ([`panzk_zkvm::solana_squared::step::fold::Child::to_bytes`]).
        #[serde(with = "packed_halves")]
        halves: [(Vec<u8>, Vec<u8>); 2],
    },
    /// The proof by which L1 settles the batches from `first_seq` to `last_seq` at once, under the key of roots with this digest: of what they did, and of the proof of that, as [`Self::Fold`] has them.
    Root {
        job_id: u64,
        first_seq: u64,
        last_seq: u64,
        root_key: String,
        told_hex: String,
        span_hex: String,
    },
    PermissionlessDaFallback {
        job_id: u64,
        seq: u64,
        room_name: String,
        inst: Root,
        pre_root: Root,
        header_bytes_hex: String,
        cert_wire_hex: String,
        published_da_hex: String,
        #[serde(with = "crossings")]
        deposits: Vec<Crossing>,
        #[serde(with = "crossings")]
        exits: Vec<Crossing>,
    },
}

impl ProverJob {
    pub fn id(&self) -> u64 {
        match self {
            Self::Custody { job_id, .. } => *job_id,
            Self::OffchainStepBatch { job_id, .. } | Self::L1TransparentSpan { job_id, .. } | Self::PermissionlessDaFallback { job_id, .. } | Self::Child { job_id, .. } | Self::Fold { job_id, .. } | Self::Root { job_id, .. } => *job_id,
        }
    }
}

/// Words as base64 of their bytes: a proof for L1 has thirty thousand.
mod packed_words {
    use base64::Engine as _;
    use base64::engine::general_purpose::STANDARD;
    use serde::{Deserialize as _, Deserializer, Serializer, de::Error as _};

    pub fn serialize<S: Serializer>(w: &[u64], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&STANDARD.encode(w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u64>, D::Error> {
        let b = STANDARD.decode(String::deserialize(d)?).map_err(D::Error::custom)?;
        let words = b.chunks_exact(8);
        if !words.remainder().is_empty() {
            return Err(D::Error::custom("not whole words"));
        }
        Ok(words.map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes"))).collect())
    }
}

/// Bytes as base64: a proof that is folded has 330,000.
mod packed_bytes {
    use base64::Engine as _;
    use base64::engine::general_purpose::STANDARD;
    use serde::{Deserialize as _, Deserializer, Serializer, de::Error as _};

    pub fn serialize<S: Serializer>(b: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&STANDARD.encode(b))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        STANDARD.decode(String::deserialize(d)?).map_err(D::Error::custom)
    }
}

mod packed_halves {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    struct Half(#[serde(with = "super::packed_bytes")] Vec<u8>, #[serde(with = "super::packed_bytes")] Vec<u8>);

    pub fn serialize<S: Serializer>(h: &[(Vec<u8>, Vec<u8>); 2], s: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct BorrowedHalf<'a>(
            #[serde(serialize_with = "super::packed_bytes::serialize")] &'a [u8],
            #[serde(serialize_with = "super::packed_bytes::serialize")] &'a [u8],
        );
        h.each_ref().map(|(a, b)| BorrowedHalf(a, b)).serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[(Vec<u8>, Vec<u8>); 2], D::Error> {
        Ok(<[Half; 2]>::deserialize(d)?.map(|h| (h.0, h.1)))
    }
}

/// What batches did, for who folds their proofs.
pub fn encode_told(t: &Told) -> Vec<u8> {
    let mut w = BinWriter::new();
    [&t.inst, &t.pre, &t.post].into_iter().for_each(|r| w.root(r));
    w.u64(t.acts);
    w.u32(t.claims.len() as u32);
    t.claims.iter().for_each(|c| w.root(c));
    for l in [&t.deposits, &t.exits] {
        w.u32(l.len() as u32);
        l.iter().for_each(|x| w.fixed(&x.to_bytes()));
    }
    w.finish()
}

pub fn decode_told(b: &[u8]) -> Option<Told> {
    let mut r = BinReader::new(b);
    let (inst, pre, post, acts) = (r.root()?, r.root()?, r.root()?, r.u64()?);
    let claims = (0..r.u32()?).map(|_| r.root()).collect::<Option<_>>()?;
    let mut list = || (0..r.u32()?).map(|_| Some(Crossing::from_bytes(&r.fixed()?))).collect::<Option<Vec<_>>>();
    let (deposits, exits) = (list()?, list()?);
    r.is_empty().then_some(Told { inst, pre, post, acts, claims, deposits, exits })
}

/// Completed proof returned by a `Prover` worker.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ProverOutput {
    /// Local to the prover. A peer can never supply a proof to be uploaded at our expense.
    #[serde(skip)]
    Custody { job_id: u64, frame: crate::l1::clean::Frame, proof: crate::l1::last_proof::LastProof },
    OffchainStepBatch {
        job_id: u64,
        prover_id: u32,
        seq: u64,
        settled_wire_hex: String,
    },
    L1TransparentSpan {
        job_id: u64,
        prover_id: u32,
        first_seq: u64,
        last_seq: u64,
        /// The digest of the key it is under. The key is the room's, and whoever takes the proof has it.
        key_hex: String,
        #[serde(with = "packed_words")]
        proof_words: Vec<u64>,
        post_root: Root,
        #[serde(with = "crossings")]
        deposits: Vec<Crossing>,
        #[serde(with = "crossings")]
        exits: Vec<Crossing>,
    },
    /// A proof of the batches `first_seq` to `last_seq` that is folded: of one, or of two proofs of which the second begins at `mid_seq`.
    Folded {
        job_id: u64,
        prover_id: u32,
        first_seq: u64,
        mid_seq: u64,
        last_seq: u64,
        #[serde(with = "packed_bytes")]
        child: Vec<u8>,
    },
    PermissionlessSettledOnL1 {
        job_id: u64,
        prover_id: u32,
        seq: u64,
        l1_units: u64,
    },
}

/// Client/Operator HTTP & JSON-RPC requests handled by `NodeCore`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "method", rename_all = "snake_case")]
pub enum RpcRequest {
    Health,
    Status,
    /// `GET /network` (`Solana² Cipherclerk` network descriptor).
    GetNetwork,
    /// `GET /state` (`Solana²` Web Desk & Cipherclerk shielded state + `Package` light header).
    GetDeskState,
    /// `GET /state?leaves=<n>&spent=<n>&records=<n>`: the same without that many of the first commitments, nullifiers and payments of the shielded account. These
    /// lists only grow, so a wallet that has read them once asks for the rest.
    GetDeskStateSince { leaves: usize, spent: usize, records: usize },
    /// `GET /light/notes?leaves=<n>&spent=<n>&records=<n>`: the public history of the account of private notes, without that much of each list's beginning
    /// ([`crate::note_history`]), and in a frozen vault that of the state it ended in.
    GetNoteHistory { had: [usize; 3] },
    /// `POST /quote { sell, amount }`.
    QuoteAmm { sell: bool, amount: u64 },
    /// `GET /agents/brain/<key>`: the circuit and the run order of a brain of agents.
    GetAgentBrain { key_hex: String },
    /// `GET /agents/beacon/<slot>`: what opens a slot for the episodes that wait for it, once enough members gave out their secrets ([`crate::beacon`]).
    GetAgentBeacon { slot: u64 },
    /// `GET /claims`: live claims markets, keyless `ScoringDealer` Q62 hull quotes & NURBS density, and polytope margin covers.
    GetClaims,
    /// `GET /solana/programs`: the Solana programs that were deployed on the ledger, and what one costs.
    GetDeployments,
    /// `GET /solana/programs/<address>`: one of them, with its file.
    GetDeployment { address: Root },
    /// `GET /chains`: what the network follows of other chains.
    GetChains,
    /// The other venues, and what an order there would come to.
    GetLaunchpad,
    PrepareLaunchpad { ask: crate::book::launchpad::Ask },
    GetMarkets,
    QuoteMarket { of: crate::markets::MarketQuote },
    /// Submit any [`MempoolAction`] to the Sequencer / Gateway.
    SubmitAction { action: MempoolAction },
    /// `POST /focil`: give an action to a member of the committee, which has the sequencer take it in ([`crate::inclusion`]).
    ListAction { action: MempoolAction },
    /// Fetch published ticket keys for `(seq, round, ticket)` across all committee members so clients can `blind_seq::seal`.
    GetTicketKeys { seq: u64, round: u8, ticket: u32 },
    /// The members' keys of slot encryption for the next batch, each with its path to the member's root in the manifest.
    GetSlotColumns,
    /// `GET /forced-windows?window=<n>`: the keys of the vault's epoch that a sealed entry of L1's queue is sealed to, and the members' columns of that window as this node has them; the window of now
    /// without a number. Any member answers, so whoever the sequencer refuses asks another. The vault has the keys' hash, and the columns are checked against them.
    GetWindowColumns { window: Option<u64> },
    /// A read-only quote. For a sealed order bytes is its ciphertext length.
    FeeQuote { bytes: u64, trace_bits: u64, tip: u64, risk: Option<u64>, sealed: bool },
    /// `GET /ggm/ticket?owner=<key>`: a ticket that nobody else is given, with the members' keys of it and their word that it is the key `owner_hex`'s, which whoever asks made for this
    /// ticket alone ([`crate::tickets::Tickets::told_to`]). The envelope under it is signed with that key, and nothing else is opened under the ticket.
    GetTicket {
        #[serde(default)]
        owner_hex: String,
    },
    /// Fetch verified `step::settle::LightProof` (handoffs + header + committee cert + 144 B ZODA sample + Merkle `Opening`) for `account_key`.
    GetAccountLightProof { account_key: Root },
    /// `POST /messages/check`: what a message for a program would do if it were the next entry of the vault's queue, or why no batch could take it in.
    CheckMessage { message_hex: String, #[serde(default)] lamports: u64 },
    /// `GET /messages/<entry>`: whether an entry of the vault's queue waits, is in a batch, or is settled.
    GetMessage { entry: u64 },
    /// A VK account in the last ledger whose root the vault accepted.
    GetProgram { account_key: Root, tx: Option<Root> },
    /// `GET /child/<number>`: a child of this ledger with all of its state ([`crate::child::Kept::told`]).
    GetChild { child: u32 },
    /// A ledger inside this one, by the accounts that lead to it.
    GetLedger { path: Vec<Root> },
    /// `GET /light/certified/<number>/<account>`: a statement of the stakers with its certificate, and the account in the state that it is of. Whoever is in a step across
    /// instances keeps these from the step's beginning on: they are what it shows the others.
    GetCertifiedAccount { number: u64, account_key: Root },
    /// `GET /light/batch/<seq>`: a certified batch with what it pays, for the calls on L1 that claim it.
    GetBatch { seq: u64 },
    /// `GET /names`: the directory's root and letters' chain, with the account whose state they are, shown as by [`RpcRequest::GetAccountLightProof`].
    /// With `whole`, the directory too.
    GetNames { whole: bool },
    /// `GET /studio`: the studio's commitment, with the account whose state it is in. With `whole`, its pieces too.
    GetStudio { whole: bool },
    /// `GET /credentials`: what the doors of this ledger ask ([`crate::doors`]); null where it has none. Or the issuer's list, the association sets, whom the faucet owes for a tag,
    /// or what the issuer goes on from.
    GetDoors { what: DoorsQuery },
    /// What the identity of an account asks of a verifier, and whether the certificate shows it. Changes nothing. With no address the identity is a wallet's.
    /// `over` has the programs of an improvement on the verifier in force ([`agile::translation_bytes`]) and their certificate.
    JudgeVerifier {
        address_hex: Option<String>,
        verifier_hex: String,
        zolean_cert_hex: String,
        /// The programs of an improvement, its finder, and the certificate that names them.
        over: Option<[String; 3]>,
    },
    /// What the statement of an improvement asks of a circuit offered to a contract, and whether the certificate shows it. Changes nothing.
    JudgeImprovement {
        address_hex: String,
        next_circuit_code_hex: String,
        zolean_cert_hex: String,
    },
    /// `GET /pool/buckets?from=<epoch>&to=<epoch>`: the shielded account's nullifiers by the epochs they were spent in, for wallets that keep up
    /// with it by whole epochs and name no note ([`panzk_zkvm::solana_squared::global_nullifiers::GlobalSync`]).
    GetPoolBuckets { from: u64, to: u64 },
    /// Submit an observed `Preconf` directly to a Watchtower.
    ReportPreconf { instance_hex: String, slot: u64, seq: u64, digest_hex: String, signature_hex: String },
    /// Peer protocol message tunnelled over `POST /peer`.
    PeerMessage { from: PeerId, msg: WireMsg },
}

/// What of the doors.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DoorsQuery {
    All,
    Tree,
    Claim { tag_hex: String },
    Issued,
}

/// Deterministic RPC reply produced by `NodeCore`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum RpcResponse {
    Ok(serde_json::Value),
    Err(String),
}

/// Real-time WebSocket event pushed on `/ws`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum WsEvent {
    PreconfIssued(PreconfReceipt),
    BlindBatchLocked { seq: u64, round: u8, blind_root_hex: String, tickets: Vec<u32> },
    BatchCertified { seq: u64, post_state_hex: String, zoda_hex: String },
    /// The batches `first_seq` to `seq`, by one settlement.
    BatchSettledOnL1 { first_seq: u64, seq: u64, l1_slot: u64, units: u64 },
    WatchtowerAlert { kind: String, detail: String },
}

pub fn decode_ticket_key(b: &[u8]) -> Option<PublishedTicketKey> {
    PublishedTicketKey::decode(b).ok()
}

pub fn encode_ticket_key(k: &PublishedTicketKey) -> Result<Vec<u8>, String> {
    k.encode().map_err(|e| format!("{e:?}"))
}

pub fn decode_ticket_release(b: &[u8]) -> Option<TicketRelease> {
    TicketRelease::decode(b).ok()
}

pub fn encode_ticket_release(r: &TicketRelease) -> Result<Vec<u8>, String> {
    r.encode().map_err(|e| format!("{e:?}"))
}

/// Entries and exits as hex, each its bytes.
mod crossings {
    use super::Crossing;
    use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};

    pub fn serialize<S: Serializer>(l: &[Crossing], s: S) -> Result<S::Ok, S::Error> {
        l.iter().map(|x| hex::encode(x.to_bytes())).collect::<Vec<_>>().serialize(s)
    }

    pub fn deserialize<'d, D: Deserializer<'d>>(d: D) -> Result<Vec<Crossing>, D::Error> {
        let l = Vec::<String>::deserialize(d)?;
        l.iter().map(|x| crate::config::decode_hex_exact("a crossing", x).map(|b| Crossing::from_bytes(&b)).map_err(D::Error::custom)).collect()
    }
}
