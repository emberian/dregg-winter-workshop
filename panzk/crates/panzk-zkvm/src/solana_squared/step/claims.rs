// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a batch's proof leaves to be checked, and what shows it (Lean `Discharge`).
//!
//! A [`Claim`] is a statement, whole. The proof commits to the digests of a batch's claims in order, so a receiver that holds the
//! statements knows none is left out. A [`ClaimBundle`] has one proof a claim, of the kinds [`super::super::evidence`] knows:
//!
//! * [`Claim::Evidence`]: the Solana accounts a transaction wrote. The proof is a [`SolanaProof`] of a message: conservation steps of
//!   the built-in programs, or runs of deployed bytecode (Lean `callBook`, `settles_with_callbook`), or the message alone, which the receiver
//!   runs again: that is what a network of `solana-squared-node` shows its members;
//! * [`Claim::Leg`]: a leg under a key the program does not read. An Ed25519 key, a program's circuit with its owner's signature, or a
//!   wallet of ML-DSA-65 devices, whose signatures are in the bundle or in one [`Aggregate`] of all of them; or a move of a
//!   withdrawal gate with its language model's receipt ([`qwen_gate`](super::super::qwen_gate)); or the orders one pool took, with a
//!   leg by its order of each owner ([`fission`](super::super::fission));
//! * [`Claim::Consent`] and [`Claim::Floor`]: the present key agrees to an account's next one, and the next one refines its floor.
//!
//! **A message is done once.** The program knows a transaction by a digest of a salt, its exits and the accounts it touches, in an
//! order its maker picks. For a message the salt is the message's digest ([`message_salt`]) and all the rest is read off the
//! message: which accounts, in its own order. With any choice left, one message would have two digests and could be done twice.

use dsig_solana_wire::ledger_run::Crossing;
use super::super::evidence::{
    Aside, Chain, Exit, Form, Marks, Proof, SolanaProof, StepChain, Stripped, Verifier, Walked, World, exits_of, ledger_accounts, message_accounts, signers_of, step_account_of,
    step_consent, tx_digest,
};
use super::super::evm_vk_account::BatchMemo;
use super::super::pq_wallet::{Aggregate, SigClaim};
use super::super::shielded_amm::hiding::HidingAccounts;
use super::super::{Account, Backend, Delta, Digest, Key, LegStatement, NATIVE, SvmStatement, solana_key};
use super::{Moves, Root, StepLeg, Transaction, chain, narrow, record, short, tx_of, wide};
use crate::checked;
use crate::solana_slot::account_proof::AccountInfoSnapshot;

/// One thing a transaction did, as its evidence states it (Lean `EvItem`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvItem {
    Write { key: Root, old: Option<Account>, new: Account },
    Call { key: Root, commitment: Root, moves: Moves },
    Exit(Crossing),
    /// Tokens of the layer above left, of this asset.
    Sent(Crossing, u64),
    /// An entry of the queue ordered the message, and nobody signed it here (Lean `EvItem.posted`): first, if it is there.
    Posted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    Leg { tx: Root, key: Root, commitment: Root, moves: Moves, before: Root, vk: Root, nonce: u64, slot: u64 },
    Consent { vk: Root, key: Root, next: Root, nonce: u64 },
    Floor { floor: Root, vk: Root },
    Evidence { tx: Root, slot: u64, fee: u64, items: Vec<EvItem> },
    /// In the state with this root the entry for `to` that carries `what` does not stay: by its kind, a message that does not run or an account that cannot be let in
    /// (Lean `stuckOf`).
    Stuck { root: Root, to: Root, what: Root, lamports: u64, kind: u64 },
}

/// The digest a change of key is done under (Lean `handoverOf`).
pub fn handover(key: &Root, next: &Root, nonce: u64) -> Root {
    chain(&[*key, *next, [3, nonce, 0, 0]])
}

impl Claim {
    /// The blocks of its digest (Lean `legOf`, `consentOf`, `floorOf`, `evBlocks`), for the instance `inst`. `None` for an account
    /// the program does not keep.
    fn blocks(&self, inst: &Root) -> Option<Vec<Root>> {
        Some(match self {
            Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } => {
                vec![*tx, *key, *commitment, moves.words(), *before, *vk, *inst, [1, *nonce, *slot, 0]]
            }
            Claim::Consent { vk, key, next, nonce } => vec![*vk, handover(key, next, *nonce), [4, 0, 0, 0]],
            Claim::Floor { floor, vk } => vec![*floor, *vk, [5, 0, 0, 0]],
            Claim::Evidence { tx, slot, fee, items } => {
                let leaf = |k: &Root, a: &Account| Some(chain(&record(k, a).filter(|_| a.as_vk().is_none())?));
                let mut l = vec![*tx];
                for i in items {
                    l.extend(match i {
                        EvItem::Write { key, old, new } => {
                            let old = old.as_ref().map_or(Some(super::ZERO), |a| leaf(key, a))?;
                            [[6, 0, 0, 0], chain(&[old, leaf(key, new)?])]
                        }
                        EvItem::Call { key, commitment, moves } => [[7, 0, 0, 0], chain(&[*tx, *key, *commitment, moves.words()])],
                        EvItem::Exit(x) => {
                            l.extend([[8, x.n, x.kind, 0], x.to, x.data]);
                            continue;
                        }
                        EvItem::Sent(x, a) => {
                            l.extend([[20, x.n, x.kind, *a], x.to, x.data]);
                            continue;
                        }
                        EvItem::Posted => {
                            l.push([10, 0, 0, 0]);
                            continue;
                        }
                    });
                }
                l.push([9, *fee, *slot, 0]);
                l
            }
            Claim::Stuck { root, to, what, lamports, kind } => dsig_solana_wire::claim_run::stuck::blocks(root, to, what, *lamports, *kind).to_vec(),
        })
    }

    pub fn digest(&self, inst: &Root) -> Option<Root> {
        self.blocks(inst).map(|b| chain(&b))
    }
}

/// What shows a batch's claims.
#[derive(Clone, Debug, Default)]
pub struct ClaimBundle {
    /// One a claim, in their order.
    pub proofs: Vec<Proof>,
    /// One proof of the signatures the stripped legs among them do not carry.
    pub pq: Option<Aggregate>,
}

fn deltas_of(m: &Moves) -> Vec<Delta> {
    let mut d = vec![Delta { asset: NATIVE, delta: m.lamports }];
    if m.asset != NATIVE {
        d.push(Delta { asset: m.asset, delta: m.amount });
    }
    d
}

/// The statement of a leg of an account under `vk` in the instance `inst`, in the program's blocks (Lean `legOf`).
pub(in super::super) fn leg_blocks(inst: &Root, vk: &Digest, st: &LegStatement) -> [Root; 8] {
    let lamports = st.deltas.first().map_or(0, |d| d.delta);
    let (asset, amount) = st.deltas.get(1).map_or((NATIVE, 0), |d| (d.asset, d.delta));
    [short(&st.tx), short(&st.key), short(&st.after), Moves { lamports, asset, amount }.words(), short(&st.before), short(vk), *inst, [1, st.nonce, st.slot, 0]]
}

/// What the holder of the key `vk` signs of a leg's statement: the digest the program makes of it, which names the instance.
pub(in super::super) fn leg_usage(inst: &Root, vk: &Digest, st: &LegStatement) -> Digest {
    wide(&chain(&leg_blocks(inst, vk, st)))
}

/// What the holder of a leg's key signs, of the leg's claim.
pub(super) fn leg_usage_of(inst: &Root, leg: &Claim) -> Option<Digest> {
    leg.digest(inst).map(|d| wide(&d))
}

/// The salt of a message's transaction.
pub fn message_salt(message: &[u8]) -> Root {
    short(&tx_digest(message))
}

fn exit_roots(exits: &[Exit]) -> Vec<Crossing> {
    exits.iter().map(Exit::crossing).collect()
}

/// The transaction of `message` where `called` are the accounts with a leg: its digest, and the accounts it writes in order.
fn read_message(chain: &Chain, message: &[u8], called: &[Key]) -> Result<(Root, Vec<[u8; 32]>), String> {
    let named: Vec<Key> = message_accounts(message)?.iter().map(solana_key).collect();
    // The legs are the message's accounts, each once, as it orders them.
    if !named.iter().filter(|k| called.contains(k)).eq(called) {
        return Err("the legs are not the message's accounts in its order".into());
    }
    let writes = ledger_accounts(chain, message, called)?;
    let keys = writes.iter().map(solana_key).chain(called.iter().copied()).map(|k| short(&k));
    Ok((tx_of(&message_salt(message), &exit_roots(&exits_of(message)?), keys), writes))
}

/// The digest of the transaction of `message` in which the accounts `called` have legs, in the message's order.
pub fn message_tx(chain: &Chain, message: &[u8], called: &[Root]) -> Result<Root, String> {
    read_message(chain, message, &called.iter().map(wide).collect::<Vec<_>>()).map(|r| r.0)
}

/// Make the transaction of `message` and the proof of its evidence. `before` are the Solana accounts it names that are there; the
/// legs are of the accounts of keys it names. `aside` has the numbers of the accounts that came down, and the data of those that come back up. The accounts after are returned too.
pub fn solana_transaction(
    chain: &Chain, message: Vec<u8>, signatures: Vec<[u8; 64]>, before: Vec<AccountInfoSnapshot>, aside: &Aside, legs: Vec<StepLeg>, seed: [u8; 32],
) -> Result<(Transaction, Proof, Vec<AccountInfoSnapshot>), String> {
    let make = |m, named: &[_], before, aside: &_, calls: &[_]| SolanaProof::prove(chain, m, signatures, named, before, aside, calls, seed);
    transaction_of(chain, message, before, aside, legs, make).map(|(t, p, w)| (t, p, w.after))
}

/// The same with evidence that whoever gets it checks by running the message itself, and all that the message did.
pub fn solana_run(
    chain: &Chain, message: Vec<u8>, signatures: Vec<[u8; 64]>, before: Vec<AccountInfoSnapshot>, aside: &Aside, legs: Vec<StepLeg>,
) -> Result<(Transaction, Proof, Walked), String> {
    transaction_of(chain, message, before, aside, legs, |m, named, before, aside, calls| SolanaProof::run(chain, m, signatures, named, before, aside, calls))
}

fn transaction_of(
    chain: &Chain, message: Vec<u8>, before: Vec<AccountInfoSnapshot>, aside: &Aside, legs: Vec<StepLeg>,
    make: impl FnOnce(Vec<u8>, &[[u8; 32]], Vec<AccountInfoSnapshot>, &Aside, &[(Key, Vec<Delta>)]) -> Result<(SolanaProof, Walked), String>,
) -> Result<(Transaction, Proof, Walked), String> {
    let calls: Vec<(Key, Vec<Delta>)> = legs.iter().map(|g| (wide(&g.key), deltas_of(&g.moves))).collect();
    let (_, named) = read_message(chain, &message, &calls.iter().map(|c| c.0).collect::<Vec<_>>())?;
    let (salt, exits) = (message_salt(&message), exit_roots(&exits_of(&message)?));
    let marks: Marks = aside.marks.iter().filter(|m| before.iter().any(|b| b.pubkey == *m.0)).map(|m| (*m.0, *m.1)).collect();
    let (proof, w) = make(message, &named, before, &Aside { marks, brought: aside.brought.clone() }, &calls)?;
    let writes = w.after.iter().map(|a| Ok((short(&solana_key(&a.pubkey)), step_account_of(a, &w.marks)?))).collect::<Result<_, String>>()?;
    Ok((Transaction { salt, writes, legs, exits, fee: w.fee }, Proof::Solana(Box::new(proof)), w))
}

/// Check the evidence of a transaction's writes.
fn check_evidence(chain: &Chain, tx: &Root, slot: u64, fee: u64, items: &[EvItem], p: &SolanaProof) -> Result<(), String> {
    check_execution(chain, tx, slot, fee, items, p, None)
}

/// Check an ordered V3 execution after the vault authenticated its signer.
/// The raw message, the entry digest, and the transaction must all agree.
pub fn check_posted(
    chain: &Chain,
    entry: &dsig_solana_wire::bridge_vault::InboxRecordV3,
    claim: &Claim,
    proof: &SolanaProof,
) -> Result<(), String> {
    use dsig_solana_wire::{bridge_vault as vault, claim_run::dg, keccak::HostKeccak256};
    let Claim::Evidence { tx, slot, fee, items } = claim else {
        return Err("expected program evidence".into());
    };
    let signers = vault::message_signers(&proof.message).ok_or("malformed posted message")?;
    if entry.mint != [0; 32]
        || entry.kind != vault::INBOX_KIND_FORCED_PUBLIC_TX
        || signers != [entry.l2_recipient]
        || vault::inbox_payload_hash_v3(&HostKeccak256, &proof.message) != entry.payload_hash
        || proof.steps.is_none()
        || proof.runs.is_empty()
    {
        return Err("execution is not the posted program message".into());
    }
    check_execution(chain, tx, *slot, *fee, items, proof, Some(dg(&entry.payload_hash)))
}

/// An ordered V3 message has the payload hash from the verified inbox, not
/// the salt of a legacy bridge POST. Keep the two receivers disjoint.
pub(super) fn check_execution(chain: &Chain, tx: &Root, slot: u64, fee: u64, items: &[EvItem], p: &SolanaProof, posted: Option<Root>) -> Result<(), String> {
    let (mut before, mut after, mut calls, mut exits) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for i in items {
        match i {
            EvItem::Write { key, old, new } => {
                before.push((wide(key), old.clone()));
                after.push((wide(key), new.clone()));
            }
            EvItem::Call { key, commitment, moves } => calls.push((wide(key), wide(commitment), deltas_of(moves))),
            EvItem::Exit(x) | EvItem::Sent(x, _) => exits.push(*x),
            EvItem::Posted => {}
        }
    }
    let (of, writes) = read_message(chain, &p.message, &calls.iter().map(|c| c.0).collect::<Vec<_>>())?;
    let of = match posted {
        None => of,
        Some(salt) if items.first() == Some(&EvItem::Posted) && calls.is_empty() =>
            tx_of(&salt, &exit_roots(&exits_of(&p.message)?), writes.iter().map(solana_key).map(|k| short(&k))),
        Some(_) => return Err("expected an ordered execution without external legs".into()),
    };
    if of != *tx {
        return Err("another transaction".into());
    }
    if !writes.iter().map(solana_key).eq(after.iter().map(|w| w.0)) {
        return Err("the writes are not the message's accounts in its order".into());
    }
    if exits != exit_roots(&exits_of(&p.message)?) {
        return Err("the exits are not the message's".into());
    }
    let exits = exits.iter().map(|e| (NATIVE, e.n)).collect();
    p.verify_as(chain, &SvmStatement { tx: tx_digest(&p.message), slot, before, after, calls, exits, fee }, &|a, marks| step_account_of(a, marks), items.first() == Some(&EvItem::Posted))
}

fn check(v: &Verifier<'_>, solana: Option<&Chain>, claim: &Claim, p: &Proof, rights: Option<&super::StepRightsBook>) -> Result<(), String> {
    let ok = match claim {
        Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } => {
            let mut st = LegStatement {
                tx: wide(tx),
                key: wide(key),
                nonce: *nonce,
                slot: *slot,
                before: wide(before),
                after: wide(commitment),
                deltas: deltas_of(moves),
            };
            if let Some(book) = rights {
                book.extend(&mut st.deltas)?;
                match p {
                    Proof::Signed { desc: super::super::evidence::VkDesc::Signer(pk), signature } => {
                        let Form::Step(of) = v.form else { return Err("not a step ledger".into()) };
                        let msg = book.message(&of.instance(), claim).ok_or("a bearer signature")?;
                        if *vk != vk_of(&super::super::evidence::VkDesc::Signer(*pk))
                            || !super::super::operator::signed_by(pk, &msg, signature) {
                            return Err("the bearer's signature".into());
                        }
                        v.orders.signs(st.tx, st.key);
                        return Ok(());
                    }
                    Proof::DarkLadder(p) if *vk == short(&p.key.bearer_vk()) => {}
                    Proof::PolytopeCover(p) if *vk == short(&p.bearer_vk()) => {}
                    Proof::ScoringDealer(_) | Proof::AutopoieticVenue(_) | Proof::Shielded(_) => {}
                    _ => return Err("this key does not authorize bearer changes".into()),
                }
            }
            v.leg(&wide(vk), &st, p)
        }
        Claim::Consent { vk, key, next, nonce } => {
            v.handover(&wide(vk), &wide(&handover(key, next, *nonce)), &wide(key), *nonce, &wide(next), p)
        }
        Claim::Floor { floor, vk } => v.floor(&wide(floor), &wide(vk), Some(p)),
        Claim::Evidence { tx, slot, fee, items } => {
            let Proof::Solana(p) = p else { return Err("not a Solana transaction's proof".into()) };
            let chain = solana.ok_or("evidence of writes for a ledger that runs no Solana programs")?;
            check_evidence(chain, tx, *slot, *fee, items, p)?;
            signers_of(&p.message)?.into_iter().for_each(|k| v.orders.signs(wide(tx), k));
            return Ok(());
        }
        Claim::Stuck { .. } => return Err("a call that does not run is shown by a run".into()),
    };
    if ok { Ok(()) } else { Err(v.why.take().unwrap_or_else(|| "a key's consent".into())) }
}

/// The signatures the stripped legs of a bundle leave to its aggregate, once every claim is shown. While a proof waits for its check that is not known ([`checked::pending`]): a claim that fails then may fail
/// for want of what the proof admits, and the ones after it are asked all the same, so that whatever waits is found at once.
pub fn stripped(world: &World, of: &StepChain, claims: &[Claim], proofs: &[Proof]) -> Result<Vec<SigClaim>, String> {
    stripped_in_draft(world, of, claims, proofs, None)
}

/// [`stripped`] with the draft's cache of pure WETH9 slab checks. All claims,
/// including the surrounding EVM leg, still pass through the normal verifier.
pub fn stripped_in_draft(
    world: &World, of: &StepChain, claims: &[Claim], proofs: &[Proof], memo: Option<&BatchMemo>,
) -> Result<Vec<SigClaim>, String> {
    collect_claims(world, of, claims, proofs, memo).map(|(left, _)| left)
}

fn collect_claims(world: &World, of: &StepChain, claims: &[Claim], proofs: &[Proof], memo: Option<&BatchMemo>) -> Result<(Vec<SigClaim>, HidingAccounts), String> {
    if claims.len() != proofs.len() {
        return Err(format!("{} proofs of {} claims", proofs.len(), claims.len()));
    }
    let solana = of.solana.as_ref().map(|d| world.chains.get(d).ok_or("a Solana configuration this receiver does not know")).transpose()?;
    if solana.is_some_and(|c| c.id != of.id) {
        return Err("a Solana configuration of another instance".into());
    }
    if let Some(d) = &of.floors {
        let c = world.checkers.get(d).ok_or("a checker of floors this receiver does not know")?;
        if world.floors.as_ref().is_some_and(|f| f.borrow().interface().digest() != c.interface()) {
            return Err("a checker of floors of another interface".into());
        }
    }
    let mut v = Verifier::of(world, Form::Step(of), Stripped::Collect(Default::default()));
    v.batches = memo;
    let rights = super::rights::checked(solana, claims, proofs)?;
    let mut fill_end = 0;
    let mut group_end = 0;
    for (i, (c, p)) in claims.iter().zip(proofs).enumerate() {
        let shown = match (c, p) {
            (Claim::Stuck { .. }, Proof::Stuck(p)) => super::l1_claims::stuck_holds(world, of, c, p),
            (_, Proof::PolytopeSettle(release)) if !rights.contains_key(&i) => release.check(&of.instance(), &claims[i..], &proofs[i..]),
            (_, Proof::RootPayment(_) | Proof::RootClearing(_)) => {
                if rights.contains_key(&i) { return Err("a root clearing cannot move bearer rights".into()); }
                if i >= group_end {
                    let shape = world.root_clearing.ok_or("no registered root clearing")?;
                    let n = proofs[i..].iter().take_while(|x| matches!(x, Proof::RootPayment(_))).count();
                    let Some(Proof::RootClearing(report)) = proofs.get(i+n) else { return Err("missing clearing receipt".into()) };
                    let signatures: Vec<_> = proofs[i..i+n].iter().filter_map(|p| match p {
                        Proof::RootPayment(s) => Some((**s).clone()),
                        _ => None,
                    }).collect();
                    let group = report.group(shape, &claims[i+n], n)?;
                    report.check_registered()?;
                    group.verify(&of.instance(), &claims[i..i+n], &signatures)?;
                    let Claim::Leg { slot, .. } = &claims[i+n] else { return Err("missing clearing anchor".into()) };
                    if claims[i..i+n].iter().any(|c| !matches!(c, Claim::Leg { slot: s, .. } if s == slot)) {
                        return Err("clearing receipt in another slot".into());
                    }
                    group_end = i+n+1;
                }
                Ok(())
            }
            (_, Proof::RootFill(fill)) => {
                if world.root_clearing.is_some() { return Err("expected a group of proved root payments".into()); }
                if rights.contains_key(&i) { return Err("a root fill cannot move bearer rights".into()); }
                if i >= fill_end {
                    fill_end = i.checked_add(usize::from(fill.count)).filter(|&n| n <= claims.len()).ok_or("truncated root fill")?;
                    super::super::blind_combinatorial::funded::verify_group(&of.instance(), &claims[i..fill_end], &proofs[i..fill_end])?;
                }
                Ok(())
            }
            (_, Proof::Proven(t)) if !rights.contains_key(&i) => t.check_node(&of.instance(), c),
            (_, Proof::Mosaic(t)) if !rights.contains_key(&i) => t.check_node(c),
            (_, Proof::OwingPort(_)) => Ok(()),
            _ => check(&v, solana, c, p, rights.get(&i)),
        };
        if let Err(e) = shown && !checked::pending() {
            return Err(format!("claim {i}: {e}"));
        }
    }
    if !checked::pending() {
        v.orders.settle()?;
    }
    let Stripped::Collect(left) = v.stripped else { unreachable!("a collecting verifier") };
    Ok((left.into_inner(), v.hiding.into_inner()))
}

/// Check each claim of a batch of `of` by its proof in `bundle` (Lean `Discharge.ok` of all of them).
pub fn discharge(world: &World, of: &StepChain, claims: &[Claim], bundle: &ClaimBundle) -> Result<(), String> {
    check_bundle(world, of, claims, bundle).map(drop)
}

/// The same checks as [`discharge`], returning the receiver snapshots to retain once
/// the batch settles. Never export speculative state while any proof is deferred.
pub fn discharge_and_follow(world: &World, of: &StepChain, claims: &[Claim], bundle: &ClaimBundle) -> Result<HidingAccounts, String> {
    let after = check_bundle(world, of, claims, bundle)?;
    checked::none_waits()?;
    Ok(after)
}

fn check_bundle(world: &World, of: &StepChain, claims: &[Claim], bundle: &ClaimBundle) -> Result<HidingAccounts, String> {
    let (left, after) = collect_claims(world, of, claims, &bundle.proofs, None)?;
    match (&bundle.pq, left.is_empty()) {
        (None, true) => Ok(()),
        (Some(a), false) => a.verify(&world.devices, &left),
        (None, false) => Err("stripped legs and no aggregate".into()),
        (Some(_), true) => Err("an aggregate of no leg".into()),
    }?;
    Ok(after)
}

/// The verifier key a step ledger names an engine's key by.
pub fn vk_of(desc: &super::super::evidence::VkDesc) -> Root {
    short(&desc.digest())
}

/// What the present holder of an account's key signs to give it the key `next`.
pub fn consent_digest(inst: &Root, key: &Root, next: &Root, nonce: u64) -> Digest {
    step_consent(inst, &wide(&handover(key, next, nonce)))
}

/// An address as the ledger's key.
pub fn key_of(address: &[u8; 32]) -> Root {
    narrow(&solana_key(address)).expect("32 bytes")
}
