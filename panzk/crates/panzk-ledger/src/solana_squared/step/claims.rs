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
    below_of,
    Aside, Chain, Exit, Form, Marks, Proof, SolanaProof, StepChain, Stripped, Verifier, Walked, World, exits_of, ledger_accounts, message_accounts, signers_of, step_account_of,
    step_consent, tx_digest,
};
use super::super::evm_vk_account::BatchMemo;
use super::super::pq_wallet::{Aggregate, SigClaim};
use super::super::shielded_amm::hiding::HidingAccounts;
use super::super::{Backend, Delta, Digest, Key, LegStatement, NATIVE, SvmStatement, solana_key};
use super::{Moves, Root, StepLeg, Transaction, chain, narrow, short, tx_of, wide};
use crate::checked;
use crate::solana_slot::account_proof::AccountInfoSnapshot;

pub use panzk_orders::solana_squared::step::claims::{Claim, EvItem, handover};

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
        // The two queues name one ordered message by two digests of all its bytes. Which queue a ledger has, its vault says: the entry's crossing carries this salt.
        None if of != *tx && items.first() == Some(&EvItem::Posted) && calls.is_empty() => {
            let salt = dsig_solana_wire::claim_run::dg(&dsig_solana_wire::bridge_vault::inbox_payload_hash_v3(&dsig_solana_wire::keccak::HostKeccak256, &p.message));
            tx_of(&salt, &exit_roots(&exits_of(&p.message)?), writes.iter().map(solana_key).map(|k| short(&k)))
        }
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
    // A signed message runs by the programs that were deployed here too.
    let running = of.solana.as_ref().and_then(|d| world.deployed.get(d)).or(solana);
    let mut fill_end = 0;
    let mut issue_end = 0;
    let mut group_end = 0;
    for (i, (c, p)) in claims.iter().zip(proofs).enumerate() {
        let shown = match (c, p) {
            // Only the configured custody instance uses the checked nonzero
            // exit. Never fall through to legacy refusal or a deferred check.
            (Claim::Stuck { .. }, _) if world.posted_refunds == Some(of.instance()) => {
                let [Proof::Stuck(proof)] = proofs else { return Err("expected one checked posted refund".into()) };
                let chain = solana.ok_or("no programs for a posted refund")?;
                let (_, run) = super::sbpf_evidence_book::PostedRun::replay_refund(chain, c, proof)?;
                if run.instance() != &of.instance() {
                    return Err("a posted refund of another instance".into());
                }
                Ok(())
            }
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
            (_, Proof::Issued(issue)) => {
                issue_end = i + issue.count();
                if issue_end > claims.len() || !proofs[i+1..issue_end].iter().all(|p| matches!(p, Proof::IssuePart))
                    || (i..issue_end).any(|k| rights.contains_key(&k)) {
                    return Err("incomplete or overlapping rights group".into());
                }
                issue.checked(&of.instance(), &claims[i..issue_end]).map(|_| ())
            }
            (_, Proof::IssuePart) if i < issue_end => Ok(()),
            (_, Proof::IssuePart) => Err("orphan right".into()),
            (_, Proof::Proven(t)) if !rights.contains_key(&i) => {
                let (program, bound) = t.registration(&of.instance(), c)?;
                if bound && program.shapes == [dsig_solana_wire::wind_out::rights::LP_SHAPE, super::rights_proof::MARK] {
                    if let Claim::Leg { tx, moves, .. } = c {
                        v.orders.traded(wide(tx), moves.asset, i128::from(moves.lamports), i128::from(moves.amount));
                    }
                }
                Ok(())
            }
            (_, Proof::Door(w)) if !rights.contains_key(&i) => w.check(&of.instance(), c),
            (_, Proof::Directory(w)) if !rights.contains_key(&i) => w.check(&of.instance(), c),
            (_, Proof::Mosaic(t)) if !rights.contains_key(&i) => t.check_node(c),
            (_, Proof::OwingPort(_)) => Ok(()),
            // A child takes from the message who signs its calls, and that an account was sealed by its program. The evidence of the message shows both, and a batch leaves that
            // claim only where the transaction writes an account of Solana.
            (Claim::Leg { tx, .. }, Proof::Step(_)) if !claims[i + 1..].iter().any(|c| matches!(c, Claim::Evidence { tx: of, .. } if of == tx)) => {
                Err("a child's leg without the evidence of its transaction".into())
            }
            (Claim::Evidence { tx, .. }, Proof::Solana(p))
                if !below_of(&p.message)?.iter().all(|k| {
                    claims[..i].iter().zip(proofs).any(|x| matches!(x, (Claim::Leg { tx: of, key, .. }, Proof::Step(_)) if of == tx && *key == short(&solana_key(k))))
                }) =>
            {
                Err("an account into or from what is no child that settles here".into())
            }
            // What L1's queue ordered is checked as L1 would run it.
            (Claim::Evidence { items, .. }, _) if items.first() == Some(&EvItem::Posted) => check(&v, solana, c, p, rights.get(&i)),
            _ => check(&v, running, c, p, rights.get(&i)),
        };
        if let Err(e) = shown && !checked::pending() {
            return Err(format!("claim {i}: {e}"));
        }
    }
    if !checked::pending() {
        // A bound book is first and the notes leg second. Both were checked
        // above. A taker's ordinary signed leg never enters this pairing.
        if let Some((market, bound, notes, asset)) = world.shared_clob {
            for (cs, ps) in claims.windows(2).zip(proofs.windows(2)) {
                let [Proof::Proven(_), Proof::Shielded(flow)] = ps else { continue };
                let [Claim::Leg { tx, key, vk, moves, slot, .. },
                    Claim::Leg { tx: other, key: account, slot: at, .. }] = cs else { continue };
                if *key == market && *vk == bound && *account == notes && slot == at && tx == other
                    && moves.asset == asset && flow.key.asset == asset && flow.key.on_l1()
                    && matches!(&flow.op, super::super::shielded_amm::Op::Flow(_))
                {
                    v.orders.shared_trade(wide(tx), flow.key.pool, asset, moves.lamports, moves.amount)?;
                }
            }
        }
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
