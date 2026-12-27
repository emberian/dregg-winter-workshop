// SPDX-License-Identifier: AGPL-3.0-or-later
//! What L1 is given to establish a batch's claims itself ([`dsig_solana_wire::claim_run`]).
//!
//! A receiver off chain checks a claim by its proof ([`super::claims::discharge`]). L1 finds the claim out from what the proof is
//! of: a key's signature, the program of a key's circuit, a transaction with its accounts as they were. [`script`] takes that from
//! the proofs in a bundle, call by call and in the claims' order, and [`rehearse`] runs the L1 code on it here. Both refuse a claim
//! L1 has no way to establish: a leg under a post-quantum wallet or a gate, and a transaction of a program that invokes another.
//!
//! A treasury's leg is shown by the wires of its circuit, which its hiding proof does not have ([`Wires`]); that its circuit is
//! admitted for its floor, by a check L1 has made of the certificate ([`Show::Admitted`], [`super::l1_floor`]).

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{CLAIMS_CONSENT, CLAIMS_FLOOR, CLAIMS_LEG, CLAIMS_POOL};
use dsig_solana_wire::claim_run::shielded;
use dsig_solana_wire::claim_run::{self as l1, HEAD, IMAGE_HEAD, MAX_IMAGES, MESSAGE, Prog, RECORD, Tx};
use dsig_solana_wire::vault_floor::{Circuit, Terms};

use super::super::evidence::{Address, Chain, Marks, Proof, SolanaProof, StepChain, VkDesc, World, message_accounts, sizes};
use super::super::shielded_amm::OnL1;
use super::super::wallet_book::Shown as WalletShown;
use super::super::{Delta, Digest, LegStatement, NATIVE, solana_key};
use super::claims::{Claim, EvItem, consent_digest, leg_usage_of};
use super::stuck::StuckProof;
use super::{Ledger, Root, StepError, step_book, wide};
use crate::sbpf_zk_exec::cpi::{derive_address, on_curve};
use crate::solana_slot::account_proof::AccountInfoSnapshot;
use crate::vk_refine::{CanonProg, CircuitDesc, VkError, Witness};

/// Close a batch containing venue legs directly. Every proof is checked against the
/// corresponding leg before the book rechecks its witness. This path needs no
/// external claim script. The receiver must pin the Mosaic book key.
pub fn prove_mosaic(
    batch: super::Batch,
    names: super::closed::Opening,
    shown: &[super::closed::Shown],
    opening: super::l1::Opening1,
    entropy: [u8; 32],
) -> Result<(super::l1::L1Proof, Ledger), String> {
    let closed = super::closed::Closed::of(batch, names, shown)?;
    if !std::ptr::eq(closed.program(), super::closed::mosaic::book()) {
        return Err("no Mosaic leg".into());
    }
    let exec = closed.run().map_err(|e| format!("venue execution: {e:?}"))?;
    let room = crate::sem_vm::SemTileCounts::of(&exec);
    let proof = super::l1::L1Proof::of(closed.program(), exec, opening, &room, entropy).map_err(|e| format!("venue L1 proof: {e:?}"))?;
    Ok((proof, closed.ledger().clone()))
}

/// An Ed25519 signature: whose, and of what.
pub type Signed = (Address, [u8; 64], Vec<u8>);

/// One claim's evidence.
#[derive(Clone, Debug)]
pub enum Show {
    /// One call: its opcode and data, before which the index of the signatures' instruction goes unless there is none.
    Call { op: u8, data: Vec<u8>, signed: Vec<Signed> },
    /// A transaction: its message and its accounts as they were, and the data of `CLAIMS_BEGIN`.
    Transaction { message: Vec<u8>, accounts: Vec<u8>, begin: Vec<u8>, signed: Vec<Signed>, ordered: bool },
    /// That the circuit `circuit` is admitted for the floor `floor`: the numbers to make first, if one call has too few units, and the data of
    /// `CLAIMS_ADMITTED`, which is called beside a finished check of a certificate of the statement about the two.
    Admitted { floor: Digest, circuit: Digest, numbers: Vec<u64>, data: Vec<u8> },
    /// That a call does not run.
    Stuck(StuckProof),
    /// A leg of an account of private notes: the data of `CLAIMS_NOTES`, what is written before it, and the proofs that the program at `verifier` checks beside it.
    Notes { verifier: Address, begin: Vec<u8>, leg: Box<OnL1> },
    /// A leg under a book's key (`CLAIMS_PROVED`): the book's sealed key digest, the leg's statement digest (`claim_run::proven_leg`), and the 176-byte payload.
    Proved { book: Address, statement: Root, data: Vec<u8> },
    /// A leg of a child ledger settled by a transparent L1 batch proof (`CLAIMS_STEP`) and optional child claims script.
    Step {
        message: Vec<u8>,
        /// Payload of `CLAIMS_STEP` before trailing `vault_keys`.
        data: Vec<u8>,
        proof: Vec<u64>,
        child_opening: Option<Vec<u8>>,
        child_script: Option<Box<Script>>,
    },
}

/// The wires of treasuries' updates, by their claims' places.
pub type Wires = BTreeMap<usize, Witness>;

/// A script and the memory its account needs.
#[derive(Clone, Debug)]
pub struct Script {
    pub shows: Vec<Show>,
    pub stack: usize,
    pub heap: usize,
    /// Bytes of the account.
    pub space: usize,
}

fn words(l: &[Root]) -> Vec<u8> {
    l.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The words each program of `chain` is sealed as, in its order. The payload of a sealed account has four bytes of `0xFF` before them.
pub fn programs(chain: &Chain) -> Vec<Vec<u64>> {
    let of = |(k, p): &(Address, crate::sbpf_zk_exec::cpi::Program)| {
        l1::program_words(k, p.version().as_u64(), p.entry(), p.text_vaddr(), p.code(), p.rodata())
    };
    // L1 has sealed those in the chain's name. A message for one that was deployed here is given back above ([`stuck::BLOCKED`](l1::stuck::BLOCKED)): its address is an account of a key.
    chain.programs.deployed.iter().filter(|p| !p.1.is_native()).map(of).collect()
}

/// The data that opens an account of claims for the ledger `of`.
pub fn opening(world: &World, of: &StepChain, s: &Script) -> Result<Vec<u8>, String> {
    opening_with(world, of, s, false)
}

/// The data that opens a child ledger's account of claims (carrying its explicit 50-byte `of.id`).
pub fn opening_child(world: &World, of: &StepChain, s: &Script) -> Result<Vec<u8>, String> {
    opening_with(world, of, s, true)
}

fn opening_with(world: &World, of: &StepChain, s: &Script, child: bool) -> Result<Vec<u8>, String> {
    let mut d = [(s.stack as u32).to_le_bytes(), (s.heap as u32).to_le_bytes()].concat();
    d.extend(step_book().book_digest());
    match &of.solana {
        None => d.push(0),
        Some(c) => {
            let c = world.chains.get(c).ok_or("a Solana configuration this world does not know")?;
            let assets: Vec<u8> = c.assets.iter().flat_map(|(k, a)| [&k[..], &a.to_le_bytes()].concat()).collect();
            let bridged: Vec<u8> = c.bridged.iter().flat_map(|a| a.to_le_bytes()).collect();
            if child {
                d.push(2);
                d.extend(of.id);
            } else {
                d.push(1);
            }
            for l in [assets, bridged] {
                d.extend((l.len() as u32).to_le_bytes());
                d.extend(l);
            }
            d.extend(c.programs.token);
            d.push(c.profile.id());
            d.extend(c.programs.rent);
        }
    }
    match &of.floors {
        None => d.push(0),
        Some(c) => {
            d.push(1);
            d.extend(world.checkers.get(c).ok_or("a checker of floors this world does not know")?.to_bytes());
        }
    }
    Ok(d)
}

/// The kind of a key and who signs for it, as L1 has them; and for a program the digests of it and its circuit.
fn holder(desc: &VkDesc) -> Result<(u8, Address, Vec<u8>), String> {
    match desc {
        VkDesc::Signer(pk) => Ok((0, *pk, Vec::new())),
        VkDesc::Program { prog, circuit, owner } => Ok((1, *owner, [&prog[..], circuit].concat())),
        VkDesc::Vault { floor, circuit, owner } => Ok((2, *owner, [&floor[..], circuit].concat())),
        _ => Err("a key L1 does not read".into()),
    }
}

fn transaction(chain: &Chain, claim: (&Root, u64, &[EvItem]), p: &SolanaProof) -> Result<(Show, usize, usize), String> {
    let (_, slot, items) = claim;
    let mut accounts = Vec::new();
    let mut calls = Vec::new();
    // An account may grow, by its program or on its way to the bridge.
    let keys = message_accounts(&p.message)?;
    let at = |key: &Root| keys.iter().find(|k| solana_key(k) == wide(key)).copied().ok_or("an account the message does not name");
    let (mut written, mut legs) = (Vec::new(), BTreeMap::new());
    for i in items {
        match i {
            EvItem::Write { key, .. } => written.push(at(key)?),
            EvItem::Call { key, moves, .. } => drop(legs.insert(at(key)?, moves.lamports as i128)),
            EvItem::Exit(_) | EvItem::Sent(..) | EvItem::Posted => {}
        }
    }
    let sizes = sizes(chain, &p.message, &written, &p.before, &p.aside, &legs)?;
    let size = |k: &Address| sizes.get(k).map_or(0, |n| n.next_multiple_of(8));
    for i in items {
        match i {
            EvItem::Write { key, .. } => {
                let was = p.before.iter().find(|a| solana_key(&a.pubkey) == wide(key));
                let mark = was.and_then(|a| p.aside.marks.get(&a.pubkey)).map_or(0, |m| m + 1);
                let (len, cap) = (was.map_or(0, |a| a.data.len()), size(&at(key)?));
                let head = [was.is_some() as u64, was.map_or(0, |a| a.lamports)].map(u64::to_le_bytes).concat();
                accounts.extend([&head[..], &was.map_or([0; 32], |a| a.owner), &(len as u64).to_le_bytes(), &(cap as u64).to_le_bytes(), &mark.to_le_bytes()].concat());
                accounts.extend(was.map_or(&[][..], |a| &a.data));
                accounts.resize(accounts.len() + cap - len, 0);
            }
            EvItem::Call { key, commitment, moves } => {
                if moves.asset != 0 {
                    return Err("a leg of tokens beside writes".into());
                }
                calls.extend([words(&[*key, *commitment]), moves.lamports.to_le_bytes().to_vec()].concat());
            }
            EvItem::Exit(_) | EvItem::Sent(..) | EvItem::Posted => {}
        }
    }
    if !p.aside.brought.is_empty() {
        accounts.extend((p.aside.brought.len() as u32).to_le_bytes());
        for (k, (owner, data)) in &p.aside.brought {
            accounts.push(0);
            accounts.extend(k);
            accounts.extend(owner);
            accounts.extend((data.len() as u32).to_le_bytes());
            accounts.extend(data);
        }
        accounts.resize(accounts.len().next_multiple_of(8), 0);
    }
    // The longest input of an instruction, its accounts at their longest.
    let ran = chain.programs.deployed.iter().any(|d| keys.contains(&d.0));
    let input = if ran { 1_400 + keys.iter().map(|k| 96 + 10_240 + size(k)).sum::<usize>() } else { 0 };
    let begin = [&(p.message.len() as u16).to_le_bytes()[..], &(accounts.len() as u32).to_le_bytes(), &slot.to_le_bytes(), &calls].concat();
    let signed = keys.iter().zip(&p.signatures).map(|(k, s)| (*k, *s, p.message.clone())).collect();
    let data = accounts.len();
    debug_assert!(data >= IMAGE_HEAD * items.iter().filter(|i| matches!(i, EvItem::Write { .. })).count().min(MAX_IMAGES));
    Ok((Show::Transaction { message: p.message.clone(), accounts, begin, signed, ordered: items.first() == Some(&EvItem::Posted) }, data, input))
}

/// What shows L1 the claims `claims` of a batch of `of`, given their proofs, and the wires of the treasuries' updates that their counts
/// before and after leave open.
pub fn script(world: &World, of: &StepChain, claims: &[Claim], proofs: &[Proof], wires: &Wires) -> Result<Script, String> {
    if claims.len() != proofs.len() {
        return Err(format!("{} proofs of {} claims", proofs.len(), claims.len()));
    }
    let inst = of.instance();
    let (mut shows, mut most, mut notes) = (Vec::new(), 0, 0);
    for (i, (c, p)) in claims.iter().zip(proofs).enumerate() {
        let no = |e: String| format!("claim {i}: {e}");
        shows.push(match (c, p) {
            (Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. }, Proof::Signed { .. } | Proof::Program(_) | Proof::Vault(_)) => {
                let usage = leg_usage_of(&inst, c).ok_or_else(|| no("an account the ledger does not keep".into()))?;
                let moved = [moves.lamports as u64, moves.asset, moves.amount as u64, *nonce, *slot].map(u64::to_le_bytes).concat();
                let front = [words(&[*tx, *key, *commitment]), moved].concat();
                let (kind, pk, signature, rest) = match p {
                    Proof::Signed { desc: VkDesc::Signer(pk), signature } => (0, *pk, *signature, words(&[*before])),
                    Proof::Program(q) => {
                        let registry = world.registry.as_ref().ok_or_else(|| no("no registry of circuits".into()))?.borrow();
                        let a = registry.key(&q.prog, &q.circuit).ok_or_else(|| no("a circuit not admitted for the program".into()))?;
                        let states = [q.before, q.after].map(u64::to_le_bytes).concat();
                        (1, q.owner, q.signature, [&q.circuit[..], &states, &a.prog.code()].concat())
                    }
                    Proof::Vault(q) => {
                        let registry = world.floors.as_ref().ok_or_else(|| no("no registry of floors".into()))?.borrow();
                        let c = &registry.key(&q.floor, &q.circuit).ok_or_else(|| no("a circuit not admitted for the floor".into()))?.desc;
                        let w = match wires.get(&i) {
                            Some(w) => w.clone(),
                            None => c.solve(q.before, q.after).map_err(|e| no(format!("the wires of an update: {e:?}")))?,
                        };
                        c.check(q.before, q.after, &w).map_err(|e| no(format!("{e:?}")))?;
                        let (code, states) = (c.code(), [q.before, q.after].map(u64::to_le_bytes).concat());
                        let len = u16::try_from(code.len()).map_err(|_| no("a circuit too long for a call".into()))?.to_le_bytes();
                        let wires = c.wires_of(&w).map_err(|e| no(format!("{e:?}")))?;
                        (2, q.owner, q.signature, [&q.floor[..], &states, &len, &code, &wires].concat())
                    }
                    _ => return Err(no("a signature of a key that is no signer's".into())),
                };
                Show::Call { op: CLAIMS_LEG, data: [&[kind][..], &pk, &front, &rest].concat(), signed: vec![(pk, signature, usage.to_vec())] }
            }
            (Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. }, Proof::Shielded(p)) => {
                let deltas = vec![Delta { asset: NATIVE, delta: moves.lamports }, Delta { asset: moves.asset, delta: moves.amount }];
                let st = LegStatement { tx: wide(tx), key: wide(key), nonce: *nonce, slot: *slot, before: wide(before), after: wide(commitment), deltas };
                let leg = p.on_l1(&inst, &st, of.profile).map_err(no)?;
                let numbers = [moves.lamports as u64, moves.asset, moves.amount as u64].map(u64::to_le_bytes).concat();
                let long = |n: usize| u32::try_from(n).expect("a leg of less than 4 GB").to_le_bytes();
                let begin = [words(&[*tx, *key, *commitment]), numbers, words(&[*before]), [*nonce, *slot].map(u64::to_le_bytes).concat(), [leg.room, leg.op.len(), leg.witness.len()].map(long).concat()].concat();
                notes = notes.max(leg.space());
                Show::Notes { verifier: p.key.out.ok_or_else(|| no("an account whose key names no verifier".into()))?.verifier, begin, leg: Box::new(leg) }
            }
            // One order, which the leg before gave it: a pool takes others' orders where members of a committee check them.
            (Claim::Leg { commitment, moves, nonce, slot, .. }, Proof::FissionedPool(p)) if matches!(shows.last(), Some(Show::Notes { .. })) => {
                let t = &p.key.terms;
                let numbers = [moves.lamports as u64, moves.amount as u64, *nonce, *slot].map(u64::to_le_bytes).concat();
                let pool = [t.fee.parts, t.fee.cap, t.transfer.parts, t.transfer.cap, p.pool.lamports, p.pool.tokens, p.pool.fees, p.pool.withheld].map(u64::to_le_bytes).concat();
                Show::Call { op: CLAIMS_POOL, data: [&words(&[*commitment])[..], &numbers, super::super::fission::book().book_digest(), &pool].concat(), signed: Vec::new() }
            }
            (Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot }, Proof::WalletBook(p)) => {
                let book = world.wallet_book.filter(|k| l1::book_vk(k) == *vk).ok_or_else(|| no("a wallets' book this world does not know".into()))?;
                let mut deltas = vec![Delta { asset: NATIVE, delta: moves.lamports }];
                if moves.asset != NATIVE {
                    deltas.push(Delta { asset: moves.asset, delta: moves.amount });
                }
                let st = LegStatement { tx: wide(tx), key: wide(key), nonce: *nonce, slot: *slot, before: wide(before), after: wide(commitment), deltas };
                let shown = WalletShown::live(&inst, &wide(vk), &st, (**p).clone());
                if !shown.check(&world.devices).map_err(no)?.is_empty() {
                    return Err(no("a wallet leg with stripped signatures cannot be shown to L1".into()));
                }
                let statement = dsig_solana_wire::ledger_run::chain_from(
                    dsig_solana_wire::ledger_run::ZERO,
                    &[*tx, *key, *commitment, [moves.lamports as u64, moves.asset, moves.amount as u64, 0], *before, *vk, inst, [1, *nonce, *slot, 0]],
                );
                let data = [
                    words(&[*tx, *key, *commitment]),
                    [moves.lamports as u64, moves.asset, moves.amount as u64].map(u64::to_le_bytes).concat(),
                    words(&[*before, *vk]),
                    [*nonce, *slot].map(u64::to_le_bytes).concat(),
                ]
                .concat();
                Show::Proved { book, statement, data }
            }
            (Claim::Leg { .. }, Proof::Child(_)) => return Err(no("a ledger inside this one, which the batch's own proof shows".into())),
            (Claim::Leg { key, nonce, slot, .. }, Proof::Step(p)) => {
                let Some(l1_proof) = &p.l1_proof else {
                    return Err(no("a child batch without an L1 proof".into()));
                };
                if p.called != [*key] {
                    return Err(no("a child settlement must name only the child account".into()));
                }
                let parent_chain = of.solana.as_ref().and_then(|c| world.chains.get(c)).ok_or_else(|| no("a ledger that runs no Solana programs".into()))?;
                let child_id = of.child_id(&wide(key));
                let child_chain = Chain { id: child_id, ..parent_chain.clone() };
                let child_of = StepChain { id: child_id, profile: child_chain.profile, solana: Some(child_chain.digest()), floors: None };
                let (child_opening, child_script) = if p.batch.claims.is_empty() {
                    (None, None)
                } else {
                    let mut cw = World::default();
                    cw.add(child_chain);
                    let cs = script(&cw, &child_of, &p.batch.claims, &p.claims.proofs, &Default::default()).map_err(no)?;
                    let co = opening_child(&cw, &child_of, &cs).map_err(no)?;
                    (Some(co), Some(Box::new(cs)))
                };
                let [assets, bridged, programs, token, profile, rent] = parent_chain.parts();
                let long = |b: &[u8]| [&(b.len() as u32).to_le_bytes()[..], b].concat();
                let msg_len = u16::try_from(p.message.len()).map_err(|_| no("a parent message too long for L1".into()))?;
                let data = [
                    &words(&[*key])[..],
                    &msg_len.to_le_bytes(),
                    &nonce.to_le_bytes(),
                    &slot.to_le_bytes(),
                    step_book().book_digest(),
                    &long(&assets),
                    &long(&bridged),
                    &long(&programs),
                    &token,
                    &profile,
                    &rent,
                ]
                .concat();
                Show::Step { message: p.message.clone(), data, proof: l1_proof.clone(), child_opening, child_script }
            }
            (Claim::Consent { key, next, nonce, .. }, Proof::Signed { desc, signature }) => {
                let (kind, pk, of) = holder(desc).map_err(no)?;
                let data = [&[kind][..], &pk, &words(&[*key, *next]), &nonce.to_le_bytes(), &of].concat();
                Show::Call { op: CLAIMS_CONSENT, data, signed: vec![(pk, *signature, consent_digest(&inst, key, next, *nonce).to_vec())] }
            }
            (Claim::Floor { .. }, Proof::Floor { desc: VkDesc::Vault { floor, circuit, owner }, .. }) => {
                if of.floors.is_none() {
                    return Err(no("a treasury's floor in an instance that names no checker of them".into()));
                }
                let registry = world.floors.as_ref().ok_or_else(|| no("no registry of floors".into()))?.borrow();
                let a = registry.key(floor, circuit).ok_or_else(|| no("a circuit not admitted for the floor".into()))?;
                let code = a.desc.code();
                let numbers = Terms::first(a.spec.unit, a.spec.count, &Circuit::read(&code).map_err(|e| no(format!("{e:?}")))?);
                let data = [&owner[..], &a.spec.unit.to_le_bytes(), &a.spec.count.to_le_bytes(), &code].concat();
                Show::Admitted { floor: *floor, circuit: *circuit, numbers, data }
            }
            (Claim::Floor { .. }, Proof::Floor { desc, .. }) => {
                let (_, owner, of) = holder(desc).map_err(no)?;
                Show::Call { op: CLAIMS_FLOOR, data: [&of[..], &owner].concat(), signed: Vec::new() }
            }
            (Claim::Evidence { tx, slot, items, .. }, Proof::Solana(p)) => {
                let chain = of.solana.as_ref().and_then(|c| world.chains.get(c)).ok_or_else(|| no("a ledger that runs no Solana programs".into()))?;
                let (t, data, input) = transaction(chain, (tx, *slot, items), p).map_err(no)?;
                most = most.max(data + input);
                t
            }
            (Claim::Stuck { .. }, Proof::Stuck(p)) => {
                most = most.max(p.accounts.len() + p.input);
                Show::Stuck((**p).clone())
            }
            _ => return Err(no("nothing here shows L1 this claim".into())),
        });
    }
    let (stack, heap) = if most == 0 { (0, 0) } else { (l1::STACK, l1::HEAP) };
    Ok(Script { shows, stack, heap, space: (HEAD + MESSAGE + stack + heap + most.max(notes)).next_multiple_of(8) })
}

/// A check L1 finished under the key with the digest `key`, as its account has it: the statement it is of. For [`rehearse`], where nobody
/// checks a proof.
#[cfg(any(test, feature = "deterministic-testing"))]
pub fn finished(key: &Root, st: &crate::sem_vm::SemVmStatement) -> Vec<u64> {
    use dsig_solana_wire::semvm::machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
    let mut w = vec![0; c::LEN + STATEMENT_WORDS];
    (w[c::MAGIC], w[c::PHASE]) = (CHECK_MAGIC, DONE);
    w[c::KEY..c::PHASE].copy_from_slice(key);
    let s = &mut w[c::LEN..];
    s[4..8].copy_from_slice(&st.pre_root);
    s[11..15].copy_from_slice(&st.settled_root);
    w
}

/// Run the L1 code on `s`: the digest of the claims it establishes, or the first it does not and why. The signatures are checked. `checks`
/// are the finished checks of certificates, by floor and circuit.
pub fn rehearse(world: &World, of: &StepChain, s: &Script, checks: &BTreeMap<(Digest, Digest), Vec<u64>>) -> Result<Root, String> {
    in_account(world, of, s, |h, m, progs| {
        for (i, show) in s.shows.iter().enumerate() {
            let signed: &[Signed] = match show {
                Show::Call { signed, .. } | Show::Transaction { signed, .. } => signed,
                Show::Admitted { .. } | Show::Stuck(_) | Show::Notes { .. } | Show::Proved { .. } | Show::Step { .. } => &[],
            };
            let by = |k: &Address, m: &[u8]| signed.iter().any(|s| s.0 == *k && s.2 == m && super::super::operator::signed_by(k, m, &s.1));
            let r = match show {
                Show::Call { op: CLAIMS_LEG, data, .. } => l1::leg(h, data, by),
                Show::Call { op: CLAIMS_CONSENT, data, .. } => l1::consent(h, data, by),
                Show::Call { op: CLAIMS_POOL, data, .. } => shielded::pool(h, data),
                Show::Notes { verifier, begin, leg } => leg.run(h, m, l1::data_at(s.stack, s.heap), begin, verifier, 1_300_000).map(|_| ()),
                Show::Proved { book, statement, data } => l1::proven_leg(h, data, checks.get(&(wide(&l1::dg(book)), wide(statement))).map_or(&[], |c| c)),
                Show::Call { data, .. } => l1::floor(h, data),
                Show::Admitted { floor, circuit, numbers, data } => numbers
                    .iter()
                    .try_for_each(|n| l1::number(h, *n))
                    .and_then(|()| l1::admitted(h, data, checks.get(&(*floor, *circuit)).map_or(&[], |c| c))),
                Show::Stuck(p) => p.run(h, m, l1::data_at(s.stack, s.heap), progs),
                Show::Transaction { message, accounts, begin, ordered, .. } => l1::write(h, m, 0, message)
                    .and_then(|()| l1::write(h, m, l1::data_at(s.stack, s.heap), accounts))
                    .and_then(|()| l1::begin(h, m, begin, (!ordered).then_some(by)))
                    .and_then(|()| {
                        loop {
                            let mut tx = Tx::of(h, m, |seeds, program| derive_address(&seeds.iter().map(|s| s.to_vec()).collect::<Vec<_>>(), program), on_curve);
                            let p = tx.wants();
                            if tx.go(p.map(|i| &progs[i]), 1_300_000)? {
                                return Ok(());
                            }
                        }
                    }),
                Show::Step { .. } => Err(l1::Refused::State),
            };
            r.map_err(|e| format!("claim {i}: {e:?}"))?;
        }
        Ok(())
    })
}

/// Open the same account for a full script or one borrowed recovery candidate.
fn in_account(
    world: &World, of: &StepChain, s: &Script, run: impl FnOnce(&mut l1::Head, &mut [u8], &[Prog<'_>]) -> Result<(), String>,
) -> Result<Root, String> {
    let sealed = of.solana.as_ref().and_then(|c| world.chains.get(c)).map_or(Vec::new(), programs);
    let progs: Vec<Prog<'_>> = sealed.iter().map(|w| Prog::read(w).ok_or("a program L1 does not run")).collect::<Result<_, _>>()?;
    let records = progs
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let mut b = vec![0u64; RECORD / 8];
            let r = l1::record_mut(bytes_mut(&mut b)).expect("a record's size");
            r.begin([i as u64 + 1, 0, 0, 0], p);
            r.hash(p, u64::MAX).map_err(|e| format!("a program: {e:?}"))?;
            Ok(r.hashed().expect("hashed"))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut account = vec![0u64; s.space / 8];
    let (h, m) = l1::split(bytes_mut(&mut account)).ok_or("the account's size")?;
    let vault: Address = of.id[..32].try_into().expect("32 bytes");
    l1::open(h, m, &[0; 32], &vault, &opening(world, of, s)?, records.len(), |i| records.get(i).copied()).map_err(|e| format!("the opening: {e:?}"))?;
    run(h, m, &progs)?;
    Ok(h.claims)
}

/// Whether `p` shows the claim `c`, a call that does not run, to the L1 program run here.
pub fn stuck_holds(world: &World, of: &StepChain, c: &Claim, p: &StuckProof) -> Result<(), String> {
    if Ok(rehearse_stuck(world, of, p)?) == digest(of, std::slice::from_ref(c)) { Ok(()) } else { Err("another call's".into()) }
}

fn rehearse_stuck(world: &World, of: &StepChain, p: &StuckProof) -> Result<Root, String> {
    let space = l1::space(l1::STACK, l1::HEAP, p.accounts.len(), p.input).next_multiple_of(8);
    let s = Script { shows: Vec::new(), stack: l1::STACK, heap: l1::HEAP, space };
    in_account(world, of, &s, |h, m, progs| {
        p.run(h, m, l1::data_at(s.stack, s.heap), progs).map_err(|e| format!("claim 0: {e:?}"))
    })
}

/// Show that a call does not run in the state `ledger`, or that it does: `None`. `before` are the Solana accounts there that its message names.
pub fn stuck(
    world: &World, of: &StepChain, ledger: &Ledger, to: &Root, lamports: u64, message: Option<&[u8]>, before: &[AccountInfoSnapshot], marks: &Marks,
) -> Option<StuckProof> {
    let chain = of.solana.as_ref().and_then(|c| world.chains.get(c));
    let ways = |room| super::stuck::ways(chain, ledger, to, lamports, message, before, marks, room);
    let run = |p: &StuckProof| rehearse_stuck(world, of, p);
    if let Some(p) = ways(None).into_iter().find(|p| run(p).is_ok()) {
        return Some(p);
    }
    // That memory is short is about what was given and not about the message.
    let short = format!("claim 0: {:?}", l1::Refused::Memory);
    for room in super::stuck::ROOMS {
        let p = ways(Some(room)).pop()?;
        match run(&p) {
            Ok(_) => return Some(p),
            Err(e) if e == short => {}
            Err(_) => return None,
        }
    }
    None
}

fn bytes_mut(w: &mut [u64]) -> &mut [u8] {
    // SAFETY: words are bytes.
    unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }
}

/// The digest a batch's proof has of `claims`.
pub fn digest(of: &StepChain, claims: &[Claim]) -> Result<Root, StepError> {
    let of = of.instance();
    let l = claims.iter().map(|c| c.digest(&of)).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("a claim of no account"))?;
    Ok(super::chain(&l))
}

/// The message of an Ed25519 key's holder that sends its account's lamports to `to` when the vault is frozen.
pub fn escape_message(vault: &Address, key: &Root, to: &Address) -> Digest {
    wide(&dsig_solana_wire::wind_out::consent(vault, key, to))
}

/// What the data of an escape has after the index of the signature, for an account whose floor is the program `prog` and whose settled state is
/// `state` ([`dsig_solana_wire::wind_out::RUNS`]). Its owner signs [`escape_message`].
pub fn escape_by_run(circuit: &Digest, state: u64, prog: &CanonProg) -> Vec<u8> {
    [&circuit[..], &state.to_le_bytes(), &prog.code()].concat()
}

/// An update of a treasury in a frozen vault: from the count `settled` of the settled state and the lamports `paid` it was paid since, it
/// releases `lamports` by the wires `w` ([`dsig_solana_wire::wind_out::TREASURY`]).
pub struct LastUpdate<'a> {
    pub floor: &'a Digest,
    pub circuit: &'a CircuitDesc,
    pub settled: u64,
    pub paid: u64,
    pub lamports: u64,
}

impl LastUpdate<'_> {
    /// What the data of the escape has after the index of the signature.
    pub fn data(&self, w: &Witness) -> Result<Vec<u8>, VkError> {
        let code = self.circuit.code();
        let len = u16::try_from(code.len()).map_err(|_| VkError::CircuitSize)?.to_le_bytes();
        Ok([&self.floor[..], &self.settled.to_le_bytes(), &self.lamports.to_le_bytes(), &len, &code, &self.circuit.wires_of(w)?].concat())
    }

    /// The message of the treasury's owner that has `to` paid by it.
    pub fn message(&self, vault: &Address, key: &Root, to: &Address) -> Digest {
        let from = self.settled + self.paid;
        wide(&dsig_solana_wire::wind_out::release(vault, key, to, from, from + self.lamports))
    }
}

#[cfg(test)]
mod tests {
    use dsig_binfield::BinZkProfile;
    use dsig_field::rng::XofRng;
    use ed25519_dalek::{Signer as _, SigningKey};

    use super::super::super::evidence::{BRIDGE_PROGRAM, INSTRUCTION_UNITS, Instruction, Marks, message, step_account_of, walk};
    use super::super::claims::message_tx;
    use super::*;
    use crate::sbpf_zk_exec::cpi::{Program, Programs, Reserved, SYSTEM_PROGRAM, execute};
    use crate::sbpf_zk_exec::{self, SbpfVersion, sbpf_raw as op, syscall_number as number};
    use crate::solana_slot::account_proof::AccountInfoSnapshot;

    #[test]
    fn a_borrowed_stuck_candidate_runs_as_a_one_claim_script() {
        let world = World::default();
        let of = StepChain { id: solana_key(&[9; 32]), profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let ledger = Ledger::genesis(Vec::new(), &[]).unwrap();
        let to = [7; 4];
        let mut p = stuck(&world, &of, &ledger, &to, 1, None, &[], &Marks::new()).unwrap();
        assert_eq!(p, super::super::stuck::no_programs(&ledger, &to, 1, &[0; 4]));
        let claim = Claim::Stuck { root: ledger.root(), to, what: [0; 4], lamports: 1, kind: dsig_solana_wire::ledger_run::CALL };
        let expected = digest(&of, &[claim]).unwrap();
        for valid in [true, false] {
            if !valid {
                p.data.clear();
                p.accounts.resize(1 << 17, 0);
            }
            let got = rehearse_stuck(&world, &of, &p);
            let space = l1::space(l1::STACK, l1::HEAP, p.accounts.len(), p.input).next_multiple_of(8);
            let s = Script { shows: vec![Show::Stuck(p.clone())], stack: l1::STACK, heap: l1::HEAP, space };
            assert_eq!(got, if valid { Ok(expected) } else { Err(format!("claim 0: {:?}", l1::Refused::Shape)) });
            assert_eq!(got, rehearse(&world, &of, &s, &BTreeMap::new()));
        }
    }

    /// L1 takes a batch's word that an account does not stay only of a ledger without programs, and not for a call.
    #[test]
    fn an_account_goes_back_only_from_a_ledger_without_programs() {
        use dsig_solana_wire::ledger_run::{ACCOUNT, CALL};
        let mut world = World::default();
        let id = solana_key(&[9; 32]);
        let programs = Programs { deployed: vec![], token: l1::TOKEN, reserved: Reserved::runtime(), rent: l1::RENT };
        let chain = Chain { id, assets: Default::default(), bridged: Default::default(), programs, profile: BinZkProfile::Everyday80 };
        let without = StepChain { id, profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let with = StepChain { solana: Some(world.add(chain)), ..without };
        let ledger = Ledger::genesis(Vec::new(), &[]).unwrap();
        let (to, what) = ([7; 4], [8; 4]);
        let p = super::super::stuck::no_accounts(&ledger, &to, 1, &what);
        let claim = |kind| Claim::Stuck { root: ledger.root(), to, what, lamports: 1, kind };
        stuck_holds(&world, &without, &claim(ACCOUNT), &p).unwrap();
        stuck_holds(&world, &without, &claim(CALL), &p).unwrap_err();
        let runs = stuck_holds(&world, &with, &claim(ACCOUNT), &p).unwrap_err();
        assert!(runs.contains(&format!("{:?}", l1::Refused::Runs)), "{runs}");
        let long = StuckProof { data: [&p.data[..], &[0]].concat(), ..p };
        stuck_holds(&world, &without, &claim(ACCOUNT), &long).unwrap_err();
    }

    const RUNNER: Address = [0x51; 32];
    const CELL: Address = [0xD5; 32];
    /// Where the account's data is in the input: after the count, and the account's 88 bytes.
    const DATA: i16 = 96;

    /// A program that loads eight registers from its account, does `n` things to them and to the memory, and stores them back.
    fn program(version: SbpfVersion, rng: &mut XofRng, n: usize) -> Program {
        let v3 = version == SbpfVersion::V3;
        let regs = [0u8, 2, 3, 4, 5, 7, 8, 9];
        let mut c = vec![op(0xbf, 6, 1, 0, 0)];
        c.extend(regs.iter().enumerate().map(|(i, r)| op(0x79, *r, 6, DATA + 8 * i as i16, 0)));
        for _ in 0..n {
            let w = rng.next_u64();
            let (dst, src) = (regs[(w & 7) as usize], regs[(w >> 3 & 7) as usize]);
            let imm = match w >> 6 & 3 { 0 => 0, 1 => -1, 2 => (w >> 40) as i32 & 63, _ => (w >> 32) as i32 };
            let slot = (w >> 12 & 63) as i16;
            match w >> 8 & 15 {
                // Arithmetic, of 64 bits and of 32, with a register or not; division by zero among it.
                0..=6 => {
                    let k = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12][(w >> 18) as usize % 13];
                    let reg = if k == 8 { 0 } else { (w >> 24 & 1) as u8 * 8 };
                    c.push(op(k << 4 | reg | if w >> 25 & 1 == 1 { 7 } else { 4 }, dst, src, 0, imm));
                }
                7 => c.push(op(if w >> 25 & 1 == 1 { 0xd4 } else { 0xdc }, dst, 0, 0, [16, 32, 64][(w >> 26) as usize % 3])),
                // A jump over the next instruction, on every condition.
                8..=10 => {
                    let k = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13][(w >> 18) as usize % 12];
                    let class = if v3 && k != 0 && w >> 25 & 1 == 1 { 6 } else { 5 };
                    c.push(op(k << 4 | if k != 0 { (w >> 24 & 1) as u8 * 8 } else { 0 } | class, dst, src, 1, imm));
                    c.push(op(0x07, dst, 0, 0, 1));
                }
                // The stack, at any alignment and width, and back.
                11..=12 => {
                    let width = [0x60, 0x68, 0x70, 0x78][(w >> 18 & 3) as usize];
                    c.push(op(width | if w >> 20 & 1 == 1 { 3 } else { 2 }, 10, src, -80 + slot, imm));
                    c.push(op(width | 1, dst, 10, -80 + (w >> 26 & 63) as i16, 0));
                }
                // Read-only data, and a wide constant.
                13 => {
                    let at = (if v3 { 0u64 } else { 1 << 32 }) + slot as u64;
                    c.extend([op(0x18, dst, 0, 0, at as u32 as i32), op(0, 0, 0, 0, (at >> 32) as i32), op(0x79, dst, dst, 0, 0)]);
                }
                // A function of this program.
                14 => c.push(op(0x85, 0, 1, 0, 0)),
                // Memory moved, set and compared by syscalls, between the stack's slots.
                _ => {
                    let k = [number::MEMMOVE, number::MEMSET, number::MEMCMP, number::MEMCPY][(w >> 18 & 3) as usize];
                    c.extend([
                        op(0xbf, 1, 10, 0, 0), op(0x07, 1, 0, 0, -160 + slot as i32),
                        op(0xbf, 2, 10, 0, 0), op(0x07, 2, 0, 0, -80 + (w >> 26 & 63) as i32 - 24),
                        op(0xb7, 3, 0, 0, (w >> 34 & 31) as i32),
                        op(0xbf, 4, 10, 0, 0), op(0x07, 4, 0, 0, -8),
                        op(0x85, 0, 0, 0, k as i32), op(0x79, 5, 10, -8, 0),
                    ]);
                }
            }
        }
        c.extend(regs.iter().enumerate().map(|(i, r)| op(0x7b, 6, *r, DATA + 8 * i as i16, 0)));
        c.extend([op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)]);
        // The function: it changes registers its caller keeps and one it does not.
        let f = c.len();
        c.extend([op(0x07, 7, 0, 0, 5), op(0x7b, 10, 2, -16, 0), op(0x79, 0, 10, -16, 0), op(0x07, 0, 0, 0, 3), op(0x95, 0, 0, 0, 0)]);
        for i in 0..f {
            if c[i] as u8 == 0x85 && c[i] >> 12 & 15 == 1 {
                c[i] = op(0x85, 0, 1, 0, (f - i - 1) as i32);
            }
        }
        Program::new(version, c, 0, (0..100u8).map(|i| i.wrapping_mul(37)).collect())
    }

    /// What a vault computes of a ledger's parts is the instance that the ledger's accounts sign for, and the code that its address names.
    #[test]
    fn a_vault_computes_the_instance_of_its_ledger() {
        use dsig_solana_wire::ledger_name::{Parts, instance, namespace};
        let (vault, checker) = ([9; 32], [8; 50]);
        let id = solana_key(&vault);
        let programs = Programs { deployed: vec![(RUNNER, Program::new(SbpfVersion::V3, vec![op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)], 0, vec![1, 2, 3]))], token: [1; 32], reserved: Reserved::runtime(), rent: crate::sbpf_zk_exec::cpi::RENT };
        let chain = Chain { id, assets: BTreeMap::from([([2; 32], 7)]), bridged: [7].into_iter().collect(), programs, profile: BinZkProfile::Everyday80 };
        let mut world = World::default();
        let solana = Some(world.add(chain));
        for (solana, floors) in [(None, None), (solana, None), (None, Some(checker)), (solana, Some(checker))] {
            let of = StepChain { id, profile: BinZkProfile::Everyday80, solana, floors };
            let (parts, code) = (of.shown(&world).unwrap(), of.code(&world).unwrap());
            let p = Parts::read(&mut l1::Reader(&parts)).unwrap();
            assert_eq!((p.instance(&vault), p.code()), (of.instance(), code));
            let shown = [&[0][..], &parts].concat();
            assert_eq!(instance(&dsig_solana_wire::keccak::HostKeccak256, &vault, &[0; 32], &namespace([4; 8], &code), &mut l1::Reader(&shown)), Ok(of.instance()));
        }
    }

    /// The claim of the message that runs `p` once on `data`, by the executor of the execution book, and what L1 makes of it. Either
    /// is `None` where the run fails.
    fn both(p: Program, data: Vec<u8>) -> (Option<Root>, Option<Root>) {
        let cell = AccountInfoSnapshot { pubkey: CELL, lamports: 1_000_000, owner: RUNNER, executable: false, data };
        both_on(p, vec![cell], &Marks::new(), &[Instruction { program: RUNNER, accounts: vec![(CELL, false, true)], data: vec![1, 2, 3] }])
    }

    fn both_on(p: Program, cells: Vec<AccountInfoSnapshot>, marks: &Marks, ixs: &[Instruction]) -> (Option<Root>, Option<Root>) {
        let (book, here, _) = after_both(p, cells, marks, ixs);
        (book, here)
    }

    /// The same of the accounts `cells`, some of which came down under `marks`, and the instructions `ixs`; and the accounts as the walk leaves them.
    fn after_both(p: Program, cells: Vec<AccountInfoSnapshot>, marks: &Marks, ixs: &[Instruction]) -> (Option<Root>, Option<Root>, Vec<AccountInfoSnapshot>) {
        let p = if p.version() != SbpfVersion::V3 {
            let min_ro = (p.text_vaddr() - l1::TEXT_BASE) as usize + 8 * p.code().len();
            if p.rodata().len() < min_ro {
                let mut ro = p.rodata().to_vec();
                ro.resize(min_ro, 0);
                Program::new(p.version(), p.code().to_vec(), p.entry(), ro).with_text_vaddr(p.text_vaddr())
            } else {
                p
            }
        } else {
            p
        };
        let payer = SigningKey::from_bytes(&[7; 32]);
        let id = solana_key(&[9; 32]);
        // The program is the token program where an instruction is for that.
        let runs = if ixs.iter().any(|i| i.program == l1::TOKEN) { l1::TOKEN } else { RUNNER };
        let programs = Programs { deployed: vec![(runs, p)], token: [1; 32], reserved: Reserved::runtime(), rent: crate::sbpf_zk_exec::cpi::RENT };
        let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: BinZkProfile::Everyday80 };
        let mut world = World::default();
        let of = StepChain { id, profile: BinZkProfile::Everyday80, solana: Some(world.add(chain.clone())), floors: None };
        let pk = payer.verifying_key().to_bytes();
        let purse = AccountInfoSnapshot { pubkey: pk, lamports: 1_000_000, owner: [0; 32], executable: false, data: vec![] };
        let m = message(&chain, 0, &pk, ixs);
        // In the message's order, and those that are not there with nothing.
        let place = |k: &Address| message_accounts(&m).unwrap().iter().position(|x| x == k);
        let mut before: Vec<_> = std::iter::once(purse).chain(cells).filter(|a| place(&a.pubkey).is_some()).collect();
        before.sort_by_key(|a| place(&a.pubkey));
        let there = |a: &AccountInfoSnapshot| a.lamports != 0 || marks.contains_key(&a.pubkey);
        let mut run = |_: usize, t: &_, i: &_| execute(&chain.programs, t, i, INSTRUCTION_UNITS).map(|o| o.0).map_err(|e| format!("{e:?}"));
        let steps = |after: &[AccountInfoSnapshot], left: &Marks| -> Vec<EvItem> {
            let item = |(b, a): (&AccountInfoSnapshot, &AccountInfoSnapshot)| EvItem::Write {
                key: super::super::short(&solana_key(&b.pubkey)),
                old: there(b).then(|| step_account_of(b, marks).unwrap()),
                new: step_account_of(a, left).unwrap(),
            };
            before.iter().zip(after).map(item).collect()
        };
        let tx = message_tx(&chain, &m, &[]).unwrap();
        let claim = |items, fee| Claim::Evidence { tx, slot: 4, fee, items };
        let expected = walk(&chain, &m, &before, &marks.clone().into(), &BTreeMap::new(), &mut run).ok();
        let left = expected.as_ref().map_or(vec![], |w| w.after.clone());
        let expected = expected.map(|w| digest(&of, &[claim(steps(&w.after, &w.marks), w.fee)]).unwrap());
        // What L1 is given says nothing of the accounts after.
        let mut accounts = Vec::new();
        for a in &before {
            let room = 512;
            let (n, cap, mark) = (a.data.len() as u64, (a.data.len() + room).next_multiple_of(8), marks.get(&a.pubkey).map_or(0, |m| m + 1));
            accounts.extend([&(there(a) as u64).to_le_bytes()[..], &a.lamports.to_le_bytes(), &a.owner, &n.to_le_bytes(), &(cap as u64).to_le_bytes(), &mark.to_le_bytes(), &a.data].concat());
            accounts.resize(accounts.len() + cap - a.data.len(), 0);
        }
        let begin = [&(m.len() as u16).to_le_bytes()[..], &(accounts.len() as u32).to_le_bytes(), &4u64.to_le_bytes()].concat();
        let space = (HEAD + MESSAGE + l1::STACK + l1::HEAP + accounts.len() + 48_000).next_multiple_of(8);
        let signed = vec![(pk, payer.sign(&m).to_bytes(), m.clone())];
        let s = Script { shows: vec![Show::Transaction { message: m, accounts, begin, signed, ordered: false }], stack: l1::STACK, heap: l1::HEAP, space };
        (expected, rehearse(&world, &of, &s, &BTreeMap::new()).ok(), left)
    }

    /// L1's interpreter and the execution book's executor end random programs alike, in the three versions a cluster runs: the same
    /// accounts, or both a failure.
    #[test]
    fn l1_runs_bytecode_as_the_book_does() {
        for version in [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V3] {
            let (mut ran, mut failed) = (0, 0);
            for seed in 0..600u32 {
                let bound = |what: &[u8]| XofRng::bound([version as u8; 32], b"l1-interpreter", &[&seed.to_le_bytes(), what], &[]);
                let mut rng = bound(b"data");
                let data: Vec<u8> = (0..72).map(|_| rng.next_u64() as u8).collect();
                let of = |n: usize| both(program(version, &mut bound(b"program"), n), data.clone());
                let (book, here) = of(1 + seed as usize % 40);
                if book != here {
                    // A shorter program is a longer one's beginning.
                    let n = (1..).find(|n| { let (book, here) = of(*n); book != here }).expect("the program itself");
                    let code = program(version, &mut bound(b"program"), n).code().to_vec();
                    panic!("{version:?}, program {seed} parts at step {n}: {:x?}", &code[9..code.len() - 15]);
                }
                if book.is_some() { ran += 1 } else { failed += 1 }
            }
            println!("{version:?}: {ran} programs ended, {failed} failed, alike in both");
            assert!(ran > 200 && failed > 10);
        }
    }

    /// What the runtime does not let a program leave, L1 does not either: another's lamports, lamports from nowhere, data longer than
    /// may be; and what it does.
    #[test]
    fn l1_keeps_the_runtimes_rules() {
        let with = |body: &[u64]| {
            let code = [body, &[op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)]].concat();
            both(Program::new(SbpfVersion::V0, code, 0, vec![]), vec![5; 72])
        };
        let (book, here) = with(&[op(0x7a, 1, 0, DATA, 77)]);
        assert!(book.is_some() && book == here);
        for (what, body) in [
            ("a lamport more", vec![op(0x79, 2, 1, 80, 0), op(0x07, 2, 0, 0, 1), op(0x7b, 1, 2, 80, 0)]),
            ("a lamport less", vec![op(0x79, 2, 1, 80, 0), op(0x07, 2, 0, 0, -1), op(0x7b, 1, 2, 80, 0)]),
            ("a longer account than an instruction may make", vec![op(0x7a, 1, 0, 88, 72 + 10_241)]),
            ("an owner changed with data left", vec![op(0x7a, 1, 0, 48, 1)]),
            ("an error", vec![op(0xb7, 0, 0, 0, 1), op(0x95, 0, 0, 0, 0)]),
            ("a run without end", vec![op(0x05, 0, 0, -1, 0)]),
            ("a store to the program", vec![op(0x18, 2, 0, 0, 0), op(0, 0, 0, 0, 1), op(0x7a, 2, 0, 0, 0)]),
            ("an invocation", vec![op(0x85, 0, 0, 0, crate::sbpf_zk_exec::cpi::INVOKE_SIGNED_C as i32)]),
        ] {
            assert_eq!(with(&body), (None, None), "{what}");
        }
        // Shorter; and with its owner changed once its data is zero, to the System program, but to no other: a program here has the accounts that came
        // down to it.
        let (book, here) = with(&[op(0x7a, 1, 0, 88, 8)]);
        assert!(book.is_some() && book == here);
        let zero: Vec<u64> = (0..9).map(|i| op(0x7a, 1, 0, DATA + 8 * i, 0)).collect();
        let (book, here) = with(&[&zero[..], &(0..4).map(|i| op(0x7a, 1, 0, 48 + 8 * i, 0)).collect::<Vec<_>>()].concat());
        assert!(book.is_some() && book == here);
        assert_eq!(with(&[&zero[..], &[op(0x7a, 1, 0, 48, 1)]].concat()), (None, None));
    }

    #[test]
    fn owned_and_borrowed_walks_release_the_same_image() {
        use super::super::super::evidence::{Aside, release_data};
        use dsig_solana_wire::crossing::{SEALED, marked};
        let programs = Programs { deployed: vec![], token: [1; 32], reserved: Reserved::runtime(), rent: crate::sbpf_zk_exec::cpi::RENT };
        let chain = Chain { id: solana_key(&[9; 32]), assets: BTreeMap::new(), bridged: Default::default(), programs, profile: BinZkProfile::Everyday80 };
        let payer = [7; 32];
        let purse = AccountInfoSnapshot { pubkey: payer, lamports: 1_000_000, owner: [0; 32], executable: false, data: vec![] };
        let data: Vec<u8> = (0..8193).map(|i| (i * 7) as u8).collect();
        let amount = 100_000_000;
        let sealed = [&BRIDGE_PROGRAM[..], &RUNNER, &data].concat();
        let cell = AccountInfoSnapshot { pubkey: CELL, lamports: amount, owner: BRIDGE_PROGRAM, executable: false, data: sealed };
        let ix = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(CELL, false, true)], data: release_data(amount, &marked(17, &RUNNER, &data)) };
        let msg = message(&chain, 0, &payer, &[ix]);
        let aside = Aside::from(Marks::from([(CELL, 17)]));
        let before = vec![purse, cell];
        let calls = BTreeMap::new();
        let w = walk(&chain, &msg, &before, &aside, &calls, &mut |_, _, _| unreachable!()).unwrap();
        let written = [payer, CELL];
        let maxima = sizes(&chain, &msg, &written, &before, &aside, &calls).unwrap();
        assert_eq!(maxima[&CELL], SEALED + data.len());
        let (proof, owned) = SolanaProof::run(&chain, msg, vec![], &written, before, &aside, &[]).unwrap();
        assert_eq!(proof.before[1].data.len(), SEALED + data.len());
        assert_eq!(owned.after, w.after);
        assert_eq!(owned.most, w.most);
        assert_eq!(owned.fee, w.fee);
        assert_eq!(owned.gone, w.gone);
        assert!(owned.marks.is_empty());
        assert_eq!(owned.gone, [(17, AccountInfoSnapshot { pubkey: CELL, lamports: amount, owner: RUNNER, executable: false, data })]);
    }

    #[test]
    fn consecutive_invocations_read_the_updated_image() {
        let code = vec![
            op(0x79, 2, 1, DATA, 0), op(0x07, 2, 0, 0, 1), op(0x7b, 1, 2, DATA, 0),
            op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0),
        ];
        let mut data = vec![0; 8192];
        data[8191] = 42;
        let cell = AccountInfoSnapshot { pubkey: CELL, lamports: 100_000_000, owner: RUNNER, executable: false, data: data.clone() };
        let ix = || Instruction { program: RUNNER, accounts: vec![(CELL, false, true)], data: vec![] };
        let (book, here, after) = after_both(Program::new(SbpfVersion::V0, code, 0, vec![]), vec![cell], &Marks::new(), &[ix(), ix()]);
        assert!(book.is_some());
        assert_eq!(book, here);
        data[0] = 2;
        assert_eq!(after.iter().find(|a| a.pubkey == CELL).unwrap().data, data);
    }

    /// The counter's program, `crossing-counter-sbf`, as the instances have it.
    fn counters() -> Program {
        let elf = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"));
        let (code, ro, entry) = dsig_solana_wire::crossing::strict_elf(elf).unwrap();
        Program::new(SbpfVersion::V3, code.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect(), entry as usize, ro.to_vec())
    }

    /// An account is made where the address came down, by a program and by the System program in a message, and nowhere else: L1 refuses what the walk refuses, and finds
    /// the same claim where it does not.
    #[test]
    fn l1_makes_accounts_where_the_walk_does() {
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        let (k, bump) = (0..=255u8).rev().find_map(|b| Some((derive_address(&[b"counter".to_vec(), pk.to_vec(), vec![b]], &RUNNER)?, b))).unwrap();
        let at = |lamports, owner, data: Vec<u8>| AccountInfoSnapshot { pubkey: k, lamports, owner, executable: false, data };
        let (marked, none) = (Marks::from([(k, 3)]), Marks::new());
        let system = (SYSTEM_PROGRAM, false, false);
        let make = |how: u8, bump: u8| Instruction { program: RUNNER, accounts: vec![(k, false, true), (pk, true, true), system], data: vec![how, bump] };
        let call = |data: &[u8]| Instruction { program: RUNNER, accounts: vec![(k, false, true), (pk, true, true)], data: data.to_vec() };
        let there = [&pk[..], &4u64.to_le_bytes()].concat();
        let to = (BRIDGE_PROGRAM, false, false);
        let empty = Instruction { program: RUNNER, accounts: vec![(k, false, true), (pk, true, true), system, to, system, system, to, (pk, true, true)], data: [&b"SSQcross\x02"[..], &[bump]].concat() };
        let cases = [
            ("made at once", at(1, [0; 32], vec![]), true, vec![make(0, bump)], true),
            ("made in steps", at(1, [0; 32], vec![]), true, vec![make(1, bump), call(&[5])], true),
            ("one that has lamports enough", at(900_000, [0; 32], vec![]), true, vec![make(1, bump)], true),
            ("one that was closed, by CreateAccount", at(0, [0; 32], vec![]), true, vec![make(1, bump)], true),
            ("not the program's address", at(1, [0; 32], vec![]), true, vec![make(0, bump.wrapping_sub(1))], false),
            ("an address that did not come down", at(0, [0; 32], vec![]), false, vec![make(0, bump)], false),
            ("the same by CreateAccount", at(0, [0; 32], vec![]), false, vec![make(1, bump)], false),
            ("the same with a lamport", at(1, [0; 32], vec![]), false, vec![make(1, bump)], false),
            ("one that is there", at(900_000, RUNNER, there.clone()), true, vec![make(0, bump)], false),
            ("closed", at(900_000, RUNNER, there.clone()), true, vec![call(&[])], true),
            ("closed and made again", at(900_000, RUNNER, there.clone()), true, vec![call(&[]), make(0, bump), call(&[9])], true),
            ("nothing leaves", at(1, [0; 32], vec![]), true, vec![empty.clone()], true),
            ("nothing leaves, with a lamport of the payer", at(0, [0; 32], vec![]), true, vec![empty.clone()], true),
            ("nothing leaves that did not come down", at(1, [0; 32], vec![]), false, vec![empty.clone()], false),
            ("a counter does not leave as nothing", at(900_000, RUNNER, there), true, vec![empty], false),
        ];
        for (what, cell, down, ixs, may) in cases {
            let (book, here) = both_on(counters(), vec![cell], if down { &marked } else { &none }, &ixs);
            assert_eq!(book.is_some(), may, "{what}");
            assert_eq!(book, here, "{what}");
        }

        // In a message, for the address of a key.
        let me = Marks::from([(pk, 3)]);
        let ix = |program, accounts, data: Vec<u8>| Instruction { program, accounts, data };
        let mine = || vec![(pk, true, true)];
        let allocate = |n: u64| ix(SYSTEM_PROGRAM, mine(), [&[8, 0, 0, 0][..], &n.to_le_bytes()].concat());
        let assign = |to: Address| ix(SYSTEM_PROGRAM, mine(), [&[1, 0, 0, 0][..], &to].concat());
        let create = |tag: u8, lamports: u64, space: u64, accounts| ix(SYSTEM_PROGRAM, accounts, [&[tag, 0, 0, 0][..], &lamports.to_le_bytes(), &space.to_le_bytes(), &RUNNER].concat());
        let take = ix(BRIDGE_PROGRAM, vec![(pk, true, true), (pk, true, true), system, system, to], vec![dsig_solana_wire::crossing::TAKE]);
        let cases = [
            ("allocated and given", true, vec![allocate(40), assign(RUNNER)], true),
            ("given", true, vec![assign(RUNNER)], true),
            ("given twice", true, vec![assign(RUNNER), assign(CELL)], false),
            ("more than there is room for on Solana", true, vec![allocate((10 << 20) + 1)], false),
            ("not come down", false, vec![allocate(40)], false),
            ("given, not come down", false, vec![assign(RUNNER)], false),
            ("given to a token program", true, vec![assign(l1::TOKEN)], false),
            ("given to the bridge", true, vec![assign(BRIDGE_PROGRAM)], false),
            ("made something at once", true, vec![create(13, 0, 40, mine())], true),
            ("made something where lamports are, by CreateAccount", true, vec![create(0, 0, 40, vec![(pk, true, true), (pk, true, true)])], false),
            ("nothing leaves", true, vec![take.clone()], true),
            ("nothing leaves that did not come down", false, vec![take.clone()], false),
            ("what is there does not leave as nothing", true, vec![allocate(8), take], false),
        ];
        for (what, down, ixs, may) in cases {
            let (book, here) = both_on(counters(), vec![], if down { &me } else { &none }, &ixs);
            assert_eq!(book.is_some(), may, "{what}");
            assert_eq!(book, here, "{what}");
        }
    }

    /// A program asks for the address of some seeds, or looks for one: L1 finds what the book does, after as many trials, and neither goes on where the runtime does not.
    #[test]
    fn l1_looks_for_addresses_as_the_book_does() {
        // One seed of `len` bytes at the account's data, `count` descriptors of it, the program's id over the same bytes; the answer goes to the account as well.
        let ask = |number: u32, count: i32, len: i32, out: i32, bump: i32, desc: i32| {
            let mut c = vec![op(0xbf, 6, 1, 0, 0), op(0xbf, 7, 1, 0, 0), op(0x07, 7, 0, 0, DATA as i32), op(0xb7, 8, 0, 0, len)];
            (0..16i16).for_each(|i| c.extend([op(0x7b, 10, 7, -264 + 16 * i, 0), op(0x7b, 10, 8, -256 + 16 * i, 0)]));
            c.extend([op(0xbf, 1, 10, 0, 0), op(0x07, 1, 0, 0, -264 + desc), op(0xb7, 2, 0, 0, count), op(0xbf, 3, 7, 0, 0)]);
            c.extend([op(0xbf, 4, 7, 0, 0), op(0x07, 4, 0, 0, out), op(0xbf, 5, 7, 0, 0), op(0x07, 5, 0, 0, bump), op(0x85, 0, 0, 0, number as i32)]);
            // What it returned is in the account too, and the run ends well.
            c.extend([op(0x73, 7, 0, 71, 0), op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)]);
            Program::new(SbpfVersion::V0, c, 0, vec![])
        };
        let (find, create) = (number::TRY_FIND_PROGRAM_ADDRESS, number::CREATE_PROGRAM_ADDRESS);
        let mut points = 0;
        for i in 0..40u8 {
            let data = [i.wrapping_mul(37); 72];
            for (n, count, len) in [(find, 1, 32), (find, 15, i as i32 % 33), (find, 0, 0), (create, 16, 5), (create, 1, 32)] {
                let (book, here) = both(ask(n, count, len, 32, 64, 0), data.to_vec());
                assert!(book.is_some() && book == here, "{i}: {n:x} of {count} seeds of {len}");
            }
            let seeds = vec![vec![data[0]; 32]];
            points += derive_address(&seeds, &[data[0]; 32]).is_none() as usize;
        }
        assert!(points > 5 && points < 35, "{points}");
        for (what, p) in [
            ("16 seeds and a number", ask(find, 16, 1, 32, 64, 0)),
            ("17 seeds", ask(create, 17, 1, 32, 64, 0)),
            ("a seed of 33 bytes", ask(find, 1, 33, 32, 64, 0)),
            ("the number in the address", ask(find, 1, 32, 32, 40, 0)),
            ("descriptors at an odd place", ask(find, 1, 0, 32, 64, 4)),
            ("an answer beyond what there is", ask(find, 1, 32, 200_000, 64, 0)),
        ] {
            assert_eq!(both(p, vec![5; 72]), (None, None), "{what}");
        }
    }

    mod elf {
        include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/tests/solana_squared_l1/elf.rs"));
    }

    /// Token accounts that came down: L1 refuses what the walk refuses, and finds the same claim where it does not.
    #[test]
    fn l1_sends_token_accounts_as_the_walk_does() {
        use dsig_solana_wire::crossing::{SEND_TOKEN, TAKE};
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        let spl = elf::load_elf(std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/../../../solana-lift/programs/spl_token.so")));
        let (a, b) = ([0x32; 32], [0x33; 32]);
        let account = |k: Address, owner: Address, amount: u64, change: &[(usize, u8)]| {
            let mut data = vec![0; 165];
            (data[..32].fill(9), data[32..64].copy_from_slice(&owner), data[64..72].copy_from_slice(&amount.to_le_bytes()));
            data[108] = 1;
            change.iter().for_each(|(at, v)| data[*at] = *v);
            AccountInfoSnapshot { pubkey: k, lamports: 2_000_000, owner: l1::TOKEN, executable: false, data }
        };
        let system = (SYSTEM_PROGRAM, false, false);
        let of_token = |accounts: Vec<(Address, bool, bool)>, data: Vec<u8>| Instruction { program: l1::TOKEN, accounts, data };
        let pay = |n: u64| of_token(vec![(a, false, true), (b, false, true), (pk, true, false)], [&[3][..], &n.to_le_bytes()].concat());
        let close = of_token(vec![(a, false, true), (pk, true, true), (pk, true, false)], vec![9]);
        let send = |data: Vec<u8>| Instruction { program: BRIDGE_PROGRAM, accounts: vec![(a, false, true), (pk, true, false), system, system, (BRIDGE_PROGRAM, false, false)], data };
        let plain = |n| vec![account(a, pk, n, &[]), account(b, [3; 32], 5, &[])];
        let one = |owner, change: &[(usize, u8)]| vec![account(a, owner, 100, change)];
        let (both_down, first, none) = (Marks::from([(a, 3), (b, 4)]), Marks::from([(a, 3)]), Marks::new());
        // The token program is named so that each has it: a payment of nothing to itself.
        let still = of_token(vec![(a, false, true), (a, false, true), (pk, true, false)], [&[3][..], &0u64.to_le_bytes()].concat());
        let cases = [
            ("paid", plain(100), &both_down, vec![pay(30)], true),
            ("paid and sent", plain(100), &both_down, vec![pay(30), send(vec![SEND_TOKEN])], true),
            ("more than there is", plain(100), &both_down, vec![pay(101)], false),
            ("sent", one(pk, &[]), &first, vec![still.clone(), send(vec![SEND_TOKEN])], true),
            ("sent and paid from", plain(100), &both_down, vec![send(vec![SEND_TOKEN]), pay(1)], false),
            ("sent, not come down", one(pk, &[]), &none, vec![still.clone(), send(vec![SEND_TOKEN])], false),
            ("sent by another", one([3; 32], &[]), &first, vec![send(vec![SEND_TOKEN]), of_token(vec![(a, false, true)], vec![17])], false),
            ("sent with a delegate", one(pk, &[(72, 1), (76, 7)]), &first, vec![still.clone(), send(vec![SEND_TOKEN])], false),
            ("sent, for somebody to close", one(pk, &[(129, 1), (133, 7)]), &first, vec![still.clone(), send(vec![SEND_TOKEN])], true),
            ("sent as an address with nothing", one(pk, &[]), &first, vec![still, send(vec![TAKE])], false),
            ("closed", plain(0)[..1].to_vec(), &first, vec![close.clone()], false),
            ("closed, one of the ledger's own", plain(0)[..1].to_vec(), &none, vec![close], true),
        ];
        for (what, cells, marks, ixs, may) in cases {
            let (book, here) = both_on(spl.clone(), cells, marks, &ixs);
            assert_eq!(book.is_some(), may, "{what}");
            assert_eq!(book, here, "{what}");
        }
    }

    /// The two questions about the rent, wherever the program has the answer written, and those that an instance does not answer.
    #[test]
    fn l1_tells_the_rent_the_book_does() {
        let sysvar = |id: &Address, from: u64, n: u64| {
            // The id is written on the stack, and the answer goes to the account.
            let mut c: Vec<u64> = Vec::new();
            for (i, w) in id.chunks(8).enumerate() {
                let w = u64::from_le_bytes(w.try_into().unwrap());
                c.extend([op(0x18, 2, 0, 0, w as u32 as i32), op(0, 0, 0, 0, (w >> 32) as i32), op(0x7b, 10, 2, -32 + 8 * i as i16, 0)]);
            }
            c.extend([op(0xbf, 2, 1, 0, 0), op(0x07, 2, 0, 0, DATA as i32 + 3), op(0xbf, 1, 10, 0, 0), op(0x07, 1, 0, 0, -32)]);
            c.extend([op(0xb7, 3, 0, 0, from as i32), op(0xb7, 4, 0, 0, n as i32), op(0x85, 0, 0, 0, number::GET_SYSVAR as i32), op(0x95, 0, 0, 0, 0)]);
            c
        };
        let rent = |at: i32| vec![op(0x07, 1, 0, 0, DATA as i32 + at), op(0x85, 0, 0, 0, number::GET_RENT_SYSVAR as i32), op(0x95, 0, 0, 0, 0)];
        let (id, clock) = (crate::sbpf_zk_exec::SYSVAR_RENT_ID, crate::sbpf_zk_exec::SYSVAR_CLOCK_ID);
        for (what, code, may) in [
            ("all of it", rent(8), true),
            ("where nothing may be written so", rent(9), false),
            ("a part", sysvar(&id, 0, 8), true),
            ("another part", sysvar(&id, 5, 12), true),
            ("more than there is", sysvar(&id, 5, 13), false),
            ("nothing", sysvar(&id, 0, 0), false),
            ("the clock", sysvar(&clock, 0, 8), false),
            ("the clock, by its own", vec![op(0x07, 1, 0, 0, DATA as i32), op(0x85, 0, 0, 0, number::GET_CLOCK_SYSVAR as i32), op(0x95, 0, 0, 0, 0)], false),
        ] {
            let (book, here) = both(Program::new(SbpfVersion::V0, code, 0, vec![]), vec![5; 72]);
            assert_eq!(book.is_some(), may, "{what}");
            assert_eq!(book, here, "{what}");
        }
    }

    /// Memory as a program lays it out from `HEAP` on, for one that copies it there.
    struct Laid(Vec<u8>);

    const HEAP_AT: u64 = 3 << 32;

    impl Laid {
        fn put(&mut self, b: &[u8]) -> u64 {
            let at = HEAP_AT + self.0.len() as u64;
            self.0.extend(b);
            self.0.resize(self.0.len().next_multiple_of(8), 0);
            at
        }
        fn words(&mut self, w: &[u64]) -> u64 {
            self.put(&w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>())
        }
    }

    /// The System program is invoked by C's call and by Rust's, each with its own layout of the same invocation. `signs`: with the seeds of the address.
    #[test]
    fn l1_invokes_by_both_calls() {
        use crate::sbpf_zk_exec::cpi::{INVOKE_SIGNED_C, INVOKE_SIGNED_RUST};
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        let (k, bump) = (0..=255u8).rev().find_map(|b| Some((derive_address(&[pk.to_vec(), vec![b]], &RUNNER)?, b))).unwrap();
        // Where the two accounts are in the input: after the count, and after the first, which has no data.
        let input = 4u64 << 32;
        let at = [input + 8, input + 8 + 96 + 10_240];
        // `tag`: which of the System program's two ways to make an account; the older one names who pays first. `more`: lamports that the program says are in the account while it
        // invokes, and takes away after.
        let program = |c: bool, signs: bool, lamports: u64, tag: u8, more: i32| {
            let mut m = Laid(vec![]);
            let ix = [&[tag, 0, 0, 0][..], &lamports.to_le_bytes(), &40u64.to_le_bytes(), &RUNNER].concat();
            let data = m.put(&ix);
            let system = m.put(&SYSTEM_PROGRAM);
            let instr = if c {
                let metas = if tag == 0 { [at[1] + 8, 0x101, at[0] + 8, 0x101] } else { [at[0] + 8, 0x101, at[1] + 8, 0x101] };
                let metas = m.words(&metas);
                m.words(&[system, metas, 2, data, ix.len() as u64])
            } else {
                let (one, two) = if tag == 0 { (&pk, &k) } else { (&k, &pk) };
                let metas = m.put(&[&one[..], &[1, 1], two, &[1, 1]].concat());
                let head = [metas, 2, 2, data, ix.len() as u64, ix.len() as u64].map(u64::to_le_bytes).concat();
                m.put(&[&head[..], &SYSTEM_PROGRAM].concat())
            };
            let infos: Vec<u64> = at
                .iter()
                .flat_map(|a| {
                    if c {
                        vec![a + 8, a + 72, 0, a + 88, a + 40, u64::MAX, 0x101]
                    } else {
                        let (lamports, data) = (m.words(&[1, 1, 0, a + 72]), m.words(&[1, 1, 0, a + 88, 0]));
                        vec![a + 8, lamports, data, a + 40, u64::MAX, 0x101]
                    }
                })
                .collect();
            let infos = m.words(&infos);
            let (one, two) = (m.put(&pk), m.put(&[bump]));
            let list = m.words(&[one, 32, two, 1]);
            let seeds = m.words(&[list, 2]);
            let wide = |r: u8, w: u64| [op(0x18, r, 0, 0, w as u32 as i32), op(0, 0, 0, 0, (w >> 32) as i32)];
            let mut code = [wide(1, HEAP_AT), wide(2, 1 << 32), wide(3, m.0.len() as u64)].concat();
            code.push(op(0x85, 0, 0, 0, number::MEMCPY as i32));
            let adds = |n: i32| [&wide(6, at[0])[..], &[op(0x79, 7, 6, 72, 0), op(0x07, 7, 0, 0, n), op(0x7b, 6, 7, 72, 0)]].concat();
            code.extend(adds(more));
            code.extend([wide(1, instr), wide(2, infos), wide(3, 2), wide(4, seeds), wide(5, signs as u64)].concat());
            code.push(op(0x85, 0, 0, 0, if c { INVOKE_SIGNED_C } else { INVOKE_SIGNED_RUST } as i32));
            // It finds the account as it was made: 40 bytes, its own.
            code.extend(adds(-more));
            code.extend([op(0x79, 1, 6, 80, 0), op(0x15, 1, 0, 1, 40), op(0x95, 0, 0, 0, 0), op(0x72, 6, 0, 88, 9), op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)]);
            Program::new(SbpfVersion::V0, code, 0, m.0)
        };
        let marked = Marks::from([(k, 3)]);
        let cell = |lamports| AccountInfoSnapshot { pubkey: k, lamports, owner: SYSTEM_PROGRAM, executable: false, data: vec![] };
        let ix = Instruction { program: RUNNER, accounts: vec![(k, false, true), (pk, true, true), (SYSTEM_PROGRAM, false, false)], data: vec![] };
        for c in [true, false] {
            for (what, held, signs, lamports, tag, more, may) in [
                ("made and paid for", 1, true, 500_000, 13, 0, true),
                ("made with what it has", 500_000, true, 0, 13, 0, true),
                ("made with less than its rent", 1, true, 0, 13, 0, false),
                ("without its signature", 1, false, 500_000, 13, 0, false),
                ("with more than the payer has", 1, true, 1_000_000, 13, 0, false),
                ("by CreateAccount", 0, true, 500_000, 0, 0, true),
                ("by CreateAccount, where a lamport is", 1, true, 500_000, 0, 0, false),
                ("with lamports from nowhere until it returns", 1, true, 500_000, 13, 5, false),
            ] {
                let (book, here) = both_on(program(c, signs, lamports, tag, more), vec![cell(held)], &marked, std::slice::from_ref(&ix));
                assert_eq!(book.is_some(), may, "{what}, {c}");
                assert_eq!(book, here, "{what}, {c}");
            }
        }
    }

    /// An account that its program leaves without lamports is an empty address when the transaction ends, whatever is still in it; and one that came down still has its number.
    #[test]
    fn an_account_without_lamports_ends_with_the_transaction() {
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        // All lamports of the first account go to the second, which is after its 72 bytes of data.
        let second = (DATA as i32 - 8) + 8 + 72 + 10_240 + 8;
        let drains = |left: i32| vec![
            op(0x79, 2, 1, 80, 0), op(0x7a, 1, 0, 80, left), op(0x07, 2, 0, 0, -left), op(0x07, 1, 0, 0, second), op(0x79, 3, 1, 72, 0), op(0x0f, 3, 2, 0, 0), op(0x7b, 1, 3, 72, 0),
            op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0),
        ];
        let cell = |lamports| AccountInfoSnapshot { pubkey: CELL, lamports, owner: RUNNER, executable: false, data: vec![5; 72] };
        let ix = Instruction { program: RUNNER, accounts: vec![(CELL, false, true), (pk, true, true)], data: vec![] };
        // One that came down is not left with less than its rent, 515,000, unless it had no more.
        for (held, left, may) in [(600_000, 515_000, true), (600_000, 514_999, false), (1_000, 1_000, true), (1_000, 999, false)] {
            let (book, here, _) = after_both(Program::new(SbpfVersion::V0, drains(left), 0, vec![]), vec![cell(held)], &Marks::from([(CELL, 3)]), std::slice::from_ref(&ix));
            assert_eq!((book.is_some(), book == here), (may, true), "{held} to {left}");
        }
        for marks in [Marks::new(), Marks::from([(CELL, 3)])] {
            let (book, here, left) = after_both(Program::new(SbpfVersion::V0, drains(0), 0, vec![]), vec![cell(1_000)], &marks, std::slice::from_ref(&ix));
            assert!(book.is_some() && book == here);
            let gone = left.iter().find(|a| a.pubkey == CELL).unwrap();
            assert_eq!((gone.lamports, gone.owner, gone.data.len()), (0, SYSTEM_PROGRAM, 0));
        }
    }

    /// No program is told that nothing is at an address which may have an account above: a derived one that did not come down. A wallet's is as it is here.
    #[test]
    fn a_program_is_not_told_that_nothing_is_above() {
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        let wallet = SigningKey::from_bytes(&[8; 32]).verifying_key().to_bytes();
        let stop = (0..=255u8).rev().find_map(|b| derive_address(&[b"stop".to_vec(), vec![b]], &RUNNER)).unwrap();
        let of = |pubkey, lamports, owner, data: Vec<u8>| AccountInfoSnapshot { pubkey, lamports, owner, executable: false, data };
        let counter = of(CELL, 900_000, RUNNER, [&pk[..], &4u64.to_le_bytes()].concat());
        let nothing = |k, lamports| of(k, lamports, SYSTEM_PROGRAM, vec![]);
        // Count unless there is an account at `k`; and pay it.
        let unless = |k| Instruction { program: RUNNER, accounts: vec![(CELL, false, true), (pk, true, true), (k, false, false)], data: vec![2, 5] };
        let tip = |k| Instruction { program: RUNNER, accounts: vec![(CELL, false, true), (pk, true, true), (k, false, true), (SYSTEM_PROGRAM, false, false)], data: vec![3, 9] };
        for (what, third, down, ix, may) in [
            ("a derived address that was not sent", nothing(stop, 0), false, unless(stop), false),
            ("the same with a lamport", nothing(stop, 1), false, unless(stop), false),
            ("the same, sent", nothing(stop, 1), true, unless(stop), true),
            ("one that was sent and has an account", of(stop, 900_000, RUNNER, vec![1; 40]), true, unless(stop), false),
            ("a wallet", nothing(wallet, 0), false, unless(wallet), true),
            ("a payment to a wallet that has nothing here", nothing(wallet, 0), false, tip(wallet), true),
            ("a payment to a derived address that was not sent", nothing(stop, 5), false, tip(stop), false),
            ("a payment to one that was", nothing(stop, 1), true, tip(stop), true),
        ] {
            let marks: Marks = [(CELL, 3)].into_iter().chain(down.then_some((stop, 4))).collect();
            let (book, here) = both_on(counters(), vec![counter.clone(), third], &marks, &[ix]);
            assert_eq!(book.is_some(), may, "{what}");
            assert_eq!(book, here, "{what}");
        }

        // The signing address of the crossing, in the instruction that names it and nowhere else. The program here succeeds only if it is told that the bridge has it.
        let mine = |skip: usize| (0..=255u8).rev().filter_map(|b| Some((derive_address(&[b"crossing".to_vec(), vec![b]], &RUNNER)?, b))).nth(skip).unwrap();
        let ((signs, bump), (other, _)) = (mine(0), mine(1));
        let second = 8 + 96 + 72 + 10_240;
        let bridge = u32::from_le_bytes(BRIDGE_PROGRAM[..4].try_into().unwrap()) as i32;
        let code = vec![
            op(0x07, 1, 0, 0, second), op(0xb7, 0, 0, 0, 1), op(0x79, 2, 1, 72, 0), op(0x55, 2, 0, 3, 0),
            op(0x61, 2, 1, 40, 0), op(0x55, 2, 0, 1, bridge), op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0),
        ];
        let hook = |b: u8| [&b"SSQcross\0"[..], &[b]].concat();
        let cell = of(CELL, 900_000, RUNNER, vec![5; 72]);
        let (first, me) = ((CELL, false, true), (pk, true, true));
        for (what, k, accounts, data, may) in [
            ("as the hook has it", signs, vec![first, (signs, false, false), me], hook(bump), true),
            ("with another bump", signs, vec![first, (signs, false, false), me], hook(bump.wrapping_sub(1)), false),
            ("another address", other, vec![first, (other, false, false), me], hook(bump), false),
            ("to write", signs, vec![first, (signs, false, true), me], hook(bump), false),
            ("elsewhere", signs, vec![first, me, (signs, false, false)], hook(bump), false),
            ("in another instruction", signs, vec![first, (signs, false, false), me], vec![1], false),
        ] {
            let ix = Instruction { program: RUNNER, accounts, data };
            // One that succeeds whatever it is told, where the address is not where the other looks.
            let code = if what == "elsewhere" { vec![op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)] } else { code.clone() };
            let (book, here, left) = after_both(Program::new(SbpfVersion::V0, code, 0, vec![]), vec![cell.clone(), nothing(k, 7)], &Marks::from([(CELL, 3)]), &[ix]);
            assert_eq!(book.is_some(), may, "{what}");
            assert_eq!(book, here, "{what}");
            assert!(!may || left.contains(&nothing(k, 7)), "it is as it was");
        }
    }

    /// One canonical `solana-squared.program/v2` digest for both real deployed binaries
    /// (`crossing_counter.so` v3 at `0x1_0000_0000` and `spl_token.so` v0 at `0x1_0000_0120`)
    /// across `ProgramEntry::digest`, `Chain::digest`, and `claim_run::Record::hash`
    /// (both single-call and chunked multi-transaction budgets).
    #[test]
    fn program_v2_digest_matches_evidence_book_and_claims_for_real_binaries() {
        use super::super::sbpf_evidence_book::ProgramEntry;
        let counter = counters();
        let spl = elf::load_elf(std::path::Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zkvm",
            "/../../../solana-lift/programs/spl_token.so"
        )));
        assert_eq!(counter.text_vaddr(), 0x1_0000_0000);
        assert_eq!(spl.text_vaddr(), 0x1_0000_0120);

        for (label, key, prog) in [("crossing_counter.so", RUNNER, &counter), ("spl_token.so", l1::TOKEN, &spl)] {
            let entry_digest = ProgramEntry::of(prog).digest(&key);

            // `Chain::parts()` commits to this exact `program/v2` digest.
            let id = solana_key(&[0x42; 32]);
            let programs = Programs {
                deployed: vec![(key, prog.clone())],
                token: l1::TOKEN,
                reserved: Reserved::runtime(),
                rent: crate::sbpf_zk_exec::cpi::RENT,
            };
            let chain = Chain {
                id,
                assets: BTreeMap::new(),
                bridged: Default::default(),
                programs,
                profile: BinZkProfile::Everyday80,
            };
            let expected_chain = super::super::super::digest50(
                b"solana-squared.chain/v1",
                &[&id, &[], &[], &entry_digest, &l1::TOKEN, &[BinZkProfile::Everyday80.id()], &crate::sbpf_zk_exec::cpi::RENT],
            );
            assert_eq!(chain.digest(), expected_chain, "{label}: Chain::digest mismatch");

            // `claim_run::Record::hash` computes the identical 50-byte digest both at once and chunked.
            let sealed = l1::program_words(&key, prog.version().as_u64(), prog.entry(), prog.text_vaddr(), prog.code(), prog.rodata());
            let parsed = Prog::read(&sealed).expect("Prog::read");
            for budget in [u64::MAX, 1_300_000] {
                let mut buf = vec![0u64; RECORD / 8];
                let rec = l1::record_mut(bytes_mut(&mut buf)).expect("record_mut");
                rec.begin([1, 2, 3, 4], &parsed);
                let mut txs = 0usize;
                while !rec.hash(&parsed, budget).expect("Record::hash") {
                    txs += 1;
                    assert!(txs < 100, "{label}: too many txs");
                }
                let (_, _, got) = rec.hashed().expect("hashed");
                assert_eq!(got, entry_digest, "{label} budget={budget}: Record::hash != ProgramEntry::digest");
            }
        }

        // Changing `text_vaddr` changes both `ProgramEntry::digest` and `Record::hash`.
        let mut shifted = spl.clone().with_text_vaddr(0x1_0000_0000);
        assert_ne!(
            ProgramEntry::of(&spl).digest(&l1::TOKEN),
            ProgramEntry::of(&shifted).digest(&l1::TOKEN),
            "ProgramEntry::digest must bind text_vaddr"
        );
        let w_orig = l1::program_words(&l1::TOKEN, spl.version().as_u64(), spl.entry(), spl.text_vaddr(), spl.code(), spl.rodata());
        let w_shift = l1::program_words(&l1::TOKEN, shifted.version().as_u64(), shifted.entry(), shifted.text_vaddr(), shifted.code(), shifted.rodata());
        let hash_one = |w: &[u64]| {
            let p = Prog::read(w).unwrap();
            let mut buf = vec![0u64; RECORD / 8];
            let r = l1::record_mut(bytes_mut(&mut buf)).unwrap();
            r.begin([9, 0, 0, 0], &p);
            assert!(r.hash(&p, u64::MAX).unwrap());
            r.hashed().unwrap().2
        };
        assert_ne!(hash_one(&w_orig), hash_one(&w_shift), "Record::hash must bind text_vaddr");
        // Verify shifted text_vaddr still matches ProgramEntry::of(&shifted).
        assert_eq!(hash_one(&w_shift), ProgramEntry::of(&shifted).digest(&l1::TOKEN));
        shifted = shifted.with_text_vaddr(0x1_0000_0120);
        assert_eq!(hash_one(&w_orig), ProgramEntry::of(&shifted).digest(&l1::TOKEN));

        // Explicit mid-leaf-boundary resume check for `flags & 2` (`0x18` lddw skip bit):
        // slot 7 (last word of leaf 0) is `0x18` (lddw), slot 8 (first word of leaf 1) has low byte `0x8d`
        // (looks like callx, but is the high word of lddw so must be skipped -> stack_len = 4096).
        // Pause `Record::hash` after exactly 1 permutation (after leaf 0, with `flags & 2` set) and resume.
        let mut cross_code = vec![op(0xb7, 0, 0, 0, 0); 7];
        cross_code.push(op(0x18, 2, 0, 0, 0)); // slot 7: lddw low word
        cross_code.push(0x8d); // slot 8: lddw high word whose low byte is 0x8d (NOT a callx!)
        cross_code.push(op(0x95, 0, 0, 0, 0)); // slot 9: exit
        let cross_prog = Program::new(SbpfVersion::V3, cross_code.clone(), 0, vec![]);
        assert_eq!(super::super::sbpf_evidence_book::legacy_stack_len(&cross_prog), 4_096);
        let cross_words = l1::program_words(&RUNNER, 3, 0, 0x1_0000_0000, &cross_code, &[]);
        let cross_parsed = Prog::read(&cross_words).unwrap();
        let mut cbuf = vec![0u64; RECORD / 8];
        let crec = l1::record_mut(bytes_mut(&mut cbuf)).unwrap();
        crec.begin([7, 0, 0, 0], &cross_parsed);
        // Step 1 block at a time across the leaf boundary: leaf 0 sets `flags & 2` at slot 7 (`0x18`),
        // leaf 1 resumes with `flags & 2` and skips slot 8 (`0x8d`), then phase 4 needs >= 2 blocks (13_200 CU).
        assert!(!crec.hash(&cross_parsed, 6_600).unwrap());
        assert!(!crec.hash(&cross_parsed, 6_600).unwrap());
        while !crec.hash(&cross_parsed, 2 * 6_600).unwrap() {}
        assert_eq!(crec.hashed().unwrap().2, ProgramEntry::of(&cross_prog).digest(&RUNNER));
    }

    /// A v0 program whose `.text` starts at `0x1_0000_0120` and executes `callx` (`0x8d`)
    /// to slot 8 (with a failing decoy at old-offset slot 44) runs identically in `execute`
    /// and `l1_claims::rehearse`, and a valid posted call is NOT provable as `stuck`,
    /// whereas sealing with wrong `0x1_0000_0000` hits decoy slot 44 and proves `stuck_holds`.
    #[test]
    fn l1_v0_callx_with_nonzero_text_offset_runs_and_is_not_stuck() {
        let lddw = |dst: u8, v: u64| [op(0x18, dst, 0, 0, v as u32 as i32), op(0, 0, 0, 0, (v >> 32) as i32)];
        let [lo, hi] = lddw(4, 0x1_0000_0120 + 8 * 8);
        // 2-account transfer program (identical to `lean_vault::guests` Agave LiteSVM test).
        let mut slots = vec![
            op(0xbf, 2, 1, 0, 0),
            op(0x07, 2, 0, 0, 21025),
            op(0x71, 3, 2, 0, 0),
            lo,
            hi,
            op(0x8d, 0, 0, 0, 4),
            op(0x95, 0, 0, 0, 0),
            op(0xb7, 0, 0, 0, 99),
            op(0x79, 5, 1, 160, 0),
            op(0x1f, 5, 3, 0, 0),
            op(0x7b, 1, 5, 160, 0),
            op(0xbf, 2, 1, 0, 0),
            op(0x07, 2, 0, 0, 10664),
            op(0x79, 5, 2, 0, 0),
            op(0x0f, 5, 3, 0, 0),
            op(0x7b, 2, 5, 0, 0),
            op(0xb7, 0, 0, 0, 0),
            op(0x95, 0, 0, 0, 0),
        ];
        while slots.len() < 44 {
            slots.push(op(0xb7, 0, 0, 0, 99));
        }
        slots.push(op(0xb7, 0, 0, 0, 42));
        slots.push(op(0x95, 0, 0, 0, 0));
        let mut ro = vec![0u8; 0x120];
        for &w in &slots {
            ro.extend_from_slice(&w.to_le_bytes());
        }
        let prog = Program::new(SbpfVersion::V0, slots, 0, ro).with_text_vaddr(0x1_0000_0120);
        let make_acct = |pubkey: Address, amount: u64| {
            let mut data = vec![0u8; 165];
            data[64..72].copy_from_slice(&amount.to_le_bytes());
            data[108] = 1;
            AccountInfoSnapshot { pubkey, lamports: 5_000_000, owner: RUNNER, executable: false, data }
        };
        let (src, dst) = ([0x55; 32], [0x66; 32]);
        let ix = Instruction { program: RUNNER, accounts: vec![(src, false, true), (dst, false, true)], data: vec![12, 42] };
        let (book, here, left) = after_both(prog, vec![make_acct(src, 1000), make_acct(dst, 0)], &Marks::new(), &[ix]);
        assert!(book.is_some());
        assert_eq!(book, here);
        assert_eq!(&left.iter().find(|a| a.pubkey == src).unwrap().data[64..72], &958u64.to_le_bytes());
        assert_eq!(&left.iter().find(|a| a.pubkey == dst).unwrap().data[64..72], &42u64.to_le_bytes());

        // STOPS control via `stuck` + `stuck_holds`: good 0x120 v0+callx call is NOT stuck;
        // forcing old `0x1_0000_0000` lands on decoy slot 44 and proves `stuck_holds`.
        let mut s_code = vec![
            lo,
            hi,
            op(0x8d, 0, 0, 0, 4),
            op(0x95, 0, 0, 0, 0),
            op(0xb7, 0, 0, 0, 99),
            op(0xb7, 0, 0, 0, 99),
            op(0xb7, 0, 0, 0, 99),
            op(0xb7, 0, 0, 0, 99),
            op(0xb7, 0, 0, 0, 0),
            op(0x95, 0, 0, 0, 0),
        ];
        while s_code.len() < 44 {
            s_code.push(op(0xb7, 0, 0, 0, 99));
        }
        s_code.push(op(0xb7, 0, 0, 0, 42));
        s_code.push(op(0x95, 0, 0, 0, 0));
        let mut s_ro = vec![0u8; 0x120];
        for &w in &s_code {
            s_ro.extend_from_slice(&w.to_le_bytes());
        }
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        let to = super::super::short(&solana_key(&pk));
        let ledger = Ledger::genesis(Vec::new(), &[]).unwrap();
        for (vaddr, expect_stuck) in [(0x1_0000_0120u64, false), (0x1_0000_0000u64, true)] {
            let p = Program::new(SbpfVersion::V0, s_code.clone(), 0, s_ro.clone()).with_text_vaddr(vaddr);
            let id = solana_key(&[9; 32]);
            let chain = Chain {
                id,
                assets: BTreeMap::new(),
                bridged: Default::default(),
                programs: Programs { deployed: vec![(RUNNER, p)], token: l1::TOKEN, reserved: Reserved::runtime(), rent: crate::sbpf_zk_exec::cpi::RENT },
                profile: BinZkProfile::Everyday80,
            };
            let mut world = World::default();
            let of = StepChain { id, profile: BinZkProfile::Everyday80, solana: Some(world.add(chain.clone())), floors: None };
            let m = message(&chain, 0, &pk, &[Instruction { program: RUNNER, accounts: vec![(pk, true, true)], data: vec![1] }]);
            let got = stuck(&world, &of, &ledger, &to, 9_000_000, Some(&m), &[], &Marks::new());
            assert_eq!(got.is_some(), expect_stuck, "vaddr={vaddr:#x}");
            if let Some(proof) = got {
                let claim = Claim::Stuck {
                    root: ledger.root(),
                    to,
                    what: super::super::claims::message_salt(&m),
                    lamports: 9_000_000,
                    kind: dsig_solana_wire::ledger_run::CALL,
                };
                stuck_holds(&world, &of, &claim, &proof).expect("decoy stuck proof holds");
            }
        }
    }

    /// A sparse two-program chain with both real deployed binaries (`crossing_counter.so` and
    /// `spl_token.so`) opens under `sbpf_evidence_book::opening`, proves a failing `spl_token.so`
    /// call through both `stuck` and `stuck_holds`, and refuses to mark a succeeding call stuck.
    #[test]
    fn sparse_chain_stuck_proof_holds_for_both_real_binaries() {
        let pk = SigningKey::from_bytes(&[7; 32]).verifying_key().to_bytes();
        let counter = counters();
        let spl = elf::load_elf(std::path::Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zkvm",
            "/../../../solana-lift/programs/spl_token.so"
        )));
        let id = solana_key(&[0x44; 32]);
        let chain = Chain {
            id,
            assets: BTreeMap::new(),
            bridged: Default::default(),
            programs: Programs {
                deployed: vec![(RUNNER, counter), (l1::TOKEN, spl)],
                token: l1::TOKEN,
                reserved: Reserved::runtime(),
                rent: crate::sbpf_zk_exec::cpi::RENT,
            },
            profile: BinZkProfile::Everyday80,
        }
        .with_sparse_programs();
        let opened = super::super::sbpf_evidence_book::opening(&chain).expect("sparse opening accepted");
        assert_eq!(opened.chain, chain.digest());

        let mut world = World::default();
        let of = StepChain { id, profile: BinZkProfile::Everyday80, solana: Some(world.add(chain.clone())), floors: None };

        let (a, b) = ([0x32; 32], [0x33; 32]);
        let token_acct = |k: Address, amount: u64| {
            let mut data = vec![0u8; 165];
            data[..32].fill(9);
            data[32..64].copy_from_slice(&pk);
            data[64..72].copy_from_slice(&amount.to_le_bytes());
            data[108] = 1;
            AccountInfoSnapshot { pubkey: k, lamports: 2_000_000, owner: l1::TOKEN, executable: false, data }
        };
        let marks = Marks::from([(a, 3), (b, 4)]);
        let before = vec![token_acct(a, 100), token_acct(b, 5)];
        let mut ledger = Ledger::genesis(Vec::new(), &[]).unwrap();
        for acct in &before {
            ledger.put(super::super::short(&solana_key(&acct.pubkey)), step_account_of(acct, &marks).unwrap()).unwrap();
        }
        let to = super::super::short(&solana_key(&pk));
        let pay = |amount: u64| {
            let ix = Instruction {
                program: l1::TOKEN,
                accounts: vec![(a, false, true), (b, false, true), (pk, true, false)],
                data: [&[3u8][..], &amount.to_le_bytes()].concat(),
            };
            message(&chain, 0, &pk, &[ix])
        };

        // Overdraft transfer (101 > 100) fails inside `spl_token.so`: `stuck` + `stuck_holds` succeed.
        let fail_msg = pay(101);
        let proof = stuck(&world, &of, &ledger, &to, 9_000_000, Some(&fail_msg), &before, &marks)
            .expect("overdraft spl_token call on sparse chain must be provably stuck");
        let claim = Claim::Stuck {
            root: ledger.root(),
            to,
            what: super::super::claims::message_salt(&fail_msg),
            lamports: 9_000_000,
            kind: dsig_solana_wire::ledger_run::CALL,
        };
        stuck_holds(&world, &of, &claim, &proof).expect("stuck_holds must accept sparse-chain proof");

        // Valid transfer (30 <= 100) succeeds inside `spl_token.so`: `stuck` must return `None`.
        let ok_msg = pay(30);
        assert!(
            stuck(&world, &of, &ledger, &to, 9_000_000, Some(&ok_msg), &before, &marks).is_none(),
            "valid spl_token transfer must not be provable as stuck"
        );
    }
}
