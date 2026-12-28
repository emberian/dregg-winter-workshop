// SPDX-License-Identifier: AGPL-3.0-or-later
//! Returning holder of the sealed two-asset escrow. The finder, the operator
//! checking its offer, and the returning wallet each start with a cold process.
//! The step book checks the transfers. Its claims are discharged off chain.
//! The operator's checked root is our anchor, not a network finality proof.

use super::*;
use crate::solana_squared::{Account, VkAccount, net};
use crate::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use crate::solana_squared::step::{self, Auth, Batch, Ledger, Moves, StepLeg, Transaction, ZERO, home_of, short, wide};
use crate::solana_squared::step::claims::{ClaimBundle, discharge, key_of as address, leg_usage, vk_of};
use crate::solana_squared::step::settle::Opening;
use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::time::Instant;
use zeroize::Zeroizing;

fn network() -> StepChain {
    StepChain { id: solana_key(&SLOT.vault), profile: dsig_binfield::BinZkProfile::Standard128, solana: None, floors: None }
}

fn home(t: &Terms) -> Root {
    home_of(&short(&t.digest()), Some(&short(&t.floor_digest())), &short(&t.first), 0)
}

fn sponsor() -> SigningKey {
    SigningKey::from_bytes(&[0x31; 32])
}

fn public(sk: &SigningKey) -> [u8; 32] {
    sk.verifying_key().to_bytes()
}

fn account(l: &Ledger, key: Root) -> &VkAccount {
    l.get(&key).unwrap().as_vk().unwrap()
}

fn balances(l: &Ledger, key: Root) -> [i128; 2] {
    [NATIVE, 9].map(|a| net(&account(l, key).port, a))
}

// The payer goes first. Both credits are on this ledger, so the finder
// and holder balances can be read back independently of Held::after.
fn transfer(leg: &AgileLeg, peer: &[u8; 32], salt: u64) -> Transaction {
    let a = leg.before.after(&leg.terms, None, &leg.action).unwrap();
    assert!(a.state.is_none() && leg.state.is_none());
    let [lamports, amount] = [NATIVE, 9].map(|asset| i64::try_from(net(&a.gains, asset)).unwrap());
    let asset = if amount == 0 { NATIVE } else { 9 };
    let mut legs = vec![
        StepLeg { key: home(&leg.terms), commitment: short(&a.held.commitment()), moves: Moves { lamports, asset, amount }, auth: Auth::Claimed },
        StepLeg { key: address(peer), commitment: ZERO, moves: Moves { lamports: -lamports, asset, amount: -amount }, auth: Auth::Claimed },
    ];
    if lamports > 0 { legs.reverse(); }
    Transaction { salt: [salt; 4], legs, ..Transaction::default() }
}

fn statement(tx: &Transaction, leg: &StepLeg, v: &VkAccount, slot: u64) -> LegStatement {
    let m = leg.moves;
    let mut deltas = vec![Delta { asset: NATIVE, delta: m.lamports }];
    if m.asset != NATIVE { deltas.push(Delta { asset: m.asset, delta: m.amount }); }
    LegStatement {
        tx: wide(&tx.digest()), key: wide(&leg.key), nonce: v.nonce, slot,
        before: v.commitment, after: wide(&leg.commitment), deltas,
    }
}

fn signing(l: &Ledger, tx: &Transaction, i: usize) -> Digest {
    let g = &tx.legs[i];
    wide(&Batch::new(network().instance(), l).leg_digest(&tx.digest(), &g.key, &g.commitment, &g.moves).unwrap())
}

fn payment(pk: [u8; 32], signature: [u8; 64]) -> Proof {
    Proof::Signed { desc: VkDesc::Signer(pk), signature }
}

fn send(l: &Ledger, tx: &Transaction, leg: &AgileLeg, peer: Proof, world: &World) -> Result<Ledger, String> {
    let mut b = Batch::new(network().instance(), l);
    b.transaction(tx).map_err(|e| format!("{e:?}"))?;
    let mut proofs = vec![Proof::Agile(Box::new(leg.clone())), peer];
    if tx.legs[0].key != home(&leg.terms) { proofs.reverse(); }
    discharge(world, &network(), b.claims(), &ClaimBundle { proofs, pq: None })?;
    let root = b.run().unwrap().statement.settled_root;
    let mut reader = l.clone();
    reader.replay(&b.published()).unwrap();
    assert_eq!(reader.root(), root);
    assert!(reader.is_done(&tx.digest()));
    Ok(reader)
}

fn pay_in(l: &Ledger, leg: &AgileLeg, salt: u64) -> Ledger {
    let tx = transfer(leg, &public(&sponsor()), salt);
    let p = payment(public(&sponsor()), sponsor().sign(&signing(l, &tx, 0)).to_bytes());
    send(l, &tx, leg, p, &World::default()).unwrap()
}

fn private_move(plan: PrivateStep, sk: &SigningKey, usage: &Digest) -> (PrivateWallet, Move) {
    let (next, action) = plan.prove(context(usage), sk).unwrap();
    let action = action.signed(vec![(0, sk.sign(usage).to_bytes())]);
    assert!(!action.to_bytes().windows(32).any(|w| w == next.nonce.unwrap().to_be_bytes() || w == sk.as_bytes()));
    (next, action)
}

// Only this function has the original wallet. Save its key, both balances,
// blind and account identity before the finder is asked for an offer.
fn leave(dir: &Path) -> (Zeroizing<Vec<u8>>, Vec<u8>, Vec<u8>) {
    let sk = SigningKey::from_bytes(&crate::fresh_zk_seed(b"test/escrow/steward", [0; 32]).unwrap());
    let empty = PrivateWallet { wallet: Wallet { balances: [0; 2], key: key_of(&sk) }, nonce: None };
    let (t, initial) = Terms::new(wallet(), vec![NATIVE, 9], Store::Committed, REWARD, sealed_statements(dir).digest(), [0; 50], 0)
        .unwrap().beginning(chain(), &empty.wallet.laid(&chain()).unwrap()).unwrap();
    let vk = short(&t.digest());
    let escrow = Account::Vk(VkAccount {
        vk: wide(&vk), floor: Some(wide(&short(&t.floor_digest()))), commitment: wide(&short(&t.first)), nonce: 0, port: vec![],
    });
    let mut accounts = vec![(home(&t), escrow)];
    let mut keys = vec![vk];
    for pk in [public(&sk), public(&bob()), public(&sponsor())] {
        let key = vk_of(&VkDesc::Signer(pk));
        keys.push(key);
        let mut a = step::account(&key, &ZERO);
        // Existing local asset 9. Native funds come through the batch inbox.
        if pk == public(&sponsor()) {
            let Account::Vk(v) = &mut a else { unreachable!() };
            v.port = vec![(NATIVE, 0), (9, 79)];
        }
        accounts.push((address(&pk), a));
    }
    let mut b = Batch::new(network().instance(), &Ledger::genesis(accounts, &keys).unwrap());
    b.deposit(address(&public(&sponsor())), 1_001_998).unwrap();
    b.tick();
    b.run().unwrap();
    let fund = AgileLeg { terms: t.clone(), before: initial, state: None, action: Move::Fund { bounty: 1_000_000 } };
    let l = pay_in(b.ledger(), &fund, 20);
    let funded = fund.before.after(&t, None, &fund.action).unwrap().held;
    let plan = empty.prepare(&funded, [1_991, 77], [0; 2], [0; 2]).unwrap();
    let mut leg = AgileLeg { terms: t.clone(), before: funded, state: None, action: plan.draft().clone() };
    let tx = transfer(&leg, &public(&sponsor()), 21);
    let (old, action) = private_move(plan, &sk, &signing(&l, &tx, 1));
    leg.action = action;
    let leg = AgileLeg::from_bytes(&leg.to_bytes()).unwrap();
    let l = pay_in(&l, &leg, 21);
    let before = leg.before.after(&t, None, &leg.action).unwrap().held;
    assert_ne!(before.root, held(&old.wallet, chain()).0.root);
    assert_eq!(balances(&l, home(&t)), [1_001_991, 77]);
    check_layout(&t, &old);

    let mut saved = Zeroizing::new(Vec::with_capacity(130));
    saved.extend(sk.as_bytes());
    saved.extend(old.wallet.balances.into_iter().flat_map(u64::to_le_bytes));
    saved.extend(old.nonce.unwrap().to_be_bytes());
    saved.extend(t.digest());
    let mut terms = Vec::new();
    t.write(&mut terms);
    let mut packet = terms.clone();
    before.write(&mut packet);
    write_blob(&mut packet, &l.to_snapshot_bytes());
    assert!(!packet.windows(32).any(|w| w == sk.as_bytes() || w == old.nonce.unwrap().to_be_bytes()));
    (saved, terms, packet)
}

fn offer(dir: &Path, mut input: &[u8]) -> Vec<u8> {
    let t = Terms::read(&mut input).unwrap();
    assert!(input.is_empty());
    assert!(Statements::read(dir).unwrap().escrow_offer(dir, Payee::default()).is_err());
    let s = sealed_statements(dir);
    let start = Instant::now();
    let finder = public(&bob());
    let offer = s.escrow_offer(dir, Payee { finder, salt: [22; 4], payout: KernelPayout::Here(address(&finder)) }).unwrap();
    let offer_us = start.elapsed().as_micros();
    let committee = EscrowCommittee::new();
    let start = Instant::now();
    let envelope = committee.seal_at(&s, &t, &wide(&home(&t)), &offer);
    eprintln!("SLBC_ESCROW offer_us={offer_us} seal_us={} old_weight=48 new_weight=44 vmhwm_kib={}",
        start.elapsed().as_micros(), peak_kib());
    envelope
}

fn install(dir: &Path, mut input: &[u8]) -> Vec<u8> {
    let t = Terms::read(&mut input).unwrap();
    let before = Held::read(&mut input).unwrap();
    let l = Ledger::from_snapshot_bytes(&read_blob(&mut input).unwrap()).unwrap();
    let mut s = sealed_statements(dir);
    let opened = open_offer(&mut s, input);
    let plain = AgileLeg { terms: t.clone(), before: before.clone(), action: opened.action().clone(), state: None };
    let finder = public(&bob());
    assert_ne!(before.stewards, [key_of(&bob())]);
    let tx = transfer(&plain, &finder, 22);
    let st = statement(&tx, &tx.legs[0], account(&l, home(&t)), l.slot);
    let usage = signing(&l, &tx, 0);
    let name = |d: &Digest| wide(&short(d));
    assert_eq!(plain.check(Some(&mut s), &name, &st, &usage).unwrap_err(), "a sealed deferral is required");
    let wire = opened.deliver(&mut s, &t, &before, &st).unwrap().to_bytes();
    let parsed = AgileLeg::from_bytes(&wire).unwrap();
    assert_eq!(parsed, plain);
    let (theirs, paid) = leg_for(&t, &before, None, parsed.action.clone(), 22, [0x98; 32]);
    assert_eq!(theirs.check(Some(&mut s), &|d| *d, &paid, &paid.digest()).unwrap_err(), "a sealed deferral is required");
    let mut world = World::default();
    world.verifiers = Some(s.into());
    let receipt = payment(finder, bob().sign(&signing(&l, &tx, 1)).to_bytes());
    let start = Instant::now();
    let improved = send(&l, &tx, &parsed, receipt.clone(), &world).unwrap();
    let verify_us = start.elapsed().as_micros();
    // Same evidence on the original ledger, same transaction on the new
    // ledger, and a new attempt to improve tree to tree all fail separately.
    assert!(send(&l, &tx, &parsed, receipt, &world).unwrap_err().contains("a sealed deferral is required"));
    assert_eq!(Batch::new(network().instance(), &improved).transaction(&tx), Err(step::StepError::Place));
    assert_eq!(balances(&l, address(&finder)), [0, 0]);
    assert_eq!(balances(&improved, address(&finder)), [400, 0]);
    assert_eq!(balances(&improved, home(&t)), [1_001_591, 77]);
    let a = before.after(&t, None, &parsed.action).unwrap();
    assert!(a.needs.is_empty() && a.state.is_none());
    assert_eq!(before.prize(&t, &tree()), 400);
    assert_eq!(a.held.bounty, before.bounty - 400);
    assert_eq!(a.held.root, before.root);
    assert_eq!(a.held.layout(), &chain());
    assert_eq!(a.held.by, tree());
    assert!(why(a.held.after(&t, None, &parsed.action)).contains("fewer steps"));
    check_slbc_certificate(&parsed, &a);
    let mut s = world.verifiers.unwrap().into_inner();
    // Preserve the original above-ledger payout checks as well.
    let (above, pays) = leg_for(&t, &before, None, parsed.action.clone(), 22, finder);
    above.check_opened(Some(&mut s), &|d| *d, &pays, &pays.digest()).unwrap();
    assert!(theirs.check_opened(Some(&mut s), &|d| *d, &paid, &paid.digest()).unwrap_err().contains("ParetoEquiv"));
    assert!(above.check_opened(Some(&mut s), &|d| *d, &paid, &paid.digest()).unwrap_err().contains("credit the finder"));
    let diverted = LegStatement { tx: wide(&transfer(&parsed, &public(&sponsor()), 22).digest()), ..st.clone() };
    assert!(parsed.check_opened(Some(&mut s), &name, &diverted, &usage).unwrap_err().contains("credit the finder"));
    let mut missing = parsed;
    let Move::Defer { admits, same, carries, .. } = &mut missing.action else { unreachable!() };
    let proof_bytes = admits.len() + same.len() + carries.len();
    eprintln!("ESCROW_DEFER shards=1 proof_bytes={proof_bytes} leg_bytes={} verify_us={verify_us}", wire.len());
    carries.clear();
    assert!(missing.check_opened(Some(&mut s), &name, &st, &usage).unwrap_err().contains("Migrates"));

    let deposit = AgileLeg { terms: t.clone(), before: a.held, state: None, action: Move::Deposit { amounts: vec![7, 2] } };
    let l = pay_in(&improved, &deposit, 23);
    let pending = deposit.before.after(&t, None, &deposit.action).unwrap().held;
    assert_eq!(pending.inbox, [7, 2]);
    assert_eq!(balances(&l, home(&t)), [1_001_598, 79]);
    assert_eq!(balances(&l, address(&public(&sponsor()))), [0, 0]);
    let mut out = Vec::new();
    t.write(&mut out);
    pending.write(&mut out);
    out.extend(l.to_snapshot_bytes());
    out
}

// The wallet gets two public accounts and paths, not the operator's ledger,
// the installer's proofs, a new opening of the wallet or a migration hint.
fn read_account(input: &mut &[u8], root: &Digest, key: Root) -> (VkAccount, u64) {
    let a = Account::read(input).unwrap();
    let path = Opening::from_bytes(&read_blob(input).unwrap()).unwrap();
    assert_eq!(path.root(&key, &a).map(|r| wide(&r)), Some(*root));
    let Account::Vk(v) = a else { unreachable!() };
    (v, path.slot())
}

fn resume(mut input: &[u8]) -> Vec<u8> {
    let sk = SigningKey::from_bytes(&take(&mut input).unwrap());
    let balances = [number(&mut input).unwrap(), number(&mut input).unwrap()];
    let nonce = Cell::from_be_bytes(&take(&mut input).unwrap());
    let old = PrivateWallet { wallet: Wallet { balances, key: key_of(&sk) }, nonce: Some(nonce) };
    let pinned = take::<50>(&mut input).unwrap();
    let root = take::<50>(&mut input).unwrap();
    let t = Terms::read(&mut input).unwrap();
    let pending = Held::read(&mut input).unwrap();
    assert_eq!(t.digest(), pinned);
    let (v, slot) = read_account(&mut input, &root, home(&t));
    let pk = public(&sk);
    let (dest, other_slot) = read_account(&mut input, &root, address(&pk));
    assert!(input.is_empty());
    assert_eq!(slot, other_slot);
    assert_eq!(v.vk, wide(&short(&pinned)));
    assert_eq!(v.floor, Some(wide(&short(&t.floor_digest()))));
    assert_eq!(v.commitment, wide(&short(&pending.commitment())));
    assert_eq!(dest.vk, wide(&vk_of(&VkDesc::Signer(pk))));
    assert_eq!(pending.stewards, [old.wallet.key]);
    assert_eq!(pending.written.as_deref(), Some(&chain()));
    assert_eq!(pending.by, tree());
    // Valid public balances and steward alone cannot open the old root.
    for i in 0..4 {
        let mut bad = old.clone();
        match i {
            0 => bad.nonce = None,
            1 => bad.nonce.as_mut().unwrap().0[0] ^= 1,
            _ => bad.wallet.balances[i - 2] += 1,
        }
        assert!(matches!(bad.sweep_exit(&pending), Err(e) if e.contains("wrong wallet")));
    }
    let wrong = old.sweep_exit(&pending).unwrap();
    assert!(matches!(wrong.prove(CTX, &bob()), Err(e) if e == "wrong signer"));
    let plan = old.sweep_exit(&pending).unwrap();
    let mut leg = AgileLeg { terms: t, before: pending, state: None, action: plan.draft().clone() };
    let tx = transfer(&leg, &pk, 24);
    let sign_for = |i, v: &VkAccount| leg_usage(&network().instance(), &v.vk, &statement(&tx, &tx.legs[i], v, slot));
    let start = Instant::now();
    let (empty, action) = private_move(plan, &sk, &sign_for(0, &v));
    let prove_us = start.elapsed().as_micros();
    leg.action = action;
    let paid = leg.before.after(&leg.terms, None, &leg.action).unwrap();
    assert_eq!(empty.wallet.balances, [0; 2]);
    assert_ne!(paid.held.root, held(&empty.wallet, tree()).0.root);
    assert!(old.sweep_exit(&paid.held).is_err());
    assert!(empty.sweep_exit(&paid.held).is_ok());
    let mut out = sk.sign(&sign_for(1, &dest)).to_bytes().to_vec();
    out.extend(leg.to_bytes());
    assert!(!out.windows(32).any(|w| w == nonce.to_be_bytes() || w == sk.as_bytes()));
    eprintln!("SLBC_RETURN prove_us={prove_us} paths=2");
    out
}

fn settle(mut input: &[u8], mut saved: Zeroizing<Vec<u8>>) {
    let t = Terms::read(&mut input).unwrap();
    let pending = Held::read(&mut input).unwrap();
    let l = Ledger::from_snapshot_bytes(input).unwrap();
    let pk = pending.stewards[0].to_be_bytes();
    let dest = address(&pk);
    saved.extend(l.commitment());
    t.write(&mut saved);
    pending.write(&mut saved);
    for key in [home(&t), dest] {
        saved.extend(l.get(&key).unwrap().to_bytes());
        write_blob(&mut saved, &l.open(&key).to_bytes());
    }
    let reply = child("return", &saved);
    drop(saved);
    let mut bytes = reply.as_slice();
    let receipt = payment(pk, take(&mut bytes).unwrap());
    let mut leg = AgileLeg::from_bytes(bytes).unwrap();
    assert_eq!(leg.terms, t);
    assert_eq!(leg.before, pending);
    let tx = transfer(&leg, &pk, 24);
    let usage = signing(&l, &tx, 0);
    let ctx = context(&usage);
    let world = World::default();
    let paid = pending.after(&t, None, &leg.action).unwrap();
    assert_eq!(paid.gains, [(NATIVE, -1_998), (9, -79)]);
    assert_eq!(paid.held.inbox, [0; 2]);
    assert!(paid.held.written.is_none());
    assert_eq!(paid.held.by, tree());
    assert_eq!(paid.held.bounty, pending.bounty);
    assert_ne!(paid.held.root, pending.root);
    assert!(pending.takes(&leg.action, paid.held.root, CTX).is_err());
    let mut short_sweep = leg.action.clone();
    let Move::Step { swept, .. } = &mut short_sweep else { unreachable!() };
    swept[0] -= 1;
    assert!(pending.takes(&short_sweep, paid.held.root, ctx).unwrap_err().contains("complete inbox"));
    let mut retagged = leg.action.clone();
    let Move::Step { proof, .. } = &mut retagged else { unreachable!() };
    proof[0][0] = Cell::from(u64::from_le_bytes(*b"SSQHIDE1"));
    assert!(pending.takes(&retagged, paid.held.root, ctx).is_err());

    // Give Bob a valid signature for his own receiving leg. The holder's
    // exit is still bound to the original recipient, instance and nonce.
    let stolen = transfer(&leg, &public(&bob()), 24);
    let thief = payment(public(&bob()), bob().sign(&signing(&l, &stolen, 1)).to_bytes());
    assert!(send(&l, &stolen, &leg, thief, &world).unwrap_err().contains("hidden wallet"));
    let mut wrong = leg.clone();
    wrong.action = wrong.action.signed(vec![(0, bob().sign(&usage).to_bytes())]);
    assert!(send(&l, &tx, &wrong, receipt.clone(), &world).unwrap_err().contains("signature of steward"));
    assert!(send(&l, &tx, &leg, payment(pk, bob().sign(&signing(&l, &tx, 1)).to_bytes()), &world)
        .unwrap_err().contains("key's signature"));
    let mut stale = tx.clone();
    stale.legs[0].auth = Auth::ClaimedFor(account(&l, home(&t)).nonce + 1);
    assert!(send(&l, &stale, &leg, receipt.clone(), &world).unwrap_err().contains("hidden wallet"));

    let start = Instant::now();
    let end = send(&l, &tx, &leg, receipt.clone(), &world).unwrap();
    let verify_us = start.elapsed().as_micros();
    assert_eq!(account(&end, home(&t)).commitment, wide(&short(&paid.held.commitment())));
    assert_eq!(account(&end, home(&t)).nonce, 5);
    assert_eq!(balances(&l, dest), [0, 0]);
    assert_eq!(balances(&end, dest), [1_998, 79]);
    assert_eq!(balances(&end, home(&t)), [999_600, 0]);
    assert_eq!(balances(&end, address(&public(&bob()))), [400, 0]);
    assert_eq!(account(&end, address(&public(&bob()))).nonce, 1);
    assert_eq!(balances(&end, address(&public(&sponsor()))), [0, 0]);
    assert_eq!((end.vault, end.fees), (1_001_998, 0));
    assert!(send(&end, &tx, &leg, receipt.clone(), &world).is_err());
    let Move::Step { proof, .. } = &mut leg.action else { unreachable!() };
    assert_eq!(proof[0][1], Cell::ONE);
    let proof_bytes = proof[0][2].as_u64().unwrap();
    proof[1][3].0[0] ^= 1;
    assert!(pending.takes(&leg.action, paid.held.root, ctx).is_err());
    assert!(send(&l, &tx, &leg, receipt, &world).is_err());
    eprintln!("SLBC_EXIT certified=true shards=1 vmhwm_kib={} proof_bytes={proof_bytes} leg_bytes={} verify_us={verify_us} old_steps={} new_steps={}",
        peak_kib(), bytes.len(), steps(&chain().code), steps(&tree().code));
    eprintln!("SLBC_CHECKED finder=400 holder=1998,79 bounty=999600 signer_and_nonce_controls=ok");
}

// Frame only public replies among libtest's stdout. No secrets in argv,
// environment, files, or diagnostics. The backup goes only to the return pipe.
const ROLE: &str = "SSQ_SLBC_RECEIVER";
const FRAME: &[u8] = b"\0SSQ_ESCROW_REPLY\0";

fn child(role: &str, packet: &[u8]) -> Vec<u8> {
    let mut p = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "solana_squared::agile::tests::sealed_slbc_escrow_upgrade", "--ignored", "--nocapture", "--test-threads=1"])
        .env(ROLE, role).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    p.stdin.take().unwrap().write_all(packet).unwrap();
    let output = p.wait_with_output().unwrap();
    assert!(output.status.success(), "{role} failed");
    let at = output.stdout.windows(FRAME.len()).position(|w| w == FRAME).expect("child reply");
    read_blob(&mut &output.stdout[at + FRAME.len()..]).unwrap()
}

pub(super) fn run() {
    let dir = std::env::var_os("PRAOD_EXPORT").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts"),
        std::path::PathBuf::from,
    );
    if let Ok(role) = std::env::var(ROLE) {
        let mut input = Zeroizing::new(Vec::new());
        std::io::stdin().read_to_end(&mut input).unwrap();
        let reply = match role.as_str() {
            "finder" => offer(&dir, &input),
            "operator" => install(&dir, &input),
            "return" => resume(&input),
            _ => panic!("unknown escrow test role"),
        };
        let mut out = FRAME.to_vec();
        write_blob(&mut out, &reply);
        std::io::stdout().write_all(&out).unwrap();
        return;
    }
    let (saved, terms, mut packet) = leave(&dir);
    packet.extend(child("finder", &terms));
    let public = child("operator", &packet);
    settle(&public, saved);
}
