// SPDX-License-Identifier: AGPL-3.0-or-later
//! A withdrawal gate on SolanaSquared under Qwen3.5-0.8B, all 24 layers (`solana_squared::qwen_gate`), with the two recorded
//! receipts of `dreggference-qwen-verify`: `" safe"` for 2 of 1,000 coins to a recipient paid before, `" fraud"` for 900 of
//! 1,000 to a new one. The gate stands where the receipts were made for: its ledger, its account and its recipients have the
//! addresses the receipts are bound to, and nothing about them is replaced.
//!
//! The tests of a window put the same gate under a network of `MXFP4` experts (`dreggference-moe-verify`), whose receipts are made here.
//!
//! `a_proved_batch_settles_by_a_receipt` proves a batch of the step book and settles it with its claims. The other tests check
//! the claims alone, which is what their refusals are about. Every refusal stands beside a control that is accepted.

use std::collections::BTreeMap;
use std::sync::OnceLock;
use std::time::Instant;

use dreggference_moe_verify::screen::demonstration_screen;
use dreggference_qwen_verify::WeightModelRoot24L;
use dreggference_qwen_verify::claim::{Ruling, Screen, evm_address, uint};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::ledger_run::Crossing;
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, Reserved};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{BatchError, Node, receive};
use panzk_zkvm::solana_squared::evidence::{Address, BRIDGE_PROGRAM, Chain, Exit, Instruction, Proof, StepChain, VkDesc, World, exit_data, message};
use panzk_zkvm::solana_squared::pq_wallet::{Keyset, WALLET_CTX};
use panzk_zkvm::solana_squared::qwen_gate::{
    Config, Flow, Gate, GateKey, GateLeg, INCINERATOR, Move, OPTIMISTIC, Opening, Place, VALIDITY_PROOF, signer, slash,
};
use panzk_zkvm::solana_squared::step::claims::{Claim, ClaimBundle, discharge, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Auth, Batch, Keys, Ledger, Moves, Root, StepLeg, Transaction, account, short, tx_of};
use panzk_zkvm::solana_squared::{Account, Action, Deposit, Leg, NATIVE, Refused, VkAccount, net, solana_key};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const COIN: u64 = 1_000_000_000;
const FUNDER: Address = [0x46; 32];
const THIEF: Address = [0x7F; 32];
const FINDER: Address = [0xF1; 32];
/// What the funder brings into the ledger.
const DEPOSIT: u64 = 4_000 * COIN;
const LOCK: u64 = 6;
const REVIEW: u64 = 3;
const WINDOW: u64 = 4;
const GRACE: u64 = 10;

const ROOT: &[u8] = include_bytes!("../../../../dreggference/crates/dreggference-qwen-verify/tests/fixtures/model_root.bin");
const SAFE: &[u8] = include_bytes!("../../../../dreggference/crates/dreggference-qwen-verify/tests/fixtures/ordinary.evidence");
const FRAUD: &[u8] = include_bytes!("../../../../dreggference/crates/dreggference-qwen-verify/tests/fixtures/drain.evidence");

// What the receipts were made for.
fn ledger_name() -> Address {
    uint(11_155_111)
}
fn gate_at() -> Address {
    evm_address(&[0x5e; 20])
}
/// Of the ordinary withdrawal, number 1.
fn regular() -> Address {
    evm_address(&[0xa1; 20])
}
/// Of the drain, number 2.
fn stranger() -> Address {
    evm_address(&[0xa2; 20])
}

struct Device {
    sk: ExpandedSigningKey<MlDsa65>,
    pk: Vec<u8>,
}

/// Nine devices: three of the owner, three of the council, three of the operator.
fn devices() -> &'static [Device] {
    static D: OnceLock<Vec<Device>> = OnceLock::new();
    D.get_or_init(|| {
        let new = |n: u8| {
            let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
            let pk = sk.verifying_key().encode().as_slice().to_vec();
            Device { sk, pk }
        };
        (0x40..0x49).map(new).collect()
    })
}

struct Known {
    world: World,
    key: GateKey,
    config: Config,
}

/// What every receiver here knows: the devices and the published model.
fn known() -> Known {
    let mut world = World::default();
    let d: Vec<_> = devices().iter().map(|d| world.devices.add(&d.pk).unwrap()).collect();
    let of = |i: usize| Keyset { need: 2, devices: d[3 * i..3 * i + 3].to_vec() };
    let key = GateKey { owner: of(0), council: of(1), operator: of(2), lock: LOCK, review: REVIEW, delay: 5 };
    let (model, policy) = world.screens.add(Screen::new(WeightModelRoot24L::from_bytes(ROOT).unwrap()));
    let classes = VALIDITY_PROOF | OPTIMISTIC;
    let config = Config { model, policy, classes, cap: 950 * COIN, audit_bps: 5_000, window: WINDOW, grace: GRACE, activates_at: 0 };
    Known { world, key, config }
}

/// Two devices of the keyset that signs `m`.
fn approve(key: &GateKey, m: &Move, usage: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let Some(set) = signer(key, m) else { return Vec::new() };
    let first = [&key.owner, &key.council, &key.operator].iter().position(|k| *k == set).unwrap() * 3;
    let sign = |i: u8| devices()[first + i as usize].sk.sign_deterministic(usage, WALLET_CTX).unwrap().encode().as_slice().to_vec();
    vec![(2, sign(2)), (0, sign(0))]
}

/// A step ledger with a funder and a gate, its state as the prover holds it, and the proofs of the claims so far.
struct Run {
    k: Known,
    of: StepChain,
    b: Batch,
    from: Ledger,
    gate: Gate,
    funder: Keys,
    proofs: Vec<Proof>,
    salt: u64,
}

impl Run {
    /// A gate with `held` coins, whose owner has paid [`regular`] before.
    fn new(held: u64) -> Self {
        Self::at(E80, held)
    }

    fn at(profile: BinZkProfile, held: u64) -> Self {
        Self::under(known(), profile, held)
    }

    fn under(k: Known, profile: BinZkProfile, held: u64) -> Self {
        let of = StepChain { id: solana_key(&ledger_name()), profile, solana: None, floors: None };
        let funder = Keys::new([0x46; 32]);
        let gate = Gate::new(k.config, vec![regular()]);
        // The recorded receipts name the gate's address, so the ledger begins with it.
        let gated = account(&vk_of(&VkDesc::QwenGate(k.key.clone())), &short(&gate.commitment()));
        let from = Ledger::genesis(vec![(key_of(&FUNDER), account(&funder.vk(), &[1, 0, 0, 0])), (key_of(&gate_at()), gated)], &[]).unwrap();
        let mut b = Batch::new(of.instance(), &from);
        b.deposit(key_of(&FUNDER), DEPOSIT).unwrap();
        let mut r = Run { k, of, b, from, gate, funder, proofs: Vec::new(), salt: 0 };
        r.pay_in(Move::Fund { amount: held * COIN });
        r
    }

    fn slot(&self) -> u64 {
        self.b.ledger().slot
    }

    fn step(&self, m: &Move) -> Result<(Gate, Flow), String> {
        self.gate.step(&self.k.key, &Place { ledger: ledger_name(), gate: gate_at() }, self.slot(), &self.k.world.screens, m)
    }

    /// The transaction of a move that takes the gate to `after` and pays `exits`, and its leg's proof.
    fn leg(&mut self, m: &Move, after: &Gate, exits: &[(Address, u64)]) -> (Transaction, Proof) {
        self.salt += 1;
        let (salt, key) = ([self.salt, 0, 0, 0], key_of(&gate_at()));
        let exits: Vec<Crossing> = exits.iter().map(|(to, n)| Crossing::value(key_of(to), *n)).collect();
        let moves = Moves::lamports(-(exits.iter().map(|e| e.n).sum::<u64>() as i64));
        let commitment = short(&after.commitment());
        let usage = self.b.leg_digest(&tx_of(&salt, &exits, [key].into_iter()), &key, &commitment, &moves).unwrap();
        let approval = approve(&self.k.key, m, &panzk_zkvm::solana_squared::step::wide(&usage));
        let leg = GateLeg { key: self.k.key.clone(), before: self.gate.clone(), action: m.clone(), approval, opening: Opening::Salt(salt) };
        let legs = vec![StepLeg { key, commitment, moves, auth: Auth::Claimed }];
        (Transaction { salt, legs, exits, ..Transaction::default() }, Proof::QwenGate(Box::new(leg)))
    }

    /// Make a move the machine allows, in a transaction of the gate alone.
    fn go(&mut self, m: Move) -> Flow {
        let (after, flow) = self.step(&m).unwrap();
        let (t, p) = self.leg(&m, &after, &flow.paid);
        self.b.transaction(&t).unwrap();
        self.proofs.push(p);
        self.gate = after;
        flow
    }

    /// The funder's coins to the gate or its bond.
    fn pay_in(&mut self, m: Move) {
        let (after, flow) = self.step(&m).unwrap();
        self.salt += 1;
        let salt = [self.salt, 0, 0, 0];
        let n = flow.taken as i64;
        let to = [(key_of(&FUNDER), [1, 0, 0, 0], Moves::lamports(-n)), (key_of(&gate_at()), short(&after.commitment()), Moves::lamports(n))];
        let tx = tx_of(&salt, &[], to.iter().map(|g| g.0));
        let nonce = self.b.ledger().get(&to[0].0).unwrap().as_vk().unwrap().nonce;
        let signed = self.funder.sign(nonce, &self.b.leg_digest(&tx, &to[0].0, &to[0].1, &to[0].2).unwrap()).unwrap();
        let auth = [Auth::Signed(signed), Auth::Claimed];
        let legs = to.into_iter().zip(auth).map(|((key, commitment, moves), auth)| StepLeg { key, commitment, moves, auth }).collect();
        self.b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
        let leg = GateLeg { key: self.k.key.clone(), before: self.gate.clone(), action: m, approval: Vec::new(), opening: Opening::Salt(salt) };
        self.proofs.push(Proof::QwenGate(Box::new(leg)));
        self.gate = after;
    }

    fn wait(&mut self, slot: u64) {
        while self.slot() < slot {
            self.b.tick();
        }
    }

    /// Whether a receiver takes what the batch claims so far.
    fn check(&self) -> Result<(), String> {
        discharge(&self.k.world, &self.of, self.b.claims(), &ClaimBundle { proofs: self.proofs.clone(), pq: None })
    }

    /// Why a receiver refuses a leg that makes `m`, says it leaves `after` and pays `exits`.
    fn refuses(&mut self, m: &Move, after: &Gate, exits: &[(Address, u64)]) -> String {
        let (t, p) = self.leg(m, after, exits);
        let g = &t.legs[0];
        let v = self.b.ledger().get(&g.key).unwrap().as_vk().unwrap();
        let claim = Claim::Leg {
            tx: t.digest(),
            key: g.key,
            commitment: g.commitment,
            moves: g.moves,
            before: short(&v.commitment),
            vk: short(&v.vk),
            nonce: v.nonce,
            slot: self.slot(),
        };
        let why = discharge(&self.k.world, &self.of, &[claim], &ClaimBundle { proofs: vec![p], pq: None }).expect_err("refused");
        why.strip_prefix("claim 0: ").unwrap().to_string()
    }

    fn ordinary(&mut self) {
        self.go(Move::Queue { recipient: regular(), amount: 2 * COIN });
        assert!(!self.gate.action(1).unwrap().is_new);
    }

    /// The ordinary withdrawal paid and made good, so that the drain is number 2 of 1,000 free coins.
    fn drain(&mut self) {
        self.ordinary();
        self.go(Move::Settle { ids: vec![1], evidence: SAFE.to_vec() });
        self.pay_in(Move::Fund { amount: 2 * COIN });
        self.go(Move::Queue { recipient: stranger(), amount: 900 * COIN });
        assert!(self.gate.action(2).unwrap().is_new);
    }

    /// The state a withdrawal paid at once leaves, whatever the machine says of it.
    fn as_if_paid(&self, id: u64) -> Gate {
        let mut g = self.gate.clone();
        let a = &mut g.actions[id as usize - 1];
        (a.status, a.released) = (2, true);
        g.held -= a.amount;
        g
    }

    fn port(&self) -> i128 {
        net(&self.b.ledger().get(&key_of(&gate_at())).unwrap().as_vk().unwrap().port, NATIVE)
    }
}

#[test]
fn a_proved_batch_settles_by_a_receipt() {
    settles_at(E80);
}

/// The same with the batch's proof at the receipt's own level.
#[test]
fn a_proved_batch_settles_by_a_receipt_at_128_bits() {
    settles_at(BinZkProfile::Standard128);
}

fn settles_at(profile: BinZkProfile) {
    let mut r = Run::at(profile, 1_000);
    r.ordinary();
    let paid = r.go(Move::Settle { ids: vec![1], evidence: SAFE.to_vec() });
    assert_eq!(paid.paid, [(regular(), 2 * COIN)], "the model says safe");
    assert_eq!((r.gate.held, r.port()), (998 * COIN, 998 * COIN as i128));
    // Nobody but the gate's key holds the claims: funding, the owner's queueing, the receipt.
    assert_eq!((r.b.claims().len(), r.proofs.len()), (3, 3));
    let t = Instant::now();
    r.check().unwrap();
    println!("3 claims checked in {:?}, the receipt of {} bytes among them", t.elapsed(), SAFE.len());

    let Run { k, of, b, from, proofs, .. } = r;
    let t = Instant::now();
    let (z, after) = b.prove(profile, [5; 32]).unwrap();
    println!("{profile:?}: proved in {:?}: {} bytes, {} actions", t.elapsed(), z.proof.byte_len(), z.acts);
    let bundle = ClaimBundle { proofs, pq: None };
    let deposit = [Deposit::value(DEPOSIT, solana_key(&FUNDER))];
    let settles = |to: Address, amount: u64, bundle: &ClaimBundle| {
        of.verify(&k.world, &from.commitment(), &after.commitment(), &deposit, &[Exit::pay(to, amount)], &z, bundle)
    };
    let t = Instant::now();
    settles(regular(), 2 * COIN, &bundle).expect("the batch settles");
    println!("settled in {:?}", t.elapsed());
    // The batch's proof names the exit.
    assert!(settles(THIEF, 2 * COIN, &bundle).unwrap_err().contains("batch"));
    assert!(settles(regular(), 2 * COIN + 1, &bundle).unwrap_err().contains("batch"));
    // The claims go with their proofs: one bit of the receipt, the other receipt, none.
    let with = |evidence: Vec<u8>| {
        let mut b = bundle.clone();
        let Proof::QwenGate(leg) = &mut b.proofs[2] else { panic!("the settlement") };
        leg.action = Move::Settle { ids: vec![1], evidence };
        settles(regular(), 2 * COIN, &b).unwrap_err()
    };
    let mut bent = SAFE.to_vec();
    bent[SAFE.len() / 2] ^= 1;
    println!("{}", with(bent));
    assert!(with(FRAUD.to_vec()).ends_with("receipt was made for another claim"));
    assert!(settles(regular(), 2 * COIN, &ClaimBundle::default()).is_err());
}

#[test]
fn a_safe_receipt_pays_its_recipient_its_amount_and_nothing_else() {
    let mut r = Run::new(1_000);
    r.ordinary();
    let settle = Move::Settle { ids: vec![1], evidence: SAFE.to_vec() };
    let (after, flow) = r.step(&settle).unwrap();
    // The thief as the exit's recipient, and one lamport more or less for the right one.
    assert_eq!(r.refuses(&settle, &after, &[(THIEF, 2 * COIN)]), "the transaction pays somebody else");
    for n in [2 * COIN + 1, 2 * COIN - 1] {
        assert_eq!(r.refuses(&settle, &after, &[(regular(), n)]), "the leg does not move what the gate does");
    }
    assert_eq!(r.refuses(&settle, &after, &[(regular(), 2 * COIN - 1), (THIEF, 1)]), "the transaction pays somebody else");
    // A single changed bit, at places across the receipt.
    for i in 0..12 {
        let mut e = SAFE.to_vec();
        let at = SAFE.len() / 12 * i;
        e[at] ^= 1 << (i % 8);
        r.refuses(&Move::Settle { ids: vec![1], evidence: e }, &after, &flow.paid);
    }
    // Nobody but the owner queues, though the leg is right in all else.
    let queue = Move::Queue { recipient: THIEF, amount: COIN };
    let (queued, _) = r.step(&queue).unwrap();
    let (t, p) = r.leg(&queue, &queued, &[]);
    let Proof::QwenGate(mut leg) = p else { panic!("a gate's leg") };
    r.b.transaction(&t).unwrap();
    let n = r.proofs.len();
    leg.approval.pop();
    r.proofs.push(Proof::QwenGate(leg.clone()));
    assert_eq!(r.check().unwrap_err(), format!("claim {n}: fewer devices than the wallet needs"));

    // The withdrawal queued for a thief, or for another amount: the receipt is of another request.
    for (to, n) in [(THIEF, 2 * COIN), (regular(), 2 * COIN + 1), (regular(), 2 * COIN - 1)] {
        let mut r = Run::new(1_000);
        r.go(Move::Queue { recipient: to, amount: n });
        let after = r.as_if_paid(1);
        assert_eq!(r.refuses(&settle, &after, &[(to, n)]), "receipt was made for another claim");
    }
    // The control, once.
    let mut r = Run::new(1_000);
    r.ordinary();
    r.go(settle.clone());
    r.check().unwrap();
    let after = r.gate.clone();
    assert_eq!(r.refuses(&settle, &after, &[(regular(), 2 * COIN)]), "the withdrawal is not pending");
}

/// Another account that shares the gate's transaction could take what the gate pays: such a leg is refused.
#[test]
fn a_gate_pays_alone() {
    let mut r = Run::new(1_000);
    r.ordinary();
    let settle = Move::Settle { ids: vec![1], evidence: SAFE.to_vec() };
    let (after, flow) = r.step(&settle).unwrap();
    let (key, exits) = (key_of(&gate_at()), [Crossing::value(key_of(&regular()), 2 * COIN)]);
    let tx = |keys: &[Root]| tx_of(&[99, 0, 0, 0], &exits, keys.iter().copied());
    let v = r.b.ledger().get(&key).unwrap().as_vk().unwrap().clone();
    let claim = |tx| Claim::Leg {
        tx,
        key,
        commitment: short(&after.commitment()),
        moves: Moves::lamports(-(flow.paid[0].1 as i64)),
        before: short(&v.commitment),
        vk: short(&v.vk),
        nonce: v.nonce,
        slot: 0,
    };
    let leg = GateLeg { key: r.k.key.clone(), before: r.gate.clone(), action: settle, approval: Vec::new(), opening: Opening::Salt([99, 0, 0, 0]) };
    let bundle = ClaimBundle { proofs: vec![Proof::QwenGate(Box::new(leg))], pq: None };
    let shows = |tx| discharge(&r.k.world, &r.of, &[claim(tx)], &bundle);
    assert_eq!(shows(tx(&[key, key_of(&THIEF)])).unwrap_err(), "claim 0: the transaction pays somebody else");
    shows(tx(&[key])).unwrap();
}

#[test]
fn a_fraud_receipt_holds_the_drain_and_the_council_cancels_it() {
    let mut r = Run::new(1_000);
    r.drain();
    // The receipt does not pay, and the other withdrawal's does not either.
    let (paid, exit) = (r.as_if_paid(2), [(stranger(), 900 * COIN)]);
    for (m, why) in [
        (Move::Settle { ids: vec![2], evidence: FRAUD.to_vec() }, "the gate's state after"),
        (Move::Settle { ids: vec![2], evidence: SAFE.to_vec() }, "receipt was made for another claim"),
        (Move::Release { id: 2 }, "the withdrawal's review is not over, or it is closed"),
    ] {
        assert_eq!(r.refuses(&m, &paid, &exit), why);
    }
    let flow = r.go(Move::Settle { ids: vec![2], evidence: FRAUD.to_vec() });
    let a = r.gate.action(2).unwrap();
    assert_eq!((flow.paid.len(), a.released, a.unlock_at), (0, false, r.slot() + LOCK), "held for review");
    // What is owed stays owed: the owner cannot queue it again.
    assert_eq!(r.step(&Move::Queue { recipient: THIEF, amount: 101 * COIN }).unwrap_err(), "more than is free");
    let release = Move::Release { id: 2 };
    let paid = r.as_if_paid(2);
    assert_eq!(r.refuses(&release, &paid, &exit), "the withdrawal's review is not over, or it is closed");
    r.wait(LOCK - 1);
    assert!(r.step(&release).is_err());

    // The council cancels during the review. The owner's signatures of the same leg do not.
    let cancel = Move::Cancel { id: 2 };
    let (after, _) = r.step(&cancel).unwrap();
    let (t, p) = r.leg(&cancel, &after, &[]);
    let Proof::QwenGate(leg) = p else { panic!("a gate's leg") };
    let owners = GateKey { council: r.k.key.owner.clone(), owner: r.k.key.council.clone(), ..r.k.key.clone() };
    let mut forged = leg.clone();
    let usage = r.b.leg_digest(&t.digest(), &t.legs[0].key, &t.legs[0].commitment, &t.legs[0].moves).unwrap();
    forged.approval = approve(&owners, &Move::Queue { recipient: THIEF, amount: 1 }, &panzk_zkvm::solana_squared::step::wide(&usage));
    r.b.transaction(&t).unwrap();
    let n = r.proofs.len();
    r.proofs.push(Proof::QwenGate(forged));
    assert_eq!(r.check().unwrap_err(), format!("claim {n}: a device's signature"));
    r.proofs[n] = Proof::QwenGate(leg);
    r.gate = after;
    r.check().unwrap();
    assert_eq!((r.gate.reserved(), r.port()), (0, 1_000 * COIN as i128));
    // Cancelled is the end of it.
    r.wait(LOCK);
    assert!(r.step(&release).is_err() && r.step(&cancel).is_err());
}

#[test]
fn a_held_drain_is_paid_after_its_review() {
    let mut r = Run::new(1_000);
    r.drain();
    r.go(Move::Settle { ids: vec![2], evidence: FRAUD.to_vec() });
    r.wait(LOCK);
    assert!(r.step(&Move::Cancel { id: 2 }).is_err(), "the council's time is over");
    let flow = r.go(Move::Release { id: 2 });
    assert_eq!(flow.paid, [(stranger(), 900 * COIN)]);
    r.check().unwrap();
}

#[test]
fn a_withdrawal_without_a_verdict_is_paid_after_a_review() {
    let mut r = Run::new(1_000);
    r.ordinary();
    r.wait(GRACE);
    assert!(r.step(&Move::Fallback { id: 1 }).is_err(), "the deadline is not past");
    r.wait(GRACE + 1);
    let late = Move::Settle { ids: vec![1], evidence: SAFE.to_vec() };
    let paid = r.as_if_paid(1);
    assert_eq!(r.refuses(&late, &paid, &[(regular(), 2 * COIN)]), "the deadline is past");
    r.go(Move::Fallback { id: 1 });
    let unlock = r.gate.action(1).unwrap().unlock_at;
    assert_eq!(unlock, GRACE + 1 + REVIEW);
    r.wait(unlock - 1);
    assert!(r.step(&Move::Release { id: 1 }).is_err());
    r.wait(unlock);
    let release = Move::Release { id: 1 };
    let (after, _) = r.step(&release).unwrap();
    assert_eq!(r.refuses(&release, &after, &[(THIEF, 2 * COIN)]), "the transaction pays somebody else");
    r.go(release);
    r.check().unwrap();
}

/// Three withdrawals on one bond. Each posted verdict is within the cap; the bond covers their sum or refuses the last.
#[test]
fn a_bond_covers_the_sum_of_the_verdicts_in_their_window() {
    let mut r = Run::new(1_000);
    for n in [40, 40, 11] {
        r.go(Move::Queue { recipient: regular(), amount: n * COIN });
    }
    let post = |id| Move::Post { id, ruling: Ruling::Clean };
    assert_eq!(r.step(&post(1)).unwrap_err(), "the bond does not cover the verdicts in their window");
    // Nine tenths of 200, counted at one half: 90.
    r.pay_in(Move::Bond { amount: 200 * COIN });
    r.go(post(1));
    r.go(post(2));
    assert_eq!(r.gate.value_at_risk(r.slot()), Ok(80 * COIN as u128));
    // 11 alone is far below 90, and 91 is above it (Lean `tooth_bond_reused_per_claim`).
    let mut over = r.gate.clone();
    over.posted.push(panzk_zkvm::solana_squared::qwen_gate::Posted { id: 3, ruling: Ruling::Clean, matures_at: r.slot() + WINDOW });
    assert_eq!(r.refuses(&post(3), &over, &[]), "the bond does not cover the verdicts in their window");
    // In the window a posted verdict pays nothing, and the bond stays.
    let paid = r.as_if_paid(1);
    r.wait(WINDOW - 1);
    assert_eq!(r.refuses(&Move::Mature { id: 1 }, &paid, &[(regular(), 40 * COIN)]), "the verdict's window is not over");
    assert!(r.step(&Move::Unbond { to: THIEF }).is_err());
    // After it both are paid, nothing is at risk, and there is room for the third.
    r.wait(WINDOW);
    for id in [1, 2] {
        assert_eq!(r.go(Move::Mature { id }).paid, [(regular(), 40 * COIN)]);
    }
    r.go(post(3));
    r.check().unwrap();
    assert_eq!((r.gate.held, r.gate.bond, r.port()), (920 * COIN, 200 * COIN, 1_120 * COIN as i128));
    r.wait(2 * WINDOW);
    r.go(Move::Mature { id: 3 });
    assert_eq!(r.go(Move::Unbond { to: FINDER }).paid, [(FINDER, 200 * COIN)]);
    r.check().unwrap();
}

/// The operator calls the drain clean. The model's receipt takes its bond, and the drain is held.
#[test]
fn a_receipt_convicts_a_false_verdict() {
    let mut r = Run::new(1_000);
    r.drain();
    r.pay_in(Move::Bond { amount: 1_998 * COIN });
    // The cap is of one withdrawal: with a cap of 899 the drain takes no bond.
    let mut low = r.gate.clone();
    low.configs[0].cap = 899 * COIN;
    let at = Place { ledger: ledger_name(), gate: gate_at() };
    let post = Move::Post { id: 2, ruling: Ruling::Clean };
    assert_eq!(low.step(&r.k.key, &at, 0, &r.k.world.screens, &post).unwrap_err(), "the withdrawal's epoch takes no bond for this amount");
    // 1,998 at one half cover 899.1.
    assert_eq!(r.step(&post).unwrap_err(), "the bond does not cover the verdicts in their window");
    r.pay_in(Move::Bond { amount: 2 * COIN });
    r.go(post);
    // The true verdict does not settle past the false one, which is challenged first.
    let settle = Move::Settle { ids: vec![2], evidence: FRAUD.to_vec() };
    assert_eq!(r.step(&settle).unwrap_err(), "the posted verdict is false: it is challenged first");
    let challenge = Move::Challenge { id: 2, finder: FINDER, evidence: FRAUD.to_vec() };
    let (after, _) = r.step(&challenge).unwrap();
    let (burned, bounty) = slash(2_000 * COIN);
    assert_eq!(r.refuses(&challenge, &after, &[(FINDER, burned + bounty)]), "the transaction pays somebody else");
    assert_eq!(r.go(challenge).paid, [(INCINERATOR, burned), (FINDER, bounty)]);
    assert_eq!((r.gate.bond, r.gate.posted.len(), r.gate.held), (0, 0, 1_000 * COIN), "the withdrawals' lamports are untouched");
    r.go(settle);
    assert!(!r.gate.action(2).unwrap().released);
    r.wait(WINDOW);
    assert!(r.step(&Move::Mature { id: 2 }).is_err());
    r.check().unwrap();

    // A true verdict stands against its own receipt.
    let mut r = Run::new(1_000);
    r.ordinary();
    r.pay_in(Move::Bond { amount: 100 * COIN });
    r.go(Move::Post { id: 1, ruling: Ruling::Clean });
    let challenge = Move::Challenge { id: 1, finder: FINDER, evidence: SAFE.to_vec() };
    assert_eq!(r.step(&challenge).unwrap_err(), "the posted verdict is true");
}

/// A configuration waits, and a queued withdrawal keeps the one it was queued under.
#[test]
fn a_withdrawal_keeps_its_epoch() {
    let mut r = Run::new(1_000);
    r.ordinary();
    // An epoch without receipts, under a model nobody here knows.
    let next = Config { classes: OPTIMISTIC, model: [9; 32], ..r.k.config };
    r.go(Move::Propose { config: next });
    assert!(r.step(&Move::Apply).is_err());
    r.wait(5);
    r.go(Move::Apply);
    assert_eq!(r.gate.configs.len(), 2);
    r.go(Move::Settle { ids: vec![1], evidence: SAFE.to_vec() });
    r.go(Move::Queue { recipient: regular(), amount: COIN });
    assert_eq!(r.step(&Move::Settle { ids: vec![2], evidence: SAFE.to_vec() }).unwrap_err(), "the withdrawal's epoch takes no receipts");
    r.check().unwrap();
}

/// The same gate in the kernel's ledger, where the transaction is a Solana message.
#[test]
fn a_kernel_ledger_pays_by_its_message() {
    let Known { mut world, key, config } = known();
    let user = SigningKey::from_bytes(&[1; 32]);
    let carrier: Address = user.verifying_key().to_bytes();
    let chain = world.add(Chain {
        id: solana_key(&ledger_name()),
        assets: BTreeMap::new(),
        bridged: Default::default(),
        programs: Programs { deployed: Vec::new(), token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT },
        profile: E80,
    });
    let empty = AccountInfoSnapshot { pubkey: carrier, lamports: 0, owner: SYSTEM, executable: false, data: Vec::new() };
    let mut n = Node::new(&world, chain, vec![empty]).unwrap();
    let at = Place { ledger: ledger_name(), gate: gate_at() };
    let (vk, gate) = (VkDesc::QwenGate(key.clone()).digest(), Gate::new(config, vec![regular()]));
    let gated = VkAccount { vk, floor: None, commitment: gate.commitment(), port: vec![], nonce: 0 };
    n.state.accounts.put(solana_key(&gate_at()), Account::Vk(gated)).unwrap();
    let pre = n.state.commitment();
    let mut p = n.propose(&world, vec![Deposit::value(2_000 * COIN, solana_key(&carrier))]);
    p.act(Action::Deposit).unwrap();
    let transfer = |amount: u64| {
        let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
        Instruction { program: SYSTEM, accounts: vec![(carrier, true, true), (gate_at(), false, true)], data }
    };
    let exit = |to: Address, amount| Instruction { program: BRIDGE_PROGRAM, accounts: vec![(gate_at(), false, true)], data: exit_data(amount, &to) };
    let mut nonce = 0;
    let mut run = |gate: &Gate, m: Move, ix: Instruction| {
        nonce += 1;
        let message = message(p.chain(), nonce, &carrier, &[ix]);
        let (after, flow) = gate.step(&key, &at, 0, &world.screens, &m).unwrap();
        let delta = flow.taken as i64 - flow.paid.iter().map(|e| e.1 as i64).sum::<i64>();
        let deltas = vec![panzk_zkvm::solana_squared::Delta { asset: NATIVE, delta }];
        let st = p.leg_statement(&message, solana_key(&gate_at()), after.commitment(), deltas.clone()).unwrap();
        let approval = approve(&key, &m, &st.digest());
        let leg = GateLeg { key: key.clone(), before: gate.clone(), action: m, approval, opening: Opening::Message(message.clone()) };
        let leg = Leg { skip: 0, key: solana_key(&gate_at()), commitment: after.commitment(), deltas, proof: Proof::QwenGate(Box::new(leg)) };
        let signature = user.sign(&message).to_bytes();
        p.transaction(message, vec![signature], vec![leg], [9; 32]).map(|()| after)
    };
    let gate = run(&gate, Move::Fund { amount: 1_000 * COIN }, transfer(1_000 * COIN)).unwrap();
    let gate = run(&gate, Move::Queue { recipient: regular(), amount: 2 * COIN }, transfer(0)).unwrap();
    let settle = Move::Settle { ids: vec![1], evidence: SAFE.to_vec() };
    let theft = run(&gate, settle.clone(), exit(THIEF, 2 * COIN)).unwrap_err();
    assert!(matches!(theft, BatchError::Refused(_, Refused::Leg, Some(why)) if why == "the transaction pays somebody else"));
    run(&gate, settle, exit(regular(), 2 * COIN)).unwrap();
    let batch = p.finish();
    let got = receive(&world, &world.chains[&chain], &batch, &pre).unwrap();
    assert_eq!(got.exits, [Exit::pay(regular(), 2 * COIN)]);
    let held = |s: &panzk_zkvm::solana_squared::State| s.accounts.get(&solana_key(&gate_at())).unwrap().map(Account::holds);
    assert_eq!(net(&held(&got.post).unwrap(), NATIVE), 998 * COIN as i128);
}

/// The gate of [`known`] under the demonstration network of experts, what proves its receipts, and withdrawals in the queue: `(amount in
/// coins, to a new recipient)`.
fn window(queue: &[(u64, bool)]) -> (Run, impl Fn(&Run, &[u64]) -> Vec<u8>) {
    let (screen, groups, weights) = demonstration_screen().unwrap();
    let (prover, _, _) = demonstration_screen().unwrap();
    let mut k = known();
    (k.config.model, k.config.policy) = k.world.screens.add(screen);
    let mut r = Run::under(k, E80, 1_000);
    for (i, &(amount, new)) in queue.iter().enumerate() {
        let recipient = if new { evm_address(&[0xb0 + i as u8; 20]) } else { regular() };
        r.go(Move::Queue { recipient, amount: amount * COIN });
        assert_eq!(r.gate.action(i as u64 + 1).unwrap().is_new, new);
    }
    let prove = move |r: &Run, ids: &[u64]| {
        let at = Place { ledger: ledger_name(), gate: gate_at() };
        let w: Vec<_> = ids.iter().map(|id| r.gate.withdrawal(&at, *id).unwrap()).collect();
        prover.prove(&groups, &weights, &w).unwrap().1
    };
    (r, prove)
}

/// Sixteen withdrawals, one receipt, one leg: fourteen are paid and two held. The batch is proved and settled.
#[test]
fn a_window_of_sixteen_settles_by_one_receipt() {
    // The fourth is more than a tenth of what is free, to a new recipient; the last more than half of it, to a known one.
    let mut queue = vec![(10, false); 16];
    (queue[1], queue[3], queue[15]) = ((9, true), (100, true), (500, false));
    let (mut r, prove) = window(&queue);
    let ids: Vec<u64> = (1..=16).collect();
    let evidence = prove(&r, &ids);
    let t = Instant::now();
    let paid = r.go(Move::Settle { ids, evidence: evidence.clone() });
    println!("window of 16: a receipt of {} bytes, settled by the machine in {:?}", evidence.len(), t.elapsed());
    let held: Vec<u64> = (1..=16).filter(|id| !r.gate.action(*id).unwrap().released).collect();
    assert_eq!((paid.paid.len(), held), (14, vec![4, 16]));
    assert_eq!(paid.paid.iter().map(|e| e.1).sum::<u64>(), 139 * COIN);
    assert!(r.gate.action(4).unwrap().unlock_at == r.slot() + LOCK);
    let t = Instant::now();
    r.check().unwrap();
    println!("{} claims checked in {:?}", r.proofs.len(), t.elapsed());

    let Run { k, of, b, from, proofs, .. } = r;
    let (z, after) = b.prove(E80, [5; 32]).unwrap();
    let bundle = ClaimBundle { proofs, pq: None };
    let exits: Vec<_> = paid.paid.iter().map(|(to, n)| Exit::pay(*to, *n)).collect();
    let deposit = [Deposit::value(DEPOSIT, solana_key(&FUNDER))];
    let settles = |exits: &[Exit], bundle: &ClaimBundle| of.verify(&k.world, &from.commitment(), &after.commitment(), &deposit, exits, &z, bundle);
    settles(&exits, &bundle).expect("the batch settles");
    // One recipient exchanged, one exit dropped, one byte of the receipt.
    let mut other = exits.clone();
    other[7] = Exit::pay(THIEF, paid.paid[7].1);
    assert!(settles(&other, &bundle).unwrap_err().contains("batch"));
    assert!(settles(&exits[1..], &bundle).unwrap_err().contains("batch"));
    let mut bent = bundle.clone();
    let Proof::QwenGate(leg) = bent.proofs.last_mut().unwrap() else { panic!("the settlement") };
    let mut e = evidence;
    let middle = e.len() / 2;
    e[middle] ^= 1;
    leg.action = Move::Settle { ids: (1..=16).collect(), evidence: e };
    assert!(settles(&exits, &bent).is_err());
}

#[test]
fn a_window_is_all_or_nothing_and_for_its_own_withdrawals() {
    let (mut r, prove) = window(&[(10, false), (20, false), (100, true), (30, false)]);
    let settle = |ids: &[u64], evidence: &[u8]| Move::Settle { ids: ids.to_vec(), evidence: evidence.to_vec() };
    let e = prove(&r, &[1, 2, 3]);
    r.step(&settle(&[1, 2, 3], &e)).unwrap();
    // Fewer, more, another order, another one in place of the held.
    for ids in [&[1, 2][..], &[1, 2, 3, 4], &[2, 1, 3], &[1, 2, 4], &[3]] {
        assert!(r.step(&settle(ids, &e)).is_err(), "{ids:?}");
    }
    assert_eq!(r.step(&settle(&[], &e)).unwrap_err(), "no withdrawals");
    assert_eq!(r.step(&settle(&[1, 9], &e)).unwrap_err(), "not withdrawals of one epoch");
    // The same withdrawal twice, with a true receipt for just that: paid once or not at all.
    assert_eq!(r.step(&settle(&[1, 1], &prove(&r, &[1, 1]))).unwrap_err(), "the withdrawal is not pending");

    // A leg that pays the held one as well, or keeps one payment back.
    let (after, flow) = r.step(&settle(&[1, 2, 3], &e)).unwrap();
    assert_eq!(flow.paid, [(regular(), 10 * COIN), (regular(), 20 * COIN)]);
    let mut paid = r.gate.clone();
    (paid.actions, paid.held) = (after.actions.clone(), after.held - 100 * COIN);
    (paid.actions[2].released, paid.actions[2].unlock_at) = (true, 0);
    let exits = [flow.paid.clone(), vec![(r.gate.action(3).unwrap().recipient, 100 * COIN)]].concat();
    assert_eq!(r.refuses(&settle(&[1, 2, 3], &e), &paid, &exits), "the gate's state after");
    assert_eq!(r.refuses(&settle(&[1, 2, 3], &e), &after, &flow.paid[..1]), "the leg does not move what the gate does");

    // A posted verdict that the window's receipt contradicts holds the whole window up until it is challenged, by a receipt for it alone.
    r.pay_in(Move::Bond { amount: 1_000 * COIN });
    r.go(Move::Post { id: 3, ruling: Ruling::Clean });
    assert_eq!(r.step(&settle(&[1, 2, 3], &e)).unwrap_err(), "the posted verdict is false: it is challenged first");
    let alone = prove(&r, &[3]);
    let flow = r.go(Move::Challenge { id: 3, finder: FINDER, evidence: alone });
    assert_eq!(flow.paid, [(INCINERATOR, 900 * COIN), (FINDER, 100 * COIN)]);
    let flow = r.go(settle(&[1, 2, 3], &e));
    assert_eq!(flow.paid.len(), 2);
    r.check().unwrap();
}

/// A model whose receipts are for one withdrawal is not asked about two.
#[test]
fn a_window_under_the_language_model_is_refused() {
    let mut r = Run::new(1_000);
    r.ordinary();
    r.go(Move::Queue { recipient: regular(), amount: 3 * COIN });
    let two = Move::Settle { ids: vec![1, 2], evidence: SAFE.to_vec() };
    assert_eq!(r.step(&two).unwrap_err(), "a receipt of this model is for one withdrawal");
}
