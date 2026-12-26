// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet of three devices from its first spend to the loss of all of them.

mod common;

use std::time::Instant;

use common::*;
use panzk_zkvm::solana_squared::evidence::{home, tx_digest};
use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, DeviceKeys, Proven};
use panzk_zkvm::solana_squared::{
    Account, Action, Backend, Deposit, Exec, Key, LegStatement, NATIVE, Refused, Rules, State as Ledger, SvmStatement, net, solana_key,
};
use wallet_authority::recovery::exit_digest;
use wallet_authority::settle::*;
use wallet_authority::turn::prove_batch;
use wallet_authority::*;
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, Refusal>;

/// The wallet and everybody around it.
struct Home {
    ring: DeviceKeys,
    devices: Vec<Device>,
    witnesses: Vec<Device>,
    posters: Vec<Device>,
    clocks: Vec<Authorities>,
    guardians: Vec<Authorities>,
    charter: Charter,
    state: State,
}

const T0: u64 = 24 * HOUR;

impl Home {
    fn new() -> Self {
        let make = |from: u8, n: u8| (0..n).map(|i| Device::new(from + i)).collect::<Vec<_>>();
        let (devices, witnesses, posters) = (make(0x30, 6), make(0x50, 4), make(0x70, 2));
        let clocks: Vec<_> = (1..4).map(Authorities::clock).collect();
        let guardians: Vec<_> = (11..14).map(Authorities::guardian).collect();
        let mut ring = DeviceKeys::default();
        devices.iter().chain(&witnesses).chain(&posters).for_each(|d| {
            ring.add(&d.pk).unwrap();
        });
        let charter = charter(&witnesses.iter().collect::<Vec<_>>(), &clocks.iter().collect::<Vec<_>>(), &guardians.iter().collect::<Vec<_>>());
        let state = State::genesis(&charter, keys(&devices[..3]), limits(), T0).unwrap();
        Home { ring, devices, witnesses, posters, clocks, guardians, charter, state }
    }

    fn envelope(&self, turn: Turn, devices: &[usize], witnesses: &[usize]) -> Result<Envelope> {
        let digest = self.state.signing_digest(&self.charter, &turn)?;
        // A device signs at its place in the keyset in force.
        let place = |d: &Device| self.state.keys.devices.iter().position(|a| *a == d.authority()).expect("a device in force") as u8;
        let approval = match &turn {
            Turn::Post { .. } => devices.iter().map(|&i| (0, self.posters[i].sign(&digest))).collect(),
            _ => devices.iter().map(|&i| (place(&self.devices[i]), self.devices[i].sign(&digest))).collect(),
        };
        let witnesses = witnesses.iter().map(|&i| (i as u8, self.witnesses[i].sign(&digest))).collect();
        Ok(Envelope { turn, approval, witnesses })
    }

    fn give(&mut self, e: &Envelope) -> Result<Vec<SemanticEffect>> {
        let a = self.state.admit(&self.charter, &self.ring, e)?;
        let effects = a.effects().to_vec();
        self.state = a.settle(&Proven::default())?;
        Ok(effects)
    }

    fn act(&mut self, turn: Turn, devices: &[usize], witnesses: &[usize]) -> Result<Vec<SemanticEffect>> {
        self.give(&self.envelope(turn, devices, witnesses)?)
    }

    fn standard(&mut self, payload: Payload) -> Result<Vec<SemanticEffect>> {
        self.act(Turn::Spend { hot: false, payload, quote: Some(quote()) }, &[0, 1], &[])
    }

    fn hot(&mut self, payload: Payload) -> Result<Vec<SemanticEffect>> {
        self.act(Turn::Spend { hot: true, payload, quote: None }, &[2], &[])
    }

    fn cold(&mut self, act: ColdAct) -> Result<Vec<SemanticEffect>> {
        self.act(Turn::Cold(act), &[1, 2], &[0, 1, 3])
    }

    /// The clock authorities 0 and 2 release `time`; 1 is silent.
    fn tick(&mut self, time: u64) -> Result<Vec<SemanticEffect>> {
        let releases = vec![(0, self.clocks[0].tick(time)), (2, self.clocks[2].tick(time))];
        self.act(Turn::Tick { time, releases }, &[], &[])
    }

    fn open(&mut self, seat: u32, by: &[usize]) -> Result<Vec<SemanticEffect>> {
        let lane = self.state.claim(seat)?.lane;
        let releases = by.iter().map(|&i| (i as u32, self.guardians[i].release(lane))).collect();
        self.act(Turn::Open { seat, releases }, &[], &[])
    }
}

/// One device is hot, two are standard and cold.
fn keys(of: &[Device]) -> Keys {
    Keys::thresholds(of.iter().map(Device::authority).collect(), [1, 2, 2]).unwrap()
}

fn approve(spender: [u8; 20], amount: [u8; 32]) -> Payload {
    evm(1, DAI, 0, &call(APPROVE, &[addr(spender), amount]))
}

fn window<T: std::fmt::Debug>(r: Result<T>) -> bool {
    matches!(r, Err(Refusal::WindowCap { .. }))
}

/// Swaps on two chains, each approved by two of three devices, in one batch with no signature in it but one proof of
/// all four.
#[test]
fn two_of_three_devices_swap_on_two_chains_under_one_aggregate() {
    let mut h = Home::new();
    h.standard(approve(ROUTER, num(5_000))).unwrap();
    assert_eq!(h.state.exposure(DAY, &dai()).unwrap(), 5_000);

    let mut state = h.state.clone();
    let (mut batch, mut envelopes, mut signatures) = (Vec::new(), Vec::new(), Vec::new());
    for (payload, by) in [(amm_swap(4_000, 3_980), [0usize, 1]), (evm_swap(3_000, 2_990), [2, 1])] {
        let turn = Turn::Spend { hot: false, payload, quote: Some(quote()) };
        let digest = state.signing_digest(&h.charter, &turn).unwrap();
        let approval = by
            .iter()
            .map(|&i| {
                let (p, s) = h.devices[i].strip(&digest);
                signatures.push(s);
                (i as u8, p)
            })
            .collect();
        let e = Envelope { turn, approval, witnesses: vec![] };
        let a = state.admit(&h.charter, &h.ring, &e).unwrap();
        state = a.provisional().clone();
        batch.push(a);
        envelopes.push(e);
    }
    assert!(matches!(batch[0].effects()[1], SemanticEffect::Swap { amount_in: 4_000, .. }));
    // A stripped approval alone is worth nothing.
    assert!(matches!(batch[0].clone().settle(&Proven::default()), Err(Refusal::Aggregate(_))));
    assert!(prove_batch(&h.ring, &batch, None).is_err());

    let claims: Vec<_> = batch.iter().flat_map(|a| a.claims().to_vec()).collect();
    assert_eq!(claims.len(), 4);
    let t = Instant::now();
    let aggregate = Aggregate::prove(&h.ring, &claims, &signatures, [0x77; 32]).unwrap();
    let proved = t.elapsed();
    let t = Instant::now();
    let proven = prove_batch(&h.ring, &batch, Some(&aggregate)).unwrap();
    println!("4 stripped signatures: aggregate {} B, proved in {proved:?}, verified in {:?}", aggregate.wire_len(), t.elapsed());

    // The same aggregate with one challenge hash changed, or for one turn of the two.
    let mut bent = envelopes[0].clone();
    let Proof::Stripped(c) = &mut bent.approval[0].1 else { unreachable!() };
    c[5] ^= 1;
    let bad = [h.state.admit(&h.charter, &h.ring, &bent).unwrap(), batch[1].clone()];
    assert!(prove_batch(&h.ring, &bad, Some(&aggregate)).is_err());
    assert!(prove_batch(&h.ring, &batch[..1], Some(&aggregate)).is_err());

    for a in batch {
        h.state = a.settle(&proven).unwrap();
    }
    assert_eq!(h.state, state);
    // The router's allowance was counted when it was given: drawing on it adds nothing.
    assert_eq!(h.state.exposure(DAY, &dai()).unwrap(), 5_000);
    assert_eq!(h.state.grants[0].left, 2_000);
    assert_eq!(h.standard(evm_swap(3_000, 2_990)), Err(Refusal::NoAllowance));
}

#[test]
fn what_no_tier_below_the_cold_one_can_do() {
    let mut h = Home::new();
    let set_authority = || solana(&[Ix { program: TOKEN, accounts: vec![WALLET_USDC, WALLET], data: [&[6, 2, 1][..], &SHOP].concat() }], WALLET);
    assert_eq!(h.standard(set_authority()), Err(Refusal::AuthorityChange));
    assert_eq!(h.hot(set_authority()), Err(Refusal::AuthorityChange));
    assert_eq!(h.act(Turn::Cold(ColdAct::Execute(set_authority())), &[1, 2], &[0, 1]), Err(Refusal::Approval("too few witnesses")));
    assert_eq!(h.act(Turn::Cold(ColdAct::Execute(set_authority())), &[1], &[0, 1, 2]), Err(Refusal::GateClosed));
    h.cold(ColdAct::Execute(set_authority())).unwrap();

    // Without a bound, at any tier.
    assert_eq!(h.standard(approve(EVM_SHOP, [0xff; 32])), Err(Refusal::UnboundedAllowance));
    assert_eq!(h.cold(ColdAct::Execute(approve(EVM_SHOP, [0xff; 32]))), Err(Refusal::UnboundedAllowance));
    let assign = solana(&[Ix { program: SYSTEM, accounts: vec![WALLET], data: [&1u32.to_le_bytes()[..], &SHOP].concat() }], WALLET);
    assert_eq!(h.cold(ColdAct::Execute(assign)), Err(Refusal::OwnerReassignment));

    // Slippage: 1% at most, of prices the signers state.
    assert_eq!(h.standard(amm_swap(4_000, 3_959)), Err(Refusal::Slippage));
    h.standard(amm_swap(4_000, 3_960)).unwrap();

    // Value that went away since the highest quote stops the standard tier, for however small a spend.
    let mut poorer = quote();
    poorer.0[4].balance -= 150_000;
    let turn = Turn::Spend { hot: false, payload: usdc(SHOP, 1), quote: Some(poorer) };
    assert!(matches!(h.act(turn, &[0, 1], &[]), Err(Refusal::Drawdown { .. })));
    let turn = Turn::Spend { hot: false, payload: usdc(SHOP, 1), quote: None };
    assert_eq!(h.act(turn, &[0, 1], &[]), Err(Refusal::Unquoted));
}

#[test]
fn caps_hold_over_every_window_and_count_allowances() {
    let mut h = Home::new();
    // The hot device: 1,000 at a time, 3,000 a window, to pinned parties.
    assert!(matches!(h.hot(usdc(SHOP, 1_001)), Err(Refusal::TxCap { got: 1_001, cap: 1_000 })));
    assert_eq!(h.hot(usdc([0x99; 32], 5)), Err(Refusal::NotPinned));
    let twice = solana(&[token_ix(3, 600, &[WALLET_USDC, SHOP, WALLET], None), token_ix(3, 600, &[WALLET_USDC, SHOP, WALLET], None)], WALLET);
    assert!(matches!(h.hot(twice), Err(Refusal::TxCap { got: 1_200, .. })));
    (0..3).for_each(|_| assert!(h.hot(usdc(SHOP, 1_000)).is_ok()));
    assert!(window(h.hot(usdc(SHOP, 1))));
    // Two devices go on to the cap, wherever they pay; an hour before the window ends nothing has come back.
    h.tick(T0 + 12 * HOUR).unwrap();
    h.standard(usdc([0x99; 32], 90_000)).unwrap();
    h.tick(T0 + 23 * HOUR).unwrap();
    assert!(window(h.standard(usdc(SHOP, 7_001))));
    // At its end the first 3,000 have, and the 90,000 have not.
    h.tick(T0 + 24 * HOUR).unwrap();
    assert!(window(h.standard(usdc(SHOP, 10_001))));
    h.standard(usdc(SHOP, 10_000)).unwrap();

    // An allowance counts until it is used or revoked, however long that takes.
    h.standard(approve(EVM_SHOP, num(60_000))).unwrap();
    assert!(window(h.standard(approve([0x44; 20], num(40_001)))));
    h.tick(T0 + 72 * HOUR).unwrap();
    assert!(window(h.standard(approve([0x44; 20], num(40_001)))));
    // Another amount in place of a live one would let the spender take both.
    assert_eq!(h.standard(approve(EVM_SHOP, num(1))), Err(Refusal::AllowanceLive));
    // The spender takes some: it moves from what may leave to what left.
    let spender = Party::Evm { chain_id: 1, address: EVM_SHOP };
    h.act(Turn::Pulled { asset: dai(), spender, amount: 20_000 }, &[0, 2], &[]).unwrap();
    assert_eq!(h.state.exposure(DAY, &dai()).unwrap(), 60_000);
    // Revoked, the rest may still go until the revocation lands, so it is free a window later.
    h.standard(approve(EVM_SHOP, num(0))).unwrap();
    assert!(window(h.standard(approve([0x44; 20], num(40_001)))));
    h.tick(T0 + 96 * HOUR).unwrap();
    assert_eq!(h.state.exposure(DAY, &dai()).unwrap(), 0);

    // A signed permit cannot be taken back before it ends.
    let now = h.state.clock;
    let permit = decode_evm::TokenPermit { chain_id: 1, token: DAI, owner: EVM_WALLET, spender: EVM_SHOP, value: num(500), nonce: 0, deadline: now + HOUR };
    h.standard(Payload::TokenPermit(permit)).unwrap();
    assert_eq!(h.standard(approve(EVM_SHOP, num(0))), Err(Refusal::PermitRedeemable(now + HOUR)));
    h.tick(now + 2 * HOUR).unwrap();
    h.standard(approve(EVM_SHOP, num(0))).unwrap();
}

#[test]
fn an_approval_is_for_one_turn_under_one_policy() {
    let mut h = Home::new();
    let spend = |to| Turn::Spend { hot: false, payload: usdc(to, 10), quote: Some(quote()) };
    let e = h.envelope(spend(SHOP), &[0, 1], &[]).unwrap();
    // Another payload, another tier, one signature given twice.
    let mut other = e.clone();
    other.turn = spend(HAVEN);
    assert!(h.give(&other).is_err());
    let mut hot = e.clone();
    hot.turn = Turn::Spend { hot: true, payload: usdc(SHOP, 10), quote: Some(quote()) };
    assert!(h.give(&hot).is_err());
    let mut twice = e.clone();
    twice.approval[1] = twice.approval[0].clone();
    assert_eq!(h.give(&twice), Err(Refusal::Approval("a signer twice")));
    let before = h.state.clone();
    h.give(&e).unwrap();
    assert_eq!(h.give(&e), Err(Refusal::Approval("a signature does not verify")), "replayed");

    // Signed under the old limits; and before a freeze.
    h.state = before.clone();
    let mut tighter = limits();
    tighter.max_slippage_bps = 50;
    h.cold(ColdAct::SetLimits(tighter)).unwrap();
    assert!(h.give(&e).is_err());
    h.state = before;
    h.act(Turn::Freeze, &[2], &[]).unwrap();
    h.cold(ColdAct::Unfreeze).unwrap();
    assert!(h.give(&e).is_err());
    // New limits do not go under what is out.
    h.standard(usdc(SHOP, 50_000)).unwrap();
    let mut lower = limits();
    lower.assets[1].cap = 40_000;
    assert!(window(h.cold(ColdAct::SetLimits(lower))));
}

/// A thief with one device freezes, and asks for a keyset of their own with guardians they fooled. An owner's device
/// vetoes. The freeze ends, cannot be prolonged, and did not touch what the owner signed cold before it.
#[test]
fn a_freeze_ends_and_a_surviving_device_vetoes() {
    let mut h = Home::new();
    let cold = h.envelope(Turn::Cold(ColdAct::Unfreeze), &[0, 1], &[0, 1, 2]).unwrap();
    h.act(Turn::Freeze, &[2], &[]).unwrap();
    let until = T0 + 12 * HOUR;
    assert_eq!(h.hot(usdc(SHOP, 1)), Err(Refusal::Frozen(until)));
    assert_eq!(h.standard(usdc(SHOP, 1)), Err(Refusal::Frozen(until)));
    assert_eq!(h.act(Turn::Freeze, &[2], &[]), Err(Refusal::Frozen(until)));
    let frozen = h.state.clone();
    h.give(&cold).unwrap();
    h.standard(usdc(SHOP, 1)).unwrap();
    // Left alone it ends by itself.
    h.state = frozen;
    h.tick(until).unwrap();
    h.standard(usdc(SHOP, 1)).unwrap();

    let theirs = keys(&h.devices[3..6]);
    h.act(Turn::Post { seat: 0, keys: theirs.clone() }, &[0], &[]).unwrap();
    // A request no guardian opened costs no veto; one guardian is not two.
    assert_eq!(h.act(Turn::VetoClaim { seat: 0 }, &[0], &[]), Err(Refusal::Recovery("no guardian opened it")));
    assert!(h.open(0, &[1]).is_err());
    h.open(0, &[0, 1]).unwrap();
    // The other seat's request is in nobody's way.
    h.act(Turn::Post { seat: 1, keys: keys(&h.devices[..3]) }, &[1], &[]).unwrap();
    h.act(Turn::VetoClaim { seat: 0 }, &[0], &[]).unwrap();
    h.tick(until + TIMELOCK).unwrap();
    assert!(h.envelope(Turn::Finish { seat: 0 }, &[], &[0, 1, 2]).is_err());
    assert_eq!(h.state.keys, keys(&h.devices[..3]));

    // Asked again, it has another lane, and the releases of the first open nothing.
    h.act(Turn::Post { seat: 0, keys: theirs }, &[0], &[]).unwrap();
    let old = vec![(0, h.guardians[0].release(0)), (1, h.guardians[1].release(0))];
    assert!(h.act(Turn::Open { seat: 0, releases: old }, &[], &[]).is_err());
    h.open(0, &[0, 1]).unwrap();
    // The device used its veto of this epoch. Another has its own, and the cold gate can always rotate.
    assert!(h.act(Turn::VetoClaim { seat: 0 }, &[0], &[]).is_err());
    h.act(Turn::VetoClaim { seat: 0 }, &[1], &[]).unwrap();
    h.act(Turn::Rotate(keys(&h.devices[1..4])), &[0, 1], &[0, 1, 2]).unwrap();
    assert_eq!((h.state.key_epoch, h.state.vetoed.clone()), (1, vec![0, 0, 0]));
}

/// Every device is lost while a freeze is on; one guardian, one witness and one clock authority are silent.
#[test]
fn every_device_lost() {
    let mut h = Home::new();
    h.act(Turn::Freeze, &[0], &[]).unwrap();
    let fresh = keys(&h.devices[3..6]);
    h.act(Turn::Post { seat: 1, keys: fresh.clone() }, &[1], &[]).unwrap();
    h.open(1, &[0, 2]).unwrap();
    h.tick(T0 + TIMELOCK - HOUR).unwrap();
    assert_eq!(h.act(Turn::Finish { seat: 1 }, &[], &[0, 1, 3]), Err(Refusal::Recovery("its time has not come")));
    let one = vec![(0, h.clocks[0].tick(T0 + TIMELOCK))];
    assert!(matches!(h.act(Turn::Tick { time: T0 + TIMELOCK, releases: one }, &[], &[]), Err(Refusal::Clock(_))));
    h.tick(T0 + TIMELOCK).unwrap();
    assert!(h.act(Turn::VetoClaim { seat: 1 }, &[2], &[]).is_err(), "too late");
    assert_eq!(h.act(Turn::Finish { seat: 1 }, &[], &[0, 1]), Err(Refusal::Approval("too few witnesses")));
    h.act(Turn::Finish { seat: 1 }, &[], &[0, 1, 3]).unwrap();
    assert_eq!(h.state.keys, fresh);

    // The new devices spend at once, the old ones at no time.
    let turn = Turn::Spend { hot: false, payload: usdc(SHOP, 5), quote: Some(quote()) };
    let digest = h.state.signing_digest(&h.charter, &turn).unwrap();
    let old = Envelope { turn: turn.clone(), approval: vec![(0, h.devices[0].sign(&digest)), (1, h.devices[1].sign(&digest))], witnesses: vec![] };
    assert!(h.give(&old).is_err());
    h.act(turn, &[3, 5], &[]).unwrap();
}

/// No witness answers at all: the cold gate leaves by itself after the timelock, to the haven only.
#[test]
fn an_exit_without_witnesses() {
    let mut h = Home::new();
    let home = vec![usdc(HAVEN, 900_000), evm(1, DAI, 0, &call(TRANSFER, &[addr(EVM_HAVEN), num(900_000)]))];
    assert_eq!(h.cold(ColdAct::Exit(vec![usdc(SHOP, 1)])), Err(Refusal::NotHaven));
    h.act(Turn::QueueExit(exit_digest(&home)), &[0, 1], &[]).unwrap();
    assert!(h.act(Turn::RunExit(home.clone()), &[], &[]).is_err());
    h.act(Turn::Freeze, &[2], &[]).unwrap();
    h.tick(T0 + TIMELOCK).unwrap();
    assert!(h.act(Turn::RunExit(vec![usdc(HAVEN, 1)]), &[], &[]).is_err(), "not the one queued");
    assert_eq!(h.act(Turn::RunExit(home.clone()), &[], &[]).unwrap().len(), 4);
    assert!(h.act(Turn::RunExit(home), &[], &[]).is_err(), "once");
}

#[test]
fn a_device_of_one_time_leaves_never_signs_two_messages_with_one() {
    let dir = tempfile::tempdir().unwrap();
    let (log, secret) = (dir.path().join("leaves"), || Zeroizing::new([9; 32]));
    let mut leaves = OneTimeSigner::create(&log, secret(), 4).unwrap();
    let mut h = Home::new();
    let mixed = vec![h.devices[0].authority(), h.devices[1].authority(), leaves.authority()];
    // The cold gate: the leaves and either phone.
    let cold = Gate::new(vec![Node::Signer(0), Node::Signer(1), Node::AtLeast(1, vec![0, 1]), Node::Signer(2), Node::AtLeast(2, vec![2, 3])]).unwrap();
    let k = Keys::new(mixed.clone(), Gate::threshold(1, 3).unwrap(), Gate::threshold(2, 3).unwrap(), cold.clone()).unwrap();
    // Two phones do not open the cold gate, so a standard gate must be no stricter: three of three is.
    assert!(Keys::new(mixed, Gate::threshold(1, 3).unwrap(), Gate::threshold(3, 3).unwrap(), cold).is_err());
    h.act(Turn::Rotate(k), &[0, 1], &[0, 1, 2]).unwrap();

    let turn = Turn::QueueExit([3; 50]);
    let digest = h.state.signing_digest(&h.charter, &turn).unwrap();
    let phones = vec![(0, h.devices[0].sign(&digest)), (1, h.devices[1].sign(&digest))];
    assert_eq!(h.give(&Envelope { turn: turn.clone(), approval: phones, witnesses: vec![] }), Err(Refusal::GateClosed));
    let leaf = leaves.sign(&digest).unwrap();
    // The device stops before it hands the signature over, and starts again: the same message has the same leaf.
    let floor = leaves.checkpoint();
    drop(leaves);
    let mut leaves = OneTimeSigner::open(&log, secret(), 4, floor).unwrap();
    assert_eq!(leaves.sign(&digest).unwrap(), leaf);
    let Proof::Leaf(first) = &leaf else { unreachable!() };
    let Proof::Leaf(next) = leaves.sign(&[1; 50]).unwrap() else { unreachable!() };
    assert_eq!((first.path.index, next.path.index), (0, 1));
    println!("a one-time signature: {} B", first.wire_len());
    let approval = vec![(1, h.devices[1].sign(&digest)), (2, leaf)];
    h.give(&Envelope { turn, approval, witnesses: vec![] }).unwrap();
    // A message before the last has given up its leaf, and takes a new one. Four leaves are four.
    let Proof::Leaf(again) = leaves.sign(&digest).unwrap() else { unreachable!() };
    assert_eq!(again.path.index, 2);
    let last = leaves.sign(&[2; 50]).unwrap();
    let full = leaves.checkpoint();
    assert_eq!(leaves.sign(&[3; 50]), Err(Refusal::Latch("no leaf is left".into())));
    assert_eq!(leaves.checkpoint(), full);
    drop(leaves);
    let mut leaves = OneTimeSigner::open(&log, secret(), 4, full).unwrap();
    assert_eq!(leaves.sign(&[2; 50]).unwrap(), last);
    assert_eq!(leaves.checkpoint(), full);
}

/// Nothing else is on this ledger.
struct Nobody;

impl Backend<()> for Nobody {
    fn builtin(&self, _: &SvmStatement, _: &()) -> bool {
        false
    }
    fn bytecode(&self, _: &SvmStatement, _: &()) -> bool {
        false
    }
    fn leg(&self, _: &Digest, _: &LegStatement, _: &()) -> bool {
        false
    }
    fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &()) -> bool {
        false
    }
    fn floor(&self, _: &Digest, _: &Digest, _: Option<&()>) -> bool {
        false
    }
}

#[test]
fn a_ledger_checks_turns_as_legs() {
    const COIN: u64 = 7;
    let mut h = Home::new();
    let made = |number| on_ledger(h.charter.clone(), keys(&h.devices[..3]), limits(), T0, number).unwrap();
    let ((charter, state), (twin, same)) = (made(0), made(1));
    // Anybody may make a second account of the wallet's key and first state. It has another address.
    assert_eq!((twin.ledger_key(), same.commitment()), (charter.ledger_key(), state.commitment()));
    (h.charter, h.state) = (charter, state);
    let vk = h.charter.ledger_key();
    let me = h.charter.solana.unwrap();
    let (key, twin_key) = (solana_key(&me), solana_key(&twin.solana.unwrap()));
    assert_ne!(key, twin_key);
    const TO_TWIN: Digest = [8; 50];
    let deposits = [Deposit::value(1_000_000, key), Deposit { asset: COIN, ..Deposit::value(500_000, key) }];
    let rules = Rules {
        bridged: &|a| a == NATIVE || a == COIN,
        asset_of: &|_| None,
        first: 0,
        deposits: &deposits,
        empty: [0; 50],
        place: None,
        names: &|tx| Some(vec![if *tx == TO_TWIN { twin_key } else { key }]),
        handover_tx: &|_, _, _| [0; 50],
        home: &home,
    };
    let names = |a: &Asset| (*a == Asset::Spl(USDC)).then_some(COIN);
    let ring = h.ring.clone();
    let be = |proven| AuthorityBackend::new(&Nobody, &ring, &names, proven);
    let genesis = [
        Action::Register(vk),
        Action::Create { vk, floor: None, commitment: h.state.commitment(), number: 0, admission: None },
        Action::Create { vk, floor: None, commitment: h.state.commitment(), number: 1, admission: None },
        Action::Deposit,
        Action::Deposit,
    ];
    let mut ledger = Ledger::default().apply_all(&rules, &be(Proven::default()), &genesis).unwrap();
    // The transaction pays 700 out and a fee; the leg says so.
    let exec = |h: &Home, e: Envelope, tx, exits: Vec<(u64, u64)>, fee| -> Result<Exec<LedgerProof<()>>> {
        let a = h.state.admit(&h.charter, &h.ring, &e)?;
        let deltas = deltas_of(a.effects(), &names)?;
        let leg = AuthorityLeg { charter: h.charter.clone(), before: h.state.clone(), envelope: e }.leg(key, a.provisional().commitment(), deltas);
        Ok(Exec { tx, writes: vec![], evidence: None, legs: vec![leg], exits, fee })
    };
    let pay = |amount| solana(&[token_ix(12, amount, &[WALLET_USDC, USDC, SHOP, me], Some(6))], me);
    let payload = pay(700);
    let Payload::Solana(message) = &payload else { unreachable!() };
    let tx = tx_digest(message);
    let e = h.envelope(Turn::Spend { hot: true, payload: payload.clone(), quote: None }, &[2], &[]).unwrap();
    let good = exec(&h, e.clone(), tx, vec![(COIN, 700)], 5_000).unwrap();

    // The kernel says that the leg is refused, and the backend why.
    let refused = |x: &Exec<LedgerProof<()>>| {
        let be = be(Proven::default());
        assert_eq!(ledger.apply(&rules, &be, &Action::Exec(x.clone())).unwrap_err(), Refused::Leg);
        let leg = &x.legs[0];
        let LedgerProof::Authority(l) = &leg.proof else { unreachable!() };
        let account = ledger.accounts.get(&leg.key).unwrap().and_then(Account::as_vk).unwrap();
        be.claims(&vk, &account.states(x.tx, ledger.slot, leg), l).map(|claims| claims.len())
    };
    // More than the turn moves, another state after, another transaction, a turn that was not signed.
    let mut bad = good.clone();
    bad.legs[0].deltas.iter_mut().for_each(|d| d.delta *= 2);
    (bad.exits[0].1, bad.fee) = (1_400, 10_000);
    assert_eq!(refused(&bad), Err(Refusal::Leg("it moves something else than the turn does")));
    let mut bad = good.clone();
    bad.legs[0].commitment = [1; 50];
    assert_eq!(refused(&bad), Err(Refusal::Leg("the wallet's state after")));
    let bad = Exec { tx: [1; 50], ..good.clone() };
    assert_eq!(refused(&bad), Err(Refusal::Leg("another transaction than the one signed for")));
    let mut bad = good.clone();
    let LedgerProof::Authority(l) = &mut bad.legs[0].proof else { unreachable!() };
    l.envelope.approval.clear();
    assert_eq!(refused(&bad), Err(Refusal::GateClosed));
    // A freeze goes in any transaction, but not to the account's twin: not as it was signed, and not under the twin's charter.
    let freeze = h.envelope(Turn::Freeze, &[0], &[]).unwrap();
    let mut bad = exec(&h, freeze, TO_TWIN, vec![], 0).unwrap();
    bad.legs[0].key = twin_key;
    assert_eq!(refused(&bad), Err(Refusal::Leg("another account than the charter's")));
    let LedgerProof::Authority(l) = &mut bad.legs[0].proof else { unreachable!() };
    l.charter = twin;
    assert!(matches!(refused(&bad), Err(Refusal::Approval(_))));
    // Over the hot cap there is no leg to be made; and one with a stripped signature needs the batch's aggregate.
    let over = h.envelope(Turn::Spend { hot: true, payload: pay(1_001), quote: None }, &[2], &[]).unwrap();
    assert!(matches!(exec(&h, over, tx, vec![], 0), Err(Refusal::TxCap { .. })));
    let digest = h.state.signing_digest(&h.charter, &e.turn).unwrap();
    let (proof, signature) = h.devices[2].strip(&digest);
    let stripped = exec(&h, Envelope { approval: vec![(2, proof)], ..e.clone() }, tx, vec![(COIN, 700)], 5_000).unwrap();
    assert_eq!(refused(&stripped), Ok(1), "nothing but the signature left to prove");
    let claims = h.state.admit(&h.charter, &h.ring, &Envelope { approval: vec![(2, h.devices[2].strip(&digest).0)], ..e.clone() }).unwrap().claims().to_vec();
    let proven = Aggregate::prove(&h.ring, &claims, &[signature], [5; 32]).unwrap().proven(&h.ring, &claims).unwrap();
    let by_proof = ledger.apply(&rules, &be(proven), &Action::Exec(stripped)).unwrap();

    ledger = ledger.apply(&rules, &be(Proven::default()), &Action::Exec(good)).unwrap();
    assert_eq!(ledger.commitment(), by_proof.commitment(), "signed or proved, one state");
    h.give(&e).unwrap();
    let held = |l: &Ledger| match l.accounts.get(&key).unwrap() {
        Some(Account::Vk(v)) => (net(&v.port, NATIVE), net(&v.port, COIN), v.commitment),
        _ => panic!("the wallet's account"),
    };
    assert_eq!(held(&ledger), (995_000, 499_300, h.state.commitment()));

    // A freeze is a leg that moves nothing.
    let e = h.envelope(Turn::Freeze, &[0], &[]).unwrap();
    ledger = ledger.apply(&rules, &be(Proven::default()), &Action::Exec(exec(&h, e.clone(), [9; 50], vec![], 0).unwrap())).unwrap();
    h.give(&e).unwrap();
    assert_eq!(held(&ledger).2, h.state.commitment());
}

#[test]
fn only_verified_members_occupy_a_combiner_slot() {
    struct Committee;
    impl ThresholdScheme for Committee {
        type Share = u8;
        type Signature = ();
        fn members(&self) -> u8 { 255 }
        fn need(&self) -> u8 { 128 }
        fn check_share(&self, member: u8, _: &[u8], share: &u8) -> bool { member == *share }
        fn combine(&self, _: &[u8], _: &[(u8, u8)]) -> Option<()> { None }
        fn verify(&self, _: &[u8], _: &()) -> bool { false }
    }
    let payload = usdc(SHOP, 10);
    let limits = limits();
    let lock = Lock {
        wallet: [0; 50], policy: limits.digest(), effects: [0; 50], payload: payload.digest(),
        turn: 0, after: [0; 50], expires: T0 + HOUR,
    };
    let part = |member, share| PartialVoucher { member, share, lock: lock.digest() };
    let mut c = Combiner::new(&Committee, lock.clone(), payload, &limits).unwrap();
    let duplicate = Err(Refusal::Voucher("no such member, or its second share"));
    for i in [0, 63, 64, 127, 128, 191, 192, 254] {
        assert_eq!(c.add(part(i, i + 1)), Err(Refusal::Voucher("a share that does not verify")));
        c.add(part(i, i)).unwrap();
        assert_eq!(c.add(part(i, i)), duplicate);
    }
    assert_eq!(c.add(part(255, 255)), duplicate);
}

#[test]
fn a_committee_signs_one_turn_of_a_number() {
    let dir = tempfile::tempdir().unwrap();
    let h = Home::new();
    let seats: Vec<Device> = (0..4).map(|i| Device::new(0x90 + i)).collect();
    let scheme = MlDsaCommittee { keys: seats.iter().map(|d| d.pk.clone()).collect(), need: 3 };
    let path = |i: usize| dir.path().join(format!("member{i}"));
    let mut members: Vec<_> =
        (0..4).map(|i| VoucherMember::create(i as u8, h.charter.clone(), h.state.clone(), path(i), [i as u8; 32]).unwrap()).collect();
    let spend = |amount| h.envelope(Turn::Spend { hot: true, payload: usdc(SHOP, amount), quote: None }, &[2], &[]).unwrap();
    let (e, other) = (spend(10), spend(11));
    let none = Proven::default();
    let expires = T0 + HOUR;
    let lock = members[0].lock(&h.ring, &e, expires).unwrap();
    let share = |m: &mut VoucherMember, e: &Envelope, lock: &Lock| {
        let i = m.index as usize;
        m.share(&h.ring, e, &none, lock, |msg| seats[i].raw(msg, COMMITTEE_CTX))
    };
    // A lock of another turn, a turn the floor refuses, and the coordinator's word for either.
    assert!(share(&mut members[0], &other, &lock).is_err());
    assert!(matches!(members[0].lock(&h.ring, &spend(1_001), expires), Err(Refusal::TxCap { .. })));

    let mut c = Combiner::new(&scheme, lock.clone(), usdc(SHOP, 10), &h.state.limits).unwrap();
    assert!(Combiner::new(&scheme, lock.clone(), usdc(SHOP, 11), &h.state.limits).is_err());
    let first = share(&mut members[0], &e, &lock).unwrap();
    c.add(first.clone()).unwrap();
    assert!(c.add(first.clone()).is_err(), "a member twice");
    assert!(c.add(PartialVoucher { member: 1, ..first }).is_err(), "another member's share");

    // Member 0 loses its state, not its log, and is shown another turn of the same number.
    let floor = members[0].checkpoint();
    drop(members.remove(0));
    let mut back = VoucherMember::open(0, h.charter.clone(), h.state.clone(), path(0), [0; 32], floor).unwrap();
    let second = back.lock(&h.ring, &other, expires).unwrap();
    assert_eq!(second.turn, lock.turn);
    assert!(matches!(share(&mut back, &other, &second), Err(Refusal::Latch(_))));
    share(&mut back, &e, &lock).unwrap();

    c.add(share(&mut members[0], &e, &lock).unwrap()).unwrap();
    c.add(share(&mut members[2], &e, &lock).unwrap()).unwrap();
    let v = c.combine().unwrap();
    let message = v.payload.signing_bytes(&h.state.limits).unwrap();
    assert!(scheme.verify(&message, &v.signature));
    assert!(!scheme.verify(&message, &v.signature[..2].to_vec()));
    assert_eq!(v.lock, lock);

    // A lock that ran out with one share given: the others count the turn as sent, and all go on to the next together.
    let e = back_envelope(&h, back.state());
    let late = back.lock(&h.ring, &e, T0 - 1).unwrap();
    assert_eq!(share(&mut back, &e, &late).unwrap_err(), Refusal::Voucher("expired"));
    let lock2 = back.lock(&h.ring, &e, expires).unwrap();
    share(&mut back, &e, &lock2).unwrap();
    members[0].follow(&h.ring, &e, &none).unwrap();
    assert_eq!(members[0].state(), back.state());

    // Two of four need not meet two of four.
    let weak = MlDsaCommittee { need: 2, ..scheme };
    assert!(Combiner::new(&weak, lock, usdc(SHOP, 10), &h.state.limits).is_err());
}

/// The hot device's next spend after the state `s`.
fn back_envelope(h: &Home, s: &State) -> Envelope {
    let turn = Turn::Spend { hot: true, payload: usdc(SHOP, 20), quote: None };
    let digest = s.signing_digest(&h.charter, &turn).unwrap();
    Envelope { turn, approval: vec![(2, h.devices[2].sign(&digest))], witnesses: vec![] }
}

/// Who may be sure of what in a charter.
#[test]
fn a_charter_that_would_lock_or_leak_is_refused() {
    let h = Home::new();
    let bad = |f: &dyn Fn(&mut Charter)| {
        let mut c = h.charter.clone();
        f(&mut c);
        State::genesis(&c, keys(&h.devices[..3]), limits(), T0).is_err()
    };
    use panzk_zkvm::solana_squared::guarded_wallet::Formula;
    assert!(bad(&|c| c.need_witnesses = 2), "two pairs of four need not meet");
    assert!(bad(&|c| c.haven.clear()));
    assert!(bad(&|c| c.recovery.recovery = Formula::After(10)), "time alone");
    assert!(bad(&|c| c.recovery.recovery = Formula::Threshold(4, (0..4).map(Formula::Guardian).collect())), "a guardian there is not");
    assert!(bad(&|c| c.witnesses[1] = c.witnesses[0]));
    assert!(Keys::thresholds(vec![h.devices[0].authority(); 2], [1, 1, 2]).is_err(), "one device as two");
    assert!(Keys::thresholds(h.devices[..3].iter().map(Device::authority).collect(), [2, 1, 2]).is_err());
}

#[test]
fn sizes() {
    let h = Home::new();
    let signed = h.envelope(Turn::Freeze, &[0], &[]).unwrap();
    let Proof::Signature(s) = &signed.approval[0].1 else { unreachable!() };
    assert_eq!((s.len(), 48), (3_309, dsig_realcrypto::mldsa65::CTILDE_BYTES));
    // A guardian's commitment: member, chain, epoch, count, root. Its release for a lane of eight.
    let c = h.guardians[0].1.commitment();
    assert_eq!(size_of_val(&c.member) + size_of_val(&c.chain_id) + size_of_val(&c.epoch) + size_of_val(&c.count) + size_of_val(&c.root), 56);
    println!("release of a guardian: {} B; of a clock: {} B", h.guardians[0].release(0).encode().unwrap().len(), h.clocks[0].tick(T0).encode().unwrap().len());
    let turn = Turn::Spend { hot: false, payload: amm_swap(4_000, 3_980), quote: Some(quote()) };
    let e = h.envelope(turn, &[0, 1], &[]).unwrap();
    let t = Instant::now();
    (0..100).for_each(|_| drop(h.state.admit(&h.charter, &h.ring, &e).unwrap()));
    println!("a signed two-device swap is checked in {:?}", t.elapsed() / 100);
}
