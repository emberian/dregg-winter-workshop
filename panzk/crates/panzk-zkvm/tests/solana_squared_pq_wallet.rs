// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account of SolanaSquared under a post-quantum wallet's key
//! (`panzk_zkvm::solana_squared::pq_wallet`, Lean `PanZk.Bushel.PqSmartWallet`): two of three
//! ML-DSA-65 devices sign each leg. Devices sign with the RustCrypto `ml-dsa` crate.
//!
//! The first batch carries the signatures (3,309 bytes each). The second strips them: its legs
//! carry device positions and 48-byte challenge hashes, and the batch one aggregate proof of all four
//! signatures (`dsig_realcrypto::mldsa65_dovetail`). The receiver accepts the stripped batch only with
//! an aggregate of exactly the signatures its legs claim.

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mldsa65::{SIG_BYTES, Signature};
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, Reserved};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{BatchError, BatchProof, Node, Proposer, receive};
use panzk_zkvm::solana_squared::evidence::{Address, Chain, Instruction, Proof, Verifier, VkDesc, World, home, message};
use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, Keyset, WALLET_CTX, strip};
use panzk_zkvm::solana_squared::*;

/// Where the wallet of `keyset` is, which began with the state `[1; 50]`.
fn wallet(keyset: &Keyset) -> Address {
    home(&VkDesc::PqWallet(keyset.clone()).digest(), None, &[1; 50], 0)[..32].try_into().unwrap()
}
const FEE: u64 = 5_000;

fn user(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[n; 32])
}

fn addr(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

fn lamports(delta: i64) -> Vec<Delta> {
    vec![Delta { asset: NATIVE, delta }]
}

fn transfer(src: Address, signs: bool, dst: Address, amount: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
    Instruction { program: SYSTEM, accounts: vec![(src, signs, true), (dst, false, true)], data }
}

struct Device {
    sk: ExpandedSigningKey<MlDsa65>,
    pk: Vec<u8>,
}

impl Device {
    fn new(n: u8) -> Self {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        Device { sk, pk }
    }

    fn sign(&self, digest: &Digest) -> Vec<u8> {
        self.sk.sign_deterministic(digest, WALLET_CTX).expect("the context fits").encode().as_slice().to_vec()
    }
}

struct Setup {
    world: World,
    chain: Digest,
    node: Node,
    devices: Vec<Device>,
    keyset: Keyset,
    alice: SigningKey,
    bob: SigningKey,
}

fn setup() -> Setup {
    let (alice, bob) = (user(1), user(2));
    let devices: Vec<Device> = (0..3).map(|i| Device::new(0x30 + i)).collect();
    let mut world = World::default();
    let chain = world.add(Chain {
        id: solana_key(&[0x11; 32]),
        assets: BTreeMap::new(),
        bridged: Default::default(),
        programs: Programs { deployed: Vec::new(), token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT },
        profile: BinZkProfile::Everyday80,
    });
    let keyset = Keyset { need: 2, devices: devices.iter().map(|d| world.devices.add(&d.pk).unwrap()).collect() };
    let empty = |k: Address| AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM, executable: false, data: Vec::new() };
    let node = Node::new(&world, chain, vec![empty(addr(&alice)), empty(addr(&bob))]).unwrap();
    Setup { world, chain, node, devices, keyset, alice, bob }
}

/// The devices' signatures of a leg's statement, as a wallet of `keyset` shows them.
fn signed(st: &LegStatement, keyset: &Keyset, signers: &[(u8, &Device)]) -> Proof {
    let approval = signers.iter().map(|(at, d)| (*at, d.sign(&st.digest()))).collect();
    Proof::PqSigned { desc: VkDesc::PqWallet(keyset.clone()), approval }
}

/// A leg of the wallet with the devices' signatures in it.
fn signed_leg(p: &Proposer<'_>, m: &[u8], keyset: &Keyset, signers: &[(u8, &Device)], after: Digest, deltas: Vec<Delta>) -> Leg<Proof> {
    let st = p.leg_statement(m, solana_key(&wallet(keyset)), after, deltas.clone()).unwrap();
    Leg { skip: 0, key: solana_key(&wallet(keyset)), commitment: after, deltas, proof: signed(&st, keyset, signers) }
}

/// A leg of the wallet without them, and the signatures its aggregate is proved from.
fn stripped_leg(
    p: &Proposer<'_>, m: &[u8], keyset: &Keyset, signers: &[(u8, &Device)], after: Digest, deltas: Vec<Delta>,
) -> (Leg<Proof>, Vec<Signature>) {
    let st = p.leg_statement(m, solana_key(&wallet(keyset)), after, deltas.clone()).unwrap();
    let (approval, signatures) = signers
        .iter()
        .map(|(at, d)| {
            let (c_tilde, s) = strip(&d.pk, &st.digest(), &d.sign(&st.digest())).expect("a signature of two SampleInBall blocks");
            ((*at, c_tilde), s)
        })
        .unzip();
    let proof = Proof::PqStripped { desc: VkDesc::PqWallet(keyset.clone()), approval };
    (Leg { skip: 0, key: solana_key(&wallet(keyset)), commitment: after, deltas, proof }, signatures)
}

fn pay(p: &mut Proposer<'_>, by: &SigningKey, nonce: u64, ix: Instruction, leg: impl FnOnce(&Proposer<'_>, &[u8]) -> Leg<Proof>) -> Result<(), BatchError> {
    let m = message(p.chain(), nonce, &addr(by), &[ix]);
    let leg = leg(p, &m);
    let signature = by.sign(&m).to_bytes();
    p.transaction(m, vec![signature], vec![leg], [9; 32])
}

fn balance(n: &Node, k: &Address) -> u64 {
    match n.state.accounts.get(&solana_key(k)).unwrap() {
        Some(Account::Svm { lamports, .. }) => *lamports,
        a => panic!("no Solana account: {a:?}"),
    }
}

fn port(n: &Node, k: &Address) -> i128 {
    net(&n.state.accounts.get(&solana_key(k)).unwrap().unwrap().as_vk().unwrap().port, NATIVE)
}

fn is_leg(r: Result<(), BatchError>) -> bool {
    matches!(r, Err(BatchError::Refused(_, Refused::Leg, _)))
}

fn signatures_refused(r: Result<impl Sized, BatchError>) -> bool {
    matches!(r, Err(BatchError::Signatures(_)))
}

#[test]
fn a_wallet_of_devices_signs_its_legs_or_a_batch_proves_them() {
    let Setup { world: w, chain, mut node, devices: dev, keyset, alice, bob } = setup();
    let config = &w.chains[&chain];
    let at = wallet(&keyset);
    let vk = VkDesc::PqWallet(keyset.clone()).digest();
    let genesis = node.state.commitment();

    // --- Signatures in the legs ---
    let mut p = node.propose(&w, vec![Deposit::value(1_000_000, solana_key(&addr(&alice)))]);
    p.act(Action::Deposit).unwrap();
    p.act(Action::Register(vk)).unwrap();
    p.act(Action::Create { vk, floor: None, commitment: [1; 50], number: 0, admission: None }).unwrap();
    let fund = |p: &mut Proposer<'_>, nonce: u64, signers: &[(u8, &Device)]| {
        pay(p, &alice, nonce, transfer(addr(&alice), true, at, 1_000), |p, m| signed_leg(p, m, &keyset, signers, [2; 50], lamports(1_000)))
    };
    // The kernel refuses a leg one device signs, and one that states another commitment than was signed.
    assert!(is_leg(fund(&mut p, 0, &[(0, &dev[0])])));
    assert!(is_leg(pay(&mut p, &alice, 1, transfer(addr(&alice), true, at, 1_000), |p, m| {
        let mut leg = signed_leg(p, m, &keyset, &[(0, &dev[0]), (2, &dev[2])], [2; 50], lamports(1_000));
        leg.commitment = [3; 50];
        leg
    })));
    // The quorum itself: a device twice, a place the keyset has not, a place another device signs,
    // and a quorum of another keyset.
    {
        let m = message(p.chain(), 2, &addr(&alice), &[transfer(addr(&alice), true, at, 1_000)]);
        let st = p.leg_statement(&m, solana_key(&at), [2; 50], lamports(1_000)).unwrap();
        let be = Verifier::new(&w, &w.chains[&chain]);
        let accepts = |keyset: &Keyset, signers: &[(u8, &Device)]| be.leg(&vk, &st, &signed(&st, keyset, signers));
        assert!(accepts(&keyset, &[(0, &dev[0]), (2, &dev[2])]));
        assert!(accepts(&keyset, &[(2, &dev[2]), (1, &dev[1]), (0, &dev[0])]));
        assert!(!accepts(&keyset, &[(0, &dev[0]), (0, &dev[0])]));
        assert!(!accepts(&keyset, &[(0, &dev[0]), (3, &dev[1])]));
        assert!(!accepts(&keyset, &[(0, &dev[0]), (2, &dev[1])]));
        assert!(!accepts(&Keyset { need: 1, devices: keyset.devices.clone() }, &[(0, &dev[0])]));
    }
    fund(&mut p, 5, &[(0, &dev[0]), (2, &dev[2])]).unwrap();
    let signed = p.finish();
    assert!(signed.pq.is_none());
    let got = receive(&w, config, &signed, &genesis).unwrap();
    assert_eq!(got.post.commitment(), node.state.commitment());
    assert_eq!((port(&node, &at), balance(&node, &addr(&alice))), (1_000, 1_000_000 - 1_000 - FEE));

    // --- Signatures stripped ---
    let before = node.state.commitment();
    let mut p = node.propose(&w, Vec::new());
    let mut signatures = Vec::new();
    for (nonce, amount, signers, after) in [(10, 300, [(0u8, &dev[0]), (1, &dev[1])], [4; 50]), (11, 200, [(2, &dev[2]), (1, &dev[1])], [5; 50])] {
        pay(&mut p, &alice, nonce, transfer(at, false, addr(&bob), amount), |p, m| {
            let (leg, mut s) = stripped_leg(p, m, &keyset, &signers, after, lamports(-(amount as i64)));
            signatures.append(&mut s);
            leg
        })
        .unwrap();
    }
    // One device does not make a stripped quorum either.
    assert!(is_leg(pay(&mut p, &alice, 12, transfer(at, false, addr(&bob), 1), |p, m| {
        stripped_leg(p, m, &keyset, &[(1, &dev[1])], [6; 50], lamports(-1)).0
    })));
    let mut batch = p.finish();
    assert_eq!((port(&node, &at), balance(&node, &addr(&bob))), (500, 500));

    // Without the aggregate the receiver refuses the batch.
    assert!(signatures_refused(receive(&w, config, &batch, &before)));
    let claims = batch.claims(&w, config).unwrap();
    assert_eq!(claims.len(), 4);
    let aggregate = Aggregate::prove(&w.devices, &claims, &signatures, [0x77; 32]).unwrap();
    batch.pq = Some(aggregate.clone());
    let got = receive(&w, config, &batch, &before).unwrap();
    assert_eq!(got.post.commitment(), node.state.commitment());

    let (raw, stripped) = (claims.len() * (1 + SIG_BYTES), claims.len() * 49 + aggregate.wire_len());
    // Four signatures are far below the batch size where the aggregate is the smaller: its bytes hardly
    // grow with the batch (`bench_mldsa65_dovetail --tier standard128`, the wallet's tier: 1,652 B a
    // signature at 128; 1,514 B at `Everyday80`).
    println!("4 signatures: {raw} B in signed approvals; {stripped} B stripped, {} B of them the aggregate", aggregate.wire_len());

    // --- What the aggregate binds ---
    fn stripped_of(b: &mut BatchProof, action: usize) -> &mut Vec<(u8, [u8; 48])> {
        let Action::Exec(e) = &mut b.actions[action] else { panic!("an execution") };
        let Proof::PqStripped { approval, .. } = &mut e.legs[0].proof else { panic!("a stripped leg") };
        approval
    }
    // A challenge hash of no signature.
    let mut bad = batch.clone();
    stripped_of(&mut bad, 0)[0].1[7] ^= 1;
    assert!(signatures_refused(receive(&w, config, &bad, &before)));
    // The two devices of a leg exchanged: each `c̃` under the other's key.
    let mut bad = batch.clone();
    let approval = stripped_of(&mut bad, 1);
    (approval[0].0, approval[1].0) = (approval[1].0, approval[0].0);
    assert!(signatures_refused(receive(&w, config, &bad, &before)));
    // A leg that states another commitment than the devices signed.
    let mut bad = batch.clone();
    let Action::Exec(e) = &mut bad.actions[1] else { panic!("an execution") };
    e.legs[0].commitment = [9; 50];
    assert!(signatures_refused(receive(&w, config, &bad, &before)));
    // The aggregate of other claims: the first leg's signatures given for both.
    let twice: Vec<_> = claims[..2].iter().chain(&claims[..2]).cloned().collect();
    let other: Vec<_> = signatures[..2].iter().chain(&signatures[..2]).cloned().collect();
    let mut bad = batch.clone();
    bad.pq = Some(Aggregate::prove(&w.devices, &twice, &other, [0x78; 32]).unwrap());
    assert!(signatures_refused(receive(&w, config, &bad, &before)));
    // The prover cannot make an aggregate of a claim it has no signature for.
    assert!(Aggregate::prove(&w.devices, &claims, &other, [0x79; 32]).is_err());
    // An aggregate where no leg is stripped.
    let mut bad = signed.clone();
    bad.pq = Some(aggregate.clone());
    assert!(signatures_refused(receive(&w, config, &bad, &genesis)));
    // A receiver that does not know a device's key.
    let mut stranger = World::default();
    stranger.chains = w.chains.clone();
    assert!(is_leg(receive(&stranger, config, &batch, &before).map(|_| ())));
    // A stripped leg is no proof where nobody checks an aggregate.
    let Action::Exec(e) = &batch.actions[0] else { panic!("an execution") };
    let v = node.state.accounts.get(&solana_key(&at)).unwrap().unwrap().as_vk().unwrap().clone();
    let st = LegStatement { tx: e.tx, key: e.legs[0].key, nonce: 1, slot: 0, before: [2; 50], after: [4; 50], deltas: e.legs[0].deltas.clone() };
    assert_eq!(v.vk, vk);
    assert!(Verifier::collecting(&w, config).leg(&vk, &st, &e.legs[0].proof));
    assert!(!Verifier::new(&w, config).leg(&vk, &st, &e.legs[0].proof));
    // A court that judges one step has the aggregate's claims proved first, and accepts the leg by
    // them: the step the devices signed, and no other statement.
    let proven = aggregate.proven(&w.devices, &claims).unwrap();
    assert!(aggregate.proven(&w.devices, &claims[..2]).is_err());
    let court = Verifier::proven(&w, config, proven);
    assert!(court.leg(&vk, &st, &e.legs[0].proof));
    assert!(!court.leg(&vk, &LegStatement { after: [9; 50], ..st.clone() }, &e.legs[0].proof));
    assert!(!Verifier::proven(&w, config, Default::default()).leg(&vk, &st, &e.legs[0].proof));
}
