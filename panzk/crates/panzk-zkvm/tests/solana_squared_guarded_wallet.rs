// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet of three devices and three guardians in a batch of SolanaSquared
//! (`panzk_zkvm::solana_squared::guarded_wallet`, Lean `PanZk.Bushel.GuardedWallet`): two devices are lost, one poster
//! asks for new ones while another posts a keyset of its own, and after the delay two guardians' `pqtr-sched` releases
//! replace the devices. The receiver accepts the batch from its bytes and the devices' keys alone.

use dsig_binfield::BinZkProfile;
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, Reserved};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{BatchError, Node, Proposer, receive};
use panzk_zkvm::solana_squared::evidence::{Address, Chain, Instruction, Proof, Verifier, VkDesc, World, home, message};
use panzk_zkvm::solana_squared::guarded_wallet::{Approval, Devices, Formula, Move, Policy, State, WalletLeg, event};
use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, WALLET_CTX, strip};
use panzk_zkvm::solana_squared::*;
use pqtr_sched::{Epoch, Master, Release};

use ed25519_dalek::{Signer as _, SigningKey};

const DELAY: u64 = 3;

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
        self.sk.sign_deterministic(digest, WALLET_CTX).unwrap().encode().as_slice().to_vec()
    }
}

/// A guardian's master secret and the schedule it committed for this wallet, one event a lane.
struct Guardian(Master, Epoch);

impl Guardian {
    fn new(member: u32) -> Self {
        let master = Master::from_secret([member as u8; 32].into());
        let blank = pqtr_sched::Commitment { member, chain_id: 0xA8, epoch: 1, count: 0, root: [0; 32] };
        let tags: Vec<_> = (0..12).map(|lane| event(&blank, lane)).collect();
        let epoch = master.commit(member, &tags).unwrap();
        Guardian(master, epoch)
    }

    fn release(&self, lane: u64) -> Release {
        self.0.release(&self.1, event(&self.1.commitment(), lane)).unwrap()
    }
}

struct Wallet<'a> {
    at: Address,
    policy: Policy,
    state: State,
    alice: &'a SigningKey,
    nonce: u64,
}

impl Wallet<'_> {
    /// A leg that makes `action` in the transaction `m`, moving `delta` lamports.
    fn leg(&self, p: &Proposer<'_>, m: &[u8], slot: u64, action: Move, delta: i64, signers: &[(u8, &Device)]) -> Leg<Proof> {
        let after = self.state.next(&self.policy, slot, &action).unwrap_or(self.state.clone()).commitment();
        let deltas = if delta == 0 { vec![] } else { vec![Delta { asset: NATIVE, delta }] };
        let st = p.leg_statement(m, solana_key(&self.at), after, deltas.clone()).unwrap();
        let approval = Approval::Signed(signers.iter().map(|(at, d)| (*at, d.sign(&st.digest()))).collect());
        let proof = Proof::GuardedWallet(Box::new(WalletLeg { policy: self.policy.clone(), before: self.state.clone(), action, approval }));
        Leg { skip: 0, key: solana_key(&self.at), commitment: after, deltas, proof }
    }

    /// Make a move: Alice pays the fee, and `amount` lamports from her when it is a spend into the wallet, or to her.
    fn act(&mut self, p: &mut Proposer<'_>, slot: u64, action: Move, delta: i64, signers: &[(u8, &Device)]) -> Result<(), BatchError> {
        self.nonce += 1;
        let alice = self.alice.verifying_key().to_bytes();
        // A transaction of the wallet's names it, whether it moves lamports or not.
        let (src, dst) = if delta < 0 { (self.at, alice) } else { (alice, self.at) };
        let data = [&2u32.to_le_bytes()[..], &delta.unsigned_abs().to_le_bytes()].concat();
        let ix = Instruction { program: SYSTEM, accounts: vec![(src, src == alice, true), (dst, false, true)], data };
        let m = message(p.chain(), self.nonce, &alice, &[ix]);
        let leg = self.leg(p, &m, slot, action.clone(), delta, signers);
        p.transaction(m.clone(), vec![self.alice.sign(&m).to_bytes()], vec![leg], [9; 32])?;
        self.state = self.state.next(&self.policy, slot, &action).unwrap();
        Ok(())
    }
}

fn refused(r: Result<(), BatchError>) -> bool {
    matches!(r, Err(BatchError::Refused(_, Refused::Leg, _)))
}

#[test]
fn guardians_replace_lost_devices_in_a_batch() {
    let dev: Vec<Device> = (0..8).map(|i| Device::new(0x40 + i)).collect();
    let mut w = World::default();
    let known: Vec<Digest> = dev.iter().map(|d| w.devices.add(&d.pk).unwrap()).collect();
    let alice = SigningKey::from_bytes(&[1; 32]);
    let chain = w.add(Chain {
        id: solana_key(&[0x11; 32]),
        assets: Default::default(),
        bridged: Default::default(),
        programs: Programs { deployed: Vec::new(), token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT },
        profile: BinZkProfile::Everyday80,
    });
    let guardians: Vec<Guardian> = [3, 5, 9].map(Guardian::new).into();
    let policy = Policy {
        guardians: guardians.iter().map(|g| g.1.commitment()).collect(),
        posters: known[5..8].to_vec(),
        recovery: Formula::Threshold(2, (0..3).map(Formula::Guardian).collect()),
        delay: DELAY,
    };
    let devices = |l: &[usize], need| Devices { keys: l.iter().map(|&i| known[i]).collect(), need, freeze: 1 };
    let state = State::new(&policy, devices(&[0, 1, 2], 2));
    let vk = VkDesc::GuardedWallet(policy.clone()).digest();
    let empty = AccountInfoSnapshot { pubkey: alice.verifying_key().to_bytes(), lamports: 0, owner: SYSTEM, executable: false, data: Vec::new() };
    let mut node = Node::new(&w, chain, vec![empty]).unwrap();
    let genesis = node.state.commitment();

    let mut p = node.propose(&w, vec![Deposit::value(10_000_000, solana_key(&alice.verifying_key().to_bytes()))]);
    p.act(Action::Deposit).unwrap();
    p.act(Action::Register(vk)).unwrap();
    p.act(Action::Create { vk, floor: None, commitment: state.commitment(), number: 0, admission: None }).unwrap();
    let at = home(&vk, None, &state.commitment(), 0)[..32].try_into().unwrap();
    let mut wal = Wallet { at, policy, state, alice: &alice, nonce: 0 };

    wal.act(&mut p, 0, Move::Spend, 5_000, &[(0, &dev[0]), (2, &dev[2])]).unwrap();
    assert!(refused(wal.act(&mut p, 0, Move::Spend, 10, &[(0, &dev[0])])));
    // One device freezes, and the quorum cannot spend until it says otherwise.
    wal.act(&mut p, 0, Move::Freeze, 0, &[(1, &dev[1])]).unwrap();
    assert!(refused(wal.act(&mut p, 0, Move::Spend, -10, &[(0, &dev[0]), (1, &dev[1])])));
    wal.act(&mut p, 0, Move::Unfreeze, 0, &[(0, &dev[0]), (1, &dev[1])]).unwrap();
    assert_eq!((wal.state.freeze_epoch, wal.state.frozen), (1, false));

    // Devices 1 and 2 are lost. Poster 1 asks for 0, 3 and 4; poster 0 for a key of its own.
    let wanted = devices(&[0, 3, 4], 2);
    assert!(refused(wal.act(&mut p, 0, Move::Post(1, wanted.clone()), 0, &[(0, &dev[5])])));
    wal.act(&mut p, 0, Move::Post(1, wanted.clone()), 0, &[(0, &dev[6])]).unwrap();
    wal.act(&mut p, 0, Move::Post(0, devices(&[5], 1)), 0, &[(0, &dev[5])]).unwrap();
    let lane = wal.state.slots[1].request.as_ref().unwrap().lane;
    let of = |l: &[usize], lane| Move::Finish(1, l.iter().map(|&i| (i as u32, guardians[i].release(lane))).collect());
    assert!(refused(wal.act(&mut p, 0, of(&[0, 2], lane), 0, &[])));
    (0..DELAY).for_each(|_| p.act(Action::Tick).unwrap());

    // One guardian; one twice; true releases of the other request's event; a seed of another event under this one's name.
    assert!(refused(wal.act(&mut p, DELAY, of(&[0], lane), 0, &[])));
    assert!(refused(wal.act(&mut p, DELAY, of(&[0, 0], lane), 0, &[])));
    assert!(refused(wal.act(&mut p, DELAY, of(&[0, 2], 0), 0, &[])));
    let mut relabelled = guardians[2].release(0);
    relabelled.tag = event(&guardians[2].1.commitment(), lane);
    let forged = Move::Finish(1, vec![(0, guardians[0].release(lane)), (2, relabelled)]);
    assert!(refused(wal.act(&mut p, DELAY, forged, 0, &[])));
    // The same releases move no lamports, whoever sends them. A leg that lists none of them, as every leg of a step ledger does, moves none.
    {
        let m = message(p.chain(), 99, &alice.verifying_key().to_bytes(), &[]);
        let be = Verifier::new(&w, &w.chains[&chain]);
        let accepts = |deltas: &[i64]| {
            let leg = wal.leg(&p, &m, DELAY, of(&[0, 2], lane), 0, &[]);
            let deltas = deltas.iter().map(|&delta| Delta { asset: NATIVE, delta }).collect();
            let st = p.leg_statement(&m, solana_key(&wal.at), leg.commitment, deltas).unwrap();
            be.leg(&vk, &st, &leg.proof)
        };
        assert_eq!([&[][..], &[0], &[-1], &[1]].map(accepts), [true, true, false, false]);
    }
    wal.act(&mut p, DELAY, of(&[0, 2], lane), 0, &[]).unwrap();
    assert_eq!(wal.state.devices, wanted);

    // The lost devices sign nothing any more, the new ones do, and the requests are gone.
    assert!(refused(wal.act(&mut p, DELAY, Move::Spend, -10, &[(1, &dev[1]), (2, &dev[2])])));
    assert!(refused(wal.act(&mut p, DELAY, of(&[0, 2], lane), 0, &[])));
    wal.act(&mut p, DELAY, Move::Spend, -2_000, &[(0, &dev[0]), (1, &dev[3])]).unwrap();
    let batch = p.finish();
    let got = receive(&w, &w.chains[&chain], &batch, &genesis).unwrap();
    assert_eq!(got.post.commitment(), node.state.commitment());
    let a = node.state.accounts.get(&solana_key(&wal.at)).unwrap().unwrap().as_vk().unwrap().clone();
    assert_eq!((net(&a.port, NATIVE), a.commitment, a.vk), (3_000, wal.state.commitment(), vk));

    // --- A stripped leg: the signatures left to the batch's aggregate ---
    let before = node.state.commitment();
    let mut p = node.propose(&w, Vec::new());
    let alice_at = alice.verifying_key().to_bytes();
    let data = [&2u32.to_le_bytes()[..], &500u64.to_le_bytes()].concat();
    let m = message(p.chain(), 200, &alice_at, &[Instruction { program: SYSTEM, accounts: vec![(wal.at, false, true), (alice_at, false, true)], data }]);
    let mut leg = wal.leg(&p, &m, DELAY, Move::Spend, -500, &[]);
    let st = p.leg_statement(&m, solana_key(&wal.at), leg.commitment, leg.deltas.clone()).unwrap();
    let (approval, signatures): (Vec<_>, Vec<_>) = [(0u8, &dev[0]), (2, &dev[4])]
        .map(|(at, d)| strip(&d.pk, &st.digest(), &d.sign(&st.digest())).map(|(c, s)| ((at, c), s)).unwrap())
        .into_iter()
        .unzip();
    let Proof::GuardedWallet(proof) = &mut leg.proof else { unreachable!() };
    proof.approval = Approval::Stripped(approval);
    p.transaction(m.clone(), vec![alice.sign(&m).to_bytes()], vec![leg], [9; 32]).unwrap();
    let mut batch = p.finish();
    assert!(matches!(receive(&w, &w.chains[&chain], &batch, &before), Err(BatchError::Signatures(_))));
    let claims = batch.claims(&w, &w.chains[&chain]).unwrap();
    assert_eq!(claims.len(), 2);
    batch.pq = Some(Aggregate::prove(&w.devices, &claims, &signatures, [0x77; 32]).unwrap());
    receive(&w, &w.chains[&chain], &batch, &before).unwrap();
}

/// Lean checks the same strings (`GuardedWallet.lean`, "The bytes of Rust").
#[test]
fn bytes_are_leans() {
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let guardian = Guardian::new(3);
    let c = guardian.1.commitment();
    let policy = Policy {
        guardians: vec![c],
        posters: vec![[7; 50], [8; 50]],
        recovery: Formula::Threshold(1, vec![Formula::Guardian(0), Formula::After(9)]),
        delay: 4,
    };
    let state = State::new(&policy, Devices { keys: vec![[1; 50], [2; 50]], need: 2, freeze: 1 });
    let asked = state.next(&policy, 5, &Move::Post(1, Devices { keys: vec![[4; 50]], need: 1, freeze: 1 })).unwrap();
    let r = guardian.release(1);
    let path: Vec<String> = r.path.siblings.iter().map(|s| hex(s)).collect();
    assert_eq!(hex(&c.root), "6067bf2780ca982eb62812242196f49273bd2ad872a03ef4619d591d1d6b4306");
    assert_eq!(hex(&r.seed), "e254db4b3e0487006b7a584408bb46ecdcd5a1a0a8c9469ca2f445d922aecf96070f440d2b4759c71eb714240eca424d0411dbe2d5f6bc709ce7a7a4cc2e4e47");
    assert_eq!(hex(&r.key_hash), "a51b17571fba19a4691e2c2f2ed704cb6fb03d3fdc177b84f8585400b48ef7b0");
    assert_eq!(path, [
        "1135d020de23e9720ec86feb875eca19e02e96df036a855fa42d569eae70d497",
        "aa2d39ecfa0563e0ba9f1c490afd3a0262f0b7ffd308f8972142af140a38a0fc",
        "b51e3113c990e5b181f4ef87b0e55347af086b343e463cb6a2dede063074e63c",
        "0a545ab1529ece845b516e7e8c731d35f619001375e9945171ea9eb983692eef",
    ]);
    assert_eq!(hex(&policy.digest()), "04e67f8eed4c56b8e9bea72a1a117dd70094ea45c8e89a52b006f9ca8ef027f10fe3f01aa8083fd3b56027aed334ac8a3e3e");
    assert_eq!(hex(&state.commitment()), "18d4bfba2f82e776638f89366b4d8add036ec1aade76b5acff59cdb7761420f1b7d294416b54d9bf9db9d1b7936d37c67166");
    assert_eq!(hex(&asked.commitment()), "65f45141f7845df6c0678d1f293182a96a03b40cab43047a217ff8bc35d45aa19bfbb6f2e81a661056f18291fc88401bbe25");
    asked.next(&policy, 9, &Move::Finish(1, vec![(0, r)])).unwrap();
}
