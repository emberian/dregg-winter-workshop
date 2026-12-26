// SPDX-License-Identifier: AGPL-3.0-or-later
//! Wallets of ML-DSA-65 devices under a book's key (`panzk_zkvm::solana_squared::wallet_book`, Lean `PanZk.Bushel.PqQuorumWallet`): the wallets of today go there while the ledger lives, one where it is and one
//! by a leg to a new account; a wallet that lost its devices gets others from its guardians and pays; and out of a frozen vault each leg is the statement that L1 compares a finished check with.

use dsig_solana_wire::claim_run::book_vk;
use dsig_solana_wire::wind_out::exit_leg;
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::guarded_wallet::{Approval, Devices, Formula, Move, Policy, State, WalletLeg, event};
use panzk_zkvm::solana_squared::pq_wallet::{Keyset, WALLET_CTX, device_digest};
use panzk_zkvm::solana_squared::step::claims::{self, ClaimBundle};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Ledger, Moves, Root, StepLeg, Transaction, tx_of};
use panzk_zkvm::solana_squared::wallet_book::{Exit, InPlace, MoveOver, Shown, address, alone, commitment, device_name};
use panzk_zkvm::solana_squared::{Digest, NATIVE, VkAccount, solana_key};
use pqtr_sched::{Epoch, Master, Release};

/// The digest of the book's sealed key. What is said here is said of any.
const BOOK: [u8; 32] = [0xb0; 32];
const DELAY: u64 = 3;

struct Device(ExpandedSigningKey<MlDsa65>, Vec<u8>);

impl Device {
    fn new(n: u8) -> Self {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        Device(sk, pk)
    }

    fn sign(&self, d: &Digest) -> Vec<u8> {
        self.0.sign_deterministic(d, WALLET_CTX).unwrap().encode().as_slice().to_vec()
    }
}

struct Guardian(Master, Epoch);

impl Guardian {
    fn new(member: u32) -> Self {
        let master = Master::from_secret([member as u8; 32].into());
        let blank = pqtr_sched::Commitment { member, chain_id: 0xa8, epoch: 1, count: 0, root: [0; 32] };
        let tags: Vec<_> = (0..12).map(|lane| event(&blank, lane)).collect();
        let epoch = master.commit(member, &tags).unwrap();
        Guardian(master, epoch)
    }

    fn release(&self, lane: u64) -> Release {
        self.0.release(&self.1, event(&self.1.commitment(), lane)).unwrap()
    }
}

/// Signatures of `d` by the devices at these places of the wallet.
fn by(l: &[(u8, &Device)], d: &Digest) -> Approval {
    Approval::Signed(l.iter().map(|(at, dev)| (*at, dev.sign(d))).collect())
}

struct Book<'a> {
    w: World,
    of: StepChain,
    b: Batch,
    proofs: Vec<Proof>,
    holder: &'a SigningKey,
    holder_at: Root,
    salt: u64,
}

impl Book<'_> {
    fn account(&self, k: &Root) -> VkAccount {
        self.b.ledger().get(k).unwrap().as_vk().unwrap().clone()
    }

    /// A transaction in which the account at `key` has a leg to `after`, and `lamports` go from the holder to it, or to the holder. `show` makes what shows the leg, of its digest and slot.
    fn send(&mut self, key: Root, after: Root, lamports: i64, show: impl FnOnce(&Digest) -> Proof) -> Result<(), String> {
        self.salt += 1;
        let accounts = [key, self.holder_at];
        let tx = tx_of(&[self.salt; 4], &[], accounts.iter().copied());
        let (com, moves) = ([after, [7; 4]], [lamports, -lamports].map(Moves::lamports));
        let digest = |i: usize| step::wide(&self.b.leg_digest(&tx, &accounts[i], &com[i], &moves[i]).unwrap());
        let shown = vec![show(&digest(0)), Proof::Signed { desc: VkDesc::Signer(self.holder.verifying_key().to_bytes()), signature: self.holder.sign(&digest(1)).to_bytes() }];
        let legs = (0..2).map(|i| StepLeg { key: accounts[i], commitment: com[i], moves: moves[i], auth: Auth::Claimed }).collect();
        self.perform(&Transaction { salt: [self.salt; 4], legs, ..Transaction::default() }, shown)
    }

    /// Whether whoever receives the batch takes the transaction's claims; it goes on only then.
    fn perform(&mut self, t: &Transaction, shown: Vec<Proof>) -> Result<(), String> {
        let (kept, had) = (self.b.clone(), self.b.claims().len());
        self.b.transaction(t).map_err(|e| format!("{e:?}"))?;
        let bundle = ClaimBundle { proofs: shown, pq: None };
        let r = claims::discharge(&self.w, &self.of, &self.b.claims()[had..], &bundle);
        match &r {
            Ok(()) => self.proofs.extend(bundle.proofs),
            Err(_) => self.b = kept,
        }
        r
    }

    /// A step of a wallet under the book's key.
    fn step(&mut self, key: Root, policy: &Policy, state: &mut State, action: Move, lamports: i64, signers: &[(u8, &Device)]) -> Result<(), String> {
        let after = state.next(policy, self.b.ledger().slot, &action).unwrap_or(state.clone());
        let leg = |d: &Digest| WalletLeg { policy: policy.clone(), before: state.clone(), action: action.clone(), approval: by(signers, d) };
        self.send(key, commitment(policy, &after)?, lamports, |d| Proof::WalletBook(Box::new(leg(d))))?;
        *state = after;
        Ok(())
    }
}

fn setup<'a>(holder: &'a SigningKey, devices: &[Device], vks: &[Digest]) -> Book<'a> {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: dsig_binfield::BinZkProfile::Everyday80, solana: None, floors: None };
    let mut w = World { wallet_book: Some(BOOK), ..World::default() };
    devices.iter().for_each(|d| drop(w.devices.add(&d.1).unwrap()));
    let mut b = Batch::new(of.instance(), &Ledger::genesis(vec![], &[]).unwrap());
    let signer = step::short(&VkDesc::Signer(holder.verifying_key().to_bytes()).digest());
    for vk in vks.iter().map(step::short).chain([signer, book_vk(&BOOK)]) {
        b.register(vk).unwrap();
    }
    let holder_at = b.create(signer, None, [7; 4], 0).unwrap();
    b.deposit(holder_at, 1_000_000).unwrap();
    Book { w, of, b, proofs: vec![], holder, holder_at, salt: 0 }
}

fn wide_name(d: &Device) -> Digest {
    device_name(&d.1)
}

#[test]
fn a_keysets_wallet_goes_under_the_book_where_it_is() {
    let dev: Vec<Device> = (0..3).map(|i| Device::new(0x40 + i)).collect();
    let holder = SigningKey::from_bytes(&[1; 32]);
    let keyset = Keyset { need: 2, devices: dev.iter().map(|d| device_digest(&d.1)).collect() };
    let old = VkDesc::PqWallet(keyset.clone());
    let mut l = setup(&holder, &dev, &[old.digest()]);
    let key = l.b.create(step::short(&old.digest()), None, [3; 4], 0).unwrap();
    l.b.deposit(key, 50_000).unwrap();

    let pks: Vec<_> = dev.iter().map(|d| d.1.clone()).collect();
    assert!(InPlace::of(key, BOOK, &keyset, &pks[..2], 1, alone()).is_err());
    let go = InPlace::of(key, BOOK, &keyset, &pks, 1, alone()).unwrap();
    let after = go.leg().unwrap().commitment;
    let signed = |l: &[usize], d: &Digest| Proof::PqSigned { desc: old.clone(), approval: l.iter().map(|&i| (i as u8, dev[i].sign(d))).collect() };
    l.send(key, after, 0, |d| signed(&[2], d)).unwrap_err();
    l.send(key, after, 0, |d| signed(&[2, 0], d)).unwrap();

    // The change of key, which one device does not make.
    let nonce = l.account(&key).nonce;
    let (consent, had) = (go.consent(&l.of.instance(), nonce), l.b.claims().len());
    l.b.upgrade(key, go.next(), Auth::Claimed).unwrap();
    let agreed = |p: Proof| claims::discharge(&l.w, &l.of, &l.b.claims()[had..], &ClaimBundle { proofs: vec![p], pq: None });
    agreed(signed(&[1], &consent)).unwrap_err();
    agreed(signed(&[1, 2], &consent)).unwrap();
    let v = l.account(&key);
    assert_eq!((v.vk, v.port, v.commitment), (VkDesc::WalletBook(BOOK).digest(), vec![(NATIVE, 50_000)], step::wide(&commitment(&go.policy, &go.state).unwrap())));

    // It is the same wallet at the same address, and the old key shows nothing of it.
    let mut s = go.state.clone();
    l.step(key, &go.policy, &mut s, Move::Spend, -20_000, &[(0, &dev[0])]).unwrap_err();
    l.send(key, after, -20_000, |d| signed(&[0, 1], d)).unwrap_err();
    l.step(key, &go.policy, &mut s, Move::Spend, -20_000, &[(0, &dev[0]), (2, &dev[2])]).unwrap();
    assert_eq!(l.account(&key).port, vec![(NATIVE, 30_000)]);
    // A receiver that knows no wallets' book takes none of this.
    l.w.wallet_book = None;
    l.step(key, &go.policy, &mut s, Move::Spend, -1, &[(0, &dev[0]), (2, &dev[2])]).unwrap_err();
}

#[test]
fn a_guarded_wallet_goes_over_loses_its_devices_and_pays() {
    let dev: Vec<Device> = (0..6).map(|i| Device::new(0x50 + i)).collect();
    let holder = SigningKey::from_bytes(&[2; 32]);
    let guardians: Vec<Guardian> = [3, 5, 9].map(Guardian::new).into();
    let old = Policy {
        guardians: guardians.iter().map(|g| g.1.commitment()).collect(),
        posters: vec![device_digest(&dev[5].1)],
        recovery: Formula::Threshold(2, (0..3).map(Formula::Guardian).collect()),
        delay: DELAY,
    };
    let was = State::new(&old, Devices { keys: dev[..3].iter().map(|d| device_digest(&d.1)).collect(), need: 2, freeze: 1 });
    let vk = VkDesc::GuardedWallet(old.clone());
    let mut l = setup(&holder, &dev, &[vk.digest()]);
    let from = l.b.create(step::short(&vk.digest()), None, step::short(&was.commitment()), 0).unwrap();
    l.b.deposit(from, 90_000).unwrap();

    // Over: one transaction empties the old account into the new one.
    let name = |d: &Digest| dev.iter().find(|x| device_digest(&x.1) == *d).map(wide_name);
    assert!(MoveOver::of(from, BOOK, &old, &State { frozen: true, ..was.clone() }, &name, 0).is_err());
    let go = MoveOver::of(from, BOOK, &old, &was, &name, 0).unwrap();
    assert_eq!(go.to, address(&BOOK, &go.policy, &go.state, 0).unwrap());
    let mut s = go.state.clone();
    assert_eq!(l.b.create(book_vk(&BOOK), None, commitment(&go.policy, &s).unwrap(), 0).unwrap(), go.to);
    let mut over = |held: i64, signers: [&[(u8, &Device)]; 2]| {
        let legs = go.legs(Moves::lamports(held), step::short(&was.commitment())).unwrap();
        let tx = tx_of(&[90; 4], &[], [from, go.to].into_iter());
        let digest = |i: usize| step::wide(&l.b.leg_digest(&tx, &legs[i].key, &legs[i].commitment, &legs[i].moves).unwrap());
        let spend = |p: &Policy, s: &State, i: usize| Box::new(WalletLeg { policy: p.clone(), before: s.clone(), action: Move::Spend, approval: by(signers[i], &digest(i)) });
        let shown = vec![Proof::GuardedWallet(spend(&old, &was, 0)), Proof::WalletBook(spend(&go.policy, &go.state, 1))];
        l.perform(&Transaction { salt: [90; 4], legs: legs.to_vec(), ..Transaction::default() }, shown)
    };
    let two: &[(u8, &Device)] = &[(0, &dev[0]), (1, &dev[1])];
    over(90_000, [two, &two[..1]]).unwrap_err();
    over(90_000, [&two[..1], two]).unwrap_err();
    over(90_001, [two, two]).unwrap_err();
    over(90_000, [two, two]).unwrap();
    over(90_000, [two, two]).unwrap_err();
    assert_eq!((l.account(&from).port, l.account(&go.to).port), (vec![(NATIVE, 0)], vec![(NATIVE, 90_000)]));

    // Devices 0 and 1 are lost. Every leg here lists its lamports, none of them for a request and for its end.
    let wanted = Devices { keys: vec![wide_name(&dev[3]), wide_name(&dev[4])], need: 2, freeze: 1 };
    let (p, to) = (go.policy.clone(), go.to);
    l.step(to, &p, &mut s, Move::Post(0, wanted.clone()), 0, &[(0, &dev[2])]).unwrap_err();
    l.step(to, &p, &mut s, Move::Post(0, wanted.clone()), 0, &[(0, &dev[5])]).unwrap();
    let lane = s.slots[0].request.as_ref().unwrap().lane;
    let of = |g: &[usize]| Move::Finish(0, g.iter().map(|&i| (i as u32, guardians[i].release(lane))).collect());
    l.step(to, &p, &mut s, of(&[0, 2]), 0, &[]).unwrap_err();
    (0..DELAY).for_each(|_| l.b.tick());
    l.step(to, &p, &mut s, of(&[0]), 0, &[]).unwrap_err();
    l.step(to, &p, &mut s, of(&[0, 2]), -1, &[]).unwrap_err();
    let lost = s.clone();
    l.step(to, &p, &mut s, of(&[0, 2]), 0, &[]).unwrap();
    assert_eq!(s.devices, wanted);
    l.step(to, &p, &mut s, Move::Spend, -10, two).unwrap_err();
    l.step(to, &p, &mut s, Move::Spend, -10, &[(0, &dev[3]), (1, &dev[4])]).unwrap();
    assert_eq!(l.account(&to).port, vec![(NATIVE, 89_990)]);

    // The same out of a frozen vault: a leg that ends the recovery, and one that pays. Each statement is what the vault's program makes of the call's data.
    let (vault, thief) = ([0xee; 32], [0xdd; 32]);
    let exit = Exit { vault, book: BOOK, key: to, to: [0xaa; 32], lamports: 0, nonce: 9, slot: l.b.ledger().slot + 40 };
    let leg = |before: &State, action: Move, approval| WalletLeg { policy: p.clone(), before: before.clone(), action, approval };
    let none = || Approval::Signed(vec![]);
    let ends = exit.shown(leg(&lost, of(&[1, 2]), none())).unwrap();
    assert!(ends.check(&l.w.devices).unwrap().is_empty());
    let at = |s: &State| commitment(&p, s).unwrap();
    assert_eq!(ends.digest(), exit_leg(&vault, &to, &book_vk(&BOOK), &exit.to, &at(&lost), &at(&s), 0, 9, exit.slot));
    let pays = Exit { lamports: 89_990, nonce: 10, ..exit };
    let signed = step::wide(&pays.digest(&at(&s), &at(&s)));
    let shown = |e: &Exit, l: &[(u8, &Device)]| e.shown(leg(&s, Move::Spend, by(l, &signed))).unwrap();
    let both: &[(u8, &Device)] = &[(0, &dev[3]), (1, &dev[4])];
    shown(&pays, both).check(&l.w.devices).unwrap();
    // Fewer devices, one twice, the lost ones, another recipient, more lamports, another vault, a later leg.
    for few in [&both[..1], &[both[0], both[0]], two] {
        shown(&pays, few).check(&l.w.devices).unwrap_err();
    }
    for e in [Exit { to: thief, ..pays }, Exit { lamports: 89_991, ..pays }, Exit { vault: thief, ..pays }, Exit { nonce: 11, ..pays }] {
        shown(&e, both).check(&l.w.devices).unwrap_err();
    }
    // The releases pay nobody, and a word of the statement changed is another statement.
    Exit { lamports: 1, ..exit }.shown(leg(&lost, of(&[1, 2]), none())).unwrap().check(&l.w.devices).unwrap_err();
    for i in 0..8 {
        for j in 0..4 {
            let mut x: Shown = shown(&pays, both);
            x.leg[i][j] ^= 1;
            assert!(x.check(&l.w.devices).is_err(), "block {i}, word {j}");
        }
    }
}

/// Lean has the same four words (`PqQuorumWalletBook.lean`, "The words of Rust").
#[test]
fn commitments_are_leans() {
    let g = pqtr_sched::Commitment { member: 3, chain_id: 0xa8, epoch: 1, count: 12, root: std::array::from_fn(|i| i as u8) };
    let narrow = |n: u8| solana_key(&[n; 32]);
    let policy = Policy { guardians: vec![g], posters: vec![narrow(7), narrow(8)], recovery: Formula::Threshold(1, vec![Formula::Guardian(0), Formula::After(9)]), delay: 4 };
    let state = State::new(&policy, Devices { keys: vec![narrow(1), narrow(2)], need: 2, freeze: 1 });
    let asked = state.next(&policy, 5, &Move::Post(1, Devices { keys: vec![narrow(4)], need: 1, freeze: 1 })).unwrap();
    assert_eq!(commitment(&policy, &state).unwrap(), [0xcfbc624a3e6f5049, 0xfd44a9fd2a08aa77, 0x46838d5c1293a409, 0xc8fc3dd02dba4266]);
    assert_eq!(commitment(&policy, &asked).unwrap(), [0x06a98c88f39da69b, 0x0eaf2e4d757cb28e, 0x7bf94f848d70a272, 0xcba1d3583aa8d4ca]);
    assert_eq!(step::short(&device_name(&[5; 1952])), [0x93e8ae02f02c4c2c, 0x367a3661e68c1348, 0xcfc67f6a52d332b6, 0x886f220164f438c7]);
}
