// SPDX-License-Identifier: AGPL-3.0-or-later
//! Many owners' signed orders settle against one pool in one transaction of a step ledger, whose tree is opened at the pool once.
#![cfg(feature = "full")]

use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::fission::{self, Ask, Filled, Order, Pool, PoolKey, PoolLeg, Rate, Terms};
use panzk_zkvm::solana_squared::step::claims::{self, ClaimBundle, key_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, BatchZk, LIMIT, Ledger, Moves, Root, StepLeg, Transaction};
use panzk_zkvm::solana_squared::{Account, Deposit, NATIVE, VkAccount, solana_key};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const POOL: [u8; 32] = [0xb0; 32];
const USD: u64 = 7_777;
const K: u64 = 16;
const FEE: u64 = 5_000;
const START: Pool = Pool { lamports: 40_000_000, tokens: 90_000_000, fees: 0, withheld: 0 };

fn key() -> PoolKey {
    PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }, asset: USD }
}

fn owner(i: u64) -> SigningKey {
    SigningKey::from_bytes(&[i as u8 + 1; 32])
}

fn address(i: u64) -> [u8; 32] {
    owner(i).verifying_key().to_bytes()
}

struct World1 {
    w: World,
    of: StepChain,
    before: Ledger,
    batch: BatchZk,
    after: Ledger,
    bundle: ClaimBundle,
    deposits: Vec<Deposit>,
}

/// `K` owners and a pool; every third order asks more than the pool pays. The proofs of the claims are the legs' in order, the
/// pool's last.
fn world() -> World1 {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let mut w = World::default();
    w.add_step(of);
    let inst = of.instance();
    let account = |vk: Root, commitment: Root, tokens: u64| {
        let port = vec![(NATIVE, 0), (USD, tokens as i128)];
        Account::Vk(VkAccount { vk: step::wide(&vk), floor: None, commitment: step::wide(&commitment), port, nonce: 0 })
    };
    let mut accounts: Vec<_> =
        (0..K).map(|i| (key_of(&address(i)), account(claims::vk_of(&VkDesc::Signer(address(i))), [i, 1, 0, 0], 500_000))).collect();
    accounts.push((key_of(&POOL), account(claims::vk_of(&VkDesc::FissionedPool(key())), START.commitment(), START.tokens)));
    let before = Ledger::genesis(accounts, &[]).unwrap();
    let mut b = Batch::new(inst, &before);
    let mut deposits = Vec::new();
    for (to, n) in (0..K).map(|i| (address(i), 1_000_000)).chain([(POOL, START.lamports)]) {
        b.deposit(key_of(&to), n).unwrap();
        deposits.push(Deposit { asset: NATIVE, amount: n, to: solana_key(&to) });
    }

    let orders: Vec<Order> = (0..K)
        .map(|i| {
            let ask = Ask { sell: i % 2 == 1, amount: 10_000 + 1_000 * i, least: if i % 3 == 0 { LIMIT } else { 1 } };
            Order { pool: solana_key(&POOL), asset: USD, ask, fee: FEE, until: 10 }
        })
        .collect();
    let (o, leg) = fission::prove(&key(), &START, &orders.iter().map(|o| o.ask).collect::<Vec<_>>(), E80, [5; 32]).unwrap();
    let claimed = |key: Root, commitment: Root, [lamports, amount]: [i64; 2]| StepLeg {
        key,
        commitment,
        moves: Moves { lamports, asset: USD, amount },
        auth: Auth::Claimed,
    };
    let mut legs = Vec::new();
    let mut proofs = Vec::new();
    for (i, (order, &paid)) in (0..K).zip(orders.iter().zip(&o.paid)) {
        legs.push(claimed(key_of(&address(i)), [i, 1, 0, 0], order.moves(paid).unwrap()));
        let signature = owner(i).sign(&order.signed_digest(&inst, &key_of(&address(i)), 0)).to_bytes();
        proofs.push(Proof::Filled(Box::new(Filled { signer: address(i), order: *order, signature, paid })));
    }
    legs.push(claimed(key_of(&POOL), o.after.commitment(), o.gained));
    proofs.push(Proof::FissionedPool(Box::new(leg)));
    b.transaction(&Transaction { salt: [1; 4], writes: Vec::new(), legs, exits: Vec::new(), fee: K * FEE }).unwrap();
    let (batch, after) = b.prove(E80, [6; 32]).unwrap();

    // The pool's account moved once, and has what its commitment says.
    let v = after.get(&key_of(&POOL)).unwrap().as_vk().unwrap().clone();
    let [lamports, tokens] = o.after.holds().map(i128::from);
    assert_eq!((v.nonce, v.port), (1, vec![(NATIVE, lamports), (USD, tokens)]));
    assert_eq!(o.paid.iter().filter(|p| **p == 0).count(), 6);
    World1 { w, of, before, batch, after, bundle: ClaimBundle { proofs, pq: None }, deposits }
}

impl World1 {
    fn check(&self, bundle: &ClaimBundle) -> Result<(), String> {
        self.of.verify(&self.w, &self.before.commitment(), &self.after.commitment(), &self.deposits, &[], &self.batch, bundle)
    }

    #[track_caller]
    fn refused(&self, why: &str, f: impl FnOnce(&mut Vec<Proof>)) {
        let mut b = self.bundle.clone();
        f(&mut b.proofs);
        let e = self.check(&b).unwrap_err();
        assert!(e.contains(why), "{e}");
    }
}

fn filled(p: &mut Proof) -> &mut Filled {
    let Proof::Filled(f) = p else { panic!("an owner's leg") };
    f
}

fn pool_leg(p: &mut Proof) -> &mut PoolLeg {
    let Proof::FissionedPool(p) = p else { panic!("the pool's leg") };
    p
}

#[test]
fn orders_of_many_owners_settle_in_one_leg_of_the_pool() {
    let s = world();
    assert_eq!((s.batch.claims.len() as u64, s.batch.acts), (K + 1, K + 2));
    s.check(&s.bundle).unwrap();

    // An order nobody signed: another limit, amount, fee, or a signature for another account.
    s.refused("the owner's signature", |p| filled(&mut p[0]).order.ask.least = 1);
    s.refused("the owner's signature", |p| filled(&mut p[1]).order.fee += 1);
    s.refused("the owner's signature", |p| filled(&mut p[1]).signature = owner(2).sign(b"another").to_bytes());
    // An order that is said to have been paid something else than the leg moves.
    s.refused("does not move what the order was paid", |p| filled(&mut p[1]).paid += 1);
    s.refused("does not move what the order was paid", |p| filled(&mut p[0]).paid = 1);
    // The pool's proof with another count or digest of orders, or of other terms.
    s.refused("a pool's orders", |p| pool_leg(&mut p[K as usize]).orders -= 1);
    s.refused("a pool's orders", |p| pool_leg(&mut p[K as usize]).fills[0] ^= 1);
    s.refused("not a proof under the account's key", |p| pool_leg(&mut p[K as usize]).key.terms.fee.parts = 0);
    // A proof for an owner's leg that is not its order.
    s.refused("", |p| p.swap(0, 1));
}

/// Orders the owners signed, against a pool that took others: each leg is good by itself, and together they are refused.
#[test]
fn a_pools_orders_are_the_ones_its_owners_signed() {
    let s = world();
    // The pool's proof of the same orders where the first asks for less, and is still not filled, says all the same but for its digest.
    let asks: Vec<Ask> = s.bundle.proofs[..K as usize].iter().map(|p| if let Proof::Filled(f) = p { f.order.ask } else { panic!() }).collect();
    let mut others = asks.clone();
    others[0].least -= 1;
    let (o, leg) = fission::prove(&key(), &START, &others, E80, [7; 32]).unwrap();
    let v = s.after.get(&key_of(&POOL)).unwrap().as_vk().unwrap().commitment;
    assert_eq!(step::wide(&o.after.commitment()), v);
    s.refused("are not the legs'", |p| p[K as usize] = Proof::FissionedPool(Box::new(leg)));
}
