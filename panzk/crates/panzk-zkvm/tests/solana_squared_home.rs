// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet of ML-DSA-65 devices opens its house to an agent and the agent trades out of it, in one transaction of a step ledger: the
//! wallet lets the agent in, pays lamports in, makes the capability it has of itself, derives a narrower one for the agent, and the agent
//! buys at a pool under it. A receiver has the batch's proof, the four legs' and nothing else.
#![cfg(feature = "full")]

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{digest50_framed, digest50_to_words};
use ed25519_dalek::{Signer, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::fission::{self, Ask, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::guarded_wallet::{Approval, Devices, Formula, Move, Policy, State, WalletLeg};
use panzk_zkvm::solana_squared::home::{
    self, Action, Author, CAP_DERIVE, CAP_MINT, Call, Grant, House, HouseKey, HouseLeg, Name, OWNER, Opening, Post, PostSignature, TRADE, Turn,
};
use panzk_zkvm::solana_squared::pq_wallet::WALLET_CTX;
use panzk_zkvm::solana_squared::step::claims::{ClaimBundle, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, LIMIT, Ledger, Moves, Root, StepLeg, Transaction};
use panzk_zkvm::solana_squared::{Account, Deposit, NATIVE, VkAccount, solana_key};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const WALLET: [u8; 32] = [0xa8; 32];
const HOUSE: [u8; 32] = [0xd0; 32];
const POOL: [u8; 32] = [0xb0; 32];
const USD: u64 = 7_777;
const FEE: u64 = 5_000;
const START: Pool = Pool { lamports: 40_000_000, tokens: 90_000_000, fees: 0, withheld: 0 };

fn device(n: u8) -> (ExpandedSigningKey<MlDsa65>, Vec<u8>) {
    let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
    let pk = sk.verifying_key().encode().as_slice().to_vec();
    (sk, pk)
}

fn name(n: u8) -> Name {
    digest50_to_words(&digest50_framed(b"a cell", &[&[n]]))
}

fn turn(cell: Name, tag: u64, operands: Vec<u64>) -> Call {
    Call::Turn(Turn { cell, caller: OWNER, tag, seq: 0, co: 0, operands, under: None, posted: false })
}

#[test]
fn a_wallet_lets_an_agent_trade_from_its_house_in_one_transaction() {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let inst = of.instance();
    let mut w = World::default();
    w.add_step(of);

    // The wallet: two of three devices. The agent: a key. The house: the wallet's, on whose board the agent may post. The pool.
    let devices = [1, 2, 3].map(device);
    let keys = devices.iter().map(|d| w.devices.add(&d.1).unwrap()).collect();
    let policy = Policy { guardians: vec![], posters: vec![], recovery: Formula::Threshold(1, vec![]), delay: 9 };
    let wallet = State::new(&policy, Devices { keys, need: 2, freeze: 1 });
    let agent = SigningKey::from_bytes(&[7; 32]);
    let agent_address = agent.verifying_key().to_bytes();
    let agent_key = VkDesc::Signer(agent_address);
    let house_key = HouseKey { owner: solana_key(&WALLET), authors: vec![Author::Signer(agent_address)] };
    let empty = House::new(solana_key(&WALLET));
    let pool_key = PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } }, asset: USD };

    let account = |d: &VkDesc, commitment: Root, tokens: u64| {
        let port = vec![(NATIVE, 0), (USD, tokens as i128)];
        Account::Vk(VkAccount { vk: step::wide(&vk_of(d)), floor: None, commitment: step::wide(&commitment), port, nonce: 0 })
    };
    let before = Ledger::genesis(
        vec![
            (key_of(&WALLET), account(&VkDesc::GuardedWallet(policy.clone()), step::short(&wallet.commitment()), 0)),
            (key_of(&agent_address), account(&agent_key, [1, 0, 0, 0], 0)),
            (key_of(&HOUSE), account(&VkDesc::House(house_key.clone()), step::short(&empty.commitment()), 0)),
            (key_of(&POOL), account(&VkDesc::FissionedPool(pool_key), START.commitment(), START.tokens)),
        ],
        &[],
    )
    .unwrap();
    let mut b = Batch::new(inst, &before);
    let mut deposits = Vec::new();
    for (to, n) in [(WALLET, 2_000_000), (agent_address, 50_000), (POOL, START.lamports)] {
        b.deposit(key_of(&to), n).unwrap();
        deposits.push(Deposit::value(n, solana_key(&to)));
    }

    // One transaction does all of it.
    let ask = Ask { sell: false, amount: 200_000, least: 1 };
    let grant = Grant { holder: 2, mask: TRADE, offset: 0, cap: 250_000, expiry: 50 };
    let calls = vec![
        Call::Join(solana_key(&agent_address)),
        Call::Fund { asset: NATIVE, amount: 300_000 },
        turn(name(0), CAP_MINT, home::mint(&name(0))),
        turn(name(1), CAP_DERIVE, grant.trades(&name(1), &solana_key(&POOL), NATIVE, &name(0), 0)),
        Call::Vouch { parent: name(0), child: name(1) },
        Call::Fill { cap: name(1), caller: 2, seq: 1, order: home::order(solana_key(&POOL), USD, ask, 50) },
    ];
    let (o, pool_leg) = fission::prove(&pool_key, &START, &[ask], E80, [5; 32]).unwrap();
    let paid = vec![o.paid[0]];
    assert!(paid[0] > 0);
    let ran = empty.run(0, &calls, &paid).unwrap();
    assert!(ran.refused.is_empty());

    let touched = [WALLET, agent_address, HOUSE, POOL].map(|a| key_of(&a));
    let salt = home::salt(&solana_key(&HOUSE), &calls, 1);
    let tx = step::tx_of(&salt, &[], touched.iter().copied());
    let moves = [
        Moves::lamports(-300_000 - FEE as i64),
        Moves::lamports(0),
        Moves { lamports: 100_000, asset: USD, amount: paid[0] as i64 },
        Moves { lamports: o.gained[0], asset: USD, amount: o.gained[1] },
    ];
    let commitments = [step::short(&wallet.commitment()), [1, 0, 0, 0], step::short(&ran.after.commitment()), o.after.commitment()];
    let legs: Vec<StepLeg> = (0..4).map(|i| StepLeg { key: touched[i], commitment: commitments[i], moves: moves[i], auth: Auth::Claimed }).collect();
    let digest = |b: &Batch, tx: &Root, i: usize| step::wide(&b.leg_digest(tx, &touched[i], &commitments[i], &moves[i]).unwrap());
    let by_devices = |at: &[usize]| {
        let signed = digest(&b, &tx, 0);
        let sign = |i: &usize| (*i as u8, devices[*i].0.sign_deterministic(&signed, WALLET_CTX).unwrap().encode().as_slice().to_vec());
        let approval = Approval::Signed(at.iter().map(sign).collect());
        Proof::GuardedWallet(Box::new(WalletLeg { policy: policy.clone(), before: wallet.clone(), action: Move::Spend, approval }))
    };
    let in_house = |calls: &[Call], number, paid: &[u64]| {
        let by = Opening::Salt { number, exits: vec![], touched: touched.to_vec() };
        let action = Action::Calls { calls: calls.to_vec(), paid: paid.to_vec(), by };
        Proof::House(Box::new(HouseLeg { key: house_key.clone(), before: empty.clone(), action }))
    };
    let mut proofs = vec![
        by_devices(&[0, 2]),
        Proof::Signed { desc: agent_key.clone(), signature: agent.sign(&digest(&b, &tx, 1)).to_bytes() },
        in_house(&calls, 1, &paid),
        Proof::FissionedPool(Box::new(pool_leg)),
    ];
    let one_device = by_devices(&[0]);
    b.transaction(&Transaction { salt, writes: vec![], legs, exits: vec![], fee: FEE }).unwrap();

    // And a second one a post on the board, which the agent's account pays for.
    let body = digest50_framed(b"what the agent will do", &[]);
    let signature = PostSignature::Signer(agent.sign(&Post::signed(&inst, &solana_key(&HOUSE), 0, &body)).to_bytes());
    let posts = vec![Post { author: 0, body, signature }];
    let after = ran.after.posted(&posts);
    let touched2 = [agent_address, HOUSE].map(|a| key_of(&a));
    let tx2 = step::tx_of(&[9; 4], &[], touched2.iter().copied());
    let pays = Moves::lamports(-(FEE as i64));
    let signed = step::wide(&b.leg_digest(&tx2, &touched2[0], &[1, 0, 0, 0], &pays).unwrap());
    proofs.push(Proof::Signed { desc: agent_key, signature: agent.sign(&signed).to_bytes() });
    proofs.push(Proof::House(Box::new(HouseLeg { key: house_key.clone(), before: ran.after.clone(), action: Action::Posts(posts) })));
    let legs = vec![
        StepLeg { key: touched2[0], commitment: [1, 0, 0, 0], moves: pays, auth: Auth::Claimed },
        StepLeg { key: touched2[1], commitment: step::short(&after.commitment()), moves: Moves::lamports(0), auth: Auth::Claimed },
    ];
    b.transaction(&Transaction { salt: [9; 4], writes: vec![], legs, exits: vec![], fee: FEE }).unwrap();
    let (batch, end) = b.prove(E80, [6; 32]).unwrap();

    let check = |proofs: Vec<Proof>| {
        let bundle = ClaimBundle { proofs, pq: None };
        of.verify(&w, &before.commitment(), &end.commitment(), &deposits, &[], &batch, &bundle)
    };
    check(proofs.clone()).unwrap();
    let house = end.get(&key_of(&HOUSE)).unwrap().as_vk().unwrap();
    assert_eq!((house.nonce, &house.port), (2, &vec![(NATIVE, 100_000), (USD, paid[0] as i128)]));
    assert_eq!(after.free.iter().map(|(a, n)| (*a, *n as i128)).collect::<Vec<_>>(), house.port);

    let refused = |at: usize, p: Proof, why: &str| {
        let mut l = proofs.clone();
        l[at] = p;
        let e = check(l).unwrap_err();
        assert!(e.contains(why), "{e}");
    };
    // One device is no quorum; the house was asked something else; it was paid something else.
    refused(0, one_device, "");
    refused(2, in_house(&calls, 2, &paid), "another transaction");
    refused(2, in_house(&calls[..5], 1, &[]), "another transaction");
    refused(2, in_house(&calls, 1, &[paid[0] + 1]), "the house's state after");
    // The pool's proof is of another order than the agent's.
    let other = fission::prove(&pool_key, &START, &[Ask { least: 2, ..ask }], E80, [7; 32]).unwrap().1;
    refused(3, Proof::FissionedPool(Box::new(other)), "are not the legs'");
}
