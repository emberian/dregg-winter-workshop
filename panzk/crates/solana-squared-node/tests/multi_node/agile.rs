// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account whose verifier is replaced, over a proof-settled network's sockets, each move by its proof (`step::agile_book`). It begins under a chain of hashes, a stranger
//! puts a tree in its place for a reward, its holder a protocol of two rounds, and it is paid into and pays out all the while. What verifiers are not admitted, and an account
//! whose state nobody shows, are the ledger's own tests (`agile::tests`, `agile_book::tests`).

use panzk_zkvm::agile_verifier::Impl;
use panzk_zkvm::solana_squared::agile::{chain, chain_to_tree, fold, stay, steps, tree, wallet};
use panzk_zkvm::solana_squared::step::agile_book::{
    AgileHeld, AgileLeg, AgileMove, AgileTerms, OneTimeWitness, STEP_SHAPE, UPGRADE_SHAPE, ZOLEAN_SHARD_SHAPE, ZoleanShardDag, compile_agile_shard_witnesses, eval_pure_tm, step_context, step_dig,
    zolean_shard_room,
};
use panzk_zkvm::solana_squared::step::closing::{Place, descriptor};
use panzk_zkvm::solana_squared::step::contract::{Statement, With, port_salt};
use panzk_zkvm::verifier_machine::Descriptor;
use solana_squared_node::wire::{AcrossLeg, AcrossProof};

use super::*;

/// Lamports for a step fewer.
const REWARD: u64 = 1_000_000;
const NONE: Root = [0; 4];

/// The account as its users know it.
struct Known {
    shapes: [Descriptor; 2],
    certificates: Descriptor,
    terms: AgileTerms,
    vk: Root,
    key: Root,
    holder: Keys,
    /// What it is, and how many lamports its state says that it has; nothing before it has begun.
    now: Option<(AgileHeld, u64)>,
    /// The next of the holder's one-time keys.
    next: Cell<u64>,
}

impl Known {
    fn root(&self, by: &Impl, has: u64) -> Root {
        eval_pure_tm(&self.state(by, has), &by.com).unwrap()
    }

    /// The state in the order in which the verifier `by` has it.
    fn state(&self, by: &Impl, has: u64) -> Vec<Root> {
        let has = [has, 0, 0, 0];
        if *by == chain() { vec![has, NONE, self.holder.vk()] } else { vec![self.holder.vk(), has, NONE] }
    }

    /// The holder's signature of what `of` says, with a key that signs nothing else.
    fn signs(&self, of: &Root) -> OneTimeWitness {
        let nonce = self.next.replace(self.next.get() + 1);
        OneTimeWitness { nonce, sig: self.holder.sign(nonce, of).unwrap() }
    }

    /// The move to `after` with its proof, in which `other` gives or gets the lamports `gain` that the account gains or loses. `make` has the transaction, which the holder signs for.
    fn action(&self, n: &Net, after: &AgileHeld, gain: i64, other: Option<&Keys>, slot: u64, make: &dyn Fn(Root, u64) -> AgileMove) -> MempoolAction {
        let nonce = n.shown(&self.key).nonce;
        let before = self.now.as_ref().map(|b| &b.0);
        let moves = Moves { lamports: gain, asset: self.terms.asset1, amount: 0 };
        let theirs = other.map(|k| home_of(&k.vk(), None, &COMMITMENT, 0));
        let salt = port_salt(self.key, self.vk, before.map_or(NONE, |b| b.commitment().unwrap()), after.commitment().unwrap(), nonce, moves);
        let place = Place { tx: tx_of(&salt, &[], [self.key].into_iter().chain(theirs)), nonce, slot, key: self.key, inst: n.inst };
        let action = make(place.tx, nonce);
        let with = theirs.filter(|_| matches!(action, AgileMove::Improve { .. })).map(|other| With { other, first: false });
        let leg = AgileLeg { terms: &self.terms, before, action: &action, place: &place, vk: self.vk, with, zolean_desc: Some(&self.certificates) };
        let (held, gains, shown) = leg.show(&self.shapes, [nonce as u8 + 1; 32]).unwrap();
        assert_eq!((&held, gains), (after, [gain, 0]));
        let mut legs = vec![AcrossLeg {
            account: self.key, commitment: after.commitment().unwrap(), lamports: gain, asset: self.terms.asset1, amount: 0, shown: AcrossProof::Proven(hex::encode(shown.node_bytes().unwrap())),
        }];
        if let Some((k, account)) = other.zip(theirs) {
            let s = n.shown(&account);
            let d = n.leg(&place.tx, &account, &s, &k.vk(), &COMMITMENT, Moves::lamports(-gain), s.nonce, slot);
            let signed = AcrossProof::OneTime(hex::encode(k.sign(s.nonce, &d).unwrap().to_bytes()));
            legs.push(AcrossLeg { account, commitment: COMMITMENT, lamports: -gain, asset: NATIVE, amount: 0, shown: signed });
        }
        MempoolAction::AcrossInstances { salt, legs, fee: 0 }
    }

    /// The holder's step that takes in what waits and pays `out`.
    fn step(&self, n: &Net, out: u64, to: &Keys, slot: u64) -> MempoolAction {
        let (before, has) = self.now.as_ref().unwrap();
        let (swept, left) = (before.inbox, has + before.inbox[0] - out);
        let after = AgileHeld { root: self.root(&before.by, left), inbox: [0; 2], ..before.clone() };
        self.action(n, &after, -(out as i64), Some(to), slot, &|tx, nonce| {
            let ctx = step_context(n.inst, tx, self.key, nonce, slot, -(out as i64), 0, before.commitment().unwrap(), after.commitment().unwrap());
            let dig = step_dig(ctx, before.root, after.root, swept, [out, 0]);
            let (by, sig) = (self.holder.vk(), self.signs(&dig));
            let first = vec![[*has, 0, 0, 0], NONE, by, [left, 0, 0, 0], NONE, by, [sig.nonce, 0, 0, 0], NONE];
            let proof = if before.by.rounds == 2 { vec![first, vec![], vec![]] } else { vec![first] };
            AgileMove::Step { inn: swept, out: [out, 0], swept, new_root: after.root, new_steward: by, proof, vm_sigs: vec![(by, dig, sig)], steward_sig: None }
        })
    }

    /// The ledger's account is as it should be, by what a light client checks.
    #[track_caller]
    fn stands(&self, n: &Net) {
        let (held, has) = self.now.as_ref().unwrap();
        let s = n.shown(&self.key);
        let v = s.account.as_vk().unwrap();
        assert_eq!((step::narrow(&v.vk), step::narrow(&v.commitment)), (Some(self.vk), Some(held.commitment().unwrap())));
        assert_eq!(s.lamports, has + held.inbox[0] + held.bounty, "what the account says is what the ledger has");
    }
}

#[test]
fn an_account_outlives_its_verifiers() {
    // The holder's keys for the account are not those of the account that it is paid on: each signs once.
    let [holder, payer, stranger, home] = [0x61, 0x62, 0x63, 0x64].map(|n| Keys::new([n; 32]));
    let [funds, finder, paid_on] = [&payer, &stranger, &home].map(|k| home_of(&k.vk(), None, &COMMITMENT, 0));
    // On a thread of its own: whoever proves is on one core from then on, and what it starts with it.
    let certified = std::thread::spawn(move || {
        let (room, opening) = zolean_shard_room();
        [("direct", [0; 32]), ("tree", [0; 32]), ("pareto_a_b", address_of(&finder)), ("fold", [0; 32]), ("migrate_same", [0; 32])].map(|(goal, finder)| {
            timed(goal, || {
                let (env, shards) = compile_agile_shard_witnesses(&artifacts(), goal, &finder).unwrap();
                (Statement::of(&env), ZoleanShardDag::prove(&env, &shards, &room, opening, [1; 32]).unwrap())
            })
        })
    });
    let [(statement, direct), (_, to_tree), (_, same), (_, to_fold), (_, carries)] = certified.join().unwrap();
    let vdir = artifacts().join("sem_vm/verifier");
    let of = |name| descriptor(&vdir, name).unwrap();
    let (shapes, certificates) = ([of(STEP_SHAPE), of(UPGRADE_SHAPE)], of(ZOLEAN_SHARD_SHAPE));
    let terms = AgileTerms { identity: wallet(), asset1: 1, committed: false, reward: REWARD, number: 0, statement, zolean_shard_shape: certificates.digest() };
    let vk = terms.key([shapes[0].digest(), shapes[1].digest()]).unwrap().bound_vk();
    let mut c = Known { shapes, certificates, terms, vk, key: home_of(&vk, None, &NONE, 0), holder: holder.clone(), now: None, next: Cell::new(0) };

    let n = Net::with(|o| o.pool = false);
    for k in [&payer, &stranger, &home] {
        n.act(|_| MempoolAction::CreateAccount { vk: k.vk(), commitment: COMMITMENT, number: 0, signer_pubkey_hex: None });
    }
    n.deposit(&address_of(&funds), 1_000_000_000);
    n.act(|_| MempoolAction::CreateAccount { vk, commitment: NONE, number: 0, signer_pubkey_hex: None });

    // It begins under a verifier with its certificate.
    let begun = AgileHeld { by: chain(), written: chain(), root: c.root(&chain(), 0), bounty: 0, inbox: [0; 2], steward: holder.vk() };
    n.act(|slot| c.action(&n, &begun, 0, None, slot, &|_, _| AgileMove::Init { first: chain(), state: c.state(&chain(), 0), steward: holder.vk(), admits: direct.clone() }));
    c.now = Some((begun.clone(), 0));
    c.stands(&n);

    // A bounty for better verifiers, and money.
    let bounty = 10 * REWARD;
    let funded = AgileHeld { bounty, ..begun };
    n.act(|slot| c.action(&n, &funded, bounty as i64, Some(&payer), slot, &|_, _| AgileMove::Fund { bounty }));
    c.now = Some((funded.clone(), 0));
    let paid = AgileHeld { inbox: [50_000_000, 0], ..funded };
    n.act(|slot| c.action(&n, &paid, 50_000_000, Some(&payer), slot, &|_, _| AgileMove::Deposit { amounts: [50_000_000, 0] }));
    c.now = Some((paid, 0));
    c.stands(&n);
    let pays_out = |c: &mut Known, out: u64| {
        let had = n.shown(&paid_on).lamports;
        n.act(|slot| c.step(&n, out, &home, slot));
        let (held, has) = c.now.clone().unwrap();
        let left = has + held.inbox[0] - out;
        c.now = Some((AgileHeld { root: c.root(&held.by, left), inbox: [0; 2], ..held }, left));
        c.stands(&n);
        assert_eq!(n.shown(&paid_on).lamports, had + out);
    };
    pays_out(&mut c, 20_000_000);

    // A stranger puts the tree in the chain's place and has the prize for the steps that it saves.
    let (held, has) = c.now.clone().unwrap();
    let prize = (steps(&chain().code) - steps(&tree().code)) as u64 * REWARD;
    assert!(prize > 0 && prize < bounty);
    let better = AgileHeld { by: tree(), written: tree(), root: c.root(&tree(), has), bounty: bounty - prize, ..held };
    let improve = |slot| {
        c.action(&n, &better, -(prize as i64), Some(&stranger), slot, &|_, _| AgileMove::Improve {
            next: tree(), trans: chain_to_tree(), old_state: c.state(&chain(), has), new_state: c.state(&tree(), has), new_root: better.root, admits: to_tree.clone(), same: same.clone(),
        })
    };
    // Nobody else has it by the stranger's proof.
    n.refused("a prize for another than its finder", |slot| {
        let MempoolAction::AcrossInstances { salt, mut legs, fee } = improve(slot) else { unreachable!() };
        let (s, moves) = (n.shown(&funds), Moves::lamports(prize as i64));
        let d = n.leg(&tx_of(&salt, &[], [c.key, funds].into_iter()), &funds, &s, &payer.vk(), &COMMITMENT, moves, s.nonce, slot);
        (legs[1].account, legs[1].shown) = (funds, AcrossProof::OneTime(hex::encode(payer.sign(s.nonce, &d).unwrap().to_bytes())));
        MempoolAction::AcrossInstances { salt, legs, fee }
    });
    c.stands(&n);
    n.act(improve);
    c.now = Some((better, has));
    c.stands(&n);
    assert_eq!(n.shown(&finder).lamports, prize);
    pays_out(&mut c, 10_000_000);

    // The protocol of two rounds is for the holder to want.
    let (held, has) = c.now.clone().unwrap();
    let dearer = AgileHeld { by: fold(), written: fold(), ..held.clone() };
    n.act(|slot| {
        c.action(&n, &dearer, 0, None, slot, &|tx, nonce| {
            let ctx = step_context(n.inst, tx, c.key, nonce, slot, 0, 0, held.commitment().unwrap(), dearer.commitment().unwrap());
            AgileMove::Replace {
                next: fold(), mig: stay(), new_root: held.root, proof: vec![vec![]], vm_sigs: vec![], admits: to_fold.clone(), carries: carries.clone(), holder_sig: c.signs(&ctx),
            }
        })
    });
    c.now = Some((dearer, has));
    c.stands(&n);

    // Everything leaves under the third verifier, and a member that was away has the account as the others do.
    n.of.kill("committee-1").unwrap();
    n.of.start("committee-1").unwrap();
    pays_out(&mut c, has);
    assert_eq!(c.now.as_ref().unwrap().1, 0);
}
