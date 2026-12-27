// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bound payment, from an empty ledger to a closing with no remaining
//! claims. Synthetic keys for this example only. Generate the descriptor
//! with scripts/emit-all panzk/verifier-wallet-authority.
//! Pass --root to prove the closing and the L1 root as well. This needs
//! the fold descriptors and root emitted for the same closing book.
use panzk_zkvm::solana_squared::step::{Batch, Keys, Ledger, closing, fold, home_of};
use panzk_zkvm::solana_squared::wallet_authority_account::{Action, Policy, SHAPE, State, Turn};
use std::path::Path;

fn main() {
    run(std::env::args().any(|s| s == "--root"));
}

fn run(with_root: bool) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier");
    let shape = closing::descriptor(&dir, SHAPE).unwrap();
    let tree = fold::Keys::read(&dir).unwrap();
    let devices = [51, 52, 53].map(|b| Keys::new([b; 32]));
    let policy = Policy {
        charter: [18; 4], devices: devices.each_ref().map(Keys::vk), payee: [72; 4],
        window: 100, per_tx: 100, hot: 150, standard: 200, freeze_for: 25, drawdown: 500,
    };
    let vk = policy.key(&shape).bound_vk();
    let before = State { wallet: [64; 4], ..State::default() };
    let commitment = before.commitment();
    let account = home_of(&vk, None, &commitment, 0);
    let instance = [0x10; 4];
    let mut batch = Batch::new(instance, &Ledger::default());
    batch.tick();
    batch.register(vk).unwrap();
    batch.deposit(account, 500).unwrap();
    assert_eq!(batch.create(vk, None, commitment, 0).unwrap(), account);
    batch.run().expect("the registration, funding and creation prefix");
    let mut batch = Batch::new(instance, batch.ledger());
    // The payment is the first transaction of the next batch.
    batch.tick();
    let turn = Turn {
        policy, before, next_wallet: [65; 4], account, instance, nonce: 0, slot: 2,
        action: Action::Standard, amount: 175, fee: 1, salt: [42; 4],
    };
    let tx = turn.transaction().unwrap();
    batch.transaction(&tx).unwrap();
    let message = turn.message().unwrap();
    let signatures = [devices[0].sign(0, &message), None, devices[2].sign(0, &message)];
    let payment = turn.prove(&signatures, shape, [60; 32]).unwrap();
    assert_eq!(batch.claims(), std::slice::from_ref(&payment.claim));
    batch.run().expect("the payment alone in Step");
    let (child, _) = batch.prove_child("small", [61; 32]).expect("the Step child");
    let book = closing::closing_book();
    let closed = book.run(&instance, &tree, &child, &[payment.shown()]).unwrap();
    assert_eq!(closed.statement.settled_root, child.statement().settled_root);
    assert_eq!(closed.statement.outs[1..5], [0; 4]);
    assert_eq!(closed.statement.outs[5..], child.statement().outs[5..]);
    assert_eq!(closed.activation_counts[18], 1);
    let counts = panzk_zkvm::sem_vm::SemTileCounts::of(&closed);
    assert!(counts.fits(&closing::room()), "closing counts {counts:?}");
    println!("Closing with two device approvals {counts:?}");
    assert_eq!(child.exits, tx.exits);
    assert_eq!(child.exits[0].n, 174);
    let mut changed = payment.claim.clone();
    if let panzk_zkvm::solana_squared::step::claims::Claim::Leg { nonce, .. } = &mut changed {
        *nonce += 1;
    }
    assert!(book.run(&instance, &tree, &child, &[closing::Shown::Bound(&changed, &payment.leg)]).is_err());
    if with_root {
        use panzk_zkvm::solana_squared::step::l1::Opening1;
        let all = book.prove_child(&instance, &tree, &child, &[payment.shown()], [62; 32]).unwrap();
        assert!(all.claims.is_empty());
        all.proof.verify().unwrap();
        let root = fold::FoldBook::read_root(dir.parent().unwrap(), &tree).unwrap();
        let proof = root.prove_l1(&instance, &tree, &all, Opening1::COMMON, [63; 32]).unwrap();
        proof.verify().unwrap();
        assert_eq!(proof.statement.settled_root, closed.statement.settled_root);
        assert_eq!(proof.statement.outs[1..5], [0; 4]);
        println!("Verified Common128 L1 root, {} words.", proof.words().unwrap().len());
    }
    println!("Two devices approved 175 lamports. The exit pays 174, the fee is 1 and lane 18 cleared the claim.");
}

#[test]
fn closes_two_device_payment() {
    run(false);
}

#[test]
fn proves_two_device_root() {
    run(true);
}
