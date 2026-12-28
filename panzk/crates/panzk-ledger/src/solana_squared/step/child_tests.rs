// SPDX-License-Identifier: AGPL-3.0-or-later
//! The leg of a ledger inside another, as whoever receives the batch checks it: by the proof of what the ledger did. That a proof takes it in, to any depth, is in `closing_tests.rs`.

use dsig_binfield::BinZkProfile;

use super::super::claims::stripped;
use super::super::{Batch, Keys as Signers, Ledger, StepError, account};
use super::*;
use crate::solana_squared::evidence::Proof;

const TOP: [u64; 4] = [0x55; 4];
const KEY: Root = [6, 6, 6, 6];
const ALICE: Root = [1, 0, 0, 0];
const MALLORY: Root = [2, 0, 0, 0];

/// A receiver that has the keys which Lean emitted.
fn world() -> World {
    let keys = Keys::read(std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm/verifier"))).unwrap();
    World { tree: Some(Arc::new(keys)), ..World::default() }
}

/// What an operator can try with a batch that is good: the lamports for somebody else, more than came out, another ledger's proof, a proof that leaves a signature to be checked.
#[test]
fn a_childs_exits_are_paid_to_whom_they_name() {
    let w = world();
    let code = Code { tree: w.tree.as_ref().unwrap().digest() };
    let of = StepChain { id: wide(&TOP), profile: BinZkProfile::Everyday80, solana: None, floors: None };
    let (alice, mallory) = (Signers::new([7; 32]), Signers::new([8; 32]));
    let has = |k: Root, s: &Signers| (k, account(&s.vk(), &ZERO));
    // In the ledger Alice has 900, and above it is an account that holds those.
    let inside = super::below(&of, &KEY).instance();
    let mut c = Batch::new(inside, &Ledger::genesis(vec![has(ALICE, &alice)], &[]).unwrap());
    c.deposit(ALICE, 900).unwrap();
    let below = c.ledger().clone();
    let mut b = Batch::new(of.instance(), &Ledger::genesis(vec![has(ALICE, &alice), has(MALLORY, &mallory), (KEY, account(&code.vk(), &below.root()))], &[]).unwrap());
    b.deposit(KEY, 900).unwrap();
    let above = b.ledger().clone();

    // There she sends 400 to her account above, and signs that, or leaves it to be claimed that she did.
    let leaves = |signed: bool| {
        let mut c = Batch::new(inside, &below);
        let (exits, moves) = (vec![landing(ALICE, 400)], Moves::lamports(-400));
        let digest = c.leg_digest(&tx_of(&[4; 4], &exits, [ALICE].into_iter()), &ALICE, &ZERO, &moves).unwrap();
        let auth = if signed { Auth::Signed(alice.sign(0, &digest).unwrap()) } else { Auth::Claimed };
        c.transaction(&Transaction { salt: [4; 4], legs: vec![StepLeg { key: ALICE, commitment: ZERO, moves, auth }], exits, ..Default::default() }).unwrap();
        let (acts, post, exits) = (c.proving_tape().told().unwrap().acts, c.ledger().root(), c.exits().to_vec());
        (acts, post, exits, Arc::new(c.prove_child("small", [3; 32]).unwrap().0.to_bytes()))
    };
    let (acts, post, exits, span) = leaves(true);
    let good = Settles { key: KEY, number: 2, touched: vec![KEY, ALICE], deposits: vec![], exits };
    let settle = |s: &Settles, acts: u64, span: &Arc<Vec<u8>>, to: (&Signers, Root), n: i64| {
        let mut b = Batch::new(of.instance(), &above);
        let moves = Moves::lamports(n);
        let auth = Auth::Signed(to.0.sign(0, &b.leg_digest(&s.tx(), &to.1, &ZERO, &moves).unwrap()).unwrap());
        b.transaction(&s.transaction(post, vec![StepLeg { key: to.1, commitment: ZERO, moves, auth }], 0)?).map_err(|e| format!("{e:?}"))?;
        b.runs().map_err(|e| format!("{e:?}"))?;
        let leg = ChildLeg { code, settles: s.clone(), acts, span: span.clone() };
        assert!(stripped(&w, &of, b.claims(), &[Proof::Child(Box::new(leg))])?.is_empty());
        Ok::<_, String>(())
    };
    settle(&good, acts, &span, (&alice, ALICE), 400).unwrap();
    // Less than she sent, which the ledger's program refuses.
    assert!(settle(&good, acts, &span, (&alice, ALICE), 399).unwrap_err().contains("Refused"));
    // For mallory: not as the exit's, nor as another exit, which the proof does not say.
    assert!(settle(&Settles { touched: vec![KEY, MALLORY], ..good.clone() }, acts, &span, (&mallory, MALLORY), 400).unwrap_err().contains("lands"));
    let turned = Settles { touched: vec![KEY, MALLORY], exits: vec![landing(MALLORY, 400)], ..good.clone() };
    settle(&turned, acts, &span, (&mallory, MALLORY), 400).unwrap_err();
    settle(&good, acts + 1, &span, (&alice, ALICE), 400).unwrap_err();
    // A proof of the same batch that leaves her signature to be claimed is not one that nothing is left of.
    let (_, _, _, left) = leaves(false);
    settle(&good, acts, &left, (&alice, ALICE), 400).unwrap_err();
    // The same batch of the same code, as if it were of another child; and a ledger of other keys.
    let st = |key: &Root, s: &Settles| LegStatement { tx: wide(&s.tx()), key: wide(key), nonce: 0, slot: 0, before: wide(&below.root()), after: wide(&post), deltas: vec![] };
    let other = Settles { key: [61, 6, 6, 6], touched: vec![[61, 6, 6, 6], ALICE], ..good.clone() };
    let leg = |code: Code, s: &Settles| ChildLeg { code, settles: s.clone(), acts, span: span.clone() };
    assert!(leg(code, &other).verify(&w, &of, &code.digest(), &st(&other.key, &other)).is_err());
    let foreign = Code { tree: [1; 4] };
    assert!(leg(foreign, &good).verify(&w, &of, &foreign.digest(), &st(&KEY, &good)).is_err());
    assert!(leg(code, &good).verify(&World::default(), &of, &code.digest(), &st(&KEY, &good)).is_err());
}

/// Whatever act makes an account or changes its key, it comes under the key of a ledger inside with the root of the empty ledger alone: with a floor or without one, by a signature or by a claim that somebody
/// else is to show, in the batch itself and in one that is tried beside it.
#[test]
fn an_account_comes_under_the_key_of_a_ledger_with_nothing_in_it() {
    let (code, nothing, some, floor) = (Code { tree: [2; 4] }, Ledger::default().root(), [7, 0, 0, 0], Some([6; 4]));
    let (owner, inst) = (Signers::new([7; 32]), [1; 4]);
    let begun = |keeps: bool| {
        let mut b = Batch::new(inst, &Ledger::default()).with_ledgers(keeps.then(|| code.vk()));
        b.register(code.vk()).unwrap();
        b.register(owner.vk()).unwrap();
        b
    };
    let refused = |r: Result<Root, StepError>| assert!(matches!(r, Err(StepError::Shape(why)) if why.contains("begin with nothing in it")));
    let mut b = begun(true);
    for f in [None, floor] {
        b.create(code.vk(), f, nothing, 0).unwrap();
        refused(b.create(code.vk(), f, some, 0));
        refused(b.apart().create(code.vk(), f, some, 0));
        for n in 0..2 {
            let (empty, full) = (b.create(owner.vk(), f, nothing, n).unwrap(), b.create(owner.vk(), f, some, n).unwrap());
            let by = |k: &Root| if n == 0 { Auth::Signed(owner.changes(k, &code.vk(), 0, &inst).unwrap()) } else { Auth::Claimed };
            b.upgrade(empty, code.vk(), by(&empty)).unwrap();
            refused(b.upgrade(full, code.vk(), by(&full)).map(|()| full));
            assert_eq!(b.ledger().get(&full).unwrap().as_vk().unwrap().vk, wide(&owner.vk()));
        }
    }
    // One that has settled does not have its key again, as if it had just come.
    let settled = b.create(code.vk(), None, nothing, 9).unwrap();
    b.transaction(&Transaction { legs: vec![StepLeg { key: settled, commitment: some, moves: Moves::default(), auth: Auth::Claimed }], ..Default::default() }).unwrap();
    refused(b.upgrade(settled, code.vk(), Auth::Claimed).map(|()| settled));
    // Where no ledger is taken in, that is a key like any other.
    begun(false).create(code.vk(), None, some, 0).unwrap();
}
