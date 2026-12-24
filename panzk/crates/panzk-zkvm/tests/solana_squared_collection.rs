// SPDX-License-Identifier: AGPL-3.0-or-later
//! An artist mints pieces whose process stays theirs, one shown and one encrypted to a collector, in a collection of a step ledger; the
//! collector looks at the piece, proves a trait of it, and passes it on. A receiver has the batch's proof and the legs', and nothing else.
#![cfg(feature = "full")]

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use panzk_zkvm::solana_squared::collection::{Book, CollectionKey, CollectionLeg, CollectionMove, KINDS, Secret, TraitProof, art, pixels};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::step::claims::{ClaimBundle, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Ledger, Moves, StepLeg, Transaction};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, solana_key};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const COLLECTION: [u8; 32] = [0xc7; 32];

/// Somebody with a wallet of the pool: its spend key, and an address of it.
struct Person {
    sk: [u8; 32],
    pk: [u8; 32],
    wallet: Wallet,
}

impl Person {
    fn new(n: u8) -> Self {
        let sk = [n; 32];
        let pk = pool5_pk_prf(&sk);
        Person { sk, pk, wallet: Wallet::from_seed(&[n ^ 0xff; 32], &pk) }
    }

    fn address(&self, nonce: u8) -> Address {
        self.wallet.address(&self.wallet.index(&[nonce; 8]))
    }
}

/// A seed of four words, and settings.
fn secret(n: u64) -> Secret {
    let w = |k: u64| (n + k).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(31);
    Secret { seed: [w(1), w(2), w(3), w(4)], settings: w(5) & !art::SETTINGS_ZERO }
}

#[test]
fn a_piece_is_minted_from_a_secret_seen_by_its_holder_alone_and_moved() {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let mut world = World::default();
    world.add_step(of);
    let (collector, friend) = (Person::new(3), Person::new(4));
    let key = CollectionKey::new("Hidden rules");
    let account = solana_key(&COLLECTION);
    let mut book = Book::new(key.clone());

    let vk = step::wide(&vk_of(&VkDesc::Collection(key.clone())));
    let start = step::wide(&step::short(&book.state().commitment()));
    let made = Account::Vk(VkAccount { vk, floor: None, commitment: start, port: vec![(NATIVE, 0)], nonce: 0 });
    let before = Ledger::genesis(vec![(key_of(&COLLECTION), made)], &[]).unwrap();
    let mut b = Batch::new(of.instance(), &before);
    let mut proofs = Vec::new();
    // Each leg is a transaction of its own, which touches the collection alone.
    let mut run = |book: &mut Book, make: &dyn Fn(&Book, &[u8; 50]) -> CollectionLeg| {
        let salt = [proofs.len() as u64 + 1; 4];
        let tx = step::tx_of(&salt, &[], std::iter::once(key_of(&COLLECTION)));
        let leg = make(book, &step::wide(&tx));
        // as it travels
        let leg = CollectionLeg::from_bytes(&leg.to_bytes()).expect("a leg's bytes");
        book.take(&account, &step::wide(&tx), &leg, E80).unwrap();
        let commitment = step::short(&book.state().commitment());
        let legs = vec![StepLeg { key: key_of(&COLLECTION), commitment, moves: Moves::lamports(0), auth: Auth::Claimed }];
        b.transaction(&Transaction { salt, writes: vec![], legs, exits: vec![], fee: 0 }).unwrap();
        proofs.push(Proof::Collection(Box::new(leg)));
    };

    // The first piece is encrypted to the collector, the second shown to everybody.
    run(&mut book, &|b, _| b.mint(&account, 0, &secret(1), false, &collector.address(1), E80, &[11; 32], [21; 32]).unwrap());
    run(&mut book, &|b, _| b.mint(&account, 1, &secret(2), true, &collector.address(2), E80, &[12; 32], [22; 32]).unwrap());
    run(&mut book, &|b, _| b.mint(&account, 2, &secret(3), true, &collector.address(3), E80, &[16; 32], [26; 32]).unwrap());
    let shown = art::piece(KINDS[1], &secret(2));
    assert_eq!(*book.canvases[1], shown.canvas);
    let colours: std::collections::BTreeSet<_> = pixels(1, &shown.canvas).into_iter().collect();
    assert!(colours.len() > 3, "a picture");

    // The same process again has no place, whoever it is for and however it is shown.
    assert!(book.mint(&account, 0, &secret(1), true, &friend.address(1), E80, &[13; 32], [23; 32]).unwrap_err().contains("the process has a piece"));

    // The collector has the piece; nobody else's wallet opens it, and the ledger has only its encryption.
    let held = book.envelopes[0].open(&collector.wallet, &collector.pk, &book.records[0]).expect("the holder's");
    assert_eq!(book.envelopes[0].open(&friend.wallet, &friend.pk, &book.records[0]), None);
    let canvas = held.picture(&book.canvases[0], &book.records[0]).expect("the piece's picture");
    assert_eq!(*canvas, art::piece(KINDS[0], &secret(1)).canvas);
    assert_ne!(*book.canvases[0], *canvas);

    // One trait, to who asks: from what it is up, and not more than it is.
    let live = (held.trait_word >> 8) as u8;
    let proof = TraitProof::prove(&book.records[0], (held.trait_word, held.trait_salt), 1, [live, 255], b"a gallery's question", E80, [31; 32]).unwrap();
    proof.check(&book.records[0], b"a gallery's question", E80).unwrap();
    assert!(proof.check(&book.records[0], b"another question", E80).is_err());
    assert!(TraitProof { least: live + 1, ..proof.clone() }.check(&book.records[0], b"a gallery's question", E80).is_err());
    assert!(proof.check(&book.records[1], b"a gallery's question", E80).is_err());

    // It goes to a friend, who sees it, and then the collector cannot move it.
    let to = friend.address(9);
    run(&mut book, &|b, tx| b.transfer(&account, tx, 0, &held, &collector.sk, &to, E80, &[14; 32], [24; 32]).unwrap());
    let theirs = book.envelopes[0].open(&friend.wallet, &friend.pk, &book.records[0]).expect("the friend's");
    assert_eq!(theirs.picture(&book.canvases[0], &book.records[0]), Some(canvas));
    let again = book.transfer(&account, &[0; 50], 0, &held, &collector.sk, &to, E80, &[15; 32], [25; 32]);
    assert!(again.is_err(), "the program does not write the holder's tag");

    let kept = Book::from_bytes(&book.to_bytes()).expect("a collection's bytes");
    assert_eq!((kept.state(), &kept.records), (book.state(), &book.records));

    let (batch, end) = b.prove(E80, [6; 32]).unwrap();
    let check = |proofs: Vec<Proof>| of.verify(&world, &before.commitment(), &end.commitment(), &[], &[], &batch, &ClaimBundle { proofs, pq: None });
    check(proofs.clone()).unwrap();

    // A receiver refuses a leg with another holder, another picture, and a move of another transaction.
    let changed = |at: usize, f: &dyn Fn(&mut CollectionMove)| {
        let mut l = proofs.clone();
        let Proof::Collection(leg) = &mut l[at] else { panic!("a collection's leg") };
        f(&mut leg.action);
        check(l).unwrap_err()
    };
    let mint = |f: &dyn Fn(&mut panzk_zkvm::solana_squared::collection::Mint)| changed(0, &|a| if let CollectionMove::Mint(m) = a { f(m) });
    assert!(mint(&|m| m.piece.kind = 1).contains("the program's proof"));
    assert!(mint(&|m| m.piece.holder[0] ^= 1).contains("the program's proof"));
    assert!(mint(&|m| m.piece.envelope.body[0] ^= 1).contains("the program's proof"));
    assert!(mint(&|m| m.piece.canvas[100] ^= 1).contains("not the canvas"));
    assert!(mint(&|m| m.piece.written[0] ^= 1).contains("the program's proof"));
    let leg = |i: usize| if let Proof::Collection(l) = &proofs[i] { (**l).clone() } else { panic!("a collection's leg") };
    assert!(leg(3).check(&account, &[1; 50], E80).unwrap_err().contains("the program's proof"));
}
