// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pieces of the studio over sockets: an artist mints two that were proved at once, a stranger checks from what the gateway serves that the collection is the ledger's and
//! where a piece is from, and the piece is given on. No seed is in anything that was sent or published.

use panzk_zkvm::solana_squared::collection::{Book, CollectionKey, Given, Handover, KINDS, NewPiece, STUDIO, Secret, art};
use solana_squared_node::book::names_of;
use solana_squared_node::names::{self, studio_bound};

use super::*;

struct Holder {
    sk: [u8; 32],
    pk: [u8; 32],
    wallet: Wallet,
}

impl Holder {
    fn new(n: u8) -> Self {
        let (sk, pk) = ([n; 32], pool5_pk_prf(&[n; 32]));
        Holder { sk, pk, wallet: Wallet::from_seed(&[n ^ 0xff; 32], &pk) }
    }

    fn address(&self, nonce: u8) -> Payee {
        self.wallet.address(&self.wallet.index(&[nonce; 8]))
    }
}

fn octets(url: &str) -> Vec<u8> {
    let (status, r) = http("GET", url, &[], None);
    let mut out = Vec::new();
    r.into_reader().read_to_end(&mut out).unwrap();
    assert_eq!(status, 200, "{url}: {}", String::from_utf8_lossy(&out));
    out
}

/// The studio as the gateway serves it, held against the ledger's account.
fn seen(n: &Net) -> Book {
    let v = ask("GET", &format!("{}/studio", n.gateway), None).unwrap();
    let book = Book::from_bytes(&octets(&format!("{}/studio/whole", n.gateway))).unwrap();
    assert_eq!(v["pieces"], book.records.len());
    assert_eq!(v["studio_hex"], hex::encode(book.state().commitment()));
    let a = &v["account"];
    if a.is_null() {
        assert!(book.records.is_empty());
        return book;
    }
    // Exactly the two inputs of Pieces.all: the light package in /studio, then
    // the binary book in /studio/whole. Do not fetch a different account proof.
    let bytes = unhex(&a["package_hex"]);
    let anchor = n.m().handoff().unwrap().to_bytes();
    assert_eq!(light::Package::from_bytes(&bytes).unwrap().to_bytes(), bytes);
    let checked = light::verify(&anchor, &bytes).unwrap();
    assert_eq!(checked.seq.0, num(&a["seq"]));
    assert!(light::verify(&anchor, &bytes[..bytes.len() - 1]).is_err());
    let opening = ["self", "signer", "one_time", "owner"].into_iter()
        .find_map(|by| a["escape"][by].as_str()).expect("a directory opening");
    let opening = hex::decode(opening).unwrap();
    let mut r = dsig_solana_wire::claim_run::Reader(&opening[1..]);
    let record = dsig_solana_wire::wind_out::account(&checked.post_state.0, checked.inbox.0, &mut r).unwrap();
    assert!(r.0.is_empty());
    assert_eq!(record[0], key_of(&unhex(&v["key_hex"]).try_into().unwrap()));
    let part = |k: &str| unhex(&v["boundFrame"][k]).try_into().unwrap();
    let of = oblivious_naming::ledger::state(&part("directory"), &book.state().commitment(), &part("doors"), &part("config"));
    assert_eq!(record[4], key_of(&of));
    book
}

#[test]
fn pieces_are_minted_checked_by_a_stranger_and_given_on() {
    let n = Net::made(|o| o.pool = false, |_| ());
    let (key, account, profile) = (CollectionKey::new(STUDIO), names::studio_of(&n.inst), n.chain.profile);
    let (artist, friend) = (Holder::new(3), Holder::new(4));
    let secret = |k: u64| Secret { seed: [k, 0x5EED, 0x5EED_0000 + k, 7], settings: 0x47 };
    let made = |k: u64, shown: bool, r: u8| NewPiece::make(&key, &account, k as u8 - 1, &secret(k), shown, &artist.address(r), profile, &[r; 32], [r ^ 0x40; 32]).unwrap();
    // What a batch's proof takes of a mint: the drawing's word proof, which says what the program's proof says.
    let minted = |k: u64, shown: bool, r: u8| {
        let p = made(k, shown, r);
        let word = studio_bound::drawing_guest(p.kind).unwrap().mint(&key, &account, &p, &secret(k), [r ^ 0x2a; 32]).unwrap().to_wire_bytes();
        (Given::New(Box::new(p)), word)
    };
    let piece = |(g, word): &(Given, Vec<u8>)| MempoolAction::Piece { given_hex: hex::encode(g.to_bytes()), word_proof_hex: Some(hex::encode(word)) };

    assert!(seen(&n).records.is_empty());

    // Neither knows of the other.
    let given = [minted(1, false, 11), minted(2, true, 12)];
    let seeds: Vec<Vec<u8>> = [1, 2].map(|k| secret(k).seed.iter().flat_map(|w| w.to_le_bytes()).collect()).into();
    for g in &given {
        let seq = n.act(|_| piece(g));
        let data = n.served(1, seq).data;
        assert_eq!(names_of(&data).unwrap().pieces, [g.0.body()], "whoever has the batch's data has the piece");
        assert!(seeds.iter().all(|s| ![&data, &g.0.to_bytes(), &g.1].iter().any(|b| b.windows(16).any(|w| w == &s[..16]))));
    }
    assert!(n.refused("the same seed and settings again", |_| piece(&minted(1, true, 13))).contains("the process has a piece"));
    // A new piece whose proof was changed, and one that says another picture's digest than its proof.
    let (new, word) = minted(3, true, 14);
    let new = new.to_bytes();
    assert!(n.refused("a piece without the proof that a batch takes", |_| MempoolAction::Piece { given_hex: hex::encode(&new), word_proof_hex: None }).contains("word_proof_hex"));
    let bent = |at: usize| {
        let mut b = new.clone();
        b[at] ^= 1;
        MempoolAction::Piece { given_hex: hex::encode(b), word_proof_hex: Some(hex::encode(&word)) }
    };
    assert!(n.refused("a changed proof", |_| bent(new.len() - 200)).contains("the program's proof"));
    n.refused("another trait commitment", |_| bent(2 + 2 * 50));

    // A stranger has the gateway's address and the committee.
    let book = seen(&n);
    assert_eq!((book.records.len(), book.records[0].shown, book.records[1].shown), (2, false, true));
    assert_eq!(*book.canvases[1], art::piece(KINDS[1], &secret(2)).canvas);
    let proof = octets(&format!("{}/studio/proof/{}", n.gateway, hex::encode(book.process(0).unwrap())));
    let Some(Given::New(p)) = Given::from_bytes(&proof) else { panic!("not a mint") };
    let (record, process) = p.check(&key, &account, profile).unwrap();
    assert_eq!((record, &process), (book.records[0], book.process(0).unwrap()));

    // The artist gives the encrypted one to a friend, who sees it.
    let held = book.envelopes[0].open(&artist.wallet, &artist.pk, &book.records[0]).unwrap();
    assert!(book.envelopes[0].open(&friend.wallet, &friend.pk, &book.records[0]).is_none());
    let give = |to: &Payee, r: u8| {
        let h = Handover::make(&key, &account, &[0; 50], 0, &book.records[0], &held, &artist.sk, to, profile, &[r; 32], [r; 32]).unwrap();
        let word = studio_bound::move_word_guest().unwrap().handover(&key, &account, &h, &held, &artist.sk, to, &[r; 32], [r ^ 0x2a; 32]).unwrap().proof.to_wire_bytes();
        (Given::On(Box::new(h)), word)
    };
    n.act(|_| piece(&give(&friend.address(1), 21)));
    let now = seen(&n);
    let theirs = now.envelopes[0].open(&friend.wallet, &friend.pk, &now.records[0]).unwrap();
    assert_eq!(*theirs.picture(&now.canvases[0], &now.records[0]).unwrap(), art::piece(KINDS[0], &secret(1)).canvas);
    assert!(n.refused("a move of what was given away", |_| piece(&give(&artist.address(2), 22))).contains("the piece has moved since"));
}
