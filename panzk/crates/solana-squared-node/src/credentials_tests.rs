// SPDX-License-Identifier: AGPL-3.0-or-later
//! The service without its HTTP. A holder here has the JSON that a browser has, and its own secrets.

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use panzk_zkvm::solana_squared::credentials::{Credential, admission_for_spend};
use panzk_zkvm::solana_squared::shielded_note::{Owned, Spending, note_asset, owner_of};

use super::*;
use crate::wire::ShieldedRecordWire;

#[path = "../tests/holder/mod.rs"]
mod holder;
use holder::{ACTED, act, hash, policy};

const TODAY: u64 = 20_000;
const OF: Ledger = Ledger { inst: [1, 2, 3, 4], notes: Some([5, 6, 7, 8]) };
const ALICE: ([u64; 6], [u64; 3]) = ([34, 756, 1, 0, 20_000, 0xA11CE], [1, 2, 3]);
const CHILD: ([u64; 6], [u64; 3]) = ([17, 756, 1, 0, 20_000, 0xC41D], [4, 5, 6]);
const BOB: ([u64; 6], [u64; 3]) = ([50, 840, 1, 0, 20_000, 0xB0B], [7, 8, 9]);

fn config(dir: &Path, gated_pool: bool) -> CredentialsConfig {
    let issuer_key_file = dir.join("issuer.key");
    write_secret_0600(&issuer_key_file, &[3; 32]).unwrap();
    CredentialsConfig { issuer_key_file, dir: dir.join("credentials"), faucet: None, gated_pool, region: 756, poll: PollConfig::default() }
}

fn held(s: &Service, slot: u64, (attrs, blind): ([u64; 6], [u64; 3])) -> Credential {
    holder::credential(&s.describe(), &s.tree(), slot, attrs, blind)
}

fn payment(s: &Service, c: &Credential, day: u64, to: &Hash, seed: u8) -> Admission {
    act(&policy(&s.describe(), "faucet"), c, b"faucet", day, &claim_subject(b"faucet", day, to), seed).unwrap()
}

fn ballot(s: &Service, c: &Credential, choice: u64, seed: u8) -> Admission {
    act(&policy(&s.describe(), "poll"), c, b"poll", 1, &vote_subject(1, choice), seed).unwrap()
}

#[test]
fn a_credential_is_paid_once_a_day_and_votes_once_also_after_a_restart() {
    let dir = tempfile::tempdir().unwrap();
    let c = config(dir.path(), false);
    let mut s = Service::open(&c, OF, TODAY).unwrap();
    for (i, who) in [ALICE, CHILD, BOB].into_iter().enumerate() {
        assert_eq!(s.enroll(who.0, who.1), Ok((i as u64, TODAY)));
    }
    assert!(s.enroll(CHILD.0, ALICE.1).unwrap_err().contains("blinding factor"));
    let (alice, child, bob) = (held(&s, 0, ALICE), held(&s, 1, CHILD), held(&s, 2, BOB));
    let told = s.describe();
    assert_eq!((policy(&told, "faucet"), policy(&told, "poll")), (s.faucet.policy.clone(), s.polls.policy.clone()));
    assert_eq!((&told["enrolled"], &told["venues"]["pool"], &told["revoked_commit"]), (&json!(3), &Value::Null, &Value::Null));

    // The faucet asks, and nothing is written down until it has paid.
    let (home, elsewhere) = ([0xA1; 32], [0xE7; 32]);
    let a = payment(&s, &alice, TODAY, &home, 1);
    let tag = s.check(TODAY, &home, &a).unwrap();
    assert_eq!(s.check(TODAY, &home, &a), Ok(tag));
    assert!(s.check(TODAY, &elsewhere, &a).unwrap_err().contains("does not hold here"), "the proof names another address");
    assert!(s.check(TODAY + 1, &home, &a).unwrap_err().contains("another day"));
    s.paid(TODAY, tag).unwrap();
    // To another address, by another proof: the same credential.
    let b = payment(&s, &alice, TODAY, &elsewhere, 2);
    assert_eq!(s.check(TODAY, &elsewhere, &b), Err(ACTED.into()));
    assert_eq!(s.describe()["faucet"]["acted"], 1);

    // Under age: no proof of what the venue asks, and one of less is refused.
    let p = policy(&told, "faucet");
    let to = claim_subject(b"faucet", TODAY, &home);
    assert!(act(&p, &child, b"faucet", TODAY, &to, 3).unwrap_err().contains("first attribute"));
    let less = act(&CredentialPolicy { range: (0, 150), ..p }, &child, b"faucet", TODAY, &to, 4).unwrap();
    assert_eq!(s.check(TODAY, &home, &less), Err(Refused::Range.to_string()));

    // One vote each, and for what its proof names.
    let v = ballot(&s, &alice, 1, 5);
    assert!(s.vote(1, 0, &v).unwrap_err().contains("does not hold here"));
    assert_eq!(s.vote(1, 1, &v).unwrap().1, [0, 1]);
    assert_eq!(s.vote(1, 0, &ballot(&s, &alice, 0, 6)), Err(ACTED.into()));
    assert_eq!(s.vote(1, 0, &ballot(&s, &bob, 0, 7)).unwrap().1, [1, 1]);
    assert!(s.vote(2, 0, &v).is_err() && s.vote(1, 2, &v).is_err());

    // A restart, after a stop in the middle of a line.
    let (before, tree) = (s.describe(), s.tree());
    drop(s);
    let journal = c.dir.join("journal");
    OpenOptions::new().append(true).open(&journal).unwrap().write_all(br#"{"is":"enrolled","attrs":[1"#).unwrap();
    let mut s = Service::open(&c, OF, TODAY).unwrap();
    assert!(Service::open(&c, OF, TODAY).is_err(), "one process has the journal");
    for k in ["enrolled", "poll", "faucet", "era"] {
        assert_eq!(s.describe()[k], before[k], "{k}");
    }
    assert_eq!(s.tree()["leaves"], tree["leaves"]);
    assert_eq!(s.check(TODAY, &elsewhere, &b), Err(ACTED.into()));
    assert_eq!(s.vote(1, 0, &ballot(&s, &alice, 0, 8)), Err(ACTED.into()));

    // The operator revokes Bob, who was not paid today.
    let d = payment(&s, &bob, TODAY, &home, 9);
    s.check(TODAY, &home, &d).unwrap();
    order(&c, "revoke 2").unwrap();
    order(&c, "revoke 99").unwrap();
    s.obey().unwrap();
    let revoked = Refused::Revoked.to_string();
    assert_eq!(s.check(TODAY, &home, &d), Err(revoked.clone()));
    assert!(s.describe()["revoked_commit"].is_string());
    drop(s);
    let mut s = Service::open(&c, OF, TODAY).unwrap();
    assert_eq!(s.check(TODAY, &home, &d), Err(revoked));

    // The next day he is in no tree, and Alice is paid again.
    s.turn(TODAY + 1).unwrap();
    assert_eq!((&s.describe()["enrolled"], s.tree()["leaves"].as_array().unwrap().len()), (&json!(2), 2));
    let late = act(&policy(&s.describe(), "faucet"), &bob, b"faucet", TODAY + 1, &claim_subject(b"faucet", TODAY + 1, &home), 10).unwrap();
    assert_eq!(s.check(TODAY + 1, &home, &late), Err(Refused::Stale.to_string()));
    let again = payment(&s, &held(&s, 0, ALICE), TODAY + 1, &home, 11);
    assert_ne!(s.check(TODAY + 1, &home, &again).unwrap(), tag);
    let tree = s.tree()["leaves"].clone();
    drop(s);
    assert_eq!(Service::open(&c, OF, TODAY + 1).unwrap().tree()["leaves"], tree);
}

fn record() -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(), body_hex: String::new(), sealed_hex: None }
}

fn swap(spend: &[u8]) -> MempoolAction {
    MempoolAction::ShieldedSwap {
        sell: true, amount: 1, least: 1, owner_hex: String::new(), salt_in_hex: String::new(), salt_out_hex: String::new(), until: 9,
        spend_wire_hex: hex::encode(spend), payout: record(), change: None,
    }
}

fn renew(spend: &[u8]) -> MempoolAction {
    MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend), kept: None, change: None }
}

/// An order of the hall that a note pays for.
fn basket(spend: &[u8]) -> MempoolAction {
    let note = Some(Box::new(crate::markets::NotePays { spend_wire_hex: hex::encode(spend), change: None }));
    let act = crate::markets::MarketAct::Basket {
        note, signer_pubkey_hex: String::new(), batch: 0, limit: 1, lots: 1, sell: false, basket: [0, 0], salt_hex: String::new(), fee: 0, signature_hex: String::new(),
    };
    MempoolAction::Market { act }
}

/// The two trees, from the lists that are served.
fn sets(v: &Value) -> (CleanAssociationTree, BadDepositGapTree) {
    let (mut clean, mut bad) = (CleanAssociationTree::new(SETS_DEPTH).unwrap(), BadDepositGapTree::new(SETS_DEPTH).unwrap());
    for x in v["clean"].as_array().unwrap() {
        clean.insert_clean(holder::num(&x[0]), hash(&x[1])).unwrap();
    }
    for x in v["bad"].as_array().unwrap() {
        bad.sanction_deposit(holder::num(x)).unwrap();
    }
    assert_eq!((clean.root(), bad.root()), (hash(&v["clean_root"]), hash(&v["bad_gap_root"])));
    (clean, bad)
}

#[test]
fn a_gated_pool_takes_a_trade_only_of_a_note_that_is_shown_innocent() {
    let dir = tempfile::tempdir().unwrap();
    let c = config(dir.path(), true);
    let mut s = Service::open(&c, OF, TODAY).unwrap();
    s.enroll(ALICE.0, ALICE.1).unwrap();
    s.enroll(BOB.0, BOB.1).unwrap();
    let (alice, bob) = (held(&s, 0, ALICE), held(&s, 1, BOB));
    let p = policy(&s.describe(), "pool");
    assert_eq!(p.association, Some(SETS_DEPTH));

    // Six notes that were shielded, the fourth of them Alice's.
    let (asset, key, guard) = (note_asset(0), [0x51; 32], [0x62; 32]);
    let mine = DrgPool5Note::standard(asset, 5_000, owner_of(&key, &guard), [9; 24]);
    let of = |i: u8| DrgPool5Note::standard(asset, 100, [i; 32], [i; 24]).commitment();
    let mut leaves: Vec<Hash> = (0..6).map(|i| if i == 3 { mine.commitment() } else { of(i) }).collect();
    let json_of = |l: &[Hash]| l.iter().map(|h| json!(hex::encode(h))).collect::<Vec<_>>();
    s.notes(&json_of(&leaves)).unwrap();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    leaves.iter().for_each(|cm| drop(tree.insert(*cm).unwrap()));

    let told = s.sets().unwrap();
    let made = [
        DrgPool5Note::standard(asset, 4_000, [0xB0; 32], [1; 24]),
        DrgPool5Note::standard(asset, 1_000, mine.owner_root, [2; 24]),
        DrgPool5Note::standard(asset, 0, mine.owner_root, [3; 24]),
    ];
    let spending = Spending::new(hash(&told["scope"]), [0xB1; 32], &Owned { note: mine, key, guard }, 3, &tree, made, 0).unwrap();
    assert_eq!(spending.root, hash(&told["anchor"]));
    let seed = [0x5E; 32];
    let spend = spending.prove(PROFILE, seed).unwrap().to_bytes();
    let shown = |who: &Credential, told: &Value, seed2: u8| {
        let (clean, bad) = sets(told);
        admission_for_spend(&p, who, TODAY, &spending, seed, Some((&clean, &bad)), [seed2; 32])
    };
    let a = shown(&alice, &told, 1).unwrap().to_bytes().unwrap();
    println!("in hex: the spend {} bytes, its admission {}", 2 * spend.len(), 2 * a.len());

    assert_eq!(s.admit(&swap(&spend), None), Err("This pool takes a trade only with a credential's admission.".into()));
    assert!(s.admit(&swap(&spend), Some(b"SQAD2")).unwrap_err().contains("not an admission"));
    s.admit(&swap(&spend), Some(&a)).unwrap();
    // Of another region: she has no proof that says otherwise, and another policy's is refused.
    assert!(shown(&bob, &told, 2).is_ok_and(|b| s.admit(&swap(&spend), Some(&b.to_bytes().unwrap())) == Err(Refused::Attribute(1).to_string())));

    // More notes come. What was proved by the set before them is still good.
    s.admit(&renew(&spend), Some(&a)).unwrap();
    leaves.push(made[0].commitment());
    // A renewal that shows nothing: its notes are not clean, wherever they come. The next one is.
    let mut other = spend.clone();
    other[96..128].copy_from_slice(&of(40));
    s.admit(&renew(&other), None).unwrap();
    leaves.extend([of(40), of(41)]);
    // Nor is the change of a note that paid for an order of the hall and showed nothing.
    other[96..128].copy_from_slice(&of(50));
    s.admit(&basket(&other), None).unwrap();
    leaves.extend([of(50), of(51)]);
    s.notes(&json_of(&leaves)).unwrap();
    let now = s.sets().unwrap();
    let places: Vec<u64> = now["clean"].as_array().unwrap().iter().map(|x| holder::num(&x[0])).collect();
    assert_eq!(places, [0, 1, 2, 3, 4, 5, 6, 8, 10]);
    assert_ne!(now["clean_root"], told["clean_root"]);
    s.admit(&swap(&spend), Some(&a)).unwrap();

    // The operator marks another's note, and then hers.
    order(&c, "bad 1").unwrap();
    s.obey().unwrap();
    let by_other_sets = Refused::Innocence("it is by other sets than the venue's are now").to_string();
    assert_eq!(s.admit(&swap(&spend), Some(&a)), Err(by_other_sets.clone()));
    let b = shown(&alice, &s.sets().unwrap(), 3).unwrap().to_bytes().unwrap();
    s.admit(&swap(&spend), Some(&b)).unwrap();
    order(&c, "bad 3").unwrap();
    s.obey().unwrap();
    assert_eq!(s.admit(&swap(&spend), Some(&b)), Err(by_other_sets));
    assert!(shown(&alice, &s.sets().unwrap(), 4).unwrap_err().contains("bad set"));

    // A restart makes the same sets of the same ledger.
    let before = s.sets().unwrap();
    drop(s);
    let mut s = Service::open(&c, OF, TODAY).unwrap();
    s.notes(&json_of(&leaves)).unwrap();
    assert_eq!(s.sets().unwrap(), before);
}

#[test]
fn an_admission_is_taken_out_of_a_body_and_nothing_else_is() {
    let (plain, a) = split(br#"{"until":"18446744073709551615","n":18446744073709551615,"admission":"abcd"}"#);
    assert_eq!((serde_json::from_slice::<Value>(&plain).unwrap(), a), (json!({ "until": "18446744073709551615", "n": u64::MAX }), Some("abcd".into())));
    // Something that is no admission is not the same as none.
    assert_eq!(split(br#"{"admission":7}"#).1, Some(String::new()));
    for b in [&br#"{"a":1}"#[..], br#"{"admission":null}"#, br#"{"note":"\"admission\""}"#, b"no JSON \"admission\""] {
        assert_eq!(split(b), (b.to_vec(), None));
    }
}
