// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials and disclosures from end to end: the wallet reads a request, the prover (`prover-wasm`) makes the proofs of the job that
//! the wallet leaves, and what comes out is checked as its receiver does.

use serde_json::{Value, json};
use solana2_prover::credentials::{Admission, Innocence, SetLists, trees};
use solana2_prover::{check, prove};
use solana2_wallet::engine::credentials::{HeldCheck, claim_subject, scope_id, vote_subject};
use solana2_wallet::json::hex;
use solana2_wallet::tab::{PqSignature, PqVerifierKey, TabSigner};
use solana2_wallet::uniform_blind_vc::{IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, issuer_pk_digest, vc_held_leaf, vc_hold};
use solana2_wallet::{call, open, take_job};

const SCHEMA: u64 = 0x5351_4944_0000_0001;
const ERA: u64 = 40;
/// Age, region, person, accredited, day of issue, serial number.
const ALICE: [u64; 6] = [34, 756, 1, 0, 20_446, 0x5EC2_E75E_C2E7];
const CHILD: [u64; 6] = [17, 756, 1, 0, 20_446, 0xC41D_C41D];
const VENUE: [u8; 32] = [0x5A; 32];

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn ask1(op: &str, v: Value) -> Result<Value, String> {
    ask(json!({ op: v }))
}

fn un(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn h32(v: &Value) -> [u8; 32] {
    un(v).try_into().unwrap()
}

fn pins() -> Value {
    json!({ "bridge": hex(&[97; 32]), "vault": hex(&[8; 32]), "chain": hex(&[11; 50]), "instance": hex(&[10; 32]), "flow": flow_market() })
}

/// The market of flow orders that the network pins.
fn flow_market() -> &'static Value {
    static MARKET: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
    MARKET.get_or_init(|| {
        let deal = solana2_wallet::engine::flow_curve::FlowKeyDeal::deal_seeded([0x33; 32], 4, 3, 0, 16).unwrap();
        json!({ "keeper": "https://node.example", "epochKey": hex(&deal.epoch_key.to_bytes()), "base": "10000", "step": "1", "size": "1" })
    })
}

fn review(request: &Value) -> Value {
    ask1("review", json!({ "request": request, "pins": pins() })).unwrap()
}

fn authorize(request: &Value, shown: &Value, random: u8) -> Result<Value, String> {
    ask1("authorize", json!({ "request": request, "pins": pins(), "shown": shown, "random": hex(&[random; 32]) }))
}

fn text_of(r: &Value) -> String {
    r["effects"].as_array().unwrap().iter().map(|e| format!("{}: {}\n", e["label"].as_str().unwrap(), e["text"].as_str().unwrap())).collect()
}

fn refused(request: &Value) -> String {
    let r = review(request);
    assert!(authorize(request, &r["shown"], 1).is_err() && take_job().is_none(), "nothing is left to prove of what is refused");
    r["refused"].as_str().unwrap_or_else(|| panic!("{r}")).to_string()
}

fn blind(who: u64) -> [u64; 3] {
    [who, who ^ 0x1111, who.rotate_left(17)]
}

/// An issuer's key and its list of `people`, each by a number their blinding factor is made of. `None` was revoked.
struct List {
    issuer: TabSigner,
    leaves: Vec<[u8; 32]>,
}

impl List {
    fn of(seed: u8, people: &[Option<([u64; 6], u64)>]) -> Self {
        let issuer = TabSigner::mldsa44([seed; 32]);
        let pk = issuer_pk_digest(&issuer.verifier_key());
        let leaves = people.iter().map(|p| p.map_or([0; 32], |(attrs, who)| vc_held_leaf(SCHEMA, ERA, &pk, &attrs, &vc_hold(&blind(who))))).collect();
        List { issuer, leaves }
    }

    fn key(&self) -> String {
        let PqVerifierKey::MlDsa44 { public_key } = self.issuer.verifier_key() else { unreachable!() };
        hex(&public_key)
    }

    fn tree(&mut self) -> Value {
        let mut t = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
        self.leaves.iter().enumerate().filter(|l| *l.1 != [0; 32]).for_each(|(i, l)| t.set_leaf(i, *l).unwrap());
        let a = IssuerRootAttestation::sign(&mut self.issuer, ERA, t.root()).unwrap();
        let PqSignature::MlDsa44(signature) = &a.signature else { unreachable!() };
        json!({ "era": ERA.to_string(), "leaves": self.leaves.iter().map(|l| hex(l)).collect::<Vec<_>>(),
            "attestation": { "issuerEpoch": ERA.to_string(), "credRoot": hex(&a.cred_root), "signature": hex(signature) } })
    }

    fn credential(&self, slot: usize, attrs: [u64; 6], who: u64) -> Value {
        json!({ "issuer": self.key(), "schema": SCHEMA.to_string(), "attrs": attrs.map(|n| n.to_string()), "blind": hex(blind(who).map(u64::to_le_bytes).as_flattened()), "slot": slot.to_string() })
    }

    /// A venue for adults of region 756 who are people.
    fn policy(&self, association: Option<usize>) -> Value {
        json!({ "venue": hex(&VENUE), "issuer": self.key(), "schema": SCHEMA.to_string(), "mustShow": "6", "shown": ["0", "756", "1", "0", "0", "0"], "range": ["18", "150"],
            "association": association, "profile": "everyday80" })
    }
}

fn everybody() -> List {
    List::of(3, &[Some(([40, 840, 1, 1, 1, 1], 0xB0B)), Some((ALICE, 0xA11CE)), Some((CHILD, 0xC41D))])
}

fn faucet(policy: Value, credential: Value, tree: Value, day: u64, to: [u8; 32]) -> Value {
    json!({ "present": { "policy": policy, "act": { "faucet": { "day": day.to_string(), "to": hex(&to) } }, "credential": credential, "tree": tree } })
}

fn has(bytes: &[u8], needle: &[u8]) -> bool {
    bytes.windows(needle.len()).any(|w| w == needle)
}

/// What comes out of the prover for `request`, and what the page is told beside it.
fn proved(request: &Value, random: u8) -> (Vec<u8>, Value) {
    let r = review(request);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let told = authorize(request, &r["shown"], random).unwrap();
    let job = take_job().expect("a job");
    assert!(take_job().is_none(), "it is given once");
    let t = std::time::Instant::now();
    let out = prove(&job).unwrap();
    println!("a job of {} B: {} B in {:?}", job.len(), out.len(), t.elapsed());
    (out, told)
}

/// The parts of an answer, each after its length.
fn parts(mut b: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some((n, rest)) = b.split_first_chunk::<4>() {
        let (one, rest) = rest.split_at(u32::from_le_bytes(*n) as usize);
        out.push(one.to_vec());
        b = rest;
    }
    out
}

#[test]
fn standings_match_individual_checks_including_revoked_and_other_issuers() {
    let mut list = everybody();
    let mut tree = list.tree();
    let a = list.credential(1, ALICE, 0xA11CE);
    let b = list.credential(2, CHILD, 0xC41D);
    let other = List::of(4, &[]).credential(1, ALICE, 0xA11CE);
    let wrong = list.credential(1, CHILD, 0xA11CE);
    let credentials = [a.clone(), other, wrong, b, a];
    let batch = |tree: &Value| ask1("standings", json!({ "tree": tree, "credentials": credentials })).unwrap();
    let singles: Vec<_> = credentials.iter().map(|c| {
        ask1("standing", json!({ "tree": tree, "credential": c })).unwrap_or_default()
    }).collect();
    assert_eq!(batch(&tree), json!(singles));
    assert_eq!(singles[0]["among"], 3);
    assert!(singles[1].is_null() && singles[2].is_null());
    list.leaves[1] = [0; 32];
    tree = list.tree();
    assert_eq!(batch(&tree), json!([null, null, null, {"era":"40","among":2}, null]));
    tree["leaves"][0] = json!(hex(&[0; 32]));
    assert_eq!(batch(&tree), json!([null, null, null, null, null]));
}

#[test]
fn a_venue_gets_what_it_asks_of_a_credential_and_the_review_says_so() {
    open(&mut [7; 32]);
    let mut l = everybody();
    let (tree, alice) = (l.tree(), l.credential(1, ALICE, 0xA11CE));
    assert_eq!(ask1("standing", json!({ "credential": alice, "tree": tree })).unwrap(), json!({ "era": "40", "among": 3 }));
    let to = [0xA1; 32];
    let request = faucet(l.policy(None), alice.clone(), tree.clone(), 20_446, to);
    let text = text_of(&review(&request));
    for says in [
        "Age: proved to be from 18 to 150, and not shown", "Region: shown as it is: 756", "Person: shown as it is: yes", "Accredited: stays on this device", "Day of issue: stays on this device",
        "Serial number: stays on this device", "the faucet's day 20446", "unrelated to its tag for anything else", "one of the 3 in the issuer's list of era 40",
    ] {
        assert!(text.contains(says), "{says}: {text}");
    }

    let (bytes, told) = proved(&request, 1);
    let a = Admission::from_bytes(&bytes).unwrap();
    let st = a.presentation.uniform_blind().expect("of the venue's own issuer").statement;
    let scope = scope_id(&VENUE, b"faucet", 20_446);
    assert_eq!((h32(&told["scope"]), h32(&told["subject"])), (scope, claim_subject(b"faucet", 20_446, &to)));
    assert_eq!((st.scope, st.scope_tag), (scope, h32(&told["tag"])));
    assert_eq!((st.disclose_mask, st.disclosed_attrs, st.range_lo, st.range_hi), (0b110, [0, 756, 1, 0, 0, 0], 18, 150));
    assert!(a.innocence.is_none());
    // What stays is not in what leaves: the serial number, the blinding factor, the credential's leaf.
    for secret in [&ALICE[5].to_le_bytes()[..], &blind(0xA11CE)[0].to_le_bytes(), &blind(0xA11CE)[2].to_le_bytes(), &l.leaves[1]] {
        assert!(!has(&bytes, secret) && !told.to_string().contains(&hex(secret)));
    }
    // The tag is the same for another address on that day, and another one the day after and in a poll.
    let tag = |request: &Value| {
        let told = authorize(request, &review(request)["shown"], 2).unwrap();
        drop(take_job());
        told["tag"].clone()
    };
    assert_eq!(tag(&faucet(l.policy(None), alice.clone(), tree.clone(), 20_446, [0xE7; 32])), told["tag"]);
    assert_ne!(tag(&faucet(l.policy(None), alice.clone(), tree.clone(), 20_447, to)), told["tag"]);
    let mut vote = request.clone();
    vote["present"]["act"] = json!({ "vote": { "poll": "1", "choice": "1", "question": "Which?", "option": "The other" } });
    let r = review(&vote);
    assert!(text_of(&r).contains("option 2 of poll 1. The site calls it “The other”, of “Which?”") && text_of(&r).contains("a tag of this credential for poll 1."), "{}", text_of(&r));
    let voted = authorize(&vote, &r["shown"], 3).unwrap();
    drop(take_job());
    assert!(voted["tag"] != told["tag"] && h32(&voted["subject"]) == vote_subject(1, 1));
    // An approval is of what was shown: not of a payment to somebody else, and not of another option.
    let shown = review(&request)["shown"].clone();
    assert!(authorize(&faucet(l.policy(None), alice.clone(), tree.clone(), 20_446, [0xE7; 32]), &shown, 1).unwrap_err().contains("not the one that was shown"));
    vote["present"]["act"]["vote"]["choice"] = json!("0");
    assert!(authorize(&vote, &r["shown"], 1).is_err() && take_job().is_none());
}

#[test]
fn what_a_credential_does_not_have_is_refused_before_anything_is_proved() {
    open(&mut [7; 32]);
    let mut l = everybody();
    let (tree, alice, child, bob) = (l.tree(), l.credential(1, ALICE, 0xA11CE), l.credential(2, CHILD, 0xC41D), l.credential(0, [40, 840, 1, 1, 1, 1], 0xB0B));
    let of = |policy: Value, c: &Value, tree: &Value| refused(&faucet(policy, c.clone(), tree.clone(), 9, [1; 32]));
    let why = of(l.policy(None), &child, &tree);
    assert!(why.contains("age from 18 to 150"), "{why}");
    assert!(of(l.policy(None), &bob, &tree).contains("region 756 (ISO 3166-1)"));
    let mut rich = l.policy(None);
    (rich["mustShow"], rich["shown"][3]) = (json!("8"), json!("1"));
    assert!(of(rich, &alice, &tree).contains("accredited yes"));
    let mut others = List::of(4, &[Some((ALICE, 0xA11CE))]);
    assert!(of(others.policy(None), &alice, &tree).contains("another issuer"));
    assert!(of(l.policy(Some(6)), &alice, &tree).contains("only a spend has"));
    // A child who says it is 34 has a leaf that is in no list.
    let mut older = child.clone();
    older["attrs"][0] = json!("34");
    assert!(of(l.policy(None), &older, &tree).contains("does not have this credential"));
    // Once revoked, Alice is not in the list that the issuer signs next.
    let mut without = everybody();
    without.leaves[1] = [0; 32];
    assert!(of(l.policy(None), &alice, &without.tree()).contains("it was revoked"));
    // A list that the issuer did not sign is no list of its own: one of another issuer, one with a leaf more, one of another era.
    assert!(of(l.policy(None), &alice, &others.tree()).contains("not one that the issuer signed"));
    let mut longer = tree.clone();
    longer["leaves"].as_array_mut().unwrap().push(json!(hex(&[9; 32])));
    assert!(of(l.policy(None), &alice, &longer).contains("not one that the issuer signed"));
    let mut later = tree.clone();
    later["era"] = json!("41");
    assert!(of(l.policy(None), &alice, &later).contains("not one that the issuer signed"));
    // Words of the site that would not be read as they are.
    let mut vote = faucet(l.policy(None), alice.clone(), tree.clone(), 9, [1; 32]);
    vote["present"]["act"] = json!({ "vote": { "poll": "1", "choice": "0", "question": "Which?", "option": "yes\nAge: stays on this device" } });
    assert!(refused(&vote).contains("line of plain text"));
}

/// A shielded account with notes of this wallet, of 5, 3 and 2 SOL and 900 of asset 7, among others', and sets of depth 6 in which all are clean
/// but those at `not_clean`.
fn shielded(not_clean: &[usize], bad: &[u64]) -> (Value, SetLists) {
    let to = ask1("address", json!({ "nonce": "1" })).unwrap()["address"].clone();
    let paid = [("0", "5000000000"), ("0", "3000000000"), ("7", "900"), ("0", "2000000000")];
    let records: Vec<Value> = paid.iter().enumerate().map(|(i, (asset, amount))| {
        ask1("pay", json!({ "address": to, "note": { "asset": asset, "amount": amount }, "random": hex(&[40 + i as u8; 32]) })).unwrap()
    }).collect();
    let mut leaves: Vec<Value> = (0..6).map(|i| json!(hex(&[i + 1; 32]))).collect();
    leaves.extend(records.iter().map(|r| r["commitment"].clone()));
    let clean = leaves.iter().enumerate().filter(|l| !not_clean.contains(&l.0)).map(|(i, l)| (i as u64, h32(l))).collect();
    let of = json!({ "account": hex(&[0xc5; 32]), "asset": "7", "pool": hex(&[&[0xb0; 32][..], &[0; 18]].concat()), "slack": ["4096", "4096"], "floor": "1000", "epochSlots": "16",
        "exit": { "verifier": hex(&[0xe5; 32]), "key": hex(&[0xe6; 32]), "tier": "1", "legs": false }, "profile": "everyday80", "leaves": leaves, "spent": [], "records": records });
    (of, SetLists { depth: 6, clean, bad: bad.to_vec() })
}

fn written(s: &SetLists) -> Value {
    json!({ "depth": s.depth, "clean": s.clean.iter().map(|(at, cm)| json!([at.to_string(), hex(cm)])).collect::<Vec<_>>(), "bad": s.bad.iter().map(u64::to_string).collect::<Vec<_>>() })
}

#[test]
fn a_reader_learns_that_a_note_is_innocent_and_not_which() {
    open(&mut [7; 32]);
    let (of, sets) = shielded(&[9], &[8]);
    let (clean, bad) = trees(&sets).unwrap();
    let notes = ask1("disclosable", json!({ "of": of, "pins": pins(), "sets": written(&sets) })).unwrap();
    let innocent: Vec<_> = notes.as_array().unwrap().iter().map(|n| (n["leafIndex"].as_str().unwrap(), n["innocent"].as_bool().unwrap())).collect();
    assert_eq!(innocent, [("6", true), ("7", true), ("8", false), ("9", false)]);
    let of_note = |at: usize| of["leaves"][at].clone();
    let request = |audience: &str, challenge: u8, choices: Vec<(usize, bool)>| {
        json!({ "audience": audience, "challenge": hex(&[challenge; 32]), "expires": "99", "of": of, "sets": written(&sets), "cleanRoot": hex(&clean.root()), "badGapRoot": hex(&bad.root()),
            "choices": choices.iter().map(|(at, opening)| json!({ "commitment": of_note(*at), "opening": opening })).collect::<Vec<_>>() })
    };
    let read = |r: &Value| ask1("discloseReview", json!({ "request": r, "pins": pins() }));
    let made = |r: &Value| {
        let shown = read(r).unwrap()["shown"].clone();
        let mut d = ask1("disclose", json!({ "request": r, "pins": pins(), "shown": shown, "random": hex(&[1; 32]) })).unwrap();
        if let Some(job) = take_job() {
            d["proofs"] = parts(&prove(&job).unwrap()).iter().map(|p| json!(hex(p))).collect();
        }
        d
    };
    /// The reader's whole check: the wallet's module, and then the prover's for each proof.
    fn verify(d: &Value) -> Result<(u64, u64), String> {
        let v = ask1("verifyDisclosure", json!({ "disclosure": d }))?;
        v["checks"].as_array().unwrap().iter().try_for_each(|c| check(&un(c)))?;
        Ok((v["innocent"].as_u64().unwrap(), v["opened"].as_u64().unwrap()))
    }

    let r = request("https://desk.example", 1, vec![(7, false)]);
    let text = text_of(&read(&r).unwrap());
    assert!(text.contains("Learns: that you hold a note of the clean set") && text.contains("no key of this wallet"), "{text}");
    let d = made(&r);
    assert_eq!(verify(&d), Ok((1, 0)));
    // It has no commitment, no owner, no name of the note in its pool, and no key of the wallet.
    let (all, me) = (d.to_string(), ask(json!("account")).unwrap());
    let mine = ask1("scan", json!({ "records": [of["records"][1]], "scope": hex(&[2; 32]) })).unwrap()[0].clone();
    for secret in [&of_note(7), &mine["ownerRoot"], &mine["salt"], &me["pqPublicKey"], &me["publicKey"]] {
        assert!(!all.contains(secret.as_str().unwrap()));
    }
    // Another reader, and this one with another challenge, get other names. The same one with the same gets the same.
    let name = |r: &Value| {
        let shown = read(r).unwrap()["shown"].clone();
        let d = ask1("disclose", json!({ "request": r, "pins": pins(), "shown": shown, "random": hex(&[2; 32]) })).unwrap();
        drop(take_job());
        d["statement"]["names"][0].clone()
    };
    assert_eq!(name(&r), d["statement"]["names"][0]);
    assert_ne!(name(&request("https://other.example", 1, vec![(7, false)])), name(&r));
    assert_ne!(name(&request("https://desk.example", 2, vec![(7, false)])), name(&r));

    // A reader refuses it shown on by another site, for another time, by other sets or another tree, and of another note's name.
    for (at, v) in [
        ("audience", json!("https://other.example")), ("challenge", json!(hex(&[2; 32]))), ("expires", json!("100")), ("anchor", json!(hex(&[3; 32]))), ("cleanRoot", json!(hex(&[3; 32]))),
        ("badGapRoot", json!(hex(&[3; 32]))), ("names", json!([hex(&[3; 32])])),
    ] {
        let mut other = d.clone();
        other["statement"][at] = v;
        assert!(verify(&other).is_err(), "{at}");
    }
    let mut twice = d.clone();
    twice["proofs"] = json!([d["proofs"][0], d["proofs"][0]]);
    twice["statement"]["names"] = json!([d["statement"]["names"][0], d["statement"]["names"][0]]);
    assert!(verify(&twice).unwrap_err().contains("one proof for each note"), "one note does not count for two");
    let mut bare = d.clone();
    bare["proofs"] = json!([]);
    assert!(verify(&bare).is_err());

    // A deposit in the bad set and one that is not in the clean set are not shown innocent. They can be opened.
    for at in [8, 9] {
        assert!(read(&request("https://desk.example", 1, vec![(at, false)])).unwrap_err().contains("not in the clean set"));
    }
    let whole = request("https://desk.example", 1, vec![(9, true)]);
    assert!(text_of(&read(&whole).unwrap()).contains("this wallet's ML-DSA key"));
    let o = made(&whole);
    assert_eq!((verify(&o), &o["statement"]["openings"][0]["amount"], &o["publicKey"]), (Ok((0, 1)), &json!("2000000000"), &me["pqPublicKey"]));
    let mut richer = o.clone();
    richer["statement"]["openings"][0]["amount"] = json!("3000000000");
    assert!(verify(&richer).unwrap_err().contains("another note"));
    let mut elsewhere = o.clone();
    elsewhere["statement"]["audience"] = json!("https://other.example");
    assert!(verify(&elsewhere).unwrap_err().contains("not of this disclosure"));
    let mut unsigned = o;
    (unsigned["publicKey"], unsigned["signature"]) = (Value::Null, Value::Null);
    assert!(verify(&unsigned).is_err());
    // Nobody else's note, and none twice (enforced on BOTH wallet Request::read AND verifier Disclosure::verify!).
    assert!(read(&request("https://desk.example", 1, vec![(2, true)])).unwrap_err().contains("not an unspent note"));
    assert!(read(&request("https://desk.example", 1, vec![(7, false), (7, true)])).is_err());

    // Verifier Tooth A: forged phantom Opening not in `s.anchor` (with recomputed commitment & valid attacker signature) MUST fail `verify`.
    {
        use dreggference_wire::pool5::DrgPool5Note;
        let phantom_note = DrgPool5Note::standard([0; 32], u64::MAX, [0xAA; 32], [0xBB; 24]);
        let mut phantom = made(&request("https://desk.example", 1, vec![(9, true)]));
        phantom["statement"]["openings"][0]["commitment"] = json!(hex(&phantom_note.commitment()));
        phantom["statement"]["openings"][0]["amount"] = json!(u64::MAX.to_string());
        phantom["statement"]["openings"][0]["ownerRoot"] = json!(hex(&[0xAA; 32]));
        phantom["statement"]["openings"][0]["salt"] = json!(hex(&[0xBB; 24]));
        assert!(verify(&phantom).is_err(), "phantom note opening outside anchor must fail verification");
    }

    // Verifier Tooth B & C: counting the same note (leaf 7) once as `innocent` (`names[0]`) and once as `opened` (`openings[0]`) MUST fail `verify`!
    {
        let d_inno = made(&request("https://desk.example", 1, vec![(7, false)]));
        let d_open = made(&request("https://desk.example", 1, vec![(7, true)]));
        assert_eq!(d_inno["statement"]["names"][0], d_open["statement"]["openings"][0]["name"], "reader_scope name must match across modes");
        let mut double_count = d_open.clone();
        double_count["statement"]["names"] = d_inno["statement"]["names"].clone();
        double_count["proofs"] = json!([d_inno["proofs"][0], d_open["proofs"][0]]);
        assert!(verify(&double_count).is_err(), "same note cannot be counted as both innocent and opened");
    }
}

#[test]
fn a_prover_refuses_what_is_no_job_and_sets_that_do_not_take_the_note() {
    use solana2_wallet::engine::credentials::{HeldNotes, Presenting};
    open(&mut [7; 32]);
    let mut l = everybody();
    let request = faucet(l.policy(None), l.credential(1, ALICE, 0xA11CE), l.tree(), 9, [1; 32]);
    authorize(&request, &review(&request)["shown"], 1).unwrap();
    let job = take_job().unwrap();
    assert!(prove(&job[..job.len() - 1]).is_err() && prove(&[&job[..], &[0]].concat()).is_err() && prove(b"SSQPRES1").is_err());
    let mut p = Presenting::from_bytes(&job).unwrap();
    p.entropy = [0; 32];
    assert!(prove(&p.to_bytes()).is_err(), "a proof without randomness hides nothing");
    // A credential whose path is of another list than its attestation.
    let mut p = Presenting::from_bytes(&job).unwrap();
    p.credential.path[2].children[3][0] ^= 1;
    assert!(prove(&p.to_bytes()).is_err());
    // The prover makes the sets' trees itself.
    let (of, sets) = shielded(&[], &[]);
    let r = json!({ "audience": "https://desk.example", "challenge": hex(&[1; 32]), "expires": "99", "of": of, "sets": written(&sets), "cleanRoot": hex(&[1; 32]), "badGapRoot": hex(&[1; 32]),
        "choices": [{ "commitment": of["leaves"][7], "opening": false }] });
    let shown = ask1("discloseReview", json!({ "request": r, "pins": pins() })).unwrap()["shown"].clone();
    ask1("disclose", json!({ "request": r, "pins": pins(), "shown": shown, "random": hex(&[1; 32]) })).unwrap();
    let mut h = HeldNotes::from_bytes(&take_job().unwrap()).unwrap();
    h.sets.bad = vec![7];
    assert!(prove(&h.to_bytes().unwrap()).unwrap_err().contains("bad set"));
    (h.sets.bad, h.sets.clean) = (vec![], vec![]);
    assert!(prove(&h.to_bytes().unwrap()).unwrap_err().contains("clean set"));
    let c = HeldCheck { profile: h.notes[0].profile, depth: 6, sets: solana2_wallet::engine::credentials::Sets { clean_root: [0; 32], bad_gap_root: [0; 32] }, scope: [0; 32], anchor: [0; 32], memo: [1; 32], name: [0; 32], innocence: vec![0; 40], mode: 2 };
    assert!(check(&c.to_bytes()).is_err() && Innocence::from_bytes(&[]).is_none());
}

#[test]
fn credentials_are_sealed_under_a_key_of_this_wallet() {
    open(&mut [7; 32]);
    let key = ask(json!("storeKey")).unwrap();
    open(&mut [8; 32]);
    assert_ne!(ask(json!("storeKey")).unwrap(), key);
}

#[test]
fn bound_account_present_emits_common128_machine_admission_without_leaking_secrets() {
    open(&mut [7; 32]);
    let mut l = everybody();
    let (tree, alice) = (l.tree(), l.credential(1, ALICE, 0xA11CE));
    let door_acct = [0xCD; 32];
    let vote_req = json!({
        "present": {
            "policy": l.policy(None),
            "act": { "vote": { "poll": "1", "choice": "0", "question": "Q?", "option": "Opt 0" } },
            "credential": alice,
            "tree": tree,
            "boundAccount": hex(&door_acct),
        }
    });
    let (bytes, told) = proved(&vote_req, 9);
    let a = Admission::from_bytes(&bytes).expect("SQAD2 Common128 machine admission");
    let pres = a.presentation.uniform_blind_machine().expect("Common128 machine presentation");
    assert!(a.presentation.uniform_blind().is_none());
    let scope = scope_id(&VENUE, b"poll", 1);
    assert_eq!((h32(&told["scope"]), h32(&told["subject"])), (scope, vote_subject(1, 0)));
    assert_eq!((pres.statement.scope, pres.statement.scope_tag), (scope, h32(&told["tag"])));
    for secret in [&ALICE[5].to_le_bytes()[..], &blind(0xA11CE)[0].to_le_bytes(), &l.leaves[1]] {
        assert!(!has(&bytes, secret) && !told.to_string().contains(&hex(secret)));
    }
}

#[test]
fn payword_open_stream_and_settle_roundtrip_and_refusals() {
    use solana2_prover::shielded_payword::{PayWordSettlement, payword_binding};
    use solana2_prover::shielded_spend::Spend;
    open(&mut [7; 32]);
    let (mut of, _) = shielded(&[], &[]);
    of["exit"]["legs"] = json!(true);
    open(&mut [8; 32]);
    let payee = ask1("address", json!({ "nonce": "9002" })).unwrap();
    let payee_owner_root = payee["ownerRoot"].as_str().unwrap().to_string();

    open(&mut [7; 32]);
    // 1. Open DRGPAYW/v1 tab (deposit 800_000, 16 macro-ticks x 50_000, expiry slot 100)
    let open_req = json!({
        "payWordOpen": {
            "of": of,
            "asset": "0",
            "deposit": "800000",
            "maxTicks": "16",
            "unitPrice": "50000",
            "expirySlot": "100",
            "payeeOwnerRoot": payee_owner_root,
            "refundNonce": "9001",
        }
    });
    let (open_proof_bytes, open_pub) = proved(&open_req, 11);
    let open_spend = Spend::from_bytes(&open_proof_bytes).unwrap();
    assert_eq!(open_spend.made[0], h32(&open_pub["channelCommitment"]));

    // 2. Append opened notes into `of["leaves"]` to simulate confirmed open
    let chan_leaf = of["leaves"].as_array().unwrap().len();
    for cm in open_spend.made {
        of["leaves"].as_array_mut().unwrap().push(json!(hex(&cm)));
    }

    assert!(open_pub.get("paySeed").is_none());
    let pay_root = open_pub["payRoot"].as_str().unwrap();
    let settle_req = |k: u64, frame: Option<&str>, slot: u64, auth_nonce: u64| json!({
        "payWordSettle": {
            "of": of,
            "leafIndex": chan_leaf.to_string(),
            "asset": "0",
            "deposit": "800000",
            "saltIn": open_pub["saltIn"],
            "chanSecret": open_pub["chanSecret"],
            "payRoot": pay_root,
            "maxTicks": "16",
            "unitPrice": "50000",
            "expirySlot": "100",
            "payeeOwnerRoot": payee_owner_root,
            "payerRefundOwnerRoot": open_pub["payerRefundOwner"],
            "k": k.to_string(),
            "frame": frame,
            "refundAddress": open_pub["refundAddress"],
            "refundCoins": open_pub["refundCoins"],
            "currentSlot": slot.to_string(),
            "authNonce": auth_nonce.to_string(),
        }
    });

    let tick_req = json!({"payWordTick": settle_req(5, None, 50, 9001)["payWordSettle"]});
    let shown = review(&tick_req);
    assert_eq!(shown["refused"], Value::Null, "{shown}");
    let more = json!({"payWordTick": settle_req(6, None, 50, 9001)["payWordSettle"]});
    assert!(authorize(&more, &shown["shown"], 11).is_err());
    let tick = authorize(&tick_req, &shown["shown"], 11).unwrap();
    assert!(take_job().is_none());
    assert_eq!(&un(&tick["frame"])[..8], b"DTIK0001");
    let tick5 = tick["frame"].as_str();
    let mut forged = un(&tick["frame"]);
    forged[40] ^= 1;
    assert!(refused(&settle_req(5, Some(&hex(&forged)), 50, 9002)).contains("preimage"));

    // Negative controls (PW-2 / PW-3):
    // (a) Forged tick index k = 6 with tick 5 preimage refused
    assert!(refused(&settle_req(6, tick5, 50, 9002)).contains("preimage"));
    // (b) Payer (nonce 9001) attempting tick close k = 5 refused
    assert!(refused(&settle_req(5, tick5, 50, 9001)).contains("authorized settler"));
    // (c) Payee (nonce 9002) attempting refund k = 0 refused
    assert!(refused(&settle_req(0, None, 100, 9002)).contains("authorized settler"));
    // (d) Premature payer refund (slot 99 < expiry 100) refused
    assert!(refused(&settle_req(0, None, 99, 9001)).contains("expired"));

    open(&mut [8; 32]);
    // Positive 1: Payee proves k = 5 tick settlement via `prover-wasm` (`SSQPWST1`) and verifies cleanly!
    let (settle_bytes, settle_pub) = proved(&settle_req(5, tick5, 50, 9002), 12);
    let settled = PayWordSettlement::from_bytes(&settle_bytes).unwrap();
    let scope = h32(&ask1("noteScope", json!({ "of": of, "pins": pins() })).unwrap());
    assert!(settled.check_at(&scope, &payword_binding(&scope), 50, dsig_binfield::BinZkProfile::Everyday80, true).is_ok());
    assert_eq!(settled.settle_mode, 0);
    assert!(settled.check_at(&[0; 32], &payword_binding(&[0; 32]), 50, dsig_binfield::BinZkProfile::Everyday80, true).is_err());
    assert_eq!(settled.payee_proceeds_cm, h32(&settle_pub["payeeCommitment"]));
    assert_eq!(settled.payer_refund_cm, h32(&settle_pub["refundCommitment"]));

    let mut closed = of.clone();
    for (name, amount) in [("payeeRecord", "250000"), ("refundRecord", "550000")] {
        if name == "refundRecord" { open(&mut [7; 32]); }
        let mut record = settle_pub[name].clone();
        record["leafIndex"] = json!(closed["leaves"].as_array().unwrap().len().to_string());
        closed["leaves"].as_array_mut().unwrap().push(record["commitment"].clone());
        closed["records"].as_array_mut().unwrap().push(record.clone());
        let notes = ask1("holdings", json!({"of": closed, "pins": pins()})).unwrap();
        assert!(notes.as_array().unwrap().iter().any(|n| n["commitment"] == record["commitment"] && n["amount"] == amount));
    }
    // Positive 2: Payer proves unilateral expiry refund (k = 0, slot 100 == expiry 100) via `SSQPWST1`!
    let (refund_bytes, refund_pub) = proved(&settle_req(0, None, 100, 9001), 13);
    let refunded = PayWordSettlement::from_bytes(&refund_bytes).unwrap();
    assert_eq!(refunded.settle_mode, 1);
    assert_eq!(refunded.nullifier, settled.nullifier);
    assert_eq!(refunded.payee_proceeds_cm, [0u8; 32]);
    assert_eq!(refunded.payer_refund_cm, h32(&refund_pub["refundCommitment"]));
    assert!(refunded.check_at(&scope, &payword_binding(&scope), 99, dsig_binfield::BinZkProfile::Everyday80, true).is_err());
    assert!(refunded.check_at(&scope, &payword_binding(&scope), 100, dsig_binfield::BinZkProfile::Everyday80, true).is_ok());
}

#[test]
fn masp_private_payment_preserves_asset_and_change() {
    use solana2_wallet::engine::shielded_note::{Job, note_asset, renew_binding};
    open(&mut [7; 32]);
    let (mut of, _) = shielded(&[], &[]);
    of["asset"] = json!("0");
    of["exit"] = Value::Null;
    let to = ask1("address", json!({ "nonce": "99" })).unwrap()["address"].clone();
    let request = |id: &str, amount: &str| json!({
        "shieldedPay": { "of": of, "asset": id, "lamports": amount, "to": to }
    });
    // Several billion lamports are also in the pool. They cannot make up a shortfall.
    refused(&request("7", "901"));
    refused(&request("8", "100"));
    let pay = request("7", "650");
    let shown = review(&pay);
    let posted = authorize(&pay, &shown["shown"], 41).unwrap();
    let raw = take_job().expect("recursive renewal");
    assert_eq!(&raw[..8], b"SSQZKU11");
    let job = Job::from_bytes(&[b"SSQSPND1\0".as_slice(), &raw[8..]].concat()).unwrap();
    let work = job.spending;
    let proof = solana2_prover::shielded_spend::Spend::from_bytes(&prove(&raw).unwrap()).unwrap();
    proof.check_machine(&work.scope, (&[0; 32], 0), &renew_binding(&work.scope)).unwrap();
    assert!(proof.check_machine(&[0; 32], (&[0; 32], 0), &renew_binding(&work.scope)).is_err());
    assert_eq!(work.binding, renew_binding(&work.scope));
    assert_eq!(work.owned.note.asset_id, note_asset(7));
    assert_eq!(work.out, 0);
    assert_eq!(work.made[0].amount, 650);
    assert_eq!(work.made[1].amount, 250);
    assert!(work.made[..2].iter().all(|n| n.asset_id == note_asset(7)));
    assert_eq!(h32(&posted["payout"]["commitment"]), work.made[0].commitment());
    assert_eq!(h32(&posted["change"]["commitment"]), work.made[1].commitment());
}
