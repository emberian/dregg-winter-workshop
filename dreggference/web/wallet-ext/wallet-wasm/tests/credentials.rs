// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials and disclosures from end to end: the wallet reads a request, the prover (`prover-wasm`) makes the proofs of the job that
//! the wallet leaves, and what comes out is checked as its receiver does.

use serde_json::{Value, json};
use solana2_prover::credentials::{Admission, Innocence, SetLists, trees};
use solana2_prover::shielded_spend::Spend;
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
fn a_gated_swap_is_proved_with_its_admission_and_of_a_note_the_venue_takes() {
    open(&mut [7; 32]);
    let mut l = everybody();
    let (tree, alice) = (l.tree(), l.credential(1, ALICE, 0xA11CE));
    // The least note that is enough, of 3 SOL at 7, is bad, so the one of 5 SOL at 6 is taken.
    let (of, sets) = shielded(&[], &[7]);
    let swap = |sets: Option<&SetLists>, credential: &Value| {
        json!({ "submitFlowOrder": { "of": of, "useKeeper": true, "sell": false, "amount": "2500000000", "least": "400", "until": "99",
            "gate": { "policy": l.policy(Some(6)), "credential": credential, "tree": tree, "sets": sets.map(written) } } })
    };
    let request = swap(Some(&sets), &alice);
    let text = text_of(&review(&request));
    for says in ["a note of 5 SOL", "Age: proved to be from 18 to 150", "Region: shown as it is: 756", "No credential-specific tag is shared for this trade", "clean set and outside its bad set"] {
        assert!(text.contains(says), "{says}: {text}");
    }
    let (out, told) = proved(&request, 5);
    let out = parts(&out);
    assert_eq!(out.len(), 3);
    assert!(solana2_prover::flow_admit::FlowAdmissionProof::from_bytes(&out[2]).is_some());
    let (spend, a) = (Spend::from_bytes(&out[0]).unwrap(), Admission::from_bytes(&out[1]).unwrap());
    assert_eq!((spend.nullifiers[0], spend.anchor), (h32(&told["nullifier"]), h32(&told["root"])));
    let p = a.presentation.uniform_blind().expect("of the venue's own issuer");
    let (st, i) = (p.statement, a.innocence.as_ref().expect("the venue asks for it"));
    assert_eq!((i.ownership.nf0, i.ownership.nf1), (spend.nullifiers[0], spend.nullifiers[1]));
    assert_eq!((st.scope, st.scope_tag, st.disclosed_attrs), ([0; 32], [0; 32], [0, 756, 1, 0, 0, 0]));
    let (clean, bad) = trees(&sets).unwrap();
    let roots = solana2_prover::credentials::Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    let check = |roots: &_, memo: &_| i.check_held(6, roots, &i.ownership.pool_scope, &spend.anchor, memo, p.profile);
    assert_eq!(check(&roots, &st.bus_port_commit), Ok(spend.nullifiers[0]));
    assert!(check(&roots, &[9; 32]).is_err(), "it names this credential");
    assert!(check(&solana2_prover::credentials::Sets { bad_gap_root: [9; 32], ..roots }, &st.bus_port_commit).is_err());
    // Nobody is told which note: neither its commitment nor what opens it is in what leaves.
    let commitment = un(&of["leaves"][6]);
    assert!(!has(&out[0], &commitment) && !has(&out[1], &commitment) && !told.to_string().contains(&hex(&commitment)));

    // What a venue does not take is refused before a proof.
    let (_, none) = shielded(&[6, 7], &[]);
    assert!(refused(&swap(Some(&none), &alice)).contains("not in the venue's clean set"));
    let (_, both) = shielded(&[], &[6, 7]);
    assert!(refused(&swap(Some(&both), &alice)).contains("in its bad one"));
    assert!(refused(&swap(None, &alice)).contains("no sets of that depth"));
    assert!(refused(&swap(Some(&sets), &l.credential(2, CHILD, 0xC41D))).contains("age from 18 to 150"));
    // An offer that waits is taken back with the credential, so that the new note is as clean as the old one, if that one is.
    let renew = |sets: &SetLists| {
        let mut r = swap(Some(sets), &alice);
        let gate = r["submitFlowOrder"]["gate"].take();
        json!({ "shieldedRenew": { "of": of, "nullifier": told["nullifier"], "gate": gate } })
    };
    assert!(text_of(&review(&renew(&sets))).contains("Region: shown as it is: 756"));
    assert!(refused(&renew(&none)).contains("not in the venue's clean set"));
    // Two-input merge via shieldedRenew with a gate proves innocence for both merged notes,
    // and refuses when fewer than two clean notes exist in the venue's clean set.
    let gated_merge = |sets: &SetLists| {
        let mut r = swap(Some(sets), &alice);
        let gate = r["submitFlowOrder"]["gate"].take();
        json!({ "shieldedRenew": { "of": of, "asset": "0", "gate": gate } })
    };
    let gm = review(&gated_merge(&sets));
    assert_eq!(gm["refused"], Value::Null, "{gm}");
    assert!(text_of(&gm).contains("Merges: 2 notes into") && text_of(&gm).contains("Region: shown as it is: 756"), "{}", text_of(&gm));
    let gs = authorize(&gated_merge(&sets), &gm["shown"], 5).unwrap();
    assert!(gs["nullifier"].is_string() && gs["secondNullifier"].is_string() && gs["nullifier"] != gs["secondNullifier"]);
    let gjob = take_job().expect("gated 2-in renew job");
    let gproved = parts(&prove(&gjob).unwrap());
    assert_eq!(gproved.len(), 2, "gated 2-in renew emits both spend and admission proofs");
    let (_, one_clean) = shielded(&[7, 9], &[]);
    assert!(refused(&gated_merge(&one_clean)).contains("at least 2 unspent notes"));
    // With no venue the same swap takes the note of 3 SOL, and what was shown with one does not approve it.
    let mut plain = request.clone();
    plain["submitFlowOrder"].as_object_mut().unwrap().remove("gate");
    assert!(text_of(&review(&plain)).contains("a note of 3 SOL"));
    assert!(authorize(&plain, &review(&request)["shown"], 1).unwrap_err().contains("not the one that was shown"));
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
fn two_input_gated_spend_proves_innocence_for_both_inputs() {
    open(&mut [7; 32]);
    let mut l = everybody();
    let (tree, alice) = (l.tree(), l.credential(1, ALICE, 0xA11CE));
    // Mark the 5 SOL note (leaf 6) bad so the 4 SOL swap must pair 3 SOL (leaf 7) + 2 SOL (leaf 9).
    let (of, sets) = shielded(&[], &[6]);
    let req = |sets: &SetLists| {
        json!({ "submitFlowOrder": { "of": of, "useKeeper": true, "sell": false, "amount": "4000000000", "least": "400", "until": "99",
            "gate": { "policy": l.policy(Some(6)), "credential": alice, "tree": tree, "sets": written(sets) } } })
    };
    let request = req(&sets);
    let text = text_of(&review(&request));
    assert!(text.contains("two notes of"), "{text}");
    let (out, told) = proved(&request, 9);
    let out = parts(&out);
    assert_eq!(out.len(), 3);
    assert!(solana2_prover::flow_admit::FlowAdmissionProof::from_bytes(&out[2]).is_some());
    let (spend, a) = (Spend::from_bytes(&out[0]).unwrap(), Admission::from_bytes(&out[1]).unwrap());
    assert_eq!(spend.nullifiers[0], h32(&told["nullifier"]));
    assert_eq!(spend.nullifiers[1], h32(&told["secondNullifier"]));
    let p = a.presentation.uniform_blind().expect("uniform blind");
    let (st, i) = (p.statement, a.innocence.as_ref().expect("innocence"));
    assert_eq!((i.ownership.nf0, i.ownership.nf1), (spend.nullifiers[0], spend.nullifiers[1]));
    let (clean, bad) = trees(&sets).unwrap();
    let roots = solana2_prover::credentials::Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    assert_eq!(i.check_held(6, &roots, &i.ownership.pool_scope, &spend.anchor, &st.bus_port_commit, p.profile), Ok(spend.nullifiers[0]));

    // Marking the second note (leaf 9) bad too leaves only 3 SOL clean, so 4 SOL is refused before proving.
    let (_, bad_second) = shielded(&[], &[6, 9]);
    assert!(refused(&req(&bad_second)).contains("in its bad one"));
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
