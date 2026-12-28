// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana_squared::credentials`: a credential opens a venue's door and says nothing else, a spent note is shown innocent without
//! saying which, and a credential acts once in a scope, from whatever address.

mod issuers;

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use panzk_zkvm::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree, PoiMode};
use panzk_zkvm::solana_squared::credentials::{
    Admission, Credential, CredentialPolicy, DovetailPolicy, Innocence, Issuer, MergeAdmission, Presentation, Refused, ScopedActionBook, Sets,
    StandardPolicy, Standing, UNLINKABLE_TRADE_SCOPE, Venue, admission_for_merge, admission_for_spend, admit_merge, admit_spend, claim, present,
    scope_id,
};
use panzk_zkvm::solana_squared::shielded_note::{Consolidating, Owned, Spending, consolidate_binding, note_asset, owner_of};
use panzk_zkvm::standard_vc::{self, Format, HolderMessage, Pending};
use panzk_zkvm::uniform_blind_vc::{IssuerEraHeartbeat, vc_hold};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const SCHEMA: u64 = 7;
/// The attributes of the schema: age, region, humanity, accreditation, and two the venue never asks for.
const ADULT_HERE: [u64; 6] = [34, 756, 1, 0, 0xDEAD_BEEF, 0x5EC2_E7];

/// A venue for adults of region 756 who are people.
fn policy(issuer: &Issuer, association: Option<usize>) -> CredentialPolicy {
    CredentialPolicy {
        venue: [0x5A; 32],
        issuer: issuer.key(),
        schema_id: SCHEMA,
        must_show: 0b110,
        shown: [0, 756, 1, 0, 0, 0],
        range: (18, 150),
        association,
        profile: E80,
    }
}

fn enrolled(issuer: &mut Issuer, attrs: [u64; 6], blind: u64) -> Credential {
    let blind = [blind, blind ^ 0x1111, blind.rotate_left(17)];
    let slot = issuer.enroll(attrs, vc_hold(&blind)).unwrap();
    assert_eq!(issuer.credential(slot, [1, 2, 3]).unwrap(), None, "to anybody else it is nobody's");
    issuer.credential(slot, blind).unwrap().unwrap()
}

fn standing<'a>(heartbeats: &'a [IssuerEraHeartbeat], issuer: &'a Issuer, sets: Option<Sets>) -> Standing<'a> {
    Standing { heartbeats, wheel: None, era: issuer.era(), slot: 1_000, sets }
}

fn shown(p: &CredentialPolicy, c: &Credential, kind: &[u8], window: u64, subject: &[u8; 32], seed: u8) -> Admission {
    let presentation = present(p, c, &scope_id(&p.venue, kind, window), subject, None, [seed; 32]).unwrap();
    Admission { presentation: Presentation::UniformBlind(presentation), innocence: None }
}

#[test]
fn a_credential_acts_once_in_a_scope_from_any_address_and_says_nothing_else() {
    let mut issuer = Issuer::new([3; 32], SCHEMA, 40).unwrap();
    let p = policy(&issuer, None);
    let venue = Venue::from(p.clone());
    let alice = enrolled(&mut issuer, ADULT_HERE, 0xA11CE);
    let child = enrolled(&mut issuer, [17, 756, 1, 0, 0, 0], 0xC41D);
    let abroad = enrolled(&mut issuer, [40, 840, 1, 0, 0, 0], 0xAB0AD);
    // Each credential is of the tree as it was when its holder came, and the issuer's last word is of the tree with all three.
    let [alice, child, abroad] = [alice, child, abroad].map(|c| issuer.credential(c.slot, c.blind).unwrap().unwrap());
    let heartbeats = [issuer.word().unwrap().1];
    let s = standing(&heartbeats, &issuer, None);
    let mut book = ScopedActionBook::default();
    let (to_alice, to_mallory) = ([0xA1; 32], [0xE7; 32]);

    // The faucet of day 9 pays whoever Alice names.
    let a = shown(&p, &alice, b"faucet", 9, &to_alice, 1);
    let st = a.presentation.uniform_blind().unwrap().statement;
    let took = claim(&venue, &s, &mut book, b"faucet", 9, &to_alice, &a).unwrap();
    assert_eq!(took.tag, alice.tag(&scope_id(&p.venue, b"faucet", 9)));
    // What the receiver saw of her: the region and that she is a person, as the venue asks, and a zero for everything else.
    assert_eq!((st.disclose_mask, st.disclosed_attrs), (0b110, [0, 756, 1, 0, 0, 0]));
    assert_eq!((st.range_lo, st.range_hi), p.range);
    // The same bytes carry it.
    let again = Admission::from_bytes(&a.to_bytes().unwrap()).unwrap();
    assert_eq!(again.presentation, a.presentation);

    // A second payment that day, to another address and by another proof, is the same credential's.
    let b = shown(&p, &alice, b"faucet", 9, &to_mallory, 2);
    let refused = claim(&venue, &s, &mut book, b"faucet", 9, &to_mallory, &b).unwrap_err();
    assert_eq!((refused.clone(), refused.to_string()), (Refused::AlreadyActed, "This credential has already acted in this scope".to_string()));
    // Nor does the first proof pay somebody else: it is bound to whom it named.
    let mut other = ScopedActionBook::default();
    assert!(matches!(claim(&venue, &s, &mut other, b"faucet", 9, &to_mallory, &a), Err(Refused::Credential(_))));
    // Day 10 and a poll are other scopes: she acts in each, under tags that have nothing in common with the first.
    let day10 = claim(&venue, &s, &mut book, b"faucet", 10, &to_alice, &shown(&p, &alice, b"faucet", 10, &to_alice, 3)).unwrap();
    let poll = claim(&venue, &s, &mut book, b"poll", 1, &[1; 32], &shown(&p, &alice, b"poll", 1, &[1; 32], 4)).unwrap();
    assert!(took.tag != day10.tag && took.tag != poll.tag && day10.tag != poll.tag);
    assert_eq!(book.count(&scope_id(&p.venue, b"faucet", 9)), 1);
    assert_eq!(ScopedActionBook::from_bytes(&book.to_bytes()), Some(book.clone()));

    // A child has no proof of the venue's age, and proving its own is refused.
    assert!(present(&p, &child, &scope_id(&p.venue, b"faucet", 9), &[0; 32], None, [5; 32]).unwrap_err().contains("first attribute"));
    let lax = CredentialPolicy { range: (0, 150), ..p.clone() };
    let c = shown(&lax, &child, b"faucet", 9, &[0xC4; 32], 6);
    assert_eq!(claim(&venue, &s, &mut book, b"faucet", 9, &[0xC4; 32], &c), Err(Refused::Range));
    // Somebody of another region cannot show this one.
    let elsewhere = CredentialPolicy { shown: [0, 840, 1, 0, 0, 0], ..p.clone() };
    let d = shown(&elsewhere, &abroad, b"faucet", 9, &[0xAB; 32], 7);
    assert_eq!(claim(&venue, &s, &mut book, b"faucet", 9, &[0xAB; 32], &d), Err(Refused::Attribute(1)));

    // The issuer revokes Alice for day 11 before she comes.
    let e = shown(&p, &alice, b"faucet", 11, &to_alice, 8);
    issuer.revoke(alice.slot).unwrap();
    let without = [issuer.word().unwrap().1];
    let s = standing(&without, &issuer, None);
    assert_eq!(claim(&venue, &s, &mut book, b"faucet", 11, &to_alice, &e), Err(Refused::Stale));
    // In the next era she is in no tree, and a proof against the old one is stale.
    issuer.advance(41).unwrap();
    assert_eq!((issuer.enrolled(), issuer.credential(alice.slot, alice.blind).unwrap()), (2, None));
    let later = [issuer.word().unwrap().1];
    let s = standing(&later, &issuer, None);
    let f = shown(&p, &alice, b"faucet", 12, &to_alice, 9);
    assert_eq!(claim(&venue, &s, &mut book, b"faucet", 12, &to_alice, &f), Err(Refused::Stale));
}

#[test]
fn a_gated_spend_shows_its_note_innocent_without_saying_which() {
    let mut issuer = Issuer::new([4; 32], SCHEMA, 40).unwrap();
    let p = policy(&issuer, Some(6));
    let venue = Venue::from(p.clone());
    let alice = enrolled(&mut issuer, ADULT_HERE, 0xA11CE);
    let heartbeats = [issuer.word().unwrap().1];

    // A shielded account's tree with notes of several people; Alice's is the fourth.
    let (pool_scope, asset) = ([0x77; 32], note_asset(0));
    let (key, guard) = ([0x51; 32], [0x62; 32]);
    let mine = DrgPool5Note::standard(asset, 5_000, owner_of(&key, &guard), [9; 24]);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (mut clean, mut bad) = (CleanAssociationTree::new(6).unwrap(), BadDepositGapTree::new(6).unwrap());
    let mut at = 0;
    for i in 0..6u8 {
        let cm = if i == 3 { mine.commitment() } else { DrgPool5Note::standard(asset, 100, [i; 32], [i; 24]).commitment() };
        let (place, _) = tree.insert(cm).unwrap();
        clean.insert_clean(place.into(), cm).unwrap();
        if i == 3 {
            at = place;
        }
    }
    bad.sanction_deposit(1).unwrap();
    let owned = Owned { note: mine, key, guard };
    let made = [
        DrgPool5Note::standard(asset, 4_000, [0xB0; 32], [1; 24]),
        DrgPool5Note::standard(asset, 1_000, mine.owner_root, [2; 24]),
        DrgPool5Note::standard(asset, 0, mine.owner_root, [3; 24]),
    ];
    let spending = Spending::new(pool_scope, [0xB1; 32], &owned, at, &tree, made, 0).unwrap();
    let seed = [0x5E; 32];
    let spend = spending.prove(E80, seed).unwrap();

    let sets = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    let s = standing(&heartbeats, &issuer, Some(sets));
    let a = admission_for_spend(&p, &alice, 40, &spending, seed, Some((&clean, &bad)), [0xE1; 32]).unwrap();
    let took = admit_spend(&venue, &s, &pool_scope, &spend, &a).unwrap();
    assert_eq!(took.tag, UNLINKABLE_TRADE_SCOPE);
    assert_eq!(a.presentation.outputs().0, UNLINKABLE_TRADE_SCOPE);
    assert_ne!(took.port, [0; 32]);
    // What was handed in has neither the note's place nor its commitment.
    let bytes = a.to_bytes().unwrap();
    let has = |needle: &[u8]| bytes.windows(needle.len()).any(|w| w == needle);
    assert!(!has(&mine.commitment()) && !has(&mine.owner_root) && has(&spend.nullifiers[0]));
    let again = Admission::from_bytes(&bytes).unwrap();
    assert_eq!(admit_spend(&venue, &s, &pool_scope, &spend, &again), Ok(took));

    // Without the notes' innocence nobody trades here, and another credential's admission is not this spend's.
    let bare = Admission { innocence: None, ..a.clone() };
    assert!(matches!(admit_spend(&venue, &s, &pool_scope, &spend, &bare), Err(Refused::Innocence(_))));
    let bob = enrolled(&mut issuer, [50, 756, 1, 0, 0, 0], 0xB0B);
    let both = [heartbeats[0].clone(), issuer.word().unwrap().1];
    let s2 = standing(&both, &issuer, Some(sets));
    let b = admission_for_spend(&p, &bob, 40, &spending, seed, Some((&clean, &bad)), [0xE2; 32]).unwrap();
    assert!(admit_spend(&venue, &s2, &pool_scope, &spend, &b).is_ok(), "a later tree of the era, beside the earlier one");
    let stolen = Admission { presentation: b.presentation.clone(), innocence: a.innocence.clone() };
    assert_eq!(admit_spend(&venue, &s2, &pool_scope, &spend, &stolen), Err(Refused::Innocence("it does not name this credential")));

    // The publisher finds Alice's deposit bad. What she proved before is by sets that are no longer the venue's, and she has no new proof.
    bad.sanction_deposit(at.into()).unwrap();
    let now = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    let s3 = standing(&heartbeats, &issuer, Some(now));
    assert_eq!(admit_spend(&venue, &s3, &pool_scope, &spend, &a), Err(Refused::Innocence("it is by other sets than the venue's are now")));
    assert!(admission_for_spend(&p, &alice, 40, &spending, seed, Some((&clean, &bad)), [0xE3; 32]).unwrap_err().contains("bad set"));
}

/// A holder shows a reader that a note is in the clean set, or that it is not in the bad one, or both. Each says what it says and no
/// more: a note that is clean and also bad has the first and neither other, one that nobody called clean has the second and neither
/// other, and no proof of one passes for another, whether the reader asks for another or the bytes are relabelled.
#[test]
fn an_innocence_is_of_the_sets_that_its_mode_names() {
    use PoiMode::{BadGapExclusion, Both, CleanInclusion};
    const MODES: [PoiMode; 3] = [CleanInclusion, BadGapExclusion, Both];
    let (reader, memo, asset) = ([0xC1; 32], [0xC2; 32], note_asset(0));
    let (key, guard) = ([0x51; 32], [0x62; 32]);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (mut clean, mut bad) = (CleanAssociationTree::new(6).unwrap(), BadDepositGapTree::new(6).unwrap());
    // Of the three notes the first is clean, the second is clean and bad, and nobody has said anything of the third.
    let notes: [(DrgPool5Note, u32); 3] = std::array::from_fn(|i| {
        let n = DrgPool5Note::standard(asset, 100 + i as u64, owner_of(&key, &guard), [i as u8; 24]);
        let at = tree.insert(n.commitment()).unwrap().0;
        if i < 2 {
            clean.insert_clean(at.into(), n.commitment()).unwrap();
        }
        if i == 1 {
            bad.sanction_deposit(at.into()).unwrap();
        }
        (n, at)
    });
    let sets = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    let root = tree.root();
    let nothing = DrgPool5Note::standard(asset, 0, [0; 32], [0; 24]);
    let held = |i: usize| {
        let owned = Owned { note: notes[i].0, key, guard };
        let made = [DrgPool5Note { amount: notes[i].0.amount, ..nothing }, nothing, nothing];
        Spending::new(reader, memo, &owned, notes[i].1, &tree, made, 0).unwrap()
    };
    let prove = |i: usize, mode| Innocence::prove_mode(&held(i), [0x91; 32], &clean, &bad, &memo, mode, E80, [0x92; 32]);
    let check = |p: &Innocence, sets: &Sets, mode| p.check_held_mode(6, sets, &reader, &root, &memo, mode, E80);

    for (i, can) in [[true, true, true], [true, false, false], [false, true, false]].into_iter().enumerate() {
        for (mode, can) in MODES.into_iter().zip(can) {
            assert_eq!(prove(i, mode).is_ok(), can, "note {i}, {mode:?}");
        }
    }

    for mode in MODES {
        let p = prove(0, mode).unwrap();
        let bytes = p.to_bytes();
        let p = Innocence::from_bytes(&bytes).unwrap();
        assert_eq!(check(&p, &sets, mode), Ok(held(0).nullifier()), "{mode:?}");
        // By another list of the kind that it is about.
        let mut other = sets;
        if mode.requires_clean() { other.clean_root[0] ^= 1 } else { other.bad_gap_root[0] ^= 1 }
        assert!(check(&p, &other, mode).is_err(), "{mode:?}");
        // The bytes without a mode, and then under each other's name.
        let body = bytes.strip_prefix(b"SQPM1").map_or(&bytes[..], |b| &b[1..]);
        for asked in MODES.into_iter().filter(|m| *m != mode) {
            assert!(check(&p, &sets, asked).is_err(), "{mode:?} read as {asked:?}");
            let named = if asked == Both { body.to_vec() } else { [&b"SQPM1"[..], &[asked as u8], body].concat() };
            let named = Innocence::from_bytes(&named).unwrap();
            assert_eq!(check(&named, &sets, asked), Err(Refused::Innocence("the association proof does not verify")), "{mode:?} named {asked:?}");
        }
    }
}

/// The day of the venue: 2026-12-23.
const TODAY: u64 = 20_810;

/// A venue that takes its own issuer's credentials, and an SD-JWT and an mDL of others, each with an adult's date of birth.
fn open_to_all(issuer: &Issuer, state: &issuers::Key, rng: &mut XofRng) -> Venue {
    let standard = |profile, request: standard_vc::Request, until: &str, from: &str| StandardPolicy {
        profile, claims: request.claims, salt: request.salt, until: until.into(), from: Some(from.into()), revoked: Default::default(),
    };
    let ((sp, sr, ..), (mp, mr, ..)) = (issuers::sd_jwt(rng, state, issuers::ADA), issuers::mdl(rng, state, issuers::ADA));
    Venue {
        policy: policy(issuer, None),
        uniform_blind: true,
        sd_jwt: Some(standard(sp, sr, "exp", "iat")),
        mdl: Some(standard(mp, mr, "validUntil", "validFrom")),
        dovetail: None,
    }
}

/// What the holder of a standard credential hands in for `subject` in `scope`.
fn standard(venue: &Venue, format: Format, c: &standard_vc::Credential, key: &issuers::Key, scope: &[u8; 32], subject: &[u8; 32], rng: &mut XofRng) -> Admission {
    let policy = if format == Format::SdJwt { &venue.sd_jwt } else { &venue.mdl }.as_ref().unwrap();
    let request = policy.request(venue, scope, subject, TODAY).unwrap();
    let pending = Pending::new(&policy.profile, &request, c, rng).unwrap();
    let device = HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: TODAY * 86_400 };
    let signature = key.sign(&device.digest(&pending.challenge()).unwrap(), rng);
    let proved = pending.prove(device, &signature, venue.policy.profile, rng).unwrap();
    Admission { presentation: Venue::standard(format, &proved), innocence: None }
}

/// One door takes three kinds of credential. Of each it keeps a tag and a port, and each acts once in a scope, whatever it is and whoever is paid.
#[test]
fn an_sd_jwt_and_an_mdl_come_in_by_the_door_of_the_venues_own_credentials() {
    let mut rng = XofRng::from_seed([9; 32]);
    let (mut issuer, state) = (Issuer::new([3; 32], SCHEMA, TODAY).unwrap(), issuers::Key::new(&mut rng));
    let venue = open_to_all(&issuer, &state, &mut rng);
    let alice = enrolled(&mut issuer, ADULT_HERE, 0xA11CE);
    let heartbeats = [issuer.word().unwrap().1];
    let s = standing(&heartbeats, &issuer, None);
    let mut book = ScopedActionBook::default();
    let scope = scope_id(&venue.policy.venue, b"faucet", 9);
    let (home, elsewhere) = ([0xA1; 32], [0xE7; 32]);
    let (_, _, jwt, jwt_key) = issuers::sd_jwt(&mut rng, &state, issuers::BEA);
    let (_, _, mdl, mdl_key) = issuers::mdl(&mut rng, &state, issuers::BEA);

    let own = shown(&venue.policy, &alice, b"faucet", 9, &home, 1);
    let sd = standard(&venue, Format::SdJwt, &jwt, &jwt_key, &scope, &home, &mut rng);
    let md = standard(&venue, Format::Mdl, &mdl, &mdl_key, &scope, &home, &mut rng);
    let mut took = Vec::new();
    for a in [&own, &sd, &md] {
        let again = Admission::from_bytes(&a.to_bytes().unwrap()).unwrap();
        assert_eq!(again.presentation, a.presentation);
        took.push(claim(&venue, &s, &mut book, b"faucet", 9, &home, &again).unwrap());
    }
    assert_eq!(book.count(&scope), 3);
    assert!(took[0].tag != took[1].tag && took[1].tag != took[2].tag && took[1].port != [0; 32] && took[2].port != [0; 32]);

    // For another address, by another proof: the same credential, and the same tag.
    for (format, c, key) in [(Format::SdJwt, &jwt, &jwt_key), (Format::Mdl, &mdl, &mdl_key)] {
        let b = standard(&venue, format, c, key, &scope, &elsewhere, &mut rng);
        assert_eq!(claim(&venue, &s, &mut book, b"faucet", 9, &elsewhere, &b), Err(Refused::AlreadyActed));
    }
    // A proof is for its address, its kind and a venue that asks what this one asks.
    let mut fresh = ScopedActionBook::default();
    assert!(matches!(claim(&venue, &s, &mut fresh, b"faucet", 9, &elsewhere, &sd), Err(Refused::Credential(_))));
    let Presentation::StandardSdJwt(p) = &sd.presentation else { panic!("an SD-JWT") };
    let as_mdl = Admission { presentation: Presentation::StandardMdl(p.clone()), innocence: None };
    assert!(matches!(claim(&venue, &s, &mut fresh, b"faucet", 9, &home, &as_mdl), Err(Refused::Credential(_))));
    let closed = Venue::from(venue.policy.clone());
    assert_eq!(claim(&closed, &s, &mut fresh, b"faucet", 9, &home, &sd), Err(Refused::Kind));
    let mut tagged = sd.clone();
    if let Presentation::StandardSdJwt(p) = &mut tagged.presentation {
        p.scope_tag[0] ^= 1;
    }
    assert!(matches!(claim(&venue, &s, &mut fresh, b"faucet", 9, &home, &tagged), Err(Refused::Credential(_))), "a tag is not the holder's to choose");
    let mut revoked = venue.clone();
    revoked.sd_jwt.as_mut().unwrap().revoked.insert(took[1].tag);
    assert_eq!(claim(&revoked, &s, &mut fresh, b"faucet", 9, &home, &sd), Err(Refused::Revoked));
    // Past the credential's last day there is nothing to show.
    let late = venue.sd_jwt.as_ref().unwrap().request(&venue, &scope, &home, TODAY + 400).unwrap();
    assert!(Pending::new(&venue.sd_jwt.as_ref().unwrap().profile, &late, &jwt, &mut rng).is_err());
}

#[test]
fn mldsa65_dovetail_credential_presents_in_sub_half_second_and_enforces_sybil_door() {
    use dsig_realcrypto::mldsa65_dovetail::KeyData;
    use dsig_realcrypto::sha256::sha256;
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

    let mut rng = XofRng::from_seed([0x27; 32]);
    let (mut issuer, state) = (Issuer::new([5; 32], SCHEMA, TODAY).unwrap(), issuers::Key::new(&mut rng));
    let heartbeats = [issuer.word().unwrap().1];
    let s = standing(&heartbeats, &issuer, None);

    let pq_sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x7A; 32]));
    let pq_pk = pq_sk.verifying_key().encode().as_slice().to_vec();
    let pq_key = KeyData::new(&pq_pk).unwrap();

    let (mut sp, sr, jwt, jwt_holder_key) = issuers::sd_jwt(&mut rng, &state, issuers::ADA);
    sp.issuer = standard_vc::mldsa65_issuer_pair(&pq_pk);
    let doc_e = sha256(&[&sp.header[..], standard_vc::base64url(&jwt.doc).as_bytes()].concat());
    let pq_sig = pq_sk
        .sign_deterministic(&doc_e, standard_vc::MLDSA_VC_CTX)
        .unwrap()
        .encode()
        .as_slice()
        .to_vec();

    let dp = DovetailPolicy {
        issuer_key: pq_key.clone(),
        standard: StandardPolicy {
            profile: sp,
            claims: sr.claims,
            salt: sr.salt,
            until: "exp".into(),
            from: Some("iat".into()),
            revoked: Default::default(),
        },
    };
    let venue = Venue {
        policy: policy(&issuer, None),
        uniform_blind: true,
        sd_jwt: None,
        mdl: None,
        dovetail: Some(dp),
    };

    let scope = scope_id(&venue.policy.venue, b"faucet", 9);
    let home = [0xA1; 32];
    let req = venue.dovetail.as_ref().unwrap().standard.request(&venue, &scope, &home, TODAY).unwrap();
    let pending = Pending::new(&venue.dovetail.as_ref().unwrap().standard.profile, &req, &jwt, &mut rng).unwrap();
    let device = HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: TODAY * 86_400 };
    let holder_sig = jwt_holder_key.sign(&device.digest(&pending.challenge()).unwrap(), &mut rng);
    let proved = pending
        .prove_dovetail(&pq_key, &pq_sig, device, &holder_sig, venue.policy.profile, &mut rng)
        .unwrap();
    let admission = Admission { presentation: Venue::dovetail(&proved), innocence: None };
    let roundtrip = Admission::from_bytes(&admission.to_bytes().unwrap()).unwrap();

    let mut book = ScopedActionBook::default();
    let took = claim(&venue, &s, &mut book, b"faucet", 9, &home, &roundtrip).unwrap();
    assert_ne!(took.tag, UNLINKABLE_TRADE_SCOPE);
    assert_ne!(took.port, [0; 32]);
    assert_eq!(claim(&venue, &s, &mut book, b"faucet", 9, &home, &roundtrip), Err(Refused::AlreadyActed));
}

#[test]
fn two_input_gated_spend_checks_innocence_of_both_notes() {
    let mut issuer = Issuer::new([5; 32], SCHEMA, 40).unwrap();
    let p = policy(&issuer, Some(6));
    let venue = Venue::from(p.clone());
    let alice = enrolled(&mut issuer, ADULT_HERE, 0xA11CE);
    let heartbeats = [issuer.word().unwrap().1];

    let (pool_scope, asset) = ([0x77; 32], note_asset(0));
    let (key, guard0, guard1) = ([0x51; 32], [0x62; 32], [0x63; 32]);
    let n0 = DrgPool5Note::standard(asset, 3_000, owner_of(&key, &guard0), [9; 24]);
    let n1 = DrgPool5Note::standard(asset, 3_000, owner_of(&key, &guard1), [10; 24]);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (mut clean, mut bad) = (CleanAssociationTree::new(6).unwrap(), BadDepositGapTree::new(6).unwrap());
    let (at0, _) = tree.insert(n0.commitment()).unwrap();
    let (at1, _) = tree.insert(n1.commitment()).unwrap();
    clean.insert_clean(at0.into(), n0.commitment()).unwrap();
    clean.insert_clean(at1.into(), n1.commitment()).unwrap();

    let o0 = Owned { note: n0, key, guard: guard0 };
    let o1 = Owned { note: n1, key, guard: guard1 };
    let made = [
        DrgPool5Note::standard(asset, 5_000, [0xB0; 32], [1; 24]),
        DrgPool5Note::standard(asset, 1_000, n0.owner_root, [2; 24]),
        DrgPool5Note::standard(asset, 0, n0.owner_root, [3; 24]),
    ];
    let spending = Spending::new(pool_scope, [0xB2; 32], &o0, at0, &tree, made, 0)
        .unwrap()
        .with_second(&o1, at1, &tree)
        .unwrap();
    let seed = [0x5F; 32];
    let spend = spending.prove(E80, seed).unwrap();
    assert_eq!(spend.nullifiers[0], spending.nullifier());
    assert_eq!(spend.nullifiers[1], spending.second_nullifier().unwrap());

    let sets = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    let s = standing(&heartbeats, &issuer, Some(sets));
    let a = admission_for_spend(&p, &alice, 40, &spending, seed, Some((&clean, &bad)), [0xE4; 32]).unwrap();
    admit_spend(&venue, &s, &pool_scope, &spend, &a).unwrap();

    // Sanctioning the second input note MUST prevent admission!
    bad.sanction_deposit(at1.into()).unwrap();
    assert!(
        admission_for_spend(&p, &alice, 40, &spending, seed, Some((&clean, &bad)), [0xE5; 32])
            .unwrap_err()
            .contains("bad set")
    );
}

/// Three clean notes at three addresses of one key are merged at a gated venue: the admission shows each of them innocent, two by one proof and the third by
/// another, and the venue takes the merge as clean. It takes none that leaves a merged note out, none under another root, and none of another
/// consolidation; and whoever has a merged note in the bad set has no admission to hand in.
#[test]
fn a_merge_at_a_gated_venue_shows_every_merged_note_innocent() {
    let mut issuer = Issuer::new([5; 32], SCHEMA, 40).unwrap();
    let p = policy(&issuer, Some(6));
    let venue = Venue::from(p.clone());
    let alice = enrolled(&mut issuer, ADULT_HERE, 0xA11CE);
    let heartbeats = [issuer.word().unwrap().1];

    let (pool_scope, asset, key) = ([0x77; 32], note_asset(0), [0x51; 32]);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (mut clean, mut bad) = (CleanAssociationTree::new(6).unwrap(), BadDepositGapTree::new(6).unwrap());
    // Four notes of the key. The fourth came without anybody having said that it is clean.
    let owned: Vec<(Owned, u32)> = (0..4u8)
        .map(|i| {
            let guard = [0x60 + i; 32];
            let note = DrgPool5Note::standard(asset, 1_000 + u64::from(i), owner_of(&key, &guard), [9 + i; 24]);
            let (at, _) = tree.insert(note.commitment()).unwrap();
            if i < 3 {
                clean.insert_clean(at.into(), note.commitment()).unwrap();
            }
            (Owned { note, key, guard }, at)
        })
        .collect();
    let merging = |of: &[usize]| {
        let inputs: Vec<(&Owned, u32)> = of.iter().map(|i| (&owned[*i].0, owned[*i].1)).collect();
        Consolidating::new(pool_scope, consolidate_binding(&pool_scope), &inputs, &tree, [0x6F; 32], [0x2A; 24]).unwrap()
    };
    let three = merging(&[0, 1, 2]);
    let seed = [0x5F; 32];
    let merged = three.prove(E80, seed).unwrap();
    merged.check(&pool_scope, &consolidate_binding(&pool_scope), E80).unwrap();
    let nullifiers = merged.active_nullifiers();
    assert_eq!((nullifiers.len(), &nullifiers), (3, &three.nullifiers()));

    let sets = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
    let s = standing(&heartbeats, &issuer, Some(sets));
    let a = admission_for_merge(&p, &alice, &three, seed, Some((&clean, &bad)), [0xE4; 32]).unwrap();
    assert_eq!(a.innocence.len(), 2);
    let a = MergeAdmission::from_bytes(&a.to_bytes().unwrap()).unwrap();
    let took = admit_merge(&venue, &s, &pool_scope, &merged.anchor, &nullifiers, &a).unwrap();
    assert_eq!(took.tag, UNLINKABLE_TRADE_SCOPE);
    assert_ne!(took.port, [0; 32]);

    let no = |why| Err(Refused::Innocence(why));
    // The third note's proof is left out, or the first two's.
    for kept in [0, 1] {
        let part = MergeAdmission { presentation: a.presentation.clone(), innocence: vec![a.innocence[kept].clone()] };
        assert_eq!(admit_merge(&venue, &s, &pool_scope, &merged.anchor, &nullifiers, &part), no("a merged note is not shown innocent"));
    }
    // The same proof three times is more than three notes ask for, and says nothing of the third.
    let padded = MergeAdmission { presentation: a.presentation.clone(), innocence: vec![a.innocence[0].clone(); 3] };
    assert_eq!(admit_merge(&venue, &s, &pool_scope, &merged.anchor, &nullifiers, &padded), no("more proofs than the merged notes ask for"));
    // Another root of the account, and another account.
    assert_eq!(admit_merge(&venue, &s, &pool_scope, &[0x44; 32], &nullifiers, &a), no("it is of another spend"));
    assert_eq!(admit_merge(&venue, &s, &[0x78; 32], &merged.anchor, &nullifiers, &a), no("it is of another spend"));
    // A consolidation that takes the fourth note too: the three proofs are of three of its four notes, and its first nullifier is the same, so the
    // presentation holds and the fourth note is what is missing.
    let four = merging(&[0, 1, 2, 3]);
    assert_eq!(admit_merge(&venue, &s, &pool_scope, &merged.anchor, &four.nullifiers(), &a), no("a merged note is not shown innocent"));
    // Whoever merges it has nothing to hand in: the fourth note is in no clean set.
    assert!(admission_for_merge(&p, &alice, &four, seed, Some((&clean, &bad)), [0xE5; 32]).unwrap_err().contains("clean set"));
    // Nor has the holder of a note that the issuer holds bad.
    bad.sanction_deposit(owned[1].1.into()).unwrap();
    assert!(admission_for_merge(&p, &alice, &three, seed, Some((&clean, &bad)), [0xE6; 32]).unwrap_err().contains("bad set"));
    // A venue that asks for no innocence takes the credential alone.
    let open = policy(&issuer, None);
    let alone = admission_for_merge(&open, &alice, &three, seed, None, [0xE7; 32]).unwrap();
    assert!(alone.innocence.is_empty());
    admit_merge(&Venue::from(open), &standing(&heartbeats, &issuer, None), &pool_scope, &merged.anchor, &nullifiers, &alone).unwrap();
    // The gated one takes no credential alone.
    let bare = MergeAdmission { presentation: a.presentation.clone(), innocence: Vec::new() };
    assert_eq!(admit_merge(&venue, &s, &pool_scope, &merged.anchor, &nullifiers, &bare), no("a merged note is not shown innocent"));
}

#[test]
fn standard_policy_binds_names_claims_and_revocations() {
    let mut rng = XofRng::from_seed([19; 32]);
    let issuer = Issuer::new([3; 32], SCHEMA, TODAY).unwrap();
    let mut original = open_to_all(&issuer, &issuers::Key::new(&mut rng), &mut rng);
    let policy = original.sd_jwt.as_mut().unwrap();
    policy.profile.doc = standard_vc::Form::new().text("name", 8);
    policy.claims[0].form = standard_vc::Form::new().digits("age", 2);
    let changed = |edit: fn(&mut StandardPolicy)| {
        let mut venue = original.clone();
        let other = venue.sd_jwt.as_mut().unwrap();
        edit(other);
        let base = original.sd_jwt.as_ref().unwrap();
        assert_ne!(base.digest(), other.digest());
        assert_ne!(original.digest(), venue.digest());
    };
    changed(|p| { p.revoked.insert([8; 32]); });
    changed(|p| p.profile.digests.push("another".into()));
    changed(|p| p.profile.key_x.push('x'));
    changed(|p| p.profile.key_y.push('y'));
    changed(|p| p.profile.doc = standard_vc::Form::new().text("alias", 8));
    changed(|p| p.claims[0].form = standard_vc::Form::new().digits("years", 2));
    changed(|p| p.claims[1].num.lo ^= 1);
}
