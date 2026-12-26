//! Presentations of an SD-JWT and an mDL (`panzk_zkvm::standard_vc`), end to end.
#![cfg(feature = "full")]

mod issuers;

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use issuers::{ADA, BEA, Key, Person, mdl, sd_jwt};
use panzk_zkvm::standard_vc::{Credential, Form, Handover, HolderMessage, Pending, Presentation, Profile, Request, StandardVcError, base64url, base64url_decode, session_challenge, verify};

const TIER: BinZkProfile = BinZkProfile::Everyday80;

fn kb() -> HolderMessage {
    HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: 1_766_500_000 }
}

fn present(p: &Profile, r: &Request, c: &Credential, key: &Key, m: HolderMessage, rng: &mut XofRng) -> Result<Presentation, StandardVcError> {
    let pending = Pending::new(p, r, c, rng)?;
    let sig = key.sign(&m.digest(&pending.challenge()).unwrap(), rng);
    pending.prove(m, &sig, TIER, rng)
}

/// An honest presentation verifies, and what the verifier asked cannot be changed after it.
fn accepts_and_binds((p, r, c, key): (Profile, Request, Credential, Key), m: HolderMessage, rng: &mut XofRng) {
    let pres = present(&p, &r, &c, &key, m, rng).unwrap();
    let out = verify(&p, &r, TIER, &pres).unwrap();
    println!("proof {} bytes", pres.proof_bytes());
    let mut cutoff = r.clone();
    cutoff.claims[0].num.hi -= 1;
    let mut context = r.clone();
    context.context.push(0);
    let mut scope = r.clone();
    scope.scope[0] ^= 1;
    for (what, other) in [("range", &cutoff), ("context", &context), ("scope", &scope)] {
        assert!(verify(&p, other, TIER, &pres).is_err(), "a presentation is accepted for another {what}");
    }
    let mut issuer = p.clone();
    issuer.issuer = (key.x, key.y);
    assert!(verify(&issuer, &r, TIER, &pres).is_err(), "accepted under another issuer key");
    let mut tag = pres.clone();
    tag.scope_tag[0] ^= 1;
    assert!(verify(&p, &r, TIER, &tag).is_err(), "accepted with another pseudonym");
    // The same credential, another showing: the same pseudonym in the scope, another bus port.
    let again = Pending::new(&p, &r, &c, rng).unwrap().outputs;
    assert_eq!(again.scope_tag, out.scope_tag);
    assert_ne!(again.bus_port_commit, out.bus_port_commit);
    assert_ne!(Pending::new(&p, &scope, &c, rng).unwrap().outputs.scope_tag, out.scope_tag);
}

#[test]
fn sd_jwt_presentation_verifies_and_binds() {
    let mut rng = XofRng::from_seed([1; 32]);
    let issuer = Key::new(&mut rng);
    accepts_and_binds(sd_jwt(&mut rng, &issuer, ADA), kb(), &mut rng);
}

#[test]
fn mdl_presentation_verifies_and_binds() {
    let mut rng = XofRng::from_seed([2; 32]);
    let m = HolderMessage::MdocDevice { doc_type: "org.iso.18013.5.1.mDL".into() };
    let issuer = Key::new(&mut rng);
    accepts_and_binds(mdl(&mut rng, &issuer, ADA), m, &mut rng);
}

/// Two people of one issuer, whose names are of different lengths, show what one request asks: the same profile and the same request take both. A proof's length
/// moves with the places it opens, which are drawn, and as much between two proofs of one person as between two people's.
fn one_request_takes_both(of: impl Fn(&mut XofRng, &Key, Person) -> (Profile, Request, Credential, Key), m: HolderMessage, rng: &mut XofRng) {
    let issuer = Key::new(rng);
    let ((p, r, ada, key), (p2, r2, bea, key2)) = (of(rng, &issuer, ADA), of(rng, &issuer, BEA));
    assert!(p == p2 && r == r2, "the profile and the request are the issuer's and the verifier's alone");
    assert_ne!(ada.disclosures[1].len(), bea.disclosures[1].len());
    let a = present(&p, &r, &ada, &key, m.clone(), rng).unwrap();
    let b = present(&p, &r, &bea, &key2, m, rng).unwrap();
    let (oa, ob) = (verify(&p, &r, TIER, &a).unwrap(), verify(&p, &r, TIER, &b).unwrap());
    assert_ne!(oa.scope_tag, ob.scope_tag);
    let again = present(&p, &r, &ada, &key, a.holder.clone(), rng).unwrap();
    println!("proofs of {} and {} bytes for one name, and of {} for a longer one", a.proof_bytes(), again.proof_bytes(), b.proof_bytes());
    assert_eq!(Presentation::from_bytes(&b.to_bytes(), b.scope_tag, b.bus_port_commit), Ok(b));
}

#[test]
fn an_sd_jwt_does_not_show_how_long_a_name_is() {
    one_request_takes_both(sd_jwt, kb(), &mut XofRng::from_seed([4; 32]));
}

#[test]
fn an_mdl_does_not_show_how_long_a_name_is() {
    one_request_takes_both(mdl, HolderMessage::MdocDevice { doc_type: "org.iso.18013.5.1.mDL".into() }, &mut XofRng::from_seed([5; 32]));
}

/// A form in which a value could end its string, or whose number nobody reads, is no request.
#[test]
fn a_form_whose_cells_are_not_inside_values_is_refused() {
    let mut rng = XofRng::from_seed([6; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, key) = sd_jwt(&mut rng, &issuer, ADA);
    let head = || Form::new().lit("[\"").text("salt", 22).lit("\",\"family_name\",");
    for (why, form) in [
        ("a string's cell that takes its own quote", head().text("name", 4).lit("]")),
        ("two cells that touch", head().lit("\"").text("a", 1).text("b", 1).lit("\"]")),
        ("a hidden length before no quote", head().lit("\"").text_up_to("a", 9).lit(" x\"]")),
        ("a number nobody reads", head().digits("n", 2).lit("]")),
    ] {
        let mut asked = r.clone();
        asked.claims[1].form = form;
        let pres = present(&p, &asked, &c, &key, kb(), &mut rng);
        assert!(pres.is_err(), "{why}");
    }
}

/// A credential that does not meet the request is refused before any proof, and a wrong device key when proving.
#[test]
fn a_credential_outside_the_request_is_refused() {
    let mut rng = XofRng::from_seed([3; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, _) = sd_jwt(&mut rng, &issuer, ADA);
    let mut young = r.clone();
    young.claims[0].num.hi = 1990_05_16;
    assert!(Pending::new(&p, &young, &c, &mut rng).is_err());
    let mut swapped = c.clone();
    swapped.disclosures[0] = base64url(br#"["AAAAAAAAAAAAAAAAAAAAAA","birthdate","1950-05-17"]"#).into_bytes();
    assert!(Pending::new(&p, &r, &swapped, &mut rng).is_err(), "a disclosure the issuer did not sign");
    let thief = Key::new(&mut rng);
    assert!(present(&p, &r, &c, &thief, kb(), &mut rng).is_err(), "another device's signature");
}

const PAGE: &str = "https://solsqrd.example";
const MDL: &str = "org.iso.18013.5.1.mDL";

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The example of OpenID4VP 1.0, B.2.6.2.
#[test]
fn dc_api_session_transcript_is_the_specifications() {
    let nonce: [u8; 32] = base64url_decode(b"exc7gBkxjx1rdc9udRrveKvSsJIq80avlXeLHhGwqtA").unwrap().try_into().unwrap();
    let thumbprint = unhex("4283ec927ae0f208daaa2d026a814f2b22dca52cf85ffa8f3f8626c6bd669047").try_into().unwrap();
    let t = Handover::OpenId4Vp { thumbprint: Some(thumbprint) }.session_transcript("https://example.com", &nonce);
    assert_eq!(t, unhex("83f6f682764f70656e4944345650444341504948616e646f7665725820fbece366f4212f9762c74cfdbf83b8c69e371d5d68cea09cb4c48ca6daab761a"));
}

/// The bytes that the page makes of the same questions (`dreggference/web/scripts/dcapi-check.mjs`).
#[test]
fn dc_api_vectors() {
    let v = include_str!("data/dcapi.json");
    let is = |name: &str, b: &[u8]| {
        let hex: String = b.iter().map(|b| format!("{b:02x}")).collect();
        assert!(v.contains(&format!("\"{name}\": \"{hex}\"")), "{name}: {hex}");
    };
    let nonce = [7; 32];
    for (name, handover) in [
        ("openid4vp", Handover::OpenId4Vp { thumbprint: None }),
        ("encrypted", Handover::OpenId4Vp { thumbprint: Some([9; 32]) }),
        ("iso", Handover::IsoMdoc { x: [1; 32], y: [2; 32] }),
    ] {
        is(&format!("{name}Transcript"), &handover.session_transcript(PAGE, &nonce));
        let m = HolderMessage::DcApiMdoc { origin: PAGE.into(), handover, doc_type: MDL.into() };
        is(&format!("{name}Digest"), &m.digest(&nonce).unwrap());
        let mut w = panzk_zkvm::wire::WireWriter::new();
        m.put_wire(&mut w);
        is(&format!("{name}Holder"), &w.finish());
    }
}

/// The page asks before it has a credential, so the device's signature is there before anything of the credential is computed.
fn asked_first(p: &Profile, r: &Request, c: &Credential, key: &Key, m: HolderMessage, rng: &mut XofRng) -> Result<Presentation, StandardVcError> {
    let sig = key.sign(&m.digest(&session_challenge(p, r)).unwrap(), rng);
    Pending::new(p, r, c, rng)?.prove(m, &sig, TIER, rng)
}

#[test]
fn dc_api_mdl_presentation_verifies_and_binds() {
    let mut rng = XofRng::from_seed([7; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, key) = mdl(&mut rng, &issuer, ADA);
    let m = HolderMessage::DcApiMdoc { origin: PAGE.into(), handover: Handover::IsoMdoc { x: [1; 32], y: [2; 32] }, doc_type: MDL.into() };
    let pres = asked_first(&p, &r, &c, &key, m.clone(), &mut rng).unwrap();
    assert!(verify(&p, &r, TIER, &pres).is_ok());
    assert_eq!(Presentation::from_bytes(&pres.to_bytes(), pres.scope_tag, pres.bus_port_commit), Ok(pres.clone()));
    let other = |holder: HolderMessage| verify(&p, &r, TIER, &Presentation { holder, ..pres.clone() });
    let iso = Handover::IsoMdoc { x: [1; 32], y: [2; 32] };
    assert!(other(HolderMessage::DcApiMdoc { origin: "https://other.example".into(), handover: iso.clone(), doc_type: MDL.into() }).is_err(), "asked by another page");
    assert!(other(HolderMessage::DcApiMdoc { origin: PAGE.into(), handover: Handover::OpenId4Vp { thumbprint: None }, doc_type: MDL.into() }).is_err());
    assert!(other(HolderMessage::DcApiMdoc { origin: "https://solsqrd.example/".into(), handover: iso, doc_type: MDL.into() }).is_err());
    let mut again = r.clone();
    again.context.push(0);
    assert!(verify(&p, &again, TIER, &pres).is_err(), "for another context");
}

#[test]
fn dc_api_sd_jwt_presentation_is_for_a_scope() {
    let mut rng = XofRng::from_seed([8; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, key) = sd_jwt(&mut rng, &issuer, ADA);
    let jwt = |r: &Request, aud: &str, more: &str| {
        let nonce = base64url(&session_challenge(&p, r));
        let payload = format!(r#"{{"iat": 1766500000, "aud":"{aud}","nonce":"{nonce}","sd_hash":"{}"{more}}}"#, "A".repeat(43));
        HolderMessage::DcApiSdJwt { origin: PAGE.into(), signed: format!("{}.{}", base64url(br#"{"typ":"kb+jwt","alg":"ES256"}"#), base64url(payload.as_bytes())) }
    };
    let c0 = session_challenge(&p, &r);
    for aud in ["origin:https://solsqrd.example", "origin:https://solsqrd.example/", r"origin:https:\/\/solsqrd.example"] {
        assert!(jwt(&r, aud, "").digest(&c0).is_some(), "{aud}");
    }
    for (aud, more) in [("https://solsqrd.example", ""), ("origin:https://other.example", ""), ("origin:https://solsqrd.example", r#","nonce":"x""#), ("origin:https://solsqrd.example", r#","a":{}"#)] {
        assert!(jwt(&r, aud, more).digest(&c0).is_none(), "{aud} {more}");
    }
    let m = jwt(&r, "origin:https://solsqrd.example", "");
    let pres = asked_first(&p, &r, &c, &key, m, &mut rng).unwrap();
    assert!(verify(&p, &r, TIER, &pres).is_ok());
    // It names the credential, so nothing that is to be unlinkable takes it.
    let trade = Request { scope: [0; 32], ..r.clone() };
    let m = jwt(&trade, "origin:https://solsqrd.example", "");
    assert!(matches!(asked_first(&p, &trade, &c, &key, m, &mut rng), Err(StandardVcError::Statement(_))));
}

#[test]
fn mldsa65_dovetail_blind_svp3_verifies_hides_ctilde_and_shows_ten_times_at_zero_scope() {
    use dsig_realcrypto::mldsa65::{CTILDE_BYTES, Signature};
    use dsig_realcrypto::mldsa65_dovetail::KeyData;
    use dsig_realcrypto::sha256::sha256;
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use panzk_zkvm::standard_vc::{
        DovetailBlindPresentation, MLDSA_VC_CTX, mldsa65_issuer_pair, verify_dovetail_blind,
    };

    let mut rng = XofRng::from_seed([0x91; 32]);
    let dummy_issuer = Key::new(&mut rng);
    let (mut p, r, c, holder_key) = sd_jwt(&mut rng, &dummy_issuer, ADA);

    let pq_sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x7B; 32]));
    let pq_pk = pq_sk.verifying_key().encode().as_slice().to_vec();
    let pq_key = KeyData::new(&pq_pk).unwrap();
    p.issuer = mldsa65_issuer_pair(&pq_pk);

    let doc_e = sha256(&[&p.header[..], base64url(&c.doc).as_bytes()].concat());
    let pq_sig = pq_sk
        .sign_deterministic(&doc_e, MLDSA_VC_CTX)
        .unwrap()
        .encode()
        .as_slice()
        .to_vec();
    let parsed_sig = Signature::from_bytes(&pq_sig).unwrap();

    // Scoped SVP3 presentation verifies, round-trips with magic `SVP3`, and keeps `c_tilde` and
    // the rest of the signature off the wire.
    let pending = Pending::new(&p, &r, &c, &mut rng).unwrap();
    let m = kb();
    let holder_sig = holder_key.sign(&m.digest(&pending.challenge()).unwrap(), &mut rng);
    let pres = pending
        .prove_dovetail_blind(&pq_key, &pq_sig, m.clone(), &holder_sig, TIER, &mut rng)
        .unwrap();

    let wire = pres.to_bytes();
    assert!(wire.starts_with(b"SVP3"));
    assert!(
        !wire.windows(CTILDE_BYTES).any(|w| w == parsed_sig.c_tilde),
        "SVP3 wire must not contain c_tilde"
    );
    assert!(!wire.windows(16).any(|w| pq_sig.windows(16).any(|s| s == w)), "SVP3 wire must not contain signature bytes");
    let decoded = DovetailBlindPresentation::from_bytes(&wire, pres.scope_tag, pres.bus_port_commit).unwrap();
    assert_eq!(decoded, pres);
    let out = verify_dovetail_blind(&p, &pq_key, &r, TIER, &decoded).unwrap();
    assert_eq!(out.scope_tag, pres.scope_tag);

    // Tampering with issuer key or scope must fail verification.
    let other_sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x7C; 32]));
    let other_key = KeyData::new(other_sk.verifying_key().encode().as_slice()).unwrap();
    assert!(verify_dovetail_blind(&p, &other_key, &r, TIER, &decoded).is_err());
    let mut bad_scope = r.clone();
    bad_scope.scope[0] ^= 1;
    assert!(verify_dovetail_blind(&p, &pq_key, &bad_scope, TIER, &decoded).is_err());

    // The unlinkable scope: ten showings of the one credential, each proved and verified with no
    // tag, and no two sharing a commitment, a masked value or a message of the issuer proof.
    let zero_scope = Request { scope: [0; 32], ..r.clone() };
    let mut shown = Vec::new();
    let mut times = Vec::new();
    for _ in 0..10 {
        let pending_zero = Pending::new(&p, &zero_scope, &c, &mut rng).unwrap();
        let zero_holder_sig = holder_key.sign(&m.digest(&pending_zero.challenge()).unwrap(), &mut rng);
        let started = std::time::Instant::now();
        let pres = pending_zero.prove_dovetail_blind(&pq_key, &pq_sig, m.clone(), &zero_holder_sig, TIER, &mut rng).unwrap();
        times.push(started.elapsed());
        assert_eq!(pres.scope_tag, [0; 32]);
        let wire = pres.to_bytes();
        assert!(!wire.windows(CTILDE_BYTES).any(|w| w == parsed_sig.c_tilde));
        let decoded = DovetailBlindPresentation::from_bytes(&wire, pres.scope_tag, pres.bus_port_commit).unwrap();
        assert_eq!(verify_dovetail_blind(&p, &pq_key, &zero_scope, TIER, &decoded).unwrap().scope_tag, [0; 32]);
        // A showing at the unlinkable scope is not one at another.
        assert!(verify_dovetail_blind(&p, &pq_key, &r, TIER, &decoded).is_err());
        shown.push(pres);
    }
    times.sort();
    println!("SVP3 at the unlinkable scope: whole presentation proved in {:?} (median of 10), {:?} at most", times[5], times[9]);
    for (i, a) in shown.iter().enumerate() {
        for b in &shown[..i] {
            let (x, y) = (&a.issuer_sig, &b.issuer_sig);
            // The parts of fixed shape have one length; the mask bank's opening and the tape's
            // proof vary with the showing's coins, not with the credential.
            let (xb, yb) = (x.bytes(), y.bytes());
            assert_eq!((xb.gkr, xb.lift, xb.module, xb.gate_rounds, xb.bit_rounds), (yb.gkr, yb.lift, yb.module, yb.gate_rounds, yb.bit_rounds));
            assert_ne!(x.tape.u_ts, y.tape.u_ts);
            assert_ne!(x.hash.bank, y.hash.bank);
            assert_ne!(x.hash.gkr.top_masked, y.hash.gkr.top_masked);
            assert!(x.lifted.iter().zip(&y.lifted).all(|(u, v)| u != v));
            assert!(x.module.iter().zip(&y.module).all(|(u, v)| u != v));
            assert!(x.gate.finals.iter().zip(&y.gate.finals).all(|(u, v)| u != v));
            assert_ne!(x.bits.b_hat, y.bits.b_hat);
            assert_ne!(x.tape.v0, y.tape.v0);
            assert_ne!(a.macs, b.macs);
            assert_ne!(a.bus_port_commit, b.bus_port_commit);
        }
    }
}

#[test]
fn zero_scope_refuses_dc_api_sd_jwt_and_webauthn_in_prover_and_verifier() {
    use dsig_realcrypto::sha256::sha256;
    let mut rng = XofRng::from_seed([0x92; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, key) = sd_jwt(&mut rng, &issuer, ADA);
    let trade = Request { scope: [0; 32], ..r.clone() };

    let make_webauthn = |challenge: &[u8; 32]| {
        let mut auth_data = Vec::with_capacity(37);
        auth_data.extend_from_slice(&sha256(b"solsqrd.example"));
        auth_data.push(0x05);
        auth_data.extend_from_slice(&42u32.to_be_bytes());
        HolderMessage::WebAuthn {
            rp_id: "solsqrd.example".into(),
            origin: PAGE.into(),
            authenticator_data: auth_data,
            client_data_json: format!(
                r#"{{"type":"webauthn.get","challenge":"{}","origin":"{PAGE}","crossOrigin":false}}"#,
                base64url(challenge),
            )
            .into_bytes(),
        }
    };

    // Scoped WebAuthn verifies.
    let pending_scoped = Pending::new(&p, &r, &c, &mut rng).unwrap();
    let wa_scoped = make_webauthn(&pending_scoped.challenge());
    let wa_sig = key.sign(&wa_scoped.digest(&pending_scoped.challenge()).unwrap(), &mut rng);
    let scoped_pres = pending_scoped.prove(wa_scoped.clone(), &wa_sig, TIER, &mut rng).unwrap();
    assert!(verify(&p, &r, TIER, &scoped_pres).is_ok());

    // Zero-scope WebAuthn is refused by both prover and verifier.
    let pending_trade = Pending::new(&p, &trade, &c, &mut rng).unwrap();
    let wa_trade = make_webauthn(&pending_trade.challenge());
    let wa_trade_sig = key.sign(&wa_trade.digest(&pending_trade.challenge()).unwrap(), &mut rng);
    assert!(matches!(
        pending_trade.prove(wa_trade.clone(), &wa_trade_sig, TIER, &mut rng),
        Err(StandardVcError::Statement(_))
    ));
    assert!(matches!(
        verify(&p, &trade, TIER, &Presentation { holder: wa_trade, ..scoped_pres.clone() }),
        Err(StandardVcError::Statement(_))
    ));

    // Zero-scope DcApiSdJwt is also refused by both prover and verifier.
    let nonce = base64url(&session_challenge(&p, &trade));
    let payload = format!(r#"{{"iat":1766500000,"aud":"origin:{PAGE}","nonce":"{nonce}","sd_hash":"{}"}}"#, "A".repeat(43));
    let dc_sdjwt = HolderMessage::DcApiSdJwt {
        origin: PAGE.into(),
        signed: format!("{}.{}", base64url(br#"{"typ":"kb+jwt","alg":"ES256"}"#), base64url(payload.as_bytes())),
    };
    assert!(matches!(
        asked_first(&p, &trade, &c, &key, dc_sdjwt.clone(), &mut rng),
        Err(StandardVcError::Statement(_))
    ));
    assert!(matches!(
        verify(&p, &trade, TIER, &Presentation { holder: dc_sdjwt, ..scoped_pres }),
        Err(StandardVcError::Statement(_))
    ));

    // Zero-scope DcApiMdoc carries only the fresh ephemeral reader key and is admitted.
    let (mp, mr, mc, mkey) = mdl(&mut rng, &issuer, ADA);
    let mtrade = Request { scope: [0; 32], ..mr };
    let mholder = HolderMessage::DcApiMdoc {
        origin: PAGE.into(),
        handover: Handover::IsoMdoc { x: [3; 32], y: [4; 32] },
        doc_type: MDL.into(),
    };
    let mpres = asked_first(&mp, &mtrade, &mc, &mkey, mholder, &mut rng).unwrap();
    let mout = verify(&mp, &mtrade, TIER, &mpres).unwrap();
    assert_eq!(mout.scope_tag, [0; 32]);
}

#[test]
fn trade_slcl_projection_matches_lean_descriptor() {
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use panzk_zkvm::standard_vc::project_slcl_pub_io;

    let cases: &[(&str, &[u8], &[u8], &str)] = &[
        (
            "sdjwt",
            include_bytes!("../descriptors/vc_sdjwt.slcl"),
            include_bytes!("../descriptors/vc_sdjwt_trade.slcl"),
            include_str!("../descriptors/vc_sdjwt.map"),
        ),
        (
            "mdl",
            include_bytes!("../descriptors/vc_mdl.slcl"),
            include_bytes!("../descriptors/vc_mdl_trade.slcl"),
            include_str!("../descriptors/vc_mdl.map"),
        ),
    ];
    for &(name, full, lean_trade, map) in cases {
        let regs: Vec<u32> = map
            .lines()
            .find_map(|l| l.strip_prefix("regions "))
            .unwrap()
            .split_whitespace()
            .map(|w| w.parse::<u32>().unwrap())
            .collect();
        let start: u32 = regs[..34].iter().sum();
        let end: u32 = regs[..35].iter().sum();
        assert_eq!(end - start, 4);
        let projected = project_slcl_pub_io(full, start..end).unwrap();
        assert_eq!(projected.as_slice(), lean_trade, "{name} projected SLCL must match Lean trade descriptor byte-for-byte");
        let a = LoadedSlabCircuit::from_slcl_bytes(&projected).unwrap();
        let b = LoadedSlabCircuit::from_slcl_bytes(lean_trade).unwrap();
        assert_eq!(a.digest50(), b.digest50(), "{name} digest50 mismatch");
    }
}
