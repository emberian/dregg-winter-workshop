// SPDX-License-Identifier: AGPL-3.0-or-later
extern crate self as panzk_zkvm;
pub use solana2_prover::standard_vc;

#[path = "../../../../../panzk/crates/panzk-zkvm/tests/issuers/mod.rs"]
mod issuers;

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use solana2_prover::{credentials::Admission, prove, wire::WireWriter};
use standard_vc::{Format, HolderMessage};

#[test]
fn trade_jobs_hide_the_pseudonym_and_verify_the_holder() {
    let mut rng = XofRng::from_seed([0x53; 32]);
    let issuer = issuers::Key::new(&mut rng);
    for issue in [issuers::sd_jwt, issuers::mdl] {
        let (profile, mut request, c, holder) = issue(&mut rng, &issuer, issuers::ADA);
        request.scope = [0; 32];
        let body = |request: &standard_vc::Request| {
            let mut w = WireWriter::new();
            profile.put_wire(&mut w);
            request.put_wire(&mut w);
            w.u8(BinZkProfile::Everyday80.id());
            w.blob(&c.doc);
            w.raw(&c.signature);
            for d in &c.disclosures { w.blob(d); }
            w.flag(false);
            w.finish()
        };
        let job = |step: u8, r: &standard_vc::Request| [b"SSQVCJ01".as_slice(), &[step], &[0x43; 32], &body(r)].concat();
        let challenge = prove(&job(0, &request)).unwrap().try_into().unwrap();
        let message = match profile.format {
            Format::SdJwt => HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: 1_766_500_000 },
            Format::Mdl => HolderMessage::MdocDevice { doc_type: "org.iso.18013.5.1.mDL".into() },
        };
        let sig = holder.sign(&message.digest(&challenge).unwrap(), &mut rng);
        let mut signed = WireWriter::new();
        message.put_wire(&mut signed);
        signed.raw(&sig);
        let mut final_job = job(1, &request);
        final_job.extend(signed.finish());
        if let Some(dir) = std::env::var_os("SSQ_WASM_BENCH_DIR") {
            let file = match profile.format { Format::SdJwt => "sdjwt.job", Format::Mdl => "mdl.job" };
            std::fs::write(std::path::Path::new(&dir).join(file), &final_job).unwrap();
        }
        let start = std::time::Instant::now();
        let proved = prove(&final_job).unwrap();
        let a = Admission::from_bytes(&proved).unwrap();
        assert_eq!(a.to_bytes().unwrap(), proved);
        eprintln!("{:?} proof and verification {:?}", profile.format, start.elapsed());
        let shown = match &a.presentation {
            solana2_prover::credentials::Presentation::StandardSdJwt(s)
            | solana2_prover::credentials::Presentation::StandardMdl(s) => s,
            other => panic!("unexpected presentation kind: {other:?}"),
        };
        let pres = standard_vc::Presentation::from_bytes(&shown.proof, shown.scope_tag, shown.bus_port_commit).unwrap();
        let verified = standard_vc::verify(&profile, &request, BinZkProfile::Everyday80, &pres).unwrap();
        assert_eq!(verified.scope_tag, [0; 32]);
        assert_eq!(a.presentation.outputs().0, [0; 32]);
        assert_ne!(a.presentation.outputs().1, [0; 32]);
        request.scope[0] = 1;
        assert!(prove(&job(0, &request)).is_err());
    }
}

#[test]
fn trade_job_refuses_identifying_holder_messages() {
    use dsig_realcrypto::sha256::sha256;
    let mut rng = XofRng::from_seed([0x54; 32]);
    let issuer = issuers::Key::new(&mut rng);
    let (profile, mut request, c, holder) = issuers::sd_jwt(&mut rng, &issuer, issuers::ADA);
    request.scope = [0; 32];
    let body = {
        let mut w = WireWriter::new();
        profile.put_wire(&mut w);
        request.put_wire(&mut w);
        w.u8(BinZkProfile::Everyday80.id());
        w.blob(&c.doc);
        w.raw(&c.signature);
        for d in &c.disclosures { w.blob(d); }
        w.flag(false);
        w.finish()
    };
    let job = |step: u8| [b"SSQVCJ01".as_slice(), &[step], &[0x44; 32], &body].concat();
    let challenge: [u8; 32] = prove(&job(0)).unwrap().try_into().unwrap();
    let origin = "https://solsqrd.example";

    // A signed binding with an unrelated sd_hash must be refused.
    let session = standard_vc::session_challenge(&profile, &request);
    let payload = format!(
        r#"{{"iat":1766500000,"aud":"origin:{origin}","nonce":"{}","sd_hash":"{}"}}"#,
        standard_vc::base64url(&session),
        "A".repeat(43),
    );
    let dc_sdjwt = HolderMessage::DcApiSdJwt {
        origin: origin.into(),
        signed: format!(
            "{}.{}",
            standard_vc::base64url(br#"{"typ":"kb+jwt","alg":"ES256"}"#),
            standard_vc::base64url(payload.as_bytes()),
        ),
    };
    let mut finish_sdjwt = job(1);
    let mut w = WireWriter::new();
    dc_sdjwt.put_wire(&mut w);
    w.raw(&holder.sign(&dc_sdjwt.digest(&session).unwrap(), &mut rng));
    finish_sdjwt.extend(w.finish());
    assert!(prove(&finish_sdjwt).is_err(), "SSQVCJ01 must refuse a mismatched sd_hash");

    // Zero-scope WebAuthn leaks plaintext authenticator_data / monotonic signCount and must be refused.
    let mut auth_data = Vec::with_capacity(37);
    auth_data.extend_from_slice(&sha256(b"solsqrd.example"));
    auth_data.push(0x05);
    auth_data.extend_from_slice(&7u32.to_be_bytes());
    let webauthn = HolderMessage::WebAuthn {
        rp_id: "solsqrd.example".into(),
        origin: origin.into(),
        authenticator_data: auth_data,
        client_data_json: format!(
            r#"{{"type":"webauthn.get","challenge":"{}","origin":"{origin}","crossOrigin":false}}"#,
            standard_vc::base64url(&challenge),
        ).into_bytes(),
    };
    let mut finish_webauthn = job(1);
    let mut w = WireWriter::new();
    webauthn.put_wire(&mut w);
    w.raw(&holder.sign(&webauthn.digest(&challenge).unwrap(), &mut rng));
    finish_webauthn.extend(w.finish());
    assert!(prove(&finish_webauthn).is_err(), "zero-scope SSQVCJ01 must refuse WebAuthn");
}

#[test]
fn dovetail_uses_svp3_for_scoped_and_unlinkable_jobs() {
    use dsig_realcrypto::sha256::sha256;
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    let mut rng = XofRng::from_seed([0x71; 32]);
    let issuer = issuers::Key::new(&mut rng);
    let (mut profile, mut request, c, device) = issuers::sd_jwt(&mut rng, &issuer, issuers::ADA);
    let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x73; 32]));
    let pk = sk.verifying_key().encode();
    profile.issuer = standard_vc::mldsa65_issuer_pair(pk.as_slice());
    let digest = sha256(&[profile.header.as_slice(), standard_vc::base64url(&c.doc).as_bytes()].concat());
    let sig = sk.sign_deterministic(&digest, standard_vc::MLDSA_VC_CTX).unwrap().encode();
    let job = |q: &standard_vc::Request, step: u8, tag: &[u8; 8]| {
        let mut w = WireWriter::new();
        w.raw(tag); w.u8(step); w.raw(&[0x61; 32]);
        profile.put_wire(&mut w); q.put_wire(&mut w); w.u8(BinZkProfile::Everyday80.id());
        w.blob(&c.doc); w.raw(&[0; 64]);
        for d in &c.disclosures { w.blob(d); }
        w.flag(true); w.blob(pk.as_slice()); w.blob(sig.as_slice());
        w.finish()
    };
    let challenge = prove(&job(&request, 0, b"SSQVCJ02")).unwrap().try_into().unwrap();
    let msg = HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: 1_766_500_000 };
    let mut finish = job(&request, 1, b"SSQVCJ02");
    let mut signed = WireWriter::new();
    msg.put_wire(&mut signed);
    signed.raw(&device.sign(&msg.digest(&challenge).unwrap(), &mut rng));
    finish.extend(signed.finish());
    let p = prove(&finish).unwrap();
    assert_ne!(Admission::from_bytes(&p).unwrap().presentation.outputs().0, [0; 32]);
    if let Some(dir) = std::env::var_os("SSQ_WASM_BENCH_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("pq.job"), &finish).unwrap();
    }
    request.scope = [0; 32];
    assert!(prove(&job(&request, 0, b"SSQVCJ02")).is_err());
    let challenge = prove(&job(&request, 0, b"SSQVCJ01")).unwrap().try_into().unwrap();
    let mut finish = job(&request, 1, b"SSQVCJ01");
    let mut signed = WireWriter::new();
    msg.put_wire(&mut signed);
    signed.raw(&device.sign(&msg.digest(&challenge).unwrap(), &mut rng));
    finish.extend(signed.finish());
    let bytes = prove(&finish).unwrap();
    let admission = Admission::from_bytes(&bytes).unwrap();
    let solana2_prover::credentials::Presentation::DovetailMlDsa65(shown) = admission.presentation else {
        panic!("expected a Dovetail admission");
    };
    assert_eq!(shown.scope_tag, [0; 32]);
    assert!(shown.proof.starts_with(b"SVP3"));
    let parsed = dsig_realcrypto::mldsa65::Signature::from_bytes(sig.as_slice()).unwrap();
    assert!(!bytes.windows(parsed.c_tilde.len()).any(|w| w == parsed.c_tilde));
    let proof = standard_vc::DovetailBlindPresentation::from_bytes(&shown.proof, shown.scope_tag, shown.bus_port_commit).unwrap();
    let key = dsig_realcrypto::mldsa65_dovetail::KeyData::new(pk.as_slice()).unwrap();
    standard_vc::verify_dovetail_blind(&profile, &key, &request, BinZkProfile::Everyday80, &proof).unwrap();
}

#[test]
fn trade_job_proves_a_private_dc_api_key_binding() {
    use dsig_realcrypto::sha256::sha256;
    use standard_vc::{base64url, session_challenge, verify, Presentation};
    let mut rng = XofRng::from_seed([0x58; 32]);
    let issuer = issuers::Key::new(&mut rng);
    let (profile, mut request, c, holder) = issuers::sd_jwt(&mut rng, &issuer, issuers::ADA);
    request.scope = [0; 32];
    let session = session_challenge(&profile, &request);
    let origin = "https://solsqrd.example";
    let shown = [&profile.header[..], base64url(&c.doc).as_bytes(), b".", base64url(&c.signature).as_bytes(),
        b"~", &c.disclosures[1], b"~", &c.disclosures[0], b"~"].concat();
    let hash = base64url(&sha256(&shown));
    let payload = format!(r#"{{"iat":1766500000,"aud":"origin:{origin}","nonce":"{}","sd_hash":"{hash}"}}"#, base64url(&session));
    let signed = format!("{}.{}", base64url(br#"{"alg":"ES256","typ":"kb+jwt"}"#), base64url(payload.as_bytes()));
    let msg = HolderMessage::DcApiSdJwt { origin: origin.into(), signed: signed.clone() };
    let digest = msg.digest(&session).unwrap();
    let mut w = WireWriter::new();
    w.raw(b"SSQVCJ01");
    w.flag(true);
    w.raw(&[0x47; 32]);
    profile.put_wire(&mut w);
    request.put_wire(&mut w);
    w.u8(BinZkProfile::Everyday80.id());
    w.blob(&c.doc);
    w.raw(&c.signature);
    for d in &c.disclosures { w.blob(d); }
    w.flag(false);
    msg.put_wire(&mut w);
    w.raw(&holder.sign(&digest, &mut rng));
    let mut job = w.finish();
    let bytes = prove(&job).unwrap();
    let admission = Admission::from_bytes(&bytes).unwrap();
    let solana2_prover::credentials::Presentation::StandardSdJwt(proof) = admission.presentation else { panic!("expected SD-JWT") };
    assert_eq!(proof.scope_tag, [0; 32]);
    let mut p = Presentation::from_bytes(&proof.proof, proof.scope_tag, proof.bus_port_commit).unwrap();
    let tier = BinZkProfile::Everyday80;
    verify(&profile, &request, tier, &p).unwrap();
    assert!(matches!(p.holder, HolderMessage::PrivateSdJwt { .. }));
    for secret in [signed.as_bytes(), hash.as_bytes(), &digest, &c.signature, &c.disclosures[0]] {
        assert!(!bytes.windows(secret.len()).any(|w| w == secret));
    }
    let mut changed = request.clone();
    changed.context.push(1);
    assert!(verify(&profile, &changed, tier, &p).is_err());
    p.holder = msg;
    assert!(verify(&profile, &request, tier, &p).is_err());
    *job.last_mut().unwrap() ^= 1;
    assert!(prove(&job).is_err());
    // Step 2 clears any cached pending credential cleanly, and invalid steps are refused.
    assert_eq!(prove(&[b"SSQVCJ01".as_slice(), &[2]].concat()).unwrap(), Vec::<u8>::new());
    assert!(prove(&[b"SSQVCJ01".as_slice(), &[2, 0]].concat()).is_err());
    assert!(prove(&[b"SSQVCJ01".as_slice(), &[3]].concat()).is_err());
}
