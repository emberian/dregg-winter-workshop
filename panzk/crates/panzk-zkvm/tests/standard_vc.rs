//! Presentations of an SD-JWT and an mDL (`panzk_zkvm::standard_vc`), end to end: the credentials are built and
//! signed here as an issuer would, with no field for this system.
#![cfg(feature = "full")]

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_realcrypto::p256_ecdsa::{Modulus, ProjectivePoint, U256, divrem_wide, inv_mod};
use dsig_realcrypto::sha256::sha256;
use dsig_sidecar::fp256::P256_ORDER_N;
use panzk_zkvm::standard_vc::{
    Claim, Credential, Format, Hole, HolderMessage, Num, Pending, Presentation, Profile, Request, StandardVcError, Template, base64url,
    cbor_head, cbor_text, mso_header, verify,
};

const TIER: BinZkProfile = BinZkProfile::Everyday80;

/// A test key and textbook ECDSA (variable time, nonce from the test generator).
struct Key {
    d: U256,
    x: [u8; 32],
    y: [u8; 32],
}

fn n() -> U256 {
    U256(P256_ORDER_N)
}

fn scalar(rng: &mut XofRng) -> U256 {
    let mut b = [0u8; 32];
    rng.fill(&mut b);
    b[0] &= 0x7F;
    b[31] |= 1;
    U256::from_be_bytes(&b)
}

fn mul_n(a: &U256, b: &U256) -> U256 {
    divrem_wide(&a.mul_wide(b), &n()).1
}

impl Key {
    fn new(rng: &mut XofRng) -> Self {
        let d = scalar(rng);
        let (x, y) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().unwrap();
        Self { d, x: x.to_be_bytes(), y: y.to_be_bytes() }
    }

    fn sign(&self, digest: &[u8; 32], rng: &mut XofRng) -> [u8; 64] {
        let k = scalar(rng);
        let (x, _) = ProjectivePoint::GENERATOR.mul_scalar(&k).to_affine().unwrap();
        let reduce = |v: &U256| mul_n(v, &U256([1, 0, 0, 0]));
        let r = reduce(&x);
        let (sum, carry) = mul_n(&r, &self.d).adc(&reduce(&U256::from_be_bytes(digest)));
        assert!(!carry, "a sum of two residues that needs 257 bits: take another nonce");
        let s = mul_n(&inv_mod(k, Modulus::N), &reduce(&sum));
        let mut out = [0u8; 64];
        out[..32].copy_from_slice(&r.to_be_bytes());
        out[32..].copy_from_slice(&s.to_be_bytes());
        out
    }
}

fn sd_jwt(rng: &mut XofRng) -> (Profile, Request, Credential, Key) {
    let (issuer, holder) = (Key::new(rng), Key::new(rng));
    let mut salt = || {
        let mut b = [0u8; 16];
        rng.fill(&mut b);
        base64url(&b)
    };
    let birth = base64url(format!(r#"["{}","birthdate","1990-05-17"]"#, salt()).as_bytes());
    let country = base64url(format!(r#"["{}","nationality","NZ"]"#, salt()).as_bytes());
    let mut digests = vec![base64url(&sha256(country.as_bytes())), base64url(&sha256(birth.as_bytes()))];
    digests.extend((0..6).map(|_| base64url(&sha256(salt().as_bytes()))));
    let header = format!("{}.", base64url(br#"{"alg":"ES256","typ":"dc+sd-jwt","kid":"issuer-key-1"}"#));
    let (iat, exp) = (1_766_000_000u64, 1_797_536_000u64);
    let doc = format!(
        r#"{{"iss":"https://issuer.example","iat":{iat},"exp":{exp},"vct":"urn:eudi:pid:1","_sd_alg":"sha-256","_sd":["{}"],"cnf":{{"jwk":{{"kty":"EC","crv":"P-256","x":"{}","y":"{}"}}}}}}"#,
        digests.join(r#"",""#),
        base64url(&holder.x),
        base64url(&holder.y)
    );
    let mut t = Template::new()
        .lit(r#"{"iss":"https://issuer.example","iat":"#)
        .hole("iat", 10, Hole::Raw)
        .lit(r#","exp":"#)
        .hole("exp", 10, Hole::Raw)
        .lit(r#","vct":"urn:eudi:pid:1","_sd_alg":"sha-256","_sd":["#);
    for i in 0..digests.len() {
        t = t.lit(if i == 0 { "\"" } else { ",\"" }).hole(format!("d{i}"), 43, Hole::Plain).lit("\"");
    }
    let doc_t = t
        .lit(r#"],"cnf":{"jwk":{"kty":"EC","crv":"P-256","x":""#)
        .hole("x", 43, Hole::Plain)
        .lit(r#"","y":""#)
        .hole("y", 43, Hole::Plain)
        .lit(r#""}}}"#);
    let signature = issuer.sign(&sha256(format!("{header}{}", base64url(doc.as_bytes())).as_bytes()), rng);
    let birth_t = Template::new().lit("[\"").hole("salt", 22, Hole::Plain).lit("\",\"birthdate\",\"").hole("date", 10, Hole::Plain).lit("\"]");
    let country_t = Template::new().lit("[\"").hole("salt", 22, Hole::Plain).lit("\",\"nationality\",\"NZ\"]");
    let request = Request {
        nums: [
            Num::numeral(&doc_t, "exp", 1_770_000_000, 9_999_999_999).unwrap(),
            Num::numeral(&doc_t, "iat", 1_000_000_000, 1_770_000_000).unwrap(),
            Num::none(),
        ],
        claims: [
            Claim { num: Num::date(&birth_t, "date", 1000_01_01, 2008_12_23).unwrap(), template: birth_t },
            Claim { template: country_t, num: Num::none() },
        ],
        ..request("salt")
    };
    let profile = Profile {
        format: Format::SdJwt,
        issuer: (issuer.x, issuer.y),
        header: header.into_bytes(),
        digests: (0..digests.len()).map(|i| format!("d{i}")).collect(),
        doc: doc_t,
        key_x: "x".into(),
        key_y: "y".into(),
    };
    (profile, request, Credential { doc: doc.into_bytes(), signature, disclosures: [birth.into_bytes(), country.into_bytes()] }, holder)
}

fn request(salt: &str) -> Request {
    let blank = || Claim { template: Template::new(), num: Num::none() };
    Request {
        claims: [blank(), blank()],
        nums: [Num::none(), Num::none(), Num::none()],
        salt: salt.into(),
        issuer_epoch: 7,
        scope: [0x51; 32],
        leaf_holder: [0x33; 32],
        eff_budget: 1000,
        eff_ops: 3,
        bus_schema: 9,
        context: b"venue 12".to_vec(),
    }
}

/// `IssuerSignedItemBytes` of one element, whose value is `value` in CBOR, and its template's literal parts.
fn signed_item(id: u8, random: &[u8; 32], name: &str, value: &[u8]) -> Vec<u8> {
    let mut m = vec![0xA4];
    cbor_text(&mut m, "digestID");
    m.push(id);
    cbor_text(&mut m, "random");
    cbor_head(&mut m, 2, 32);
    m.extend_from_slice(random);
    cbor_text(&mut m, "elementIdentifier");
    cbor_text(&mut m, name);
    cbor_text(&mut m, "elementValue");
    m.extend_from_slice(value);
    let mut out = vec![0xD8, 0x18];
    cbor_head(&mut out, 2, m.len());
    out.extend(m);
    out
}

fn full_date(d: &str) -> Vec<u8> {
    let mut v = vec![0xD9, 0x03, 0xEC];
    cbor_text(&mut v, d);
    v
}

/// The template of `bytes` with holes at the given ranges.
fn holes(bytes: &[u8], at: &[(String, usize, usize)]) -> Template {
    let (mut t, mut p) = (Template::new(), 0);
    for (name, off, len) in at {
        t = t.lit(&bytes[p..*off]).hole(name.clone(), *len, Hole::Raw);
        p = off + len;
    }
    t.lit(&bytes[p..])
}

fn find(hay: &[u8], needle: &[u8]) -> usize {
    hay.windows(needle.len()).position(|w| w == needle).unwrap()
}

fn mdl(rng: &mut XofRng) -> (Profile, Request, Credential, Key) {
    let (issuer, holder) = (Key::new(rng), Key::new(rng));
    let mut random = || {
        let mut b = [0u8; 32];
        rng.fill(&mut b);
        b
    };
    let (r0, r1) = (random(), random());
    let birth = signed_item(3, &r0, "birth_date", &full_date("1990-05-17"));
    let over = signed_item(5, &r1, "age_over_18", &[0xF5]);
    let mut digests: Vec<[u8; 32]> = (0..12).map(|_| random()).collect();
    digests[3] = sha256(&birth);
    digests[5] = sha256(&over);
    let mut m = vec![0xA6];
    let mut at: Vec<(String, usize, usize)> = Vec::new();
    cbor_text(&mut m, "version");
    cbor_text(&mut m, "1.0");
    cbor_text(&mut m, "digestAlgorithm");
    cbor_text(&mut m, "SHA-256");
    cbor_text(&mut m, "valueDigests");
    m.push(0xA1);
    cbor_text(&mut m, "org.iso.18013.5.1");
    m.push(0xAC);
    for (i, d) in digests.iter().enumerate() {
        m.push(i as u8);
        cbor_head(&mut m, 2, 32);
        at.push((format!("d{i}"), m.len(), 32));
        m.extend_from_slice(d);
    }
    cbor_text(&mut m, "deviceKeyInfo");
    m.push(0xA1);
    cbor_text(&mut m, "deviceKey");
    m.extend_from_slice(&[0xA4, 0x01, 0x02, 0x20, 0x01, 0x21, 0x58, 0x20]);
    at.push(("x".into(), m.len(), 32));
    m.extend_from_slice(&holder.x);
    m.extend_from_slice(&[0x22, 0x58, 0x20]);
    at.push(("y".into(), m.len(), 32));
    m.extend_from_slice(&holder.y);
    cbor_text(&mut m, "docType");
    cbor_text(&mut m, "org.iso.18013.5.1.mDL");
    cbor_text(&mut m, "validityInfo");
    m.push(0xA3);
    for (k, v) in [("signed", "2026-01-02T03:04:05Z"), ("validFrom", "2026-01-02T03:04:05Z"), ("validUntil", "2027-01-02T03:04:05Z")] {
        cbor_text(&mut m, k);
        m.extend_from_slice(&[0xC0, 0x74]);
        at.push((k.into(), m.len(), 20));
        m.extend_from_slice(v.as_bytes());
    }
    let doc_t = holes(&m, &at);
    let header = mso_header(m.len());
    let signature = issuer.sign(&sha256(&[&header[..], &m].concat()), rng);
    let birth_t = holes(&birth, &[("salt".into(), find(&birth, &r0), 32), ("date".into(), find(&birth, b"1990-05-17"), 10)]);
    let over_t = holes(&over, &[("salt".into(), find(&over, &r1), 32)]);
    let now = 2026_12_23_00_00_00;
    let request = Request {
        nums: [
            Num::date(&doc_t, "validUntil", now, u64::MAX).unwrap(),
            Num::date(&doc_t, "validFrom", 0, now).unwrap(),
            Num::none(),
        ],
        claims: [
            Claim { num: Num::date(&birth_t, "date", 1000_01_01, 2008_12_23).unwrap(), template: birth_t },
            Claim { template: over_t, num: Num::none() },
        ],
        ..request("salt")
    };
    let profile = Profile {
        format: Format::Mdl,
        issuer: (issuer.x, issuer.y),
        header,
        digests: (0..12).map(|i| format!("d{i}")).collect(),
        doc: doc_t,
        key_x: "x".into(),
        key_y: "y".into(),
    };
    (profile, request, Credential { doc: m, signature, disclosures: [birth, over] }, holder)
}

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
    accepts_and_binds(sd_jwt(&mut rng), kb(), &mut rng);
}

#[test]
fn mdl_presentation_verifies_and_binds() {
    let mut rng = XofRng::from_seed([2; 32]);
    let m = HolderMessage::MdocDevice { doc_type: "org.iso.18013.5.1.mDL".into() };
    accepts_and_binds(mdl(&mut rng), m, &mut rng);
}

/// A credential that does not meet the request is refused before any proof, and a wrong device key when proving.
#[test]
fn a_credential_outside_the_request_is_refused() {
    let mut rng = XofRng::from_seed([3; 32]);
    let (p, r, c, _) = sd_jwt(&mut rng);
    let mut young = r.clone();
    young.claims[0].num.hi = 1990_05_16;
    assert!(Pending::new(&p, &young, &c, &mut rng).is_err());
    let mut swapped = c.clone();
    swapped.disclosures[0] = base64url(br#"["AAAAAAAAAAAAAAAAAAAAAA","birthdate","1950-05-17"]"#).into_bytes();
    assert!(Pending::new(&p, &r, &swapped, &mut rng).is_err(), "a disclosure the issuer did not sign");
    let thief = Key::new(&mut rng);
    assert!(present(&p, &r, &c, &thief, kb(), &mut rng).is_err(), "another device's signature");
}
