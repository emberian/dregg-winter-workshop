//! Issuers of standard credentials, as they are today: an SD-JWT and an mDL built and signed with no field for this system.
#![allow(dead_code)]

use dsig_field::rng::XofRng;
use dsig_realcrypto::p256_ecdsa::{Modulus, ProjectivePoint, U256, divrem_wide, inv_mod};
use dsig_realcrypto::sha256::sha256;
use dsig_sidecar::fp256::P256_ORDER_N;
use panzk_zkvm::standard_vc::{Claim, Credential, Form, Format, Num, Profile, Request, base64url, cbor_head, cbor_text, mso_header};

/// A test key and textbook ECDSA (variable time, nonce from the test generator).
pub struct Key {
    d: U256,
    pub x: [u8; 32],
    pub y: [u8; 32],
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
    pub fn new(rng: &mut XofRng) -> Self {
        let d = scalar(rng);
        let (x, y) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().unwrap();
        Self { d, x: x.to_be_bytes(), y: y.to_be_bytes() }
    }

    pub fn sign(&self, digest: &[u8; 32], rng: &mut XofRng) -> [u8; 64] {
        let k = scalar(rng);
        let (x, _) = ProjectivePoint::GENERATOR.mul_scalar(&k).to_affine().unwrap();
        let reduce = |v: &U256| mul_n(v, &U256([1, 0, 0, 0]));
        let r = reduce(&x);
        // `k^-1 r d + k^-1 e`: each product is reduced, and a sum of two residues is reduced by one subtraction.
        let ki = inv_mod(k, Modulus::N);
        let (a, b) = (mul_n(&ki, &mul_n(&r, &self.d)), mul_n(&ki, &U256::from_be_bytes(digest)));
        let (sum, carry) = a.adc(&b);
        let (less, borrow) = sum.sbb(&n());
        let s = if carry || !borrow { less } else { sum };
        let mut out = [0u8; 64];
        out[..32].copy_from_slice(&r.to_be_bytes());
        out[32..].copy_from_slice(&s.to_be_bytes());
        out
    }
}

/// Whom a credential is of: the subject's name at the issuer and the family name, as JSON writes them, and the date of birth.
#[derive(Clone, Copy)]
pub struct Person {
    pub sub: &'static str,
    pub family: &'static str,
    pub born: &'static str,
}

pub const ADA: Person = Person { sub: "u-7", family: "Ng", born: "1990-05-17" };
/// A long name with what a string may have: letters beyond ASCII, an escaped quote and an escaped letter.
pub const BEA: Person = Person { sub: "urn:example:people:0000000000000042", family: r#"O\"Reilly-Z\u00fañiga de la Vega"#, born: "1971-12-01" };

/// An SD-JWT of `who`: the profile of its issuer, a request that opens the date of birth and the family name, the credential and its holder's key.
pub fn sd_jwt(rng: &mut XofRng, issuer: &Key, who: Person) -> (Profile, Request, Credential, Key) {
    let holder = Key::new(rng);
    let mut salt = || {
        let mut b = [0u8; 16];
        rng.fill(&mut b);
        base64url(&b)
    };
    let birth = base64url(format!(r#"["{}","birthdate","{}"]"#, salt(), who.born).as_bytes());
    let family = base64url(format!(r#"["{}","family_name","{}"]"#, salt(), who.family).as_bytes());
    let mut digests = vec![base64url(&sha256(family.as_bytes())), base64url(&sha256(birth.as_bytes()))];
    digests.extend((0..6).map(|_| base64url(&sha256(salt().as_bytes()))));
    let header = format!("{}.", base64url(br#"{"alg":"ES256","typ":"dc+sd-jwt","kid":"issuer-key-1"}"#));
    let (iat, exp) = (1_766_000_000u64, 1_829_000_000u64);
    let doc = format!(
        r#"{{"iss":"https://issuer.example","sub":"{}","iat":{iat},"exp":{exp},"vct":"urn:eudi:pid:1","_sd_alg":"sha-256","_sd":["{}"],"cnf":{{"jwk":{{"kty":"EC","crv":"P-256","x":"{}","y":"{}"}}}}}}"#,
        who.sub,
        digests.join(r#"",""#),
        base64url(&holder.x),
        base64url(&holder.y)
    );
    let mut t = Form::new()
        .lit(r#"{"iss":"https://issuer.example","sub":""#)
        .text_up_to("sub", 40)
        .lit(r#"","iat":"#)
        .digits("iat", 10)
        .lit(r#","exp":"#)
        .digits("exp", 10)
        .lit(r#","vct":"urn:eudi:pid:1","_sd_alg":"sha-256","_sd":["#);
    for i in 0..digests.len() {
        t = t.lit(if i == 0 { "\"" } else { ",\"" }).text(format!("d{i}"), 43).lit("\"");
    }
    let doc_t = t
        .lit(r#"],"cnf":{"jwk":{"kty":"EC","crv":"P-256","x":""#)
        .text("x", 43)
        .lit(r#"","y":""#)
        .text("y", 43)
        .lit(r#""}}}"#);
    let signature = issuer.sign(&sha256(format!("{header}{}", base64url(doc.as_bytes())).as_bytes()), rng);
    let birth_t = Form::new().lit("[\"").text("salt", 22).lit("\",\"birthdate\",\"").text("date", 10).lit("\"]");
    let family_t = Form::new().lit("[\"").text("salt", 22).lit("\",\"family_name\",\"").text_up_to("name", 64).lit("\"]");
    let request = Request {
        nums: [
            Num::numeral(&doc_t, "exp", 1_770_000_000, 9_999_999_999).unwrap(),
            Num::numeral(&doc_t, "iat", 1_000_000_000, 1_770_000_000).unwrap(),
            Num::none(),
        ],
        claims: [
            Claim { num: Num::date(&birth_t, "date", 1000_01_01, 2008_12_23).unwrap(), form: birth_t },
            Claim { form: family_t, num: Num::none() },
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
    (profile, request, Credential { doc: doc.into_bytes(), signature, disclosures: [birth.into_bytes(), family.into_bytes()] }, holder)
}

pub fn request(salt: &str) -> Request {
    let blank = || Claim { form: Form::new(), num: Num::none() };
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

/// The form of `bytes` with cells at the given ranges. A cell with a width of its own has a CBOR text up to that.
fn cells(bytes: &[u8], at: &[(String, usize, usize, Option<usize>)]) -> Form {
    let (mut t, mut p) = (Form::new(), 0);
    for (name, off, len, up_to) in at {
        t = t.lit(&bytes[p..*off]);
        t = match up_to {
            Some(width) => t.cbor_text_up_to(name.clone(), *width),
            None => t.raw(name.clone(), *len),
        };
        p = off + len;
    }
    t.lit(&bytes[p..])
}

fn find(hay: &[u8], needle: &[u8]) -> usize {
    hay.windows(needle.len()).position(|w| w == needle).unwrap()
}

/// An mDL of `who`, likewise.
pub fn mdl(rng: &mut XofRng, issuer: &Key, who: Person) -> (Profile, Request, Credential, Key) {
    let holder = Key::new(rng);
    let mut random = || {
        let mut b = [0u8; 32];
        rng.fill(&mut b);
        b
    };
    let (r0, r1) = (random(), random());
    let birth = signed_item(3, &r0, "birth_date", &full_date(who.born));
    let mut name = Vec::new();
    cbor_text(&mut name, who.family);
    let family = signed_item(5, &r1, "family_name", &name);
    let mut digests: Vec<[u8; 32]> = (0..12).map(|_| random()).collect();
    digests[3] = sha256(&birth);
    digests[5] = sha256(&family);
    let mut m = vec![0xA6];
    let mut at: Vec<(String, usize, usize, Option<usize>)> = Vec::new();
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
        at.push((format!("d{i}"), m.len(), 32, None));
        m.extend_from_slice(d);
    }
    cbor_text(&mut m, "deviceKeyInfo");
    m.push(0xA1);
    cbor_text(&mut m, "deviceKey");
    m.extend_from_slice(&[0xA4, 0x01, 0x02, 0x20, 0x01, 0x21, 0x58, 0x20]);
    at.push(("x".into(), m.len(), 32, None));
    m.extend_from_slice(&holder.x);
    m.extend_from_slice(&[0x22, 0x58, 0x20]);
    at.push(("y".into(), m.len(), 32, None));
    m.extend_from_slice(&holder.y);
    cbor_text(&mut m, "docType");
    cbor_text(&mut m, "org.iso.18013.5.1.mDL");
    cbor_text(&mut m, "validityInfo");
    m.push(0xA3);
    for (k, v) in [("signed", "2026-01-02T03:04:05Z"), ("validFrom", "2026-01-02T03:04:05Z"), ("validUntil", "2027-01-02T03:04:05Z")] {
        cbor_text(&mut m, k);
        m.extend_from_slice(&[0xC0, 0x74]);
        at.push((k.into(), m.len(), 20, None));
        m.extend_from_slice(v.as_bytes());
    }
    let doc_t = cells(&m, &at);
    let header = mso_header(m.len());
    let signature = issuer.sign(&sha256(&[&header[..], &m].concat()), rng);
    let len = || ("len".into(), 3, 1, None);
    let birth_t = cells(&birth, &[len(), ("salt".into(), find(&birth, &r0), 32, None), ("date".into(), find(&birth, who.born.as_bytes()), 10, None)]);
    let family_t = cells(&family, &[len(), ("salt".into(), find(&family, &r1), 32, None), ("name".into(), family.len() - name.len(), name.len(), Some(66))]);
    let now = 2026_12_23_00_00_00;
    let request = Request {
        nums: [
            Num::date(&doc_t, "validUntil", now, u64::MAX).unwrap(),
            Num::date(&doc_t, "validFrom", 0, now).unwrap(),
            Num::none(),
        ],
        claims: [
            Claim { num: Num::date(&birth_t, "date", 1000_01_01, 2008_12_23).unwrap(), form: birth_t },
            Claim { form: family_t, num: Num::none() },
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
    (profile, request, Credential { doc: m, signature, disclosures: [birth, family] }, holder)
}
