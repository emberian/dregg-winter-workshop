//! Generates the WebAuthn assertion vectors of `panzk-passkey`.
//!
//! The positive vectors come out of a real software client and authenticator (passkey-rs:
//! `passkey-client` builds and hashes the clientDataJSON, `passkey-authenticator` writes the
//! authenticator data and signs). Each negative vector changes one thing of a positive one and, when
//! the change is inside the signed bytes, re-signs with the credential's own key, so that exactly
//! one check of `PanZk.Passkey.Relation.verifies` fails. Which one is recorded with the vector, and
//! the generated Lean file checks the record against the relation itself.
//!
//! Keys and blinding bytes are derived from fixed labels and ECDSA signing is RFC 6979, so a rerun
//! writes the same bytes.
//!
//! ```text
//! cargo run -p panzk-passkey-vectors -- <vectors.json> <Vectors.lean>
//! ```

use std::fmt::Write as _;

use p256::ecdsa::{Signature, SigningKey, VerifyingKey, signature::Signer};
use passkey::authenticator::{Authenticator, UiHint, UserCheck, UserValidationMethod};
use passkey::client::{Client, ClientData};
use passkey::crypto::rust_crypto::RustCryptoBackend;
use passkey::types::ctap2::{Aaguid, Ctap2Error};
use passkey::types::webauthn::{
    AttestationConveyancePreference, CredentialRequestOptions, PublicKeyCredentialRequestOptions,
    UserVerificationRequirement,
};
use passkey::types::{Bytes, Passkey};
use serde::Serialize;
use sha2::{Digest, Sha256};

const RP_ID: &str = "example.com";
const ORIGIN: &str = "https://example.com";
/// The counter the stored credential holds before the assertion; the authenticator signs one more.
const COUNTER_BEFORE: u32 = 41;

fn sha256(bytes: &[u8]) -> Vec<u8> {
    Sha256::digest(bytes).to_vec()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A P-256 key from a label: the scalar is SHA-256 of the label.
fn key_from_label(label: &str) -> SigningKey {
    SigningKey::from_slice(&sha256(label.as_bytes())).expect("a SHA-256 output below n")
}

/// The CTAP2 canonical COSE_Key of an ES256 public key.
fn cose_public(vk: &VerifyingKey) -> Vec<u8> {
    let point = vk.to_sec1_point(false);
    let mut out = vec![0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20];
    out.extend_from_slice(point.x().expect("uncompressed"));
    out.extend_from_slice(&[0x22, 0x58, 0x20]);
    out.extend_from_slice(point.y().expect("uncompressed"));
    out
}

struct Approve;

#[async_trait::async_trait]
impl UserValidationMethod for Approve {
    type PasskeyItem = Passkey;

    async fn check_user<'a>(
        &self,
        _hint: UiHint<'a, Self::PasskeyItem>,
        presence: bool,
        verification: bool,
    ) -> Result<UserCheck, Ctap2Error> {
        Ok(UserCheck { presence, verification })
    }

    fn is_presence_enabled(&self) -> bool {
        true
    }

    fn is_verification_enabled(&self) -> Option<bool> {
        Some(true)
    }
}

/// The member Chrome appends to every clientDataJSON.
#[derive(Clone, Serialize)]
struct ChromeExtra {
    other_keys_can_be_added_here: String,
}

struct Chrome;

impl ClientData<ChromeExtra> for Chrome {
    fn extra_client_data(&self) -> ChromeExtra {
        ChromeExtra {
            other_keys_can_be_added_here: "do not compare clientDataJSON against a template. See https://goo.gl/yabPex"
                .into(),
        }
    }

    fn client_data_hash(&self) -> Option<Vec<u8>> {
        None
    }
}

struct NoExtra;

impl ClientData<()> for NoExtra {
    fn extra_client_data(&self) {}

    fn client_data_hash(&self) -> Option<Vec<u8>> {
        None
    }
}

#[derive(Clone, Serialize)]
struct Statement {
    rp_id: String,
    challenge: String,
    origin: String,
    stored_sign_count: u32,
    require_uv: bool,
    key_commitment: String,
}

#[derive(Clone, Serialize)]
struct Assertion {
    authenticator_data: String,
    client_data_json: String,
    credential_public_key: String,
    blind: String,
    sig_r: String,
    sig_s: String,
}

#[derive(Clone, Serialize)]
struct Vector {
    name: String,
    comment: String,
    /// The checks of `PanZk.Passkey.Relation.checks` that fail; empty for a valid assertion.
    failing: Vec<String>,
    statement: Statement,
    assertion: Assertion,
}

/// Everything about one assertion in bytes, before hex encoding.
#[derive(Clone)]
struct Raw {
    rp_id: String,
    challenge: Vec<u8>,
    origin: String,
    stored: u32,
    require_uv: bool,
    commitment: Vec<u8>,
    auth_data: Vec<u8>,
    cdj: Vec<u8>,
    cose: Vec<u8>,
    blind: Vec<u8>,
    sig: Signature,
}

impl Raw {
    fn vector(&self, name: &str, comment: &str, failing: &[&str]) -> Vector {
        let (r, s) = self.sig.split_bytes();
        Vector {
            name: name.into(),
            comment: comment.into(),
            failing: failing.iter().map(|s| s.to_string()).collect(),
            statement: Statement {
                rp_id: self.rp_id.clone(),
                challenge: hex(&self.challenge),
                origin: self.origin.clone(),
                stored_sign_count: self.stored,
                require_uv: self.require_uv,
                key_commitment: hex(&self.commitment),
            },
            assertion: Assertion {
                authenticator_data: hex(&self.auth_data),
                client_data_json: hex(&self.cdj),
                credential_public_key: hex(&self.cose),
                blind: hex(&self.blind),
                sig_r: hex(&r),
                sig_s: hex(&s),
            },
        }
    }

    /// Sign `authData ‖ SHA-256(clientDataJSON)` again with `key`.
    fn resign(mut self, key: &SigningKey) -> Self {
        let mut msg = self.auth_data.clone();
        msg.extend(sha256(&self.cdj));
        self.sig = key.sign(&msg);
        self
    }
}

/// Run the client and authenticator once for `challenge`, with the credential of `key`.
async fn assert<E: Serialize + Clone>(key: &SigningKey, challenge: &[u8], client_data: impl ClientData<E>) -> Raw {
    let vk = VerifyingKey::from(key);
    let point = vk.to_sec1_point(false);
    let private = coset::CoseKeyBuilder::new_ec2_priv_key(
        coset::iana::EllipticCurve::P_256,
        point.x().expect("uncompressed").to_vec(),
        point.y().expect("uncompressed").to_vec(),
        key.to_bytes().to_vec(),
    )
    .algorithm(coset::iana::Algorithm::ES256)
    .build();
    let passkey = Passkey {
        key: private,
        credential_id: sha256(b"panzk passkey vector credential").into(),
        rp_id: RP_ID.into(),
        user_handle: Some(Bytes::from(b"user-0001".to_vec())),
        username: Some("alice@example.com".into()),
        user_display_name: Some("Alice".into()),
        counter: Some(COUNTER_BEFORE),
        extensions: Default::default(),
    };
    let authenticator = Authenticator::new(Aaguid::new_empty(), Some(passkey), Approve, RustCryptoBackend);
    let mut client = Client::new(authenticator);
    let request = CredentialRequestOptions {
        public_key: PublicKeyCredentialRequestOptions {
            challenge: challenge.to_vec().into(),
            timeout: None,
            rp_id: Some(RP_ID.into()),
            allow_credentials: None,
            user_verification: UserVerificationRequirement::Required,
            hints: None,
            attestation: AttestationConveyancePreference::None,
            attestation_formats: None,
            extensions: None,
        },
    };
    let origin = url::Url::parse(ORIGIN).expect("origin");
    let cred = client.authenticate(&origin, request, client_data).await.expect("the authenticator signs");
    let response = cred.response;
    let auth_data = response.authenticator_data.to_vec();
    let cdj = response.client_data_json.to_vec();
    let sig = Signature::from_der(&response.signature).expect("a DER signature");
    let cose = cose_public(&vk);
    let blind = sha256(b"panzk passkey vector blind");
    let mut committed = cose.clone();
    committed.extend(&blind);
    Raw {
        rp_id: RP_ID.into(),
        challenge: challenge.to_vec(),
        origin: ORIGIN.into(),
        stored: COUNTER_BEFORE,
        require_uv: false,
        commitment: sha256(&committed),
        auth_data,
        cdj,
        cose,
        blind,
        sig,
    }
}

/// `cdj` with `tail` in place of its final `}`.
fn with_tail(cdj: &[u8], tail: &str) -> Vec<u8> {
    assert_eq!(cdj.last(), Some(&b'}'));
    let mut out = cdj[..cdj.len() - 1].to_vec();
    out.extend_from_slice(tail.as_bytes());
    out
}

#[tokio::main(flavor = "current_thread")]
async fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, json_out, lean_out] = args.as_slice() else {
        eprintln!("usage: panzk-passkey-vectors <vectors.json> <Vectors.lean>");
        std::process::exit(2);
    };
    let key = key_from_label("panzk passkey vector key A");
    let other = key_from_label("panzk passkey vector key B");
    let challenge = sha256(b"panzk passkey vector challenge");

    let base = assert(&key, &challenge, NoExtra).await;
    let chrome = assert(&key, &challenge, Chrome).await;
    let flags = base.auth_data[32];
    let mut v = Vec::new();

    v.push(base.vector("valid", "client and authenticator output, unchanged", &[]));
    let mut uv = base.clone();
    uv.require_uv = true;
    v.push(uv.vector("valid_uv_required", "the RP requires UV and the authenticator verified the user", &[]));
    v.push(chrome.vector("valid_chrome_member", "clientDataJSON with the member Chrome appends", &[]));

    let mut x = base.clone();
    x.rp_id = "evil.example".into();
    v.push(x.vector("wrong_rp_id", "the statement names another RP ID", &["rpIdHash"]));

    let mut x = base.clone();
    x.challenge = sha256(b"another challenge");
    v.push(x.vector("wrong_challenge", "the statement names another challenge", &["clientData"]));

    let mut x = base.clone();
    x.origin = "https://evil.example".into();
    v.push(x.vector("wrong_origin", "the statement names another origin", &["clientData"]));

    let mut x = base.clone();
    x.auth_data[32] = flags & !0x01;
    v.push(x.resign(&key).vector("up_clear", "UP cleared and re-signed", &["userPresent"]));

    let mut x = base.clone();
    x.auth_data[32] = flags & !0x04;
    x.require_uv = true;
    v.push(x.resign(&key).vector("uv_missing", "the RP requires UV; UV cleared and re-signed", &["userVerified"]));

    let mut x = base.clone();
    x.auth_data[32] = (flags & !0x08) | 0x10;
    v.push(x.resign(&key).vector("bs_without_be", "BS set without BE, re-signed", &["backupState"]));

    let mut x = base.clone();
    x.auth_data[32] = flags | 0x80;
    v.push(x.resign(&key).vector("ed_without_extensions", "ED set on 37 bytes of authenticator data, re-signed", &["authDataShape"]));

    let mut x = base.clone();
    x.stored = COUNTER_BEFORE + 1;
    v.push(x.vector("counter_replay", "the RP already saw this counter value", &["signCount"]));

    let mut x = base.clone();
    let (r, s) = x.sig.split_bytes();
    let mut s = s.to_vec();
    s[31] ^= 1;
    x.sig = Signature::from_scalars(<[u8; 32]>::try_from(r.as_slice()).unwrap(), <[u8; 32]>::try_from(s.as_slice()).unwrap())
        .expect("still in range");
    v.push(x.vector("tampered_signature", "one bit of s flipped", &["signature"]));

    let mut x = base.clone();
    x.cose = cose_public(&VerifyingKey::from(&other));
    let mut committed = x.cose.clone();
    committed.extend(&x.blind);
    x.commitment = sha256(&committed);
    v.push(x.vector("swapped_key", "the commitment and COSE_Key are another key's; the signature is key A's", &["signature"]));

    let mut x = base.clone();
    x.blind[0] ^= 1;
    v.push(x.vector("wrong_blind", "the blinding bytes do not open the commitment", &["keyCommitment"]));

    let mut x = base.clone();
    x.cdj = with_tail(&base.cdj, ",\"origin\":\"https://evil.example\"}");
    v.push(x.resign(&key).vector(
        "duplicate_origin",
        "a second origin member after the prefix, re-signed: limited verification passes, JSON.parse reads the second",
        &["clientData"],
    ));

    let mut x = base.clone();
    x.cdj = with_tail(&base.cdj, ",\"\\u006frigin\":\"https://evil.example\"}");
    v.push(x.resign(&key).vector("escaped_origin_key", "the second origin member's key escaped, re-signed", &["clientData"]));

    let mut x = base.clone();
    x.cdj = with_tail(&base.cdj, ",\"x\":}");
    v.push(x.resign(&key).vector("malformed_json", "a member without a value after the prefix, re-signed", &["clientData"]));

    // The same length as `valid`, so the same program: the prefix, then `,` and nothing more. Limited
    // verification (§5.8.1.2) accepts it; it is not JSON.
    let mut x = base.clone();
    x.cdj = base.cdj[..base.cdj.len() - 1].to_vec();
    x.cdj.push(b',');
    v.push(x.resign(&key).vector(
        "truncated_after_prefix",
        "the prefix followed by a comma and nothing else, re-signed: as long as `valid`; limited verification passes, the parse does not",
        &["clientData"],
    ));

    // As long as `valid_chrome_member`: a second origin, then a filler member.
    let mut x = chrome.clone();
    let head = ",\"origin\":\"https://evil.example\",\"x\":\"";
    let fill = chrome.cdj.len() - (base.cdj.len() - 1) - head.len() - 2;
    x.cdj = with_tail(&base.cdj, &format!("{head}{}\"}}", "a".repeat(fill)));
    assert_eq!(x.cdj.len(), chrome.cdj.len());
    v.push(x.resign(&key).vector(
        "duplicate_origin_chrome_length",
        "a second origin member and a filler, re-signed: as long as `valid_chrome_member`",
        &["clientData"],
    ));

    // As long as `valid_chrome_member`: a 240-byte JSON text, then a 0 byte. Padded with zeros it is
    // the same word as the text alone, which the automaton accepts; it is not JSON.
    let mut x = chrome.clone();
    let head = ",\"x\":\"";
    let fill = chrome.cdj.len() - 1 - (base.cdj.len() - 1) - head.len() - 2;
    x.cdj = with_tail(&base.cdj, &format!("{head}{}\"}}", "a".repeat(fill)));
    x.cdj.push(0);
    assert_eq!(x.cdj.len(), chrome.cdj.len());
    v.push(x.resign(&key).vector(
        "trailing_zero_chrome_length",
        "a JSON text followed by a 0 byte, re-signed: as long as `valid_chrome_member`",
        &["clientData"],
    ));

    std::fs::write(json_out, serde_json::to_string_pretty(&v).expect("json") + "\n").expect("write the vectors");
    std::fs::write(lean_out, lean(&v)).expect("write the Lean vectors");
}

fn lean_bytes(hex_str: &str) -> String {
    let bytes: Vec<String> = (0..hex_str.len()).step_by(2).map(|i| format!("0x{}", &hex_str[i..i + 2])).collect();
    format!("[{}]", bytes.join(", "))
}

fn lean_string(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

/// The vectors as Lean definitions, each with a `#guard` that `failing` is what was recorded.
fn lean(v: &[Vector]) -> String {
    let mut out = String::from(
        "import PanZk.Passkey.Relation\n\n\
         /-! # WebAuthn assertion vectors\n\n\
         Generated by `crates/panzk-passkey-vectors` from a software client and authenticator; do not\n\
         edit. Each vector records the checks of `PanZk.Passkey.checks` it fails, and the `#guard` below\n\
         it evaluates the relation itself on the bytes. -/\n\n\
         namespace PanZk.Passkey.Vectors\n\nopen PanZk.Passkey\n\n",
    );
    for x in v {
        let st = &x.statement;
        let a = &x.assertion;
        let name = &x.name;
        let _ = writeln!(out, "/-- {} -/", x.comment);
        let _ = writeln!(out, "def {name}_st : Statement where");
        let _ = writeln!(out, "  rpId := ascii {}", lean_string(&st.rp_id));
        let _ = writeln!(out, "  challenge := {}", lean_bytes(&st.challenge));
        let _ = writeln!(out, "  origin := {}", lean_string(&st.origin));
        let _ = writeln!(out, "  storedSignCount := {}", st.stored_sign_count);
        let _ = writeln!(out, "  requireUV := {}", st.require_uv);
        let _ = writeln!(out, "  keyCommitment := #v{}\n", lean_bytes(&st.key_commitment));
        let _ = writeln!(out, "def {name}_a : Assertion where");
        let _ = writeln!(out, "  authData := {}", lean_bytes(&a.authenticator_data));
        let _ = writeln!(out, "  clientDataJSON := {}", lean_bytes(&a.client_data_json));
        let _ = writeln!(out, "  credentialPublicKey := {}", lean_bytes(&a.credential_public_key));
        let _ = writeln!(out, "  blind := {}", lean_bytes(&a.blind));
        let _ = writeln!(out, "  sigR := 0x{}", a.sig_r);
        let _ = writeln!(out, "  sigS := 0x{}\n", a.sig_s);
        let failing: Vec<String> = x.failing.iter().map(|f| lean_string(f)).collect();
        let _ = writeln!(out, "#guard failing {name}_st {name}_a == [{}]\n", failing.join(", "));
    }
    out.push_str("end PanZk.Passkey.Vectors\n");
    out
}
