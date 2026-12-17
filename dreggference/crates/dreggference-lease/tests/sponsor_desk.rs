//! The sponsor desk over a disposable operator directory. No listener, wallet
//! or chain: the test plays the fee payer and the worker host's chain reader.
use dreggference_lease::sponsor::{
    claim_id, signing_bytes, ClaimReader, Desk, Step, CHALLENGE, CLAIMS, FRESH, SETTLED,
};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use std::{
    cell::RefCell,
    fs::{self, Permissions},
    os::unix::fs::{symlink, PermissionsExt},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

const OWNER: &str = "1212121212121212121212121212121212121212121212121212121212121212";

struct Reader(RefCell<Option<String>>);
impl ClaimReader for Reader {
    fn executed(&self, _: &Path) -> Option<String> {
        self.0.borrow().clone()
    }
}

struct Host {
    _temp: tempfile::TempDir,
    root: PathBuf,
    desk: Desk,
    key: SigningKey,
    reader: Reader,
}

fn host() -> Host {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("operator");
    fs::create_dir_all(root.join("leases")).unwrap();
    let key = SigningKey::from_bytes(&[7; 32]);
    let desk = Desk::new(root.clone(), key.verifying_key().to_bytes(), OWNER, [3; 32]).unwrap();
    Host {
        _temp: temp,
        root,
        desk,
        key,
        reader: Reader(RefCell::new(None)),
    }
}

impl Host {
    fn lease(&self, name: u8, package: Option<&[u8]>) -> PathBuf {
        let dir = self.root.join("leases").join(format!("{name:02x}").repeat(32));
        fs::create_dir(&dir).unwrap();
        if let Some(bytes) = package {
            let path = dir.join("settlement.json");
            fs::write(&path, bytes).unwrap();
            fs::set_permissions(path, Permissions::from_mode(0o600)).unwrap();
        }
        dir
    }
    fn nonce(&self, now: Instant) -> Value {
        let Step::Reply(reply) = self.desk.request_at(now, "GET", CHALLENGE, None, &[]) else {
            unreachable!()
        };
        serde_json::from_slice::<Value>(&reply.body).unwrap()["nonce"].clone()
    }
    // A request as the fee payer sends it.
    fn body(&self, now: Instant, mut fields: Value) -> Vec<u8> {
        fields["nonce"] = self.nonce(now);
        fields["worker_owner"] = json!(OWNER);
        fields.to_string().into_bytes()
    }
    fn sign(&self, route: &str, body: &[u8]) -> String {
        let signature = self.key.sign(&signing_bytes(route, body));
        signature.to_bytes().iter().map(|b| format!("{b:02x}")).collect()
    }
    fn send(&self, route: &str, fields: Value) -> (u16, Vec<u8>) {
        let body = self.body(Instant::now(), fields);
        let signature = self.sign(route, &body);
        let reply = self
            .desk
            .serve(&self.reader, "POST", route, Some(&signature), &body);
        (reply.status, reply.body)
    }
    fn pending(&self, capacity: bool) -> Vec<String> {
        let (status, body) = self.send(CLAIMS, json!({"capacity":capacity,"fetch":null}));
        assert_eq!(status, 200);
        serde_json::from_value(serde_json::from_slice::<Value>(&body).unwrap()["pending"].take())
            .unwrap()
    }
}

#[test]
fn only_a_fresh_request_signed_by_the_pinned_key_is_heard() {
    let h = host();
    h.lease(0x21, Some(b"claim"));
    let start = Instant::now();
    let request = json!({"capacity":true,"fetch":null});
    let post = |now, signature: Option<&str>, body: &[u8]| {
        let Step::Reply(reply) = h.desk.request_at(now, "POST", CLAIMS, signature, body) else {
            unreachable!()
        };
        (reply.status, h.desk.live_at(now))
    };
    let body = h.body(start, request.clone());
    let good = h.sign(CLAIMS, &body);
    // No signature, another key, another route, and one changed body byte.
    let other = SigningKey::from_bytes(&[8; 32]).sign(&signing_bytes(CLAIMS, &body));
    let other: String = other.to_bytes().iter().map(|b| format!("{b:02x}")).collect();
    let mut changed = body.clone();
    let at = changed.iter().position(|&c| c == b't').unwrap();
    changed[at] = b'T';
    let crossed = h.sign(SETTLED, &body);
    for (signature, sent) in [
        (None, &body),
        (Some(other.as_str()), &body),
        (Some(crossed.as_str()), &body),
        (Some(good.as_str()), &changed),
    ] {
        assert_eq!(post(start, signature, sent), (401, false));
    }
    // A request for another worker owner, though signed, is not for this desk.
    let mut elsewhere = request.clone();
    elsewhere["nonce"] = h.nonce(start);
    elsewhere["worker_owner"] = json!("13".repeat(32));
    let elsewhere = elsewhere.to_string().into_bytes();
    assert_eq!(
        post(start, Some(&h.sign(CLAIMS, &elsewhere)), &elsewhere),
        (401, false)
    );
    // A nonce the desk never issued.
    let mut invented = request.clone();
    invented["nonce"] = json!("ab".repeat(32));
    invented["worker_owner"] = json!(OWNER);
    let invented = invented.to_string().into_bytes();
    assert_eq!(
        post(start, Some(&h.sign(CLAIMS, &invented)), &invented),
        (401, false)
    );
    // The untouched request is heard once, and its nonce never again.
    assert_eq!(post(start, Some(&good), &body), (200, true));
    assert_eq!(post(start, Some(&good), &body).0, 401);
    // The statement lapses, and so does an unused nonce.
    assert!(h.desk.live_at(start + FRESH - Duration::from_secs(1)));
    assert!(!h.desk.live_at(start + FRESH));
    let late = h.body(start, request);
    let signature = h.sign(CLAIMS, &late);
    assert_eq!(post(start + FRESH, Some(&signature), &late), (401, false));
    // A poll that states no capacity is answered and is not liveness.
    let h = host();
    assert!(h.pending(false).is_empty());
    assert!(!h.desk.live());
}

#[test]
fn the_desk_lists_and_serves_only_unsettled_private_packages() {
    let h = host();
    let first = h.lease(0x21, Some(b"first claim"));
    h.lease(0x22, None);
    let settled = h.lease(0x23, Some(b"settled claim"));
    fs::write(settled.join("settled.signature"), "A".repeat(85) + "\n").unwrap();
    let linked = h.root.join("leases").join("24".repeat(32));
    symlink(&first, &linked).unwrap();
    fs::create_dir(h.root.join("leases").join("staging")).unwrap();
    // Private lease material beside the package is never part of a reply.
    fs::write(first.join("grant.json"), b"OPENING").unwrap();
    fs::write(first.join("owner.prf"), b"OWNERSECRET").unwrap();
    let id = claim_id(b"first claim");
    assert_eq!(h.pending(true), [id.clone()]);
    let (status, package) = h.send(CLAIMS, json!({"capacity":false,"fetch":id}));
    assert_eq!((status, package.as_slice()), (200, &b"first claim"[..]));
    let unknown = claim_id(b"settled claim");
    assert_eq!(h.send(CLAIMS, json!({"capacity":false,"fetch":unknown})).0, 404);
    // A package other accounts could read is not handed out.
    let open = h.lease(0x25, Some(b"exposed"));
    fs::set_permissions(open.join("settlement.json"), Permissions::from_mode(0o644)).unwrap();
    assert_eq!(h.send(CLAIMS, json!({"capacity":true,"fetch":null})).0, 500);
}

#[test]
fn a_lease_is_settled_only_by_the_hosts_own_reading_of_the_reported_signature() {
    let h = host();
    let lease = h.lease(0x21, Some(b"claim"));
    let record = lease.join("settled.signature");
    let id = claim_id(b"claim");
    let paid = "A".repeat(85);
    let report = |signature: &str| {
        let (status, body) = h.send(SETTLED, json!({"claim":id,"signature":signature}));
        (status, String::from_utf8(body).unwrap())
    };
    assert_eq!(h.pending(true), [id.clone()]);
    assert!(h.desk.live());
    // Nothing on chain yet, then a different executed transaction.
    assert_eq!(report(&paid), (200, r#"{"settled":false}"#.into()));
    *h.reader.0.borrow_mut() = Some("B".repeat(85));
    assert_eq!(report(&paid), (200, r#"{"settled":false}"#.into()));
    assert!(!record.exists() && h.desk.live());
    // Malformed reports never reach the reader.
    assert_eq!(report("0").0, 400);
    // A claim this desk does not hold.
    let (_, body) = h.send(
        SETTLED,
        json!({"claim":claim_id(b"other"),"signature":paid}),
    );
    assert_eq!(body, br#"{"settled":false}"#);
    *h.reader.0.borrow_mut() = Some(paid.clone());
    assert_eq!(report(&paid), (200, r#"{"settled":true}"#.into()));
    assert_eq!(fs::read(&record).unwrap(), format!("{paid}\n").as_bytes());
    assert_eq!(fs::metadata(&record).unwrap().permissions().mode() & 0o777, 0o600);
    // The earlier capacity statement no longer counts, and the claim is gone.
    assert!(!h.desk.live());
    assert!(h.pending(false).is_empty());
    assert!(!h.desk.live());
    assert!(h.pending(true).is_empty());
    assert!(h.desk.live());
}
