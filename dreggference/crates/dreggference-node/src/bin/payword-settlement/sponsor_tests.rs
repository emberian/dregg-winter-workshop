//! The sponsor without a chain: package rules, restarts and lost replies
//! against an in-memory worker, then both halves over loopback HTTP with the
//! supervisor's desk from dreggference-lease and a chain the test drives.
use super::*;
use crate::wire::{ClaimReader, Desk};
use dreggference_wire::{
    coreceipt_flash::SettleOrRefundPool5PayWordArgs as Args,
    pool5_discovery::frame_v3,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS},
};
use std::{
    cell::{Cell, RefCell},
    io::{BufRead, BufReader},
    net::TcpListener,
    os::unix::fs::PermissionsExt,
    sync::{Arc, Mutex},
};

const OWNER: [u8; 32] = [0x12; 32];

/// The deployment of the Pool5 fixture description.
fn deployment() -> Deployment {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/network/pool5-devnet.json");
    Deployment::from_description(
        &dreggference_node::network::Description::read(&path, None).unwrap(),
    )
    .unwrap()
}
const SIG: &str =
    "3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333";

/// One discovery envelope with the canonical 512-byte bucket length.
fn discovery() -> Vec<u8> {
    let mut envelope = vec![0; 2126];
    envelope[..8].copy_from_slice(b"DRGDISC2");
    envelope[2126 - 516..2126 - 512].copy_from_slice(&512u32.to_le_bytes());
    envelope
}

fn ordered() -> Vec<Vec<u8>> {
    (0..2)
        .map(|slot| frame_v3(&discovery(), 0, slot).unwrap())
        .collect()
}

struct Claim {
    recipient: [u8; 32],
    mode: u64,
    refund: bool,
    envelopes: Vec<Vec<u8>>,
}

impl Claim {
    fn full() -> Self {
        Self {
            recipient: OWNER,
            mode: PAYWORD_SETTLE_MODE_TICKS,
            refund: false,
            envelopes: vec![discovery()],
        }
    }
    fn partial() -> Self {
        Self {
            refund: true,
            envelopes: ordered(),
            ..Self::full()
        }
    }
    fn timeout() -> Self {
        Self {
            mode: PAYWORD_SETTLE_MODE_REFUND,
            ..Self::full()
        }
    }
    /// The package as JSON, with the memo bound to these envelopes as a
    /// worker's wallet would bind it. The proof is empty.
    fn json(&self) -> Value {
        let views: Vec<&[u8]> = self.envelopes.iter().map(Vec::as_slice).collect();
        let memo = pool5_joinsplit_memo_hash(&views);
        let cm = |on: bool| {
            let mut word = [0; 32];
            word[0] = u8::from(on);
            word
        };
        let args = Args {
            pool_root: [1; 32],
            nullifier: [2; 32],
            payee_proceeds_cm: cm(self.mode == PAYWORD_SETTLE_MODE_TICKS),
            payer_refund_cm: cm(self.refund || self.mode == PAYWORD_SETTLE_MODE_REFUND),
            expiry_slot: 900,
            settle_mode: self.mode,
            memo_hash: memo,
        };
        let deployment = deployment();
        let pool = deployment.pool;
        json!({
            "job": {
                "route": {
                    "program": pool.program.to_bytes(), "pool_id": pool.pool_id,
                    "verifier": pool.verifier.to_bytes(), "vk": deployment.vk.to_bytes(),
                    "recipient": self.recipient, "recipient_token": null, "memo_hash": memo,
                },
                "scope": pool.scope, "tier": 1, "args": args.encode_bytes().to_vec(), "proof": [],
            },
            "envelopes": self.envelopes,
        })
    }
    fn bytes(&self) -> Vec<u8> {
        serde_json::to_vec(&self.json()).unwrap()
    }
}

fn raw(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).unwrap()
}

#[test]
fn pins_hold_before_the_signer() {
    let valid = Claim::full().json();
    validate(&raw(&valid), &deployment(), &OWNER).unwrap();
    assert!(validate(&raw(&valid), &deployment(), &[0x13; 32]).is_err());
    for field in [
        "program",
        "pool_id",
        "verifier",
        "vk",
        "recipient",
        "recipient_token",
    ] {
        let mut changed = valid.clone();
        changed["job"]["route"][field] = json!(vec![9u8; 32]);
        assert!(
            validate(&raw(&changed), &deployment(), &OWNER).is_err(),
            "{field}"
        );
    }
    // Opcode, the worker's proceeds commitment and the settlement mode.
    for offset in [0, 65, 137] {
        let mut changed = valid.clone();
        let byte = changed["job"]["args"][offset].as_u64().unwrap();
        changed["job"]["args"][offset] = json!(byte ^ 1);
        assert!(
            validate(&raw(&changed), &deployment(), &OWNER).is_err(),
            "{offset}"
        );
    }
    let mut changed = valid.clone();
    changed["job"]["tier"] = json!(2);
    assert!(validate(&raw(&changed), &deployment(), &OWNER).is_err());
    let mut changed = valid;
    changed["job"]["scope"] = json!(vec![9u8; 32]);
    assert!(validate(&raw(&changed), &deployment(), &OWNER).is_err());
    let error = validate(&Claim::timeout().bytes(), &deployment(), &OWNER)
        .err()
        .unwrap();
    assert!(error.contains("never timeout"), "{error}");
}

#[test]
fn partial_close_binds_both_deliveries_in_order() {
    validate(&Claim::partial().bytes(), &deployment(), &OWNER).unwrap();
    let both = ordered();
    let reversed: Vec<_> = both.iter().rev().cloned().collect();
    for envelopes in [vec![both[0].clone()], reversed, vec![discovery()]] {
        let claim = Claim {
            envelopes,
            ..Claim::partial()
        };
        assert!(validate(&claim.bytes(), &deployment(), &OWNER).is_err());
    }
    let full = Claim {
        envelopes: both,
        ..Claim::full()
    };
    assert!(validate(&full.bytes(), &deployment(), &OWNER).is_err());
    // Deliveries changed after the memo was bound are refused on parsing.
    let mut changed = Claim::full().json();
    changed["envelopes"][0][100] = json!(1);
    assert!(validate(&raw(&changed), &deployment(), &OWNER).is_err());
}

/// A worker host reachable only in memory.
#[derive(Default)]
struct Memory {
    queue: RefCell<Vec<String>>,
    package: Vec<u8>,
    calls: RefCell<Vec<&'static str>>,
    capacity: RefCell<Vec<bool>>,
    offline: Cell<bool>,
}
impl Memory {
    fn call(&self, name: &'static str) -> Step<()> {
        self.calls.borrow_mut().push(name);
        if self.offline.get() {
            return Err(Fault::Retry("worker unreachable".into()));
        }
        Ok(())
    }
    fn count(&self, name: &str) -> usize {
        self.calls.borrow().iter().filter(|c| **c == name).count()
    }
}
impl Worker for Memory {
    fn poll(&self, capacity: bool) -> Step<Vec<String>> {
        self.capacity.borrow_mut().push(capacity);
        self.call("poll")?;
        Ok(self.queue.borrow().clone())
    }
    fn fetch(&self, _: &str) -> Step<Vec<u8>> {
        self.call("fetch")?;
        Ok(self.package.clone())
    }
    fn report(&self, _: &str, signature: &str) -> Step<bool> {
        self.call("report")?;
        assert_eq!(signature, SIG);
        Ok(true)
    }
}

/// A submitter that answers from a script and counts its calls.
struct Script(RefCell<Vec<Step<(String, u64)>>>, Cell<usize>);
impl Script {
    fn new(results: Vec<Step<(String, u64)>>) -> Self {
        Self(RefCell::new(results), Cell::new(0))
    }
}
impl Submit for Script {
    fn settle(&self, package: &Path, _: &Path, _: Option<&Path>) -> Step<(String, u64)> {
        assert!(package.is_file());
        self.1.set(self.1.get() + 1);
        self.0.borrow_mut().remove(0)
    }
}
fn confirmed() -> Step<(String, u64)> {
    Ok((SIG.into(), 25))
}

fn key() -> Keypair {
    Keypair::new_from_array([7; 32])
}

fn state(budget: u64, max_tabs: usize) -> (tempfile::TempDir, Options) {
    let dir = tempfile::tempdir().unwrap();
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    SponsorBook::create(&dir.path().join("book.json"), key().pubkey(), budget).unwrap();
    let options = Options {
        deployment: deployment(),
        state: dir.path().into(),
        owner: OWNER,
        max_tabs,
        fee_limit: max_tabs as u64 * RESERVE,
        check: false,
    };
    (dir, options)
}

fn confirmations(o: &Options) -> Vec<Option<String>> {
    inventory(&o.state)
        .unwrap()
        .into_values()
        .map(|r| r.confirmed)
        .collect()
}

#[test]
fn worker_disappears_after_a_partial_claim_is_saved() {
    let (_dir, o) = state(RESERVE, 1);
    let data = Claim::partial().bytes();
    persist(&o.state.join(format!("{}.package", claim_id(&data))), &data).unwrap();
    let worker = Memory {
        package: data,
        ..Memory::default()
    };
    worker.offline.set(true);
    let chain = Script::new(vec![confirmed()]);
    assert!(matches!(step(&o, &worker, &chain), Err(Fault::Retry(_))));
    assert_eq!(*worker.calls.borrow(), ["report"]);
    assert_eq!(confirmations(&o), [Some(SIG.to_owned())]);
    assert!(matches!(step(&o, &worker, &chain), Err(Fault::Retry(_))));
    assert_eq!(chain.1.get(), 1);
}

#[test]
fn lost_response_keeps_the_package_and_never_settles_twice() {
    let (_dir, o) = state(RESERVE, 1);
    let data = Claim::full().bytes();
    let id = claim_id(&data);
    let worker = Memory {
        package: data,
        ..Memory::default()
    };
    let chain = Script::new(vec![Err(Fault::Retry("no status".into())), confirmed()]);
    assert_eq!(step(&o, &worker, &chain), Ok(true));
    assert_eq!(*worker.capacity.borrow(), [true]);
    worker.queue.borrow_mut().push(id);
    assert!(matches!(step(&o, &worker, &chain), Err(Fault::Retry(_))));
    assert_eq!(confirmations(&o), [None]);
    assert_eq!(worker.count("report"), 0);
    assert_eq!(step(&o, &worker, &chain), Ok(true));
    assert_eq!(worker.count("fetch"), 1);
    assert_eq!(confirmations(&o), [Some(SIG.to_owned())]);
    // The worker missed the first report. Repeat it without signing, then
    // stop offering capacity: the one lifetime claim is used.
    assert_eq!(step(&o, &worker, &chain), Ok(false));
    assert_eq!(worker.count("report"), 2);
    assert_eq!(worker.capacity.borrow().last(), Some(&false));
    assert_eq!(chain.1.get(), 2);
}

#[test]
fn a_second_unresolved_claim_or_a_mislabelled_package_stops_the_sponsor() {
    let (_dir, o) = state(RESERVE, 2);
    let data = Claim::full().bytes();
    let worker = Memory {
        queue: RefCell::new(vec!["ab".repeat(32)]),
        package: data.clone(),
        ..Memory::default()
    };
    let chain = Script::new(vec![]);
    assert!(matches!(step(&o, &worker, &chain), Err(Fault::Stop(_))));
    assert!(inventory(&o.state).unwrap().is_empty());
    for name in ["aa", "bb"] {
        persist(&o.state.join(format!("{}.package", name.repeat(32))), &data).unwrap();
    }
    // Two names, one content: counted once by content.
    assert_eq!(inventory(&o.state).unwrap().len(), 1);
    let other = Claim::partial().bytes();
    persist(
        &o.state.join(format!("{}.package", "cc".repeat(32))),
        &other,
    )
    .unwrap();
    assert!(matches!(step(&o, &worker, &chain), Err(Fault::Stop(_))));
    assert_eq!(chain.1.get(), 0);
}

/// The worker host's chain reading, set by the test.
#[derive(Default)]
struct Reading(Mutex<Option<String>>);
impl ClaimReader for Reading {
    fn executed(&self, _: &Path) -> Option<String> {
        self.0.lock().unwrap().clone()
    }
}

/// The supervisor's desk behind a loopback HTTP listener.
struct Supervisor {
    _temp: tempfile::TempDir,
    root: PathBuf,
    desk: Arc<Desk>,
    reading: Arc<Reading>,
    url: String,
}

fn supervisor() -> Supervisor {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("operator");
    fs::create_dir_all(root.join("leases")).unwrap();
    let desk = Arc::new(
        Desk::new(
            root.clone(),
            key().pubkey().to_bytes(),
            &wire::hex(&OWNER),
            [5; 32],
        )
        .unwrap(),
    );
    let reading = Arc::new(Reading::default());
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let (served, reader) = (desk.clone(), reading.clone());
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut input = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            input.read_line(&mut line).unwrap();
            let mut words = line.split(' ');
            let (method, path) = (
                words.next().unwrap().to_owned(),
                words.next().unwrap().to_owned(),
            );
            let (mut length, mut signature) = (0, None);
            loop {
                let mut header = String::new();
                input.read_line(&mut header).unwrap();
                if header == "\r\n" {
                    break;
                }
                let (name, value) = header.split_once(':').unwrap();
                let value = value.trim().to_owned();
                if name.eq_ignore_ascii_case("content-length") {
                    length = value.parse().unwrap();
                } else if name.eq_ignore_ascii_case(wire::SIGNATURE_HEADER) {
                    signature = Some(value);
                }
            }
            let mut body = vec![0; length];
            input.read_exact(&mut body).unwrap();
            let reply = served.serve(&*reader, &method, &path, signature.as_deref(), &body);
            let head = format!(
                "HTTP/1.1 {} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                reply.status,
                reply.body.len()
            );
            stream.write_all(head.as_bytes()).unwrap();
            stream.write_all(&reply.body).unwrap();
        }
    });
    Supervisor {
        _temp: temp,
        root,
        desk,
        reading,
        url,
    }
}

impl Supervisor {
    fn lease(&self, name: &str, package: &[u8]) -> PathBuf {
        let lease = self.root.join("leases").join(name.repeat(32));
        fs::create_dir(&lease).unwrap();
        let path = lease.join("settlement.json");
        fs::write(&path, package).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
        lease
    }
    fn sponsor(&self, key: Keypair) -> Http {
        Http::new(&self.url, key, OWNER).unwrap()
    }
}

#[test]
fn both_halves_over_loopback_settle_only_after_the_hosts_own_reading() {
    let host = supervisor();
    let package = Claim::partial().bytes();
    let lease = host.lease("34", &package);
    let record = lease.join("settled.signature");
    let (_dir, o) = state(2 * RESERVE, 2);

    // Without the pinned key's signature a poll lists nothing and is not
    // the sponsor's statement of capacity.
    let unsigned = ureq::post(&format!("{}{CLAIMS}", host.url))
        .send_bytes(br#"{"capacity":true,"fetch":null}"#);
    assert!(matches!(unsigned, Err(ureq::Error::Status(401, _))));
    let stranger = host.sponsor(Keypair::new_from_array([8; 32]));
    assert!(matches!(stranger.poll(true), Err(Fault::Stop(_))));
    assert!(!host.desk.live());

    let sponsor = host.sponsor(key());
    let chain = Script::new(vec![confirmed()]);
    assert_eq!(step(&o, &sponsor, &chain), Ok(true));
    assert_eq!(chain.1.get(), 1);
    // The sponsor's report alone settles nothing.
    assert!(!record.exists());
    assert_eq!(confirmations(&o), [Some(SIG.to_owned())]);

    // Another executed transaction is not this claim's settlement.
    *host.reading.0.lock().unwrap() = Some("4".repeat(88));
    assert_eq!(step(&o, &sponsor, &chain), Ok(true));
    assert!(!record.exists());

    *host.reading.0.lock().unwrap() = Some(SIG.into());
    assert_eq!(step(&o, &sponsor, &chain), Ok(true));
    assert_eq!(fs::read(&record).unwrap(), format!("{SIG}\n").as_bytes());
    assert_eq!(chain.1.get(), 1);
    // Capacity stated before the settlement no longer counts. The next
    // idle poll restores it.
    assert!(!host.desk.live());
    assert_eq!(step(&o, &sponsor, &chain), Ok(true));
    assert!(host.desk.live());

    // A package for another worker owner, then a timeout refund: fetched,
    // refused, never saved or submitted.
    let other = host.lease(
        "35",
        &Claim {
            recipient: [0x13; 32],
            ..Claim::full()
        }
        .bytes(),
    );
    assert!(matches!(step(&o, &sponsor, &chain), Err(Fault::Stop(_))));
    fs::remove_file(other.join("settlement.json")).unwrap();
    host.lease("36", &Claim::timeout().bytes());
    let error = step(&o, &sponsor, &chain).unwrap_err();
    assert!(
        matches!(&error, Fault::Stop(m) if m.contains("never timeout")),
        "{error:?}"
    );
    assert_eq!(inventory(&o.state).unwrap().len(), 1);
    assert_eq!(chain.1.get(), 1);
}

#[test]
fn the_reserve_limit_ends_the_capacity_statements() {
    let host = supervisor();
    let sponsor = host.sponsor(key());
    let chain = Script::new(vec![]);
    let (_dir, o) = state(RESERVE - 5_000, 2);
    assert_eq!(step(&o, &sponsor, &chain), Ok(false));
    assert!(!host.desk.live());
    let (_dir, o) = state(RESERVE, 2);
    assert_eq!(step(&o, &sponsor, &chain), Ok(true));
    assert!(host.desk.live());
}
