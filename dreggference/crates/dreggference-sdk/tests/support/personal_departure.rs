//! Parent metadata cannot substitute for either child verifier.
use super::{hex, home, key, personal_view, save, Pin, Policy, WormholeSigner};
use dreggference_sdk::{dreggfi_router::draw_os_bytes, personal::recovery::MachineImage};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::lair::{
    continuation::Outcome,
    obligations::{portal, Authority, Book},
};
use std::{fs, path::Path};
type Id = [u8; 32];
fn load(root: &Path, name: &str) -> Vec<u8> {
    fs::read(root.join(name)).unwrap()
}
fn authority(root: &Path, p: &Policy) -> Authority {
    Authority {
        lair_id: u64::from_le_bytes(load(root, "parent/identity").try_into().unwrap()),
        owner: p.owner,
        executor: load(root, "parent/executor").try_into().unwrap(),
    }
}
fn service(root: &Path) -> Id {
    sha256(&[b"personal/lease/v1", &load(root, "service-head")])
}
fn payment(root: &Path, approved: &[u8]) -> Id {
    sha256(&[
        b"personal/payment/v1",
        &sha256(&[approved]),
        &sha256(&[&load(root, "finish")]),
    ])
}
fn snapshot(dir: &Path, name: &str, book: &Book) {
    let (seq, head) = book.tip();
    save(&dir.join(name), &book.encode());
    save(
        &dir.join(format!("{name}.pin")),
        &[seq.to_le_bytes().as_slice(), &head].concat(),
    );
}
fn read(root: &Path, p: &Policy, name: &str) -> Book {
    let dir = root.join("parent");
    let bytes = load(&dir, &format!("{name}.pin"));
    let tip = (
        u64::from_le_bytes(bytes[..8].try_into().unwrap()),
        bytes[8..].try_into().unwrap(),
    );
    Book::restore(authority(root, p), &load(&dir, name), tip).unwrap()
}
pub(super) fn admit(root: &Path, p: &Policy, approved: &[u8]) {
    let dir = root.join("parent");
    fs::create_dir(&dir).unwrap();
    let signer = key(6);
    save(&dir.join("identity"), &draw_os_bytes::<8>().unwrap());
    save(&dir.join("executor"), &signer.public_key());
    let mut book = Book::new(authority(root, p));
    let guard = portal().unwrap();
    // Service remains live while the second obligation resolves.
    for child in [service(root), payment(root, approved)] {
        assert!(book
            .admit(&guard, &dir, child, p.executor, &key(1), &signer)
            .unwrap());
    }
    snapshot(&dir, "departed", &book);
}
pub(super) fn record(root: &Path, p: &Policy, pin: Pin, id: Id) {
    let order = root.join("authority");
    let checked = p.recover_at(&order, pin, home(p), Some(id)).unwrap();
    let (approved, _) = p.finish_binding(&order, pin).unwrap();
    assert_eq!(
        checked.intent,
        p.opening(home(p), &approved).unwrap().0.intent_id()
    );
    let child = payment(root, &approved);
    let dir = root.join("parent");
    let guard = portal().unwrap();
    let executor = key(6);
    let mut book = Book::new(authority(root, p));
    assert_eq!(book.catch_up(&guard, &dir, &executor).unwrap(), 2);
    assert_eq!(book.tip(), read(root, p, "departed").tip());
    assert!(book
        .finish(&guard, &dir, child, id, &key(5), &executor)
        .is_err());
    assert!(book
        .finish(&guard, &dir, child, id, &key(4), &executor)
        .unwrap());
    assert!(!book
        .finish(&guard, &dir, child, id, &key(4), &executor)
        .unwrap());
    assert!(read(root, p, "departed")
        .check_current(&guard, &dir)
        .is_err());
    snapshot(&dir, "current", &book);
}
pub(super) fn verify(root: &Path, p: &Policy, pin: Pin, id: Id, out: &Outcome) {
    let dir = root.join("parent");
    let guard = portal().unwrap();
    let b = read(root, p, "current");
    b.check_current(&guard, &dir).unwrap();
    let (approved, _) = p.finish_binding(&root.join("authority"), pin).unwrap();
    assert_eq!(
        out.intent,
        p.opening(home(p), &approved).unwrap().0.intent_id()
    );
    assert_eq!(b.entries()[&payment(root, &approved)].terminal, Some(id));
    assert_eq!(
        b.entries()[&service(root)].terminal,
        personal_view::terminal(root)
    );
    assert_eq!(b.tip().0, 3);
    b.check_current(&guard, &dir).unwrap();
    println!(
        "Personal machine · {} obligations · {} signed events",
        b.entries().len(),
        b.tip().0
    );
}
use panzk_zkvm::wire::{WireReader, WireWriter};
use std::{
    io::{Read, Write},
    process::{Command, Stdio},
};
use zeroize::Zeroizing;

// Only controller data. Keep the live publication service, external pins,
// enrolled public keys and key custody outside this restore set.
fn records(name: &str) -> Vec<&'static str> {
    let mut files = vec![
        "finish",
        "parent/departed",
        "service/ledger",
        "service/grants",
        "service/watch",
        "service/worker",
        "service/terms",
        "service/ticket",
    ];
    if name == "paid" {
        files.extend([
            "parent/current",
            "service/authorized",
            "service/submitted",
            "service/paid",
            "service/proof",
        ]);
    }
    files
}

fn binding(root: &Path, name: &str) -> Id {
    let mut pins = vec![
        "guard",
        "finish-head",
        "service-head",
        "parent/departed.pin",
        "parent/executor",
        "parent/identity",
    ];
    if name == "paid" {
        pins.extend([
            "parent/current.pin",
            "service/paid-head",
            "service/submitted-head",
        ]);
    }
    let mut w = WireWriter::new();
    w.raw(b"personal/controller/v1");
    w.blob(name.as_bytes());
    for f in records(name) {
        w.blob(f.as_bytes());
    }
    for f in pins {
        w.blob(&load(root, f));
    }
    sha256(&[&w.finish()])
}

pub(super) struct Backup {
    key: Zeroizing<Id>,
    digest: Id,
    shards: [Vec<u8>; 3],
}

pub(super) fn lose_and_restore(
    root: &Path,
    p: &Policy,
    pin: Pin,
    name: &str,
    old: Option<Backup>,
) -> Backup {
    let dir = root.join("authority");
    let key = old
        .as_ref()
        .map(|b| b.key.clone())
        .unwrap_or_else(|| Zeroizing::new(draw_os_bytes::<32>().unwrap()));
    let image = MachineImage {
        policy: p,
        dir: &dir,
        payment: pin,
        binding: binding(root, name),
    };
    let mut w = WireWriter::new();
    let files = records(name);
    for path in &files {
        w.blob(&load(root, path));
    }
    let private = Zeroizing::new(w.finish());
    let (digest, shards) = image.backup(&key, &private).unwrap();
    let stores = root.join(format!("stores-{name}"));
    fs::create_dir(&stores).unwrap();
    for (i, shard) in shards.iter().enumerate() {
        save(&stores.join(i.to_string()), shard);
    }
    let absent = root.join("offline").join(name);
    fs::create_dir(&absent).unwrap();
    fs::rename(stores.join("1"), absent.join("lost-store")).unwrap();
    let ids = p.archive_ids(&dir, pin).unwrap();
    for id in &ids {
        fs::rename(dir.join(hex(id)), absent.join(hex(id))).unwrap();
    }
    for (i, path) in files.iter().enumerate() {
        fs::rename(root.join(path), absent.join(i.to_string())).unwrap();
    }
    let pair = [shards[0].as_slice(), shards[2].as_slice()];
    assert!(p.finish_binding(&dir, pin).is_err());
    assert!(image.restore(&[42; 32], digest, &pair).is_err());
    let blank = absent.join("untrusted");
    fs::create_dir(&blank).unwrap();
    assert!(MachineImage {
        dir: &blank,
        ..image
    }
    .restore(&key, digest, &pair)
    .is_err());
    assert!(MachineImage {
        binding: [0; 32],
        ..image
    }
    .restore(&key, digest, &pair)
    .is_err());
    if let Some(stale) = old {
        assert!(image
            .restore(&key, stale.digest, &[&stale.shards[0], &stale.shards[2]])
            .is_err());
        assert!(image
            .restore(&key, digest, &[&stale.shards[0], &shards[2]])
            .is_err());
    }
    assert!(ids.iter().all(|id| !dir.join(hex(id)).exists()));
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "cold_continuation",
            "--ignored",
            "--test-threads=1",
        ])
        .env("DWW_HOME_PHASE", format!("restore-{name}"))
        .env("DWW_HOME_ROOT", root)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    input.write_all(&key[..]).unwrap();
    input.write_all(&digest).unwrap();
    drop(input);
    assert_eq!(child.wait().unwrap().code(), Some(42));
    let mut count = 0;
    for id in &ids {
        let original = load(&absent, &hex(id));
        count += original.len();
        assert_eq!(load(&dir, &hex(id)), original);
    }
    for (i, path) in files.iter().enumerate() {
        let original = load(&absent, &i.to_string());
        count += original.len();
        assert_eq!(load(root, path), original);
    }
    println!(
        "{name}: recovered {count} private bytes from two {} B shards",
        shards[0].len()
    );
    Backup {
        key,
        digest,
        shards,
    }
}

pub(super) fn restore_cold(root: &Path, p: &Policy, name: &str) {
    let raw = load(root, "guard");
    let pin = Pin {
        funding: raw[..32].try_into().unwrap(),
        admission: raw[32..].try_into().unwrap(),
    };
    let mut key = Zeroizing::new([0; 32]);
    let mut digest = [0; 32];
    std::io::stdin().read_exact(&mut key[..]).unwrap();
    std::io::stdin().read_exact(&mut digest).unwrap();
    let stores = root.join(format!("stores-{name}"));
    let archive = root.join("authority");
    let image = MachineImage {
        policy: p,
        dir: &archive,
        payment: pin,
        binding: binding(root, name),
    };
    let plain = image
        .restore(&key, digest, &[&load(&stores, "0"), &load(&stores, "2")])
        .unwrap();
    let mut r = WireReader::new(&plain).unwrap();
    for path in records(name) {
        save(&root.join(path), r.blob(1 << 20).unwrap());
    }
    r.end().unwrap();
}

// Only verified child results close entries. A spent bit cannot certify a payout.
pub(super) fn close_service(root: &Path, p: &Policy) {
    let dir = root.join("parent");
    let terminal = personal_view::verify_paid(root);
    let portal = portal().unwrap();
    let mut book = read(root, p, "current");
    book.check_current(&portal, &dir).unwrap();
    assert!(book
        .finish(&portal, &dir, service(root), terminal, &key(4), &key(6))
        .unwrap());
    assert!(read(root, p, "current")
        .check_current(&portal, &dir)
        .is_err());
    snapshot(&dir, "closed", &book);
}
pub(super) fn read_closed(root: &Path, p: &Policy) {
    let guard = portal().unwrap();
    let dir = root.join("parent");
    let book = read(root, p, "closed");
    book.check_current(&guard, &dir).unwrap();
    assert_eq!(book.tip().0, 4);
    assert_eq!(
        book.entries()[&service(root)].terminal,
        Some(personal_view::verify_paid(root))
    );
    let raw = load(root, "guard");
    let pin = Pin {
        funding: raw[..32].try_into().unwrap(),
        admission: raw[32..].try_into().unwrap(),
    };
    let archive = root.join("authority");
    let (approved, _) = p.finish_binding(&archive, pin).unwrap();
    let winner = book.entries()[&payment(root, &approved)].terminal.unwrap();
    let confirmed = p.recover_at(&archive, pin, home(p), Some(winner)).unwrap();
    book.check_current(&guard, &dir).unwrap();
    personal_view::coverage::check_at(root,p,&confirmed,true);
    let view = personal_view::read_at(root, p, &confirmed, true);
    book.check_current(&guard, &dir).unwrap();
    println!(
        "Personal machine · {} completed obligations · {} signed events",
        book.entries().len(),
        book.tip().0
    );
    println!("{view}");
}

pub(super) fn inspect(root: &Path, p: &Policy) {
    if root.join("parent/closed.pin").exists() {
        return read_closed(root, p);
    }
    let raw = load(root, "guard");
    let pin = Pin {
        funding: raw[..32].try_into().unwrap(),
        admission: raw[32..].try_into().unwrap(),
    };
    let id = load(root, "settle-a").try_into().unwrap();
    let outcome = p
        .recover_at(&root.join("authority"), pin, home(p), Some(id))
        .unwrap();
    personal_view::coverage::check_at(root,p,&outcome,false);
    let view = personal_view::read_at(root, p, &outcome, false);
    verify(root, p, pin, id, &outcome);
    println!("{view}");
}

// Only at the initial cut. A retained prepared draft alone does not prove
// either child is unconsumed, especially on an exact finish retry.
pub(super) fn pending_current(root: &Path, p: &Policy) {
    let book=read(root,p,"departed");
    book.check_current(&portal().unwrap(), &root.join("parent")).unwrap();
    assert_eq!(book.entries().len(),2);
    assert!(book.entries().values().all(|entry|entry.terminal.is_none()));
    println!("Current parent pins both children unconsumed before first finish");
}
