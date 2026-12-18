//! The Ed25519 batch of a captured mainnet slot as two proofs ([`dsig_sidecar::ed25519_batch`], the
//! construction of `Dsig.Sidecar.Ed25519Slot.slot_batch_sound`). Reads the circuits and run orders
//! `sidecar-emit ed25519-batch` writes (`circuits/ed25519_{sig128,sig80,key}.{qcir,qrun}`).
//!
//! * `ed25519_slot_batch_proves_and_verifies`: the first signatures of slot 482,658,242 prove and
//!   verify at Everyday80, committing every block and (`dense`, the measured prototype path)
//!   only the real copies; a different tie value, `P` or signature `S` does not verify.
//! * `measure_ed25519_slot_batch` (ignored): every signature of `ED25519_SLOT` (default
//!   482,658,242; `ED25519_N` takes the first `n`), at `ED25519_PROFILE` (`everyday80`, `lam = 80`, or
//!   `standard128`, `lam = 128`), `ED25519_DENSE=1` (both proofs commit only their real copies,
//!   `Sidecar::new_dense`, the prototype path) and `SIDECAR_RATE` (default 4): witness time, each proof's commit
//!   and finish, cold and warm, verify, proof bytes, peak RSS.

use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::BatchRate;
use dsig_sidecar::ed25519::challenge;
use dsig_sidecar::ed25519_batch::{Batch, BatchProof, CopyLayout, Curve, Item, Public, Witness, witness};
use dsig_sidecar::fields::{Fp25519, Fp25519Ext2};
use dsig_sidecar::qcir::QCircuit;
use dsig_sidecar::run::RunOrder;
use dsig_sidecar::{CircleP256Profile, PrimeField, Scalar};
use std::time::Instant;

fn short_vec(t: &[u8], i: usize) -> (usize, usize) {
    let (mut v, mut j) = (0usize, i);
    for shift in [0, 7, 14] {
        let b = t[j] as usize;
        j += 1;
        v |= (b & 0x7f) << shift;
        if b < 0x80 {
            break;
        }
    }
    (v, j)
}

/// Every signature of a slot's `SVMWIRE1` capture as `(key, sig, msg)` (as
/// `tests/ed25519_slot_witness.rs` reads them).
fn wire_signatures(b: &[u8]) -> Vec<([u8; 32], [u8; 64], Vec<u8>)> {
    assert_eq!(&b[..8], b"SVMWIRE1");
    let (mut o, mut out) = (8, Vec::new());
    while o < b.len() {
        let n = u16::from_le_bytes([b[o], b[o + 1]]) as usize;
        let t = &b[o + 2..o + 2 + n];
        o += 2 + n;
        let key = |at: usize| -> [u8; 32] { t[at..at + 32].try_into().unwrap() };
        let sig = |at: usize| -> [u8; 64] { t[at..at + 64].try_into().unwrap() };
        if t[0] == 0x81 {
            let nsig = t[1] as usize;
            let m = t.len() - 64 * nsig;
            out.extend((0..nsig).map(|j| (key(42 + 32 * j), sig(m + 64 * j), t[..m].to_vec())));
        } else {
            let (nsig, p) = short_vec(t, 0);
            let m = p + 64 * nsig;
            let h = if t[m] == 0x80 { m + 1 } else { m };
            let (_, q) = short_vec(t, h + 3);
            out.extend((0..nsig).map(|j| (key(q + 32 * j), sig(p + 64 * j), t[m..].to_vec())));
        }
    }
    out
}

/// The crate's directory, or `ED25519_BATCH_DIR` for a binary run outside its tree (the
/// circuits under `circuits/`, the captures under `../../../consensus/solcap/mainnet/`).
fn dir() -> String {
    std::env::var("ED25519_BATCH_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string())
}

fn slot_items(slot: u64, n: Option<usize>) -> Vec<Item> {
    let wire = std::fs::read(format!("{}/../../../consensus/solcap/mainnet/block-{slot}.wire", dir())).unwrap();
    let sigs = wire_signatures(&wire);
    let n = n.unwrap_or(sigs.len()).min(sigs.len());
    sigs[..n].iter().map(|(key, sig, msg)| Item { key: *key, sig: *sig, k: challenge(key, sig, msg) }).collect()
}

struct Artifacts {
    sig_bytes: Vec<u8>,
    key_bytes: Vec<u8>,
    sig: (QCircuit<Fp25519>, RunOrder<Fp25519>),
    key: (QCircuit<Fp25519>, RunOrder<Fp25519>),
}

/// The signature copy `sig{lam}` and the key copy.
fn artifacts(sig_name: &str) -> Artifacts {
    let read = |name: &str| {
        let path = format!("{}/circuits/{name}", dir());
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run `sidecar-emit ed25519-batch`)"))
    };
    let sig_bytes = read(&format!("ed25519_{sig_name}.qcir"));
    let key_bytes = read("ed25519_key.qcir");
    let sig = (QCircuit::from_bytes(&sig_bytes).unwrap(), RunOrder::from_bytes(&read(&format!("ed25519_{sig_name}.qrun"))).unwrap());
    let key = (QCircuit::from_bytes(&key_bytes).unwrap(), RunOrder::from_bytes(&read("ed25519_key.qrun")).unwrap());
    Artifacts { sig_bytes, key_bytes, sig, key }
}

/// Keccak-256 of both proofs' roots, GKR and opening bytes: a byte-exact check across builds.
fn digest(b: &Batch, proof: &BatchProof<impl Scalar<Base = Fp25519>>) -> String {
    let mut bytes = Vec::new();
    for (p, sc) in [(&proof.sig, &b.sig), (&proof.key, b.key_sidecar())] {
        bytes.extend(&p.commitment.root);
        bytes.extend(p.gkr.to_bytes());
        bytes.extend(p.basefold.to_bytes(&sc.params));
    }
    dsig_field::keccak::keccak256(&bytes).iter().take(8).map(|x| format!("{x:02x}")).collect()
}

fn peak_rss() -> String {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).map(|l| l["VmHWM:".len()..].trim().to_string()))
        .unwrap_or_else(|| "n/a".into())
}

fn prepare(slot: u64, n: Option<usize>, layout: CopyLayout, a: &Artifacts, curve: &Curve) -> (Public, Witness, f64) {
    let public = Public::new(slot, layout, slot_items(slot, n));
    let t = Instant::now();
    let w = witness(curve, &public, (&a.sig.0, &a.sig.1), (&a.key.0, &a.key.1)).unwrap();
    (public, w, t.elapsed().as_secs_f64() * 1e3)
}

#[test]
fn ed25519_slot_batch_proves_and_verifies() {
    for dense in [false, true] {
        proves_and_verifies("sig80", CopyLayout::pair(80), dense);
    }
}

fn proves_and_verifies(name: &str, layout: CopyLayout, dense: bool) {
    let curve = Curve::new();
    let a = artifacts(name);
    let (public, w, _) = prepare(482_658_242, Some(7), layout, &a, &curve);
    let rate = BatchRate::from_inverse(4).unwrap();
    let mut b = Batch::new::<Fp25519>(&a.sig_bytes, &a.key_bytes, layout, public.items.len(), public.keys.len(), CircleP256Profile::Everyday80, rate, dense).unwrap();
    let mut rng = XofRng::from_seed([0x42; 32]);
    let (proof, _) = b.prove::<Fp25519>(&public, &w, &mut rng).unwrap();
    b.verify(&curve, &public, &proof).unwrap();
    let mut other: BatchProof<Fp25519> = proof.clone();
    other.v += <Fp25519 as PrimeField>::ONE;
    assert!(b.verify(&curve, &public, &other).is_err());
    let mut other = proof.clone();
    other.p[0] += <Fp25519 as PrimeField>::ONE;
    assert!(b.verify(&curve, &public, &other).is_err());
    let mut moved = public.clone();
    moved.items[3].sig[40] ^= 1;
    assert!(b.verify(&curve, &moved, &proof).is_err());
}

fn measure<S: Scalar<Base = Fp25519>>(slot: u64, n: Option<usize>, lam: usize, profile: CircleP256Profile, inv: usize) {
    let (name, layout) = (format!("sig{lam}"), CopyLayout::pair(lam));
    let curve = Curve::new();
    let a = artifacts(&name);
    let (public, w, wit_ms) = prepare(slot, n, layout, &a, &curve);
    let (ns, nk) = (public.items.len(), public.keys.len());
    let rate = BatchRate::from_inverse(inv).expect("SIDECAR_RATE is 4, 8 or 16");
    let t = Instant::now();
    let dense = std::env::var("ED25519_DENSE").as_deref() == Ok("1");
    let mut b = Batch::new::<S>(&a.sig_bytes, &a.key_bytes, layout, ns, nk, profile, rate, dense).unwrap();
    let setup = t.elapsed().as_secs_f64() * 1e3;
    let run = |b: &mut Batch| {
        let mut rng = XofRng::from_seed([0x42; 32]);
        let t = Instant::now();
        let (proof, times) = b.prove::<S>(&public, &w, &mut rng).unwrap();
        (t.elapsed().as_secs_f64() * 1e3, proof, times)
    };
    let (cold, _, ct) = run(&mut b);
    let (warm, proof, wt) = run(&mut b);
    let t = Instant::now();
    b.verify(&curve, &public, &proof).unwrap();
    let verify = t.elapsed().as_secs_f64() * 1e3;
    let sig_bytes = proof.sig.byte_len(&b.sig);
    let key_bytes = proof.key.byte_len(b.key_sidecar());
    let bytes = proof.byte_len(&b);
    let label = format!("ed25519 slot {slot} two-proof batch (prototype, unproved) copy {name}{} {} rate 1/{inv}", if dense { " dense" } else { "" }, profile.name());
    println!("{label}: {ns} signatures, {nk} keys; sig proof {} copies log_deg {}, key proof {} copies log_deg {}", b.sig.n, b.sig.params.log_deg, b.key_sidecar().n, b.key_sidecar().params.log_deg);
    println!("{label}: witness {wit_ms:.1} ms | setup {setup:.1} ms");
    println!(
        "{label}: prove cold {cold:.1} ms (sig {:.1}, key {:.1}, tie {:.1}) | warm {warm:.1} ms (sig {:.1} = commit {:.1} + finish {:.1}; key {:.1} = commit {:.1} + finish {:.1}; tie {:.1}) | {:.2} ms/sig warm",
        ct.sig_commit + ct.sig_finish,
        ct.key_commit + ct.key_finish,
        ct.tie,
        wt.sig_commit + wt.sig_finish,
        wt.sig_commit,
        wt.sig_finish,
        wt.key_commit + wt.key_finish,
        wt.key_commit,
        wt.key_finish,
        wt.tie,
        warm / ns as f64,
    );
    println!(
        "{label}: verify {verify:.1} ms | {bytes} B (sig {sig_bytes}, key {key_bytes}; {:.1} B/sig) | peak RSS {} | proof digest {}",
        bytes as f64 / ns as f64,
        peak_rss(),
        digest(&b, &proof)
    );
    // `ED25519_PIN_COST=1`: the same batch with the signature proof's `z` pins removed (its `z` bits
    // stay committed and are no longer tied to the public `z`): what evaluating `z` outside the
    // commitment can save at most, the commitment's size being unchanged.
    if std::env::var("ED25519_PIN_COST").as_deref() == Ok("1") {
        b.sig.pins.clear();
        let (_, _, _) = run(&mut b);
        let (unpinned, proof, ut) = run(&mut b);
        let t = Instant::now();
        b.verify(&curve, &public, &proof).unwrap();
        let uverify = t.elapsed().as_secs_f64() * 1e3;
        println!(
            "{label}: without z pins: prove warm {unpinned:.1} ms (sig {:.1} = commit {:.1} + finish {:.1}) | verify {uverify:.1} ms | {} B; with pins warm {warm:.1} ms (sig finish {:.1}), verify {verify:.1} ms",
            ut.sig_commit + ut.sig_finish,
            ut.sig_commit,
            ut.sig_finish,
            proof.byte_len(&b),
            wt.sig_finish,
        );
    }
}

#[test]
#[ignore = "measurement"]
fn measure_ed25519_slot_batch() {
    let slot: u64 = std::env::var("ED25519_SLOT").map(|s| s.parse().unwrap()).unwrap_or(482_658_242);
    let n = std::env::var("ED25519_N").ok().map(|s| s.parse().unwrap());
    let inv: usize = std::env::var("SIDECAR_RATE").map(|s| s.parse().unwrap()).unwrap_or(4);
    match std::env::var("ED25519_PROFILE").as_deref() {
        Ok("standard128") => measure::<Fp25519Ext2>(slot, n, 128, CircleP256Profile::Standard128, inv),
        _ => measure::<Fp25519>(slot, n, 80, CircleP256Profile::Everyday80, inv),
    }
}
