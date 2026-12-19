//! The Ed25519 batch of a captured mainnet slot as two proofs ([`dsig_sidecar::ed25519_batch`], the
//! construction of `Dsig.Sidecar.Ed25519Slot.slot_batch_sound`). Reads the circuits and run orders
//! `sidecar-emit ed25519-batch` writes (`circuits/ed25519_{sig128,sig80,key,keytab64,keytab32,ktable64,ktable32}.{qcir,qrun}`).
//!
//! * `ed25519_slot_batch_proves_and_verifies`: the first signatures of slot 482,658,242 prove and
//!   verify at Everyday80, each proof committing only its real copies; a different tie value, `P`
//!   or signature `S` does not verify.
//! * `ed25519_slot_batch_key_table_proves_and_verifies`: the same with the key proof over the
//!   epoch key table (`Ed25519KeyTab`, prototype: rows of 64 and of 32 bits), and the table proof of
//!   those keys; a moved table coordinate verifies in neither.
//! * `measure_ed25519_slot_batch` (ignored): every signature of `ED25519_SLOT` (default
//!   482,658,242; `ED25519_N` takes the first `n`), at `ED25519_PROFILE` (`everyday80`, `lam = 80`, or
//!   `standard128`, `lam = 128`) and `SIDECAR_RATE` (default 4): witness time, each proof's commit
//!   and finish, cold and warm, verify, proof bytes, peak RSS. `ED25519_KEYS=tab64|tab32` proves the
//!   keys over the key table and also prices the table proof of every key of the slot.

use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::BatchRate;
use dsig_sidecar::ed25519::challenge;
use dsig_sidecar::ed25519_batch::{
    Batch, BatchProof, CopyLayout, Curve, Item, KeyTabLayout, KeyTable, Public, TableProver, Witness, table_witness, witness,
    witness_tab,
};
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

/// The signature copy `sig{lam}` and the key copy: `Ed25519Key`'s (`tab` none) or the copy over the
/// key table (`keytab{lam}`).
fn artifacts(sig_name: &str, tab: Option<KeyTabLayout>) -> Artifacts {
    let key_name = tab.map_or("key".to_string(), |t| format!("keytab{}", t.lam));
    let read = |name: &str| {
        let path = format!("{}/circuits/{name}", dir());
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run `sidecar-emit ed25519-batch`)"))
    };
    let sig_bytes = read(&format!("ed25519_{sig_name}.qcir"));
    let key_bytes = read(&format!("ed25519_{key_name}.qcir"));
    let sig = (QCircuit::from_bytes(&sig_bytes).unwrap(), RunOrder::from_bytes(&read(&format!("ed25519_{sig_name}.qrun"))).unwrap());
    let key = (QCircuit::from_bytes(&key_bytes).unwrap(), RunOrder::from_bytes(&read(&format!("ed25519_{key_name}.qrun"))).unwrap());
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

/// The table copy at spacing `sp` (`ed25519_ktable{sp}`).
fn table_artifacts(sp: usize) -> (Vec<u8>, QCircuit<Fp25519>, RunOrder<Fp25519>) {
    let read = |name: &str| std::fs::read(format!("{}/circuits/{name}", dir())).unwrap();
    let bytes = read(&format!("ed25519_ktable{sp}.qcir"));
    let c = QCircuit::from_bytes(&bytes).unwrap();
    let o = RunOrder::from_bytes(&read(&format!("ed25519_ktable{sp}.qrun"))).unwrap();
    (bytes, c, o)
}

/// `ED25519_KEYS`: `tab64` or `tab32` for the key proof over the epoch key table.
fn key_mode() -> Option<KeyTabLayout> {
    match std::env::var("ED25519_KEYS").as_deref() {
        Ok("tab64") => Some(KeyTabLayout::new(64)),
        Ok("tab32") => Some(KeyTabLayout::new(32)),
        _ => None,
    }
}

fn peak_rss() -> String {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).map(|l| l["VmHWM:".len()..].trim().to_string()))
        .unwrap_or_else(|| "n/a".into())
}

fn prepare(slot: u64, n: Option<usize>, layout: CopyLayout, tab: Option<KeyTabLayout>, a: &Artifacts, curve: &Curve) -> (Public, Witness, f64) {
    let mut public = Public::new(slot, layout, slot_items(slot, n));
    if let Some(lay) = tab {
        public.table = Some(KeyTable::new(curve, &public.keys, lay.lam).unwrap());
    }
    let t = Instant::now();
    let w = match tab {
        Some(lay) => witness_tab(curve, &public, (&a.sig.0, &a.sig.1), lay, (&a.key.0, &a.key.1)).unwrap(),
        None => witness(curve, &public, (&a.sig.0, &a.sig.1), (&a.key.0, &a.key.1)).unwrap(),
    };
    (public, w, t.elapsed().as_secs_f64() * 1e3)
}

#[test]
fn ed25519_slot_batch_proves_and_verifies() {
    proves_and_verifies("sig80", CopyLayout::pair(80), None);
}

/// The key proof over the epoch key table (`Ed25519KeyTab`, prototype): rows of 64 and of 32 bits,
/// and the table proof of the same keys. A moved table coordinate verifies in neither.
#[test]
fn ed25519_slot_batch_key_table_proves_and_verifies() {
    for lam in [64, 32] {
        let tab = KeyTabLayout::new(lam);
        let public = proves_and_verifies("sig80", CopyLayout::pair(80), Some(tab));
        let mut table = public.table.clone().unwrap();
        let (bytes, c, o) = table_artifacts(lam);
        let copies = table_witness(&table, (&c, &o)).unwrap();
        let rate = BatchRate::from_inverse(4).unwrap();
        let tp = TableProver::new::<Fp25519>(&bytes, lam, table.keys.len(), CircleP256Profile::Everyday80, rate).unwrap();
        let mut rng = XofRng::from_seed([0x43; 32]);
        let proof = tp.prove::<Fp25519>(&copies, &table, &mut rng).unwrap();
        tp.verify(&table, &proof).unwrap();
        table.coords[0][1].0 += <Fp25519 as PrimeField>::ONE;
        assert!(tp.verify(&table, &proof).is_err());
    }
}

fn proves_and_verifies(name: &str, layout: CopyLayout, tab: Option<KeyTabLayout>) -> Public {
    let curve = Curve::new();
    let a = artifacts(name, tab);
    let (public, w, _) = prepare(482_658_242, Some(7), layout, tab, &a, &curve);
    let rate = BatchRate::from_inverse(4).unwrap();
    let (ns, nk, p) = (public.items.len(), public.keys.len(), CircleP256Profile::Everyday80);
    let mut b = match tab {
        Some(t) => Batch::new_tab::<Fp25519>(&a.sig_bytes, &a.key_bytes, layout, t, ns, nk, p, rate).unwrap(),
        None => Batch::new::<Fp25519>(&a.sig_bytes, &a.key_bytes, layout, ns, nk, p, rate).unwrap(),
    };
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
    if tab.is_some() {
        let mut moved = public.clone();
        moved.table.as_mut().unwrap().coords[1][2].1 += <Fp25519 as PrimeField>::ONE;
        assert!(b.verify(&curve, &moved, &proof).is_err());
    }
    public
}

fn measure<S: Scalar<Base = Fp25519>>(slot: u64, n: Option<usize>, lam: usize, profile: CircleP256Profile, inv: usize) {
    let (name, layout) = (format!("sig{lam}"), CopyLayout::pair(lam));
    let tab = key_mode();
    let curve = Curve::new();
    let a = artifacts(&name, tab);
    let (public, w, wit_ms) = prepare(slot, n, layout, tab, &a, &curve);
    let (ns, nk) = (public.items.len(), public.keys.len());
    let rate = BatchRate::from_inverse(inv).expect("SIDECAR_RATE is 4, 8 or 16");
    let t = Instant::now();
    let mut b = match tab {
        Some(t) => Batch::new_tab::<S>(&a.sig_bytes, &a.key_bytes, layout, t, ns, nk, profile, rate).unwrap(),
        None => Batch::new::<S>(&a.sig_bytes, &a.key_bytes, layout, ns, nk, profile, rate).unwrap(),
    };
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
    let keys = tab.map_or("key".to_string(), |t| format!("keytab{}", t.lam));
    let label = format!("ed25519 slot {slot} two-proof batch copy {name} {keys} {} rate 1/{inv}", profile.name());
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
    // The table proof of every key of the slot, as if each were first seen in it: what a first-seen
    // key adds once an epoch beside its key copy.
    if let Some(lay) = tab {
        let table = public.table.as_ref().unwrap();
        let (bytes, c, o) = table_artifacts(lay.lam);
        let t = Instant::now();
        let copies = table_witness(table, (&c, &o)).unwrap();
        let twit = t.elapsed().as_secs_f64() * 1e3;
        let tp = TableProver::new::<S>(&bytes, lay.lam, nk, profile, rate).unwrap();
        let run = || {
            let mut rng = XofRng::from_seed([0x43; 32]);
            let t = Instant::now();
            let proof = tp.prove::<S>(&copies, table, &mut rng).unwrap();
            (t.elapsed().as_secs_f64() * 1e3, proof)
        };
        let (tcold, _) = run();
        let (twarm, tproof) = run();
        let t = Instant::now();
        tp.verify(table, &tproof).unwrap();
        let tver = t.elapsed().as_secs_f64() * 1e3;
        println!(
            "{label}: table proof of {nk} keys ({} copies log_deg {}): witness {twit:.1} ms | prove cold {tcold:.1} ms, warm {twarm:.1} ms = {:.2} ms/key | verify {tver:.1} ms | {} B | key proof warm {:.1} ms = {:.2} ms/key | peak RSS {}",
            tp.sc.n,
            tp.sc.params.log_deg,
            twarm / nk as f64,
            tproof.byte_len(&tp.sc),
            wt.key_commit + wt.key_finish,
            (wt.key_commit + wt.key_finish) / nk as f64,
            peak_rss(),
        );
    }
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
