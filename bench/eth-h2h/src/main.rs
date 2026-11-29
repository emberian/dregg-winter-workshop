//! leanXMSS aggregation with `dsig-agg` over the reference implementation's signatures.
//! See `README.md`.

use std::time::Instant;

use dsig_agg::leanxmss::{self, AggregateProof, AggregateStatement, PublicKey, Signature};
use dsig_binfield::BinTarget;
use dsig_field::keccak::hash_leaf;
use dsig_field::par;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};

const RECORD: usize = 32 + 32 + leanxmss::SIG_SIZE;
const ANCHOR: &[u8] = b"eth-h2h";

// The signer schedule of leanVM's benchmark (`crates/aggregation/src/signers_cache.rs`).
const NUM_KEYS: usize = 32;
const BOTTOM_TREE: u32 = 3_000_000_000 >> 16;

fn key_seed(k: usize) -> [u8; 32] {
    let mut seed = [10; 32];
    seed[..8].copy_from_slice(&(k as u64).to_le_bytes());
    seed
}

fn signer_message(index: usize) -> [u8; 32] {
    let round = (index / NUM_KEYS) as u32;
    let mut msg: [u8; 32] = std::array::from_fn(|i| (i * 5 + 1) as u8);
    msg.iter_mut().skip(4).zip(round.to_le_bytes()).for_each(|(b, d)| *b ^= d);
    msg
}

fn leaf_index_of(index: usize) -> u32 {
    (BOTTOM_TREE << 16) + (index / NUM_KEYS) as u32 * 16
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

/// Peak resident set of this process in MiB (Linux only).
fn peak_rss_mib() -> Option<f64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    Some(line.split_whitespace().nth(1)?.parse::<f64>().ok()? / 1024.0)
}

fn rss() -> String {
    peak_rss_mib().map_or_else(|| "peak_rss_MiB=n/a".into(), |m| format!("peak_rss_MiB={m:.0}"))
}

type Signer = ([u8; 32], [u8; 32], Vec<u8>);

fn load(path: &str, n: usize) -> Vec<Signer> {
    let bytes = std::fs::read(path).expect("signers file");
    assert!(bytes.len() >= n * RECORD, "{path} holds {} signers, {n} wanted", bytes.len() / RECORD);
    bytes.chunks_exact(RECORD).take(n).map(|r| (r[..32].try_into().unwrap(), r[32..64].try_into().unwrap(), r[64..].to_vec())).collect()
}

/// The sorted statement and the signatures in its order.
fn statement(signers: &[Signer]) -> (AggregateStatement, Vec<Signature>) {
    let mut order: Vec<usize> = (0..signers.len()).collect();
    order.sort_unstable_by_key(|&i| (signers[i].0, signers[i].1));
    let claims = order.iter().map(|&i| (PublicKey::from_bytes(&signers[i].0), signers[i].1)).collect();
    let stmt = AggregateStatement::new(hash_leaf(ANCHOR), claims);
    assert_eq!(stmt.claims.len(), signers.len(), "duplicate claims");
    (stmt, order.iter().map(|&i| Signature::from_bytes(&signers[i].2).expect("signature length")).collect())
}

fn cmd_signers(n: usize, path: &str) {
    let t = Instant::now();
    let keys = par::map_range(NUM_KEYS.min(n), 1, |k| {
        let (sk, pk) = lean_xmss::key_gen(&key_seed(k));
        sk.prepare(BOTTOM_TREE << 16);
        (sk, pk)
    });
    println!("keys={} keygen_s={:.1}", keys.len(), t.elapsed().as_secs_f64());
    let t = Instant::now();
    let records: Vec<Vec<u8>> = par::map_range(n, 1, |i| {
        let (sk, pk) = &keys[i % NUM_KEYS];
        let m = signer_message(i);
        let sig = lean_xmss::sign(sk, &m, leaf_index_of(i));
        assert!(lean_xmss::verify(pk, &m, &sig), "reference rejects its own signature {i}");
        let ours = Signature::from_bytes(&sig.to_bytes()).unwrap();
        assert!(leanxmss::verify(&PublicKey::from_bytes(&pk.to_bytes()), &m, &ours), "dsig rejects reference signature {i}");
        [&pk.to_bytes()[..], &m, &sig.to_bytes()].concat()
    });
    std::fs::write(path, records.concat()).expect("write signers");
    println!("signers={n} sign_s={:.1} file={path} bytes={}", t.elapsed().as_secs_f64(), n * RECORD);
}

fn target() -> (BinTarget, &'static str) {
    match std::env::var("DSIG_TARGET").as_deref() {
        Ok("classical128") => (BinTarget::Classical128, "classical128"),
        Ok("qrom128") | Err(_) => (BinTarget::Qrom128, "qrom128"),
        Ok(other) => panic!("DSIG_TARGET={other}: qrom128 or classical128"),
    }
}

fn cmd_prove(path: &str, n: usize, reps: usize, out: Option<&str>) {
    let (target, target_name) = target();
    let (stmt, sigs) = statement(&load(path, n));
    let (mut trace_ms, mut prove_ms) = (Vec::new(), Vec::new());
    let mut proof = None;
    for _ in 0..reps.max(1) {
        let t = Instant::now();
        let (hints, inputs) = leanxmss::trace_aggregate(&stmt, &sigs).expect("every signature verifies");
        trace_ms.push(ms(t));
        let t = Instant::now();
        proof = Some(leanxmss::prove_aggregate_traced(&stmt, hints, &inputs, target).expect("prove"));
        prove_ms.push(ms(t));
    }
    let proof = proof.unwrap();
    leanxmss::verify_aggregate_at(&stmt, &proof, target).expect("own proof verifies");
    let b = proof.bytes();
    let (trace, prove) = (median(trace_ms), median(prove_ms));
    println!(
        "[dsig prove] target={target_name} threads={} sigs={n} perms={} padded=2^{} trace_ms={trace:.1} prove_ms={prove:.1} total_ms={:.1} sigs_per_s={:.1} proof_KiB={:.1} (hints {:.1} gkr {:.1} pcs {:.1} wiring {:.1}) statement_KiB={:.1} {}",
        par::threads(),
        stmt.permutations(),
        stmt.padded_permutations().trailing_zeros(),
        trace + prove,
        n as f64 / ((trace + prove) / 1e3),
        b.total() as f64 / 1024.0,
        b.hints as f64 / 1024.0,
        b.gkr as f64 / 1024.0,
        b.pcs as f64 / 1024.0,
        b.wiring as f64 / 1024.0,
        (64 * n) as f64 / 1024.0,
        rss(),
    );
    if let Some(out) = out {
        let mut bytes = (n as u64).to_le_bytes().to_vec();
        for (pk, m) in &stmt.claims {
            bytes.extend_from_slice(&pk.to_bytes());
            bytes.extend_from_slice(m);
        }
        bytes.extend_from_slice(&proof.to_bytes());
        std::fs::write(out, bytes).expect("write proof");
    }
}

fn cmd_verify(path: &str, reps: usize) {
    let bytes = std::fs::read(path).expect("proof file");
    let n = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
    let (claims, proof_bytes) = bytes[8..].split_at(64 * n);
    let claims = claims.chunks_exact(64).map(|c| (PublicKey::from_bytes(c[..32].try_into().unwrap()), c[32..].try_into().unwrap())).collect();
    let stmt = AggregateStatement { anchor: hash_leaf(ANCHOR), claims };
    let (target, target_name) = target();
    let mut times = Vec::new();
    let mut parse = Vec::new();
    for _ in 0..reps.max(1) {
        let t = Instant::now();
        let proof = AggregateProof::from_bytes(proof_bytes).expect("proof encoding");
        parse.push(ms(t));
        leanxmss::verify_aggregate_at(&stmt, &proof, target).expect("proof verifies");
        times.push(ms(t));
    }
    // A flipped proof byte and a changed claim must both be rejected.
    let mut bad = proof_bytes.to_vec();
    let at = bad.len() / 2;
    bad[at] ^= 1;
    assert!(AggregateProof::from_bytes(&bad).is_none_or(|p| leanxmss::verify_aggregate_at(&stmt, &p, target).is_err()));
    let mut other = stmt.clone();
    other.claims[n - 1].1[31] ^= 1;
    assert!(leanxmss::verify_aggregate_at(&other, &AggregateProof::from_bytes(proof_bytes).unwrap(), target).is_err());
    println!(
        "[dsig verify] target={target_name} threads={} sigs={n} verify_ms={:.2} (decode {:.2}) proof_file_KiB={:.1} {}",
        par::threads(),
        median(times),
        median(parse),
        proof_bytes.len() as f64 / 1024.0,
        rss()
    );
}

/// The operations one verification performs (build with `--features opcount`), one thread.
fn cmd_ops(path: &str) {
    use dsig_field::opcount::{ENABLED, OPS, snapshot};
    assert!(ENABLED, "build with --features opcount");
    let bytes = std::fs::read(path).expect("proof file");
    let n = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
    let (claims, proof_bytes) = bytes[8..].split_at(64 * n);
    let claims = claims.chunks_exact(64).map(|c| (PublicKey::from_bytes(c[..32].try_into().unwrap()), c[32..].try_into().unwrap())).collect();
    let stmt = AggregateStatement { anchor: hash_leaf(ANCHOR), claims };
    let (target, target_name) = target();
    let proof = AggregateProof::from_bytes(proof_bytes).expect("proof encoding");
    let before = snapshot();
    leanxmss::verify_aggregate_at(&stmt, &proof, target).expect("proof verifies");
    let after = snapshot();
    let counts: Vec<String> = OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect();
    let b = proof.bytes();
    let nonzero = proof_bytes.iter().filter(|&&x| x != 0).count();
    println!(
        "[dsig verify ops] target={target_name} sigs={n} {} proof_bytes={} (nonzero {nonzero}) hints={} gkr={} pcs={} wiring={} statement_bytes={}",
        counts.join(" "),
        proof_bytes.len(),
        b.hints,
        b.gkr,
        b.pcs,
        b.wiring,
        64 * n
    );
}

/// Known answers for `evm/` as a Solidity file: field products, one `Keccak-p[1600, 12]` and one
/// Merkle node, computed by the Rust the verifier uses.
fn cmd_evm_vectors() {
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_field::keccak::{hash_node, keccak_p};
    let mut x = 0x0123_4567_89ab_cdefu64;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let list = |v: &[u64]| v.iter().map(|w| format!("0x{w:016x}")).collect::<Vec<_>>().join(", ");
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    println!("// SPDX-License-Identifier: MIT OR Apache-2.0\n// Written by `eth-h2h evm-vectors` (bench/eth-h2h). Do not edit.\npragma solidity ^0.8.30;\n\nlibrary Vectors {{");
    // Edge cases first: the top coefficients exercise every reduction path.
    let mut ext: Vec<([u64; 5], [u64; 5])> = vec![([u64::MAX; 5], [u64::MAX; 5]), ([1 << 63, 0, 0, 0, 1 << 63], [0, 0, 0, 0, 1 << 63])];
    ext.extend((0..6).map(|_| (core::array::from_fn(|_| next()), core::array::from_fn(|_| next()))));
    println!("    uint256 internal constant EXT_CASES = {};\n\n    /// `a`, `b` and `a * b` in GF(2^320), five limbs each.\n    function ext(uint256 i) internal pure returns (uint64[15] memory) {{", ext.len());
    for (i, (a, b)) in ext.iter().enumerate() {
        let c = BinExt(a.map(GF2_64)) * BinExt(b.map(GF2_64));
        println!("        if (i == {i}) return [{}, {}, {}];", list(&a[..]).replacen("0x", "uint64(0x", 1).replacen(',', "),", 1), list(&b[..]), list(&c.0.map(|l| l.0)));
    }
    println!("        revert();\n    }}\n");
    let mut base: Vec<(u64, u64)> = vec![(u64::MAX, u64::MAX), (1 << 63, 1 << 63), (1, 0x1b)];
    base.extend((0..5).map(|_| (next(), next())));
    println!("    uint256 internal constant BASE_CASES = {};\n\n    /// `a`, `b` and `a * b` in GF(2^64).\n    function base(uint256 i) internal pure returns (uint64[3] memory) {{", base.len());
    for (i, (a, b)) in base.iter().enumerate() {
        println!("        if (i == {i}) return [uint64(0x{a:016x}), 0x{b:016x}, 0x{:016x}];", (GF2_64(*a) * GF2_64(*b)).0);
    }
    println!("        revert();\n    }}\n");
    let state: [u64; 25] = core::array::from_fn(|_| next());
    let mut out = state;
    keccak_p(&mut out, 12);
    println!("    /// A state and its image under Keccak-p[1600, 12].\n    function permutation() internal pure returns (uint64[25] memory input, uint64[25] memory output) {{");
    println!("        input = [{}];", list(&state).replacen("0x", "uint64(0x", 1).replacen(',', "),", 1));
    println!("        output = [{}];\n    }}\n", list(&out).replacen("0x", "uint64(0x", 1).replacen(',', "),", 1));
    let (l, r): ([u8; 50], [u8; 50]) = (core::array::from_fn(|_| next() as u8), core::array::from_fn(|_| next() as u8));
    println!("    /// Two 50-byte children and their Merkle node.\n    function node() internal pure returns (bytes memory left, bytes memory right, bytes memory digest) {{");
    println!("        left = hex\"{}\";\n        right = hex\"{}\";\n        digest = hex\"{}\";\n    }}\n}}", hex(&l), hex(&r), hex(&hash_node(&l, &r)));
}

/// Random signatures near valid ones: both verifiers must agree on every one.
fn cmd_differential(path: &str, trials: usize) {
    let signers = load(path, std::fs::metadata(path).expect("signers file").len() as usize / RECORD);
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let (mut accepted, mut rejected) = (0, 0);
    for trial in 0..trials {
        let (pk, m, sig) = &signers[next() as usize % signers.len()];
        let (mut pk, mut m, mut sig) = (*pk, *m, sig.clone());
        // One in eight left valid; otherwise one bit of the key, the message or the signature, or
        // the signature of another signer.
        match next() % 8 {
            0 => {}
            1 => pk[next() as usize % 32] ^= 1 << (next() % 8),
            2 => m[next() as usize % 32] ^= 1 << (next() % 8),
            3 => sig = signers[next() as usize % signers.len()].2.clone(),
            _ => {
                let at = next() as usize % sig.len();
                sig[at] ^= 1 << (next() % 8);
            }
        }
        let reference = lean_xmss::verify(&LeanXmssPublicKey::from_bytes(&pk), &m, &LeanXmssSignature::from_bytes(sig.as_slice().try_into().unwrap()));
        let ours = leanxmss::verify(&PublicKey::from_bytes(&pk), &m, &Signature::from_bytes(&sig).unwrap());
        assert_eq!(reference, ours, "trial {trial}: the verifiers disagree");
        if ours {
            accepted += 1;
        } else {
            rejected += 1;
        }
    }
    assert!(accepted > 0 && rejected > 0);
    println!("[differential] trials={trials} accepted={accepted} rejected={rejected}: reference and dsig verifiers agree");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let arg = |i: usize| args.get(i).map(String::as_str);
    let num = |i: usize, d: usize| arg(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    match (arg(0), arg(1)) {
        (Some("signers"), Some(_)) => cmd_signers(num(1, 1400), arg(2).expect("output file")),
        (Some("prove"), Some(path)) => cmd_prove(path, num(2, 1400), num(3, 1), arg(4)),
        (Some("verify"), Some(path)) => cmd_verify(path, num(2, 7)),
        (Some("differential"), Some(path)) => cmd_differential(path, num(2, 2000)),
        (Some("ops"), Some(path)) => cmd_ops(path),
        (Some("evm-vectors"), _) => cmd_evm_vectors(),
        _ => {
            eprintln!("usage: eth-h2h signers N FILE | prove FILE N [REPS [PROOF]] | verify PROOF [REPS] | differential FILE [TRIALS] | ops PROOF | evm-vectors");
            std::process::exit(2);
        }
    }
}
