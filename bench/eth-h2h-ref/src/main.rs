//! The reference leanVM aggregator on `eth-h2h`'s signer file. See `README.md`.

use std::time::Instant;

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate};
use experimental_dispatch::ExperimentalProver;
use isa::Prover;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, Message, PUB_KEY_SIZE, SIG_SIZE};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

const RECORD: usize = PUB_KEY_SIZE + 32 + SIG_SIZE;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn rss() -> String {
    let hwm = std::fs::read_to_string("/proc/self/status").ok().and_then(|s| {
        let line = s.lines().find(|l| l.starts_with("VmHWM:"))?;
        line.split_whitespace().nth(1)?.parse::<f64>().ok()
    });
    hwm.map_or_else(|| "peak_rss_MiB=n/a".into(), |k| format!("peak_rss_MiB={:.0}", k / 1024.0))
}

fn load(path: &str, n: usize) -> Vec<(LeanXmssPublicKey, Message, LeanXmssSignature)> {
    let bytes = std::fs::read(path).expect("signers file");
    assert!(bytes.len() >= n * RECORD, "{path} holds {} signers, {n} wanted", bytes.len() / RECORD);
    bytes
        .chunks_exact(RECORD)
        .take(n)
        .map(|r| {
            let pk = LeanXmssPublicKey::from_bytes(r[..32].try_into().unwrap());
            (pk, r[32..64].try_into().unwrap(), LeanXmssSignature::from_bytes(r[64..].try_into().unwrap()))
        })
        .collect()
}

fn cmd_prove(path: &str, n: usize, log_inv_rate: usize, reps: usize, threads: usize, out: Option<&str>) {
    ExperimentalProver::set_num_threads(threads);
    ExperimentalProver::init();
    let signers = load(path, n);
    let run = || {
        let t = Instant::now();
        let (claims, proof, _) =
            aggregate::<ExperimentalProver>(&[], signers.clone(), vec![], None, OutputClaims::All, log_inv_rate).expect("aggregates");
        (ms(t), claims, proof)
    };
    run();
    let mut times = Vec::new();
    let mut last = None;
    for _ in 0..reps.max(1) {
        let (t, claims, proof) = run();
        times.push(t);
        last = Some((claims, proof));
    }
    let (claims, proof) = last.unwrap();
    assert!(proof.verify(&claims), "own proof verifies");
    assert_eq!(claims.lean_xmss.len(), n, "duplicate claims");
    let bytes = proof.to_bytes();
    let prove = median(times);
    println!(
        "[leanVM prove] threads={} sigs={n} log_inv_rate={log_inv_rate} prove_ms={prove:.1} sigs_per_s={:.1} proof_KiB={:.1} statement_KiB={:.1} {}",
        if threads == 0 { "default".to_string() } else { threads.to_string() },
        n as f64 / (prove / 1e3),
        bytes.len() as f64 / 1024.0,
        (64 * n) as f64 / 1024.0,
        rss()
    );
    if let Some(out) = out {
        let c = claims.to_bytes();
        std::fs::write(out, [&(c.len() as u64).to_le_bytes()[..], &c, &bytes].concat()).expect("write proof");
    }
}

fn cmd_verify(path: &str, reps: usize) {
    let bytes = std::fs::read(path).expect("proof file");
    let c = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
    let claims = AggregateClaims::from_bytes(&bytes[8..8 + c]).expect("claims encoding");
    let proof_bytes = &bytes[8 + c..];
    let t = Instant::now();
    let proof = AggregateProof::from_bytes(proof_bytes).expect("proof encoding");
    assert!(proof.verify(&claims), "proof verifies");
    let first = ms(t);
    let times = (0..reps.max(1))
        .map(|_| {
            let t = Instant::now();
            let proof = AggregateProof::from_bytes(proof_bytes).expect("proof encoding");
            assert!(proof.verify(&claims));
            ms(t)
        })
        .collect();
    println!(
        "[leanVM verify] sigs={} first_verify_ms={first:.2} (compiles the guest) verify_ms={:.2} proof_KiB={:.1} {}",
        claims.lean_xmss.len(),
        median(times),
        proof_bytes.len() as f64 / 1024.0,
        rss()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let arg = |i: usize| args.get(i).map(String::as_str);
    let num = |i: usize, d: usize| arg(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    match (arg(0), arg(1)) {
        (Some("prove"), Some(path)) => cmd_prove(path, num(2, 1400), num(3, 2), num(4, 3), num(5, 0), arg(6)),
        (Some("verify"), Some(path)) => cmd_verify(path, num(2, 7)),
        _ => {
            eprintln!("usage: eth-h2h-ref prove FILE N LOG_INV_RATE REPS THREADS [PROOF] | verify PROOF [REPS]");
            std::process::exit(2);
        }
    }
}
