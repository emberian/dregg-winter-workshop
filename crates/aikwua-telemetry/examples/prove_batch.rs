//! Prove and verify one meter-signed batch and print the costs.
//!
//! ```text
//! RUSTFLAGS='-C target-cpu=native' cargo run --release -p aikwua-telemetry --example prove_batch [SAMPLES] [RUNS]
//! ```
//!
//! Prints the table size, the proof size by part, and the median prover time by phase and
//! verifier time over `RUNS` runs (default 3), for a batch of `SAMPLES` samples (default 128)
//! inside the envelope.

#[path = "../tests/common/mod.rs"]
mod common;

use aikwua_telemetry::system::{System, Timings};
use common::{Meter, Rng, compliant};

fn median(mut v: Vec<std::time::Duration>) -> std::time::Duration {
    v.sort();
    v[v.len() / 2]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args.get(1).map_or(128, |s| s.parse().expect("SAMPLES"));
    let runs: usize = args.get(2).map_or(3, |s| s.parse().expect("RUNS"));
    let meter = Meter::new(7, 1);
    let samples = compliant(&mut Rng(99), n);
    let stmt = meter.statement(1, n);
    let signed = meter.sign(1, &samples);
    let sys = System::new(n).expect("system");
    println!("samples {n}: message {} bytes, table 2^{} bits", 16 + 2 * n, sys.layout().bit_vars());
    println!("threads: {}, clmul: {:?}", dsig_field::par::threads(), dsig_binfield::clmul::backend());
    let (mut times, mut verify, mut last) = (Vec::new(), Vec::new(), None);
    for i in 0..runs {
        let (proof, t) = sys.prove(&stmt, &signed, [i as u8; 32]).expect("proves");
        let clock = std::time::Instant::now();
        sys.verify(&stmt, &proof).expect("verifies");
        verify.push(clock.elapsed());
        times.push(t);
        last = Some(proof);
    }
    let proof = last.expect("one run");
    let (total, parts) = proof.byte_len();
    println!("proof {total} bytes: opening {}, sha {}, p256 {}, envelope {}, wiring {}", parts[0], parts[1], parts[2], parts[3], parts[4]);
    let phase = |f: fn(&Timings) -> std::time::Duration| median(times.iter().map(f).collect());
    println!(
        "prove {:?} (median of {runs}): witness {:?}, commit {:?}, sha {:?}, p256 {:?}, envelope {:?}, wiring {:?}, open {:?}",
        phase(Timings::total),
        phase(|t| t.witness),
        phase(|t| t.commit),
        phase(|t| t.sha),
        phase(|t| t.p256),
        phase(|t| t.envelope),
        phase(|t| t.wiring),
        phase(|t| t.open)
    );
    println!("verify {:?} (median of {runs})", median(verify));
}
