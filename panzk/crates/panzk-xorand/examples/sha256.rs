//! One SHA-256 compression proved on the spine two ways, with the same statement (`H_in = H0`
//! and the digest public, the block secret, the digest pinned by wiring):
//!
//! * `fp`: today's coprocessor, the `F_p` descriptor of `dsig-realcrypto` through `dsig-piop`
//!   and its two BitZ bridges (`dsig_slab::piop`);
//! * `xorand`: the Lean-emitted AND-constraint circuit of this crate on one `2^15` segment.
//!
//! Median of `RUNS` (default 5). Build with `-C target-cpu=native` so the binary-field
//! multiplication uses the carry-less instruction.

use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Sha256Circuit, TABLE};
use dsig_slab::piop::{PiopMap, PiopProver, PiopVerifier};
use dsig_slab::wiring::Wiring;
use dsig_slab::{Layout, SlabProver, SlabVerifier};
use panzk_xorand::{Circuit, SHA256, XorAndCo, sha256_inputs};

const TARGET: BinTarget = BinTarget::Qrom128;

fn sha_width(_: &str, column: &str) -> usize {
    match column {
        "d" | "h" | "wm7" | "wm16" | "anew" | "enew" => 32,
        c if c.starts_with("hout") => 32,
        _ => 1,
    }
}

struct Run {
    prove: Duration,
    co: Duration,
    open: Duration,
    verify: Duration,
    bytes: [usize; 3],
}

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn report(name: &str, bits: usize, runs: Vec<Run>) {
    let b = runs[0].bytes;
    println!(
        "{name}: table 2^{bits} bits; prove {:?} (coprocessor {:?}, opening {:?}); verify {:?}; proof {} bytes (coprocessor {}, wiring {}, opening {})",
        median(runs.iter().map(|r| r.prove).collect()),
        median(runs.iter().map(|r| r.co).collect()),
        median(runs.iter().map(|r| r.open).collect()),
        median(runs.iter().map(|r| r.verify).collect()),
        b.iter().sum::<usize>(),
        b[0],
        b[1],
        b[2]
    );
}

fn xorand(block: &[u8; 64], h: &[u32; 8], runs: usize) {
    let start = Instant::now();
    let circuit = Circuit::parse(SHA256).unwrap();
    let layout = Layout::new(&[("sha", circuit.segment_vars())]).unwrap();
    println!("xorand: parse {:?}, {} rows, {} wires", start.elapsed(), circuit.rows().len(), circuit.wires());
    let co = XorAndCo::new(&layout, "sha", &circuit).unwrap();
    let mut wiring = Wiring::default();
    for (j, b) in sha256_inputs(&H0, &[0; 64]).into_iter().take(256).enumerate() {
        wiring.fix(co.position(&layout, j), b);
    }
    for j in 0..256 {
        wiring.fix(co.position(&layout, circuit.output_wire(j).unwrap()), (h[j / 32] >> (j % 32)) & 1 == 1);
    }
    let mut out = Vec::new();
    let mut rng = XofRng::from_seed([1; 32]);
    for _ in 0..runs {
        let start = Instant::now();
        let wires = circuit.eval(&sha256_inputs(&H0, block));
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &wires, &mut words);
        let mut t = BinTranscript::new(b"bench");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let c0 = Instant::now();
        let sha = p.run(&co, &mut rng, &mut t).unwrap();
        let co_time = c0.elapsed();
        let wire = p.run(&wiring, &mut rng, &mut t).unwrap();
        let o0 = Instant::now();
        let opening = p.open(&mut t).unwrap();
        let open = o0.elapsed();
        let prove = start.elapsed();
        let start = Instant::now();
        let mut t = BinTranscript::new(b"bench");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&co, &sha, &mut t).unwrap();
        v.run(&wiring, &wire, &mut t).unwrap();
        v.finish(&opening, &mut t).unwrap();
        let verify = start.elapsed();
        out.push(Run { prove, co: co_time, open, verify, bytes: [sha.byte_len(), wire.byte_len(), opening.byte_len()] });
    }
    report("xorand", layout.bit_vars(), out);
}

fn fp(block: &[u8; 64], h: &[u32; 8], runs: usize) {
    let circuit = Sha256Circuit::get();
    let deferred: Vec<(String, String)> = (0..8).map(|i| (TABLE.to_string(), format!("hout{i}"))).collect();
    let deferred: Vec<(&str, &str)> = deferred.iter().map(|(t, c)| (t.as_str(), c.as_str())).collect();
    let map = PiopMap::new(circuit.descriptor(), "sha", &deferred, sha_width).unwrap();
    let layout = Layout::new(&map.segments()).unwrap();
    let mut wiring = Wiring::default();
    for (i, word) in h.iter().enumerate() {
        for row in 0..circuit.rows() {
            let value = if row == FIN_ROW { *word as u64 } else { 0 };
            for b in 0..32 {
                wiring.fix(map.position(&layout, TABLE, &format!("hout{i}"), b, row).unwrap(), (value >> b) & 1 == 1);
            }
        }
    }
    let public = circuit.public_inputs(&H0, h);
    let mut out = Vec::new();
    let mut rng = XofRng::from_seed([1; 32]);
    for _ in 0..runs {
        let start = Instant::now();
        let witness = circuit.witness(&circuit.trace(&H0, block));
        let mut words = vec![0u64; layout.words()];
        map.fill(&layout, &witness, &mut words).unwrap();
        let mut t = BinTranscript::new(b"bench");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let c0 = Instant::now();
        let sha = p.run(&PiopProver { map: &map, witness: &witness }, &mut rng, &mut t).unwrap();
        let co_time = c0.elapsed();
        let wire = p.run(&wiring, &mut rng, &mut t).unwrap();
        let o0 = Instant::now();
        let opening = p.open(&mut t).unwrap();
        let open = o0.elapsed();
        let prove = start.elapsed();
        let start = Instant::now();
        let mut t = BinTranscript::new(b"bench");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&PiopVerifier { map: &map, public: &public }, &sha, &mut t).unwrap();
        v.run(&wiring, &wire, &mut t).unwrap();
        v.finish(&opening, &mut t).unwrap();
        let verify = start.elapsed();
        out.push(Run { prove, co: co_time, open, verify, bytes: [sha.byte_len(), wire.byte_len(), opening.byte_len()] });
    }
    report("fp", layout.bit_vars(), out);
}

fn main() {
    let runs = std::env::var("RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(5);
    println!("threads: {}", std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "default".into()));
    let mut block = [0u8; 64];
    XofRng::from_seed([7; 32]).fill(&mut block);
    let mut h = H0;
    compress(&mut h, &block);
    xorand(&block, &h, runs);
    fp(&block, &h, runs);
}
