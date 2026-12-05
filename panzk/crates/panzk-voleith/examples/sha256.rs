//! One SHA-256 compression proved by VOLE-in-the-head + Quicksilver, with the statement of
//! `panzk-xorand`'s `sha256` example (`H_in = H0` and the digest public, the block secret), so
//! the two runs on one box compare the backends on one statement.
//!
//! Median of `RUNS` (default 5). Build with `-C target-cpu=native` (AES and carry-less
//! multiplication in hardware). Peak memory is the caller's to measure (`/usr/bin/time -v`).

use std::time::{Duration, Instant};

use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use panzk_voleith::{Instance, Params, Shape, prove_timed, verify};
use panzk_xorand::{sha256, sha256_inputs, sha256_output_words};

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn main() {
    let runs = std::env::var("RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(5);
    let mut block = [0u8; 64];
    XofRng::from_seed([7; 32]).fill(&mut block);
    let mut h = H0;
    compress(&mut h, &block);
    let c = sha256();
    let pin = sha256_inputs(&H0, &block);
    let w = c.eval(&pin);
    assert_eq!(sha256_output_words(&c.output_bits(&w)), h, "the circuit computes the reference compression");
    let fixed = (0..256u32).map(|j| (j, pin[j as usize])).collect();
    let claims = c.outputs().iter().enumerate().map(|(j, l)| (l.clone(), (h[j / 32] >> (j % 32)) & 1 == 1)).collect();
    let inst = Instance { circuit: c, fixed, claims };
    for params in [Params::faest_128s(), Params::faest_128f(), Params::qrom_s(), Params::qrom_f()] {
        let shape = Shape::new(&inst, &params).unwrap();
        let (mut pt, mut vt, mut ph) = (Vec::new(), Vec::new(), [const { Vec::new() }; 4]);
        let mut bytes = 0;
        for r in 0..runs {
            let t = Instant::now();
            let (proof, phases) = prove_timed(inst.clone(), &params, w.clone(), [r as u8; 32]).unwrap();
            pt.push(t.elapsed());
            for (acc, d) in ph.iter_mut().zip(phases) {
                acc.push(d);
            }
            let t = Instant::now();
            verify(&inst, &params, &proof).unwrap();
            vt.push(t.elapsed());
            bytes = proof.byte_len(&shape, &params);
            if r == 0 {
                let corr = proof.msg1.corrections.len() * shape.lhat.div_ceil(8);
                let open: usize = proof.openings.iter().map(|o| params.seed.bytes() * o.siblings.len() + 50).sum();
                println!(
                    "{}: committed {} wires, {} constraints, lhat {}; proof {} bytes (corrections {}, d {}, openings {}, rest {})",
                    params.name,
                    shape.ell,
                    shape.constraints(&inst),
                    shape.lhat,
                    bytes,
                    corr,
                    shape.ell.div_ceil(8),
                    open,
                    bytes - corr - shape.ell.div_ceil(8) - open
                );
            }
        }
        let [a, b, cc, d] = ph.map(median);
        println!(
            "{}: prove {:?} (commit {a:?}, hash+d {b:?}, quicksilver {cc:?}, grind+open {d:?}); verify {:?}; proof {bytes} bytes; runs {runs}",
            params.name,
            median(pt),
            median(vt)
        );
    }
}
