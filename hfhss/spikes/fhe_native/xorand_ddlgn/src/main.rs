//! Prove one inference of a discretized DDLGN drafter with panzk-xorand.
//!
//! `xorand-ddlgn <circuit.xorand> <io.json> [runs]`: parses the circuit written by
//! `ddlgn_export.py`, evaluates it on the recorded input bits, refuses to go on if the output bits
//! differ from the torch model's, recomputes the drafted class from the public output bits (group
//! sums, argmax), then proves and verifies "these public inputs give these public outputs" on
//! the spine. Last, it checks that the verifier refuses the honest proof against a statement
//! with one output bit flipped.

use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::wiring::Wiring;
use dsig_slab::{Layout, SlabProver, SlabVerifier};
use panzk_xorand::{Circuit, XorAndCo};

const TARGET: BinTarget = BinTarget::Qrom128;

fn bits(s: &str) -> Vec<bool> {
    s.bytes()
        .map(|b| match b {
            b'0' => false,
            b'1' => true,
            _ => panic!("bit string holds a byte other than 0 or 1"),
        })
        .collect()
}

fn statement(co: &XorAndCo, layout: &Layout, circuit: &Circuit, pin: &[bool], pout: &[bool]) -> Wiring {
    let mut wiring = Wiring::default();
    for (j, &b) in pin.iter().enumerate() {
        wiring.fix(co.position(layout, j), b);
    }
    for (j, &b) in pout.iter().enumerate() {
        let w = circuit.output_wire(j).expect("every exported output is a single wire");
        wiring.fix(co.position(layout, w), b);
    }
    wiring
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, circuit_path, io_path, rest @ ..] = args.as_slice() else {
        panic!("usage: xorand-ddlgn <circuit.xorand> <io.json> [runs]")
    };
    let runs: usize = rest.first().map(|s| s.parse().expect("runs")).unwrap_or(5);
    let io: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(io_path).unwrap()).unwrap();
    let pin = bits(io["inputs"].as_str().unwrap());
    let pout = bits(io["outputs"].as_str().unwrap());
    let group = io["group"].as_u64().unwrap() as usize;
    let classes = io["classes"].as_u64().unwrap() as usize;

    let t = Instant::now();
    let text = std::fs::read_to_string(circuit_path).unwrap();
    let circuit = Circuit::parse(&text).unwrap();
    let ands = circuit.rows().iter().filter(|r| !r.a.ws.is_empty() || r.a.c).count();
    println!(
        "parse {:?}: {} inputs, {} rows ({} with a nonzero A form), {} outputs",
        t.elapsed(),
        circuit.inputs(),
        circuit.rows().len(),
        ands,
        circuit.outputs().len()
    );
    assert_eq!(pin.len(), circuit.inputs(), "input bit count");
    assert_eq!(pout.len(), circuit.outputs().len(), "output bit count");
    assert_eq!(pout.len(), group * classes, "outputs are classes x group");

    let t = Instant::now();
    let wires = circuit.eval(&pin);
    let eval = t.elapsed();
    assert!(circuit.sat(&wires));
    let got = circuit.output_bits(&wires);
    assert_eq!(got, pout, "circuit outputs differ from the torch hard forward");
    let sums: Vec<usize> = got.chunks(group).map(|c| c.iter().filter(|&&b| b).count()).collect();
    let class = (0..classes).max_by_key(|&j| (sums[j], std::cmp::Reverse(j))).unwrap();
    assert_eq!(class as u64, io["class"].as_u64().unwrap(), "argmax of the public group sums");
    println!("eval {eval:?}; drafted class {class} (group sum {} of {group})", sums[class]);

    let layout = Layout::new(&[("ddlgn", circuit.segment_vars())]).unwrap();
    let co = XorAndCo::new(&layout, "ddlgn", &circuit).unwrap();
    let wiring = statement(&co, &layout, &circuit, &pin, &pout);
    let mut rng = XofRng::from_seed([7; 32]);
    let (mut prove, mut verify) = (Vec::new(), Vec::new());
    let mut last = None;
    for _ in 0..runs {
        let t = Instant::now();
        let wires = circuit.eval(&pin);
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &wires, &mut words);
        let mut tr = BinTranscript::new(b"ddlgn");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut tr).unwrap();
        let cp = p.run(&co, &mut rng, &mut tr).unwrap();
        let wp = p.run(&wiring, &mut rng, &mut tr).unwrap();
        let opening = p.open(&mut tr).unwrap();
        prove.push(t.elapsed());
        let t = Instant::now();
        let mut tv = BinTranscript::new(b"ddlgn");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut tv).unwrap();
        v.run(&co, &cp, &mut tv).unwrap();
        v.run(&wiring, &wp, &mut tv).unwrap();
        v.finish(&opening, &mut tv).unwrap();
        verify.push(t.elapsed());
        last = Some((cp, wp, opening));
    }
    let med = |mut v: Vec<Duration>| {
        v.sort();
        v[v.len() / 2]
    };
    let (cp, wp, opening) = last.unwrap();
    println!(
        "table 2^{} bits; prove {:?}; verify {:?}; proof {} bytes (coprocessor {}, wiring {}, opening {}); {runs} runs, median",
        layout.bit_vars(),
        med(prove),
        med(verify),
        cp.byte_len() + wp.byte_len() + opening.byte_len(),
        cp.byte_len(),
        wp.byte_len(),
        opening.byte_len()
    );

    // The same proof against a statement claiming the drafted class's first output bit flipped.
    let mut forged = pout.clone();
    let j = class * group;
    forged[j] = !forged[j];
    let wrong = statement(&co, &layout, &circuit, &pin, &forged);
    let mut tv = BinTranscript::new(b"ddlgn");
    let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut tv).unwrap();
    let refused = v.run(&co, &cp, &mut tv).is_err()
        || v.run(&wrong, &wp, &mut tv).is_err()
        || v.finish(&opening, &mut tv).is_err();
    assert!(refused, "the verifier accepted a statement with a flipped output bit");
    println!("flipped output bit {j}: refused");
}
