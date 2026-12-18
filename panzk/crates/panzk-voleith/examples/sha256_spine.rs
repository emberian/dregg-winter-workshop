//! The spine's XOR-AND path alone (`panzk-xorand`'s `sha256` example, `xorand` half): the
//! baseline the VOLE-in-the-head numbers of the `sha256` example are compared with, in a
//! process of its own so that its peak memory is its own. Same statement, same block.

use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use dsig_slab::wiring::Wiring;
use dsig_slab::{Layout, SlabProver, SlabVerifier};
use panzk_xorand::{XorAndCo, sha256, sha256_inputs};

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
    let circuit = sha256();
    let layout = Layout::new(&[("sha", circuit.segment_vars())]).unwrap();
    let co = XorAndCo::new(&layout, "sha", circuit).unwrap();
    let mut wiring = Wiring::default();
    for (j, b) in sha256_inputs(&H0, &[0; 64]).into_iter().take(256).enumerate() {
        wiring.fix(co.position(&layout, j), b);
    }
    for j in 0..256 {
        wiring.fix(co.position(&layout, circuit.output_wire(j).unwrap()), (h[j / 32] >> (j % 32)) & 1 == 1);
    }
    let mut rng = XofRng::from_seed([1; 32]);
    let (mut pt, mut vt) = (Vec::new(), Vec::new());
    let mut bytes = [0; 3];
    for _ in 0..runs {
        let start = Instant::now();
        let wires = circuit.eval(&sha256_inputs(&H0, &block));
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &wires, &mut words);
        let mut t = BinTranscript::new(b"bench");
        let mut p = SlabProver::commit(layout.clone(), words, BinTarget::Qrom128, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let sha = p.run(&co, &mut rng, &mut t).unwrap();
        let wire = p.run(&wiring, &mut rng, &mut t).unwrap();
        let opening = p.open(&mut t).unwrap();
        pt.push(start.elapsed());
        let start = Instant::now();
        let mut t = BinTranscript::new(b"bench");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Qrom128, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&co, &sha, &mut t).unwrap();
        v.run(&wiring, &wire, &mut t).unwrap();
        v.finish(&opening, &mut t).unwrap();
        vt.push(start.elapsed());
        bytes = [sha.byte_len(), wire.byte_len(), opening.byte_len()];
    }
    println!(
        "spine-xorand: table 2^{} bits; prove {:?}; verify {:?}; proof {} bytes (coprocessor {}, wiring {}, opening {}); runs {runs}",
        layout.bit_vars(),
        median(pt),
        median(vt),
        bytes.iter().sum::<usize>(),
        bytes[0],
        bytes[1],
        bytes[2]
    );
}
