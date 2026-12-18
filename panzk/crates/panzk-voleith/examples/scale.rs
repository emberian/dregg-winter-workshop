//! Where VOLE-in-the-head stops paying: `n` independent SHA-256 compressions in one XOR-AND
//! circuit (each with `H_in = H0` fixed and its digest claimed, its block secret), proved by
//! this crate or by the spine's `XorAndCo` + BinPcs, one backend per process so that peak
//! memory (`/usr/bin/time -v`) is the backend's.
//!
//! `scale voleith-s|voleith-f|spine N`. Build with `-C target-cpu=native`.

use std::time::Instant;

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use dsig_slab::wiring::Wiring;
use dsig_slab::{Layout, SlabProver, SlabVerifier};
use panzk_voleith::{Instance, Params, Shape, prove, verify};
use panzk_xorand::{Circuit, Lin, XorAndCo, sha256, sha256_inputs};

/// `n` copies of the SHA-256 circuit: copy `i`'s input `j` at `768 i + j`, its row `k` at
/// `768 n + R i + k`.
fn copies(n: usize) -> Circuit {
    let c = sha256();
    let r = c.rows().len();
    let map = |i: usize, w: u32| -> u32 {
        let w = w as usize;
        (if w < 768 { 768 * i + w } else { 768 * n + r * i + (w - 768) }) as u32
    };
    let lin = |i: usize, l: &Lin| {
        let mut s = String::from(if l.c { "1" } else { "0" });
        for &w in &l.ws {
            s.push(' ');
            s.push_str(&map(i, w).to_string());
        }
        s
    };
    let mut text = format!("xorand inputs {} rows {} outputs {}\n", 768 * n, r * n, 256 * n);
    for i in 0..n {
        for row in c.rows() {
            text.push_str(&format!("{} | {} | {} | {}\n", map(i, row.out), lin(i, &row.a), lin(i, &row.b), lin(i, &row.c)));
        }
    }
    for i in 0..n {
        for o in c.outputs() {
            text.push_str(&lin(i, o));
            text.push('\n');
        }
    }
    Circuit::parse(text.trim_end()).expect("the copied circuit parses")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let backend = args.get(1).map(String::as_str).unwrap_or("voleith-s");
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
    let c = copies(n);
    let mut pin = Vec::new();
    let mut digests = Vec::new();
    for i in 0..n {
        let mut block = [0u8; 64];
        XofRng::from_seed([i as u8; 32]).fill(&mut block);
        let mut h = H0;
        compress(&mut h, &block);
        pin.extend(sha256_inputs(&H0, &block));
        digests.push(h);
    }
    let w = c.eval(&pin);
    let out_bit = |j: usize| (digests[j / 256][(j % 256) / 32] >> (j % 32)) & 1 == 1;
    assert!(c.outputs().iter().enumerate().all(|(j, l)| l.eval(&w) == out_bit(j)));
    let t = Instant::now();
    match backend {
        "voleith-s" | "voleith-f" | "voleith-qs" | "voleith-qf" => {
            let params = match backend {
                "voleith-s" => Params::faest_128s(),
                "voleith-f" => Params::faest_128f(),
                "voleith-qs" => Params::qrom_s(),
                _ => Params::qrom_f(),
            };
            let fixed = (0..n).flat_map(|i| (0..256).map(move |j| 768 * i + j)).map(|x| (x as u32, pin[x])).collect();
            let claims = c.outputs().iter().enumerate().map(|(j, l)| (l.clone(), out_bit(j))).collect();
            let inst = Instance { circuit: &c, fixed, claims };
            let shape = Shape::new(&inst, &params).unwrap();
            let proof = prove(inst.clone(), &params, w, [1; 32]).unwrap();
            let pt = t.elapsed();
            let t = Instant::now();
            verify(&inst, &params, &proof).unwrap();
            println!(
                "{backend} n={n}: wires {} committed {} prove {pt:?} verify {:?} proof {} bytes",
                c.wires(),
                shape.ell,
                t.elapsed(),
                proof.byte_len(&shape, &params)
            );
        }
        "spine" => {
            let layout = Layout::new(&[("sha", c.segment_vars())]).unwrap();
            let co = XorAndCo::new(&layout, "sha", &c).unwrap();
            let mut wiring = Wiring::default();
            for i in 0..n {
                for j in 0..256 {
                    wiring.fix(co.position(&layout, 768 * i + j), pin[768 * i + j]);
                }
            }
            for j in 0..256 * n {
                wiring.fix(co.position(&layout, c.output_wire(j).unwrap()), out_bit(j));
            }
            let mut rng = XofRng::from_seed([1; 32]);
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &w, &mut words);
            let mut tr = BinTranscript::new(b"bench");
            let mut p = SlabProver::commit(layout.clone(), words, BinTarget::Qrom128, dsig_binfield::Destination::Offchain, b"", &mut tr).unwrap();
            let sha = p.run(&co, &mut rng, &mut tr).unwrap();
            let wire = p.run(&wiring, &mut rng, &mut tr).unwrap();
            let opening = p.open(&mut tr).unwrap();
            let pt = t.elapsed();
            let t = Instant::now();
            let mut tr = BinTranscript::new(b"bench");
            let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Qrom128, dsig_binfield::Destination::Offchain, b"", &mut tr).unwrap();
            v.run(&co, &sha, &mut tr).unwrap();
            v.run(&wiring, &wire, &mut tr).unwrap();
            v.finish(&opening, &mut tr).unwrap();
            println!(
                "spine n={n}: wires {} table 2^{} prove {pt:?} verify {:?} proof {} bytes",
                c.wires(),
                layout.bit_vars(),
                t.elapsed(),
                sha.byte_len() + wire.byte_len() + opening.byte_len()
            );
        }
        _ => panic!("backend voleith-s, voleith-f or spine"),
    }
}
