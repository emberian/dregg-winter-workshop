//! Aggregation against standalone leaves: `M` SHA-256 compressions (each with `H_in = H0` fixed
//! and its digest claimed, its block secret) as one aggregate (`agg::prove_agg`), and one leaf
//! proved alone by the plain protocol, whose bytes and time multiply by `M`.
//!
//! `agg <params> <M>`, with `<params>` one of `qrom-s qrom-f qrom-agg 128s 128f`. Build with
//! `-C target-cpu=native`.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use panzk_voleith::agg::{TableShape, prove_agg, verify_agg};
use panzk_voleith::{Instance, Params, Shape, prove, verify};
use panzk_xorand::{Circuit, Lin, sha256, sha256_inputs};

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

fn statement(n: usize) -> (Circuit, Vec<bool>, Vec<(u32, bool)>, Vec<(Lin, bool)>) {
    let c = copies(n);
    let mut pin = Vec::new();
    let mut digests = Vec::new();
    for i in 0..n {
        let mut block = [0u8; 64];
        XofRng::from_seed([(i % 251) as u8, (i / 251) as u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]).fill(&mut block);
        let mut h = H0;
        compress(&mut h, &block);
        pin.extend(sha256_inputs(&H0, &block));
        digests.push(h);
    }
    let w = c.eval(&pin);
    let out_bit = |j: usize| (digests[j / 256][(j % 256) / 32] >> (j % 32)) & 1 == 1;
    assert!(c.outputs().iter().enumerate().all(|(j, l)| l.eval(&w) == out_bit(j)));
    let fixed = (0..n).flat_map(|i| (0..256).map(move |j| 768 * i + j)).map(|x| (x as u32, pin[x])).collect();
    let claims = c.outputs().iter().enumerate().map(|(j, l)| (l.clone(), out_bit(j))).collect();
    (c, w, fixed, claims)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let params = match args.get(1).map(String::as_str).unwrap_or("qrom-s") {
        "qrom-s" => Params::qrom_s(),
        "qrom-f" => Params::qrom_f(),
        "qrom-agg" => Params::qrom_agg(),
        "128s" => Params::faest_128s(),
        _ => Params::faest_128f(),
    };
    let m: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);

    let (c1, w1, f1, cl1) = statement(1);
    let leaf = Instance { circuit: &c1, fixed: f1, claims: cl1 };
    let t = Instant::now();
    let lp = prove(leaf.clone(), &params, w1, [2; 32]).unwrap();
    let lpt = t.elapsed();
    let t = Instant::now();
    verify(&leaf, &params, &lp).unwrap();
    let lvt = t.elapsed();
    let lbytes = lp.byte_len(&Shape::new(&leaf, &params).unwrap(), &params);

    let (c, w, fixed, claims) = statement(m);
    let inst = Instance { circuit: &c, fixed, claims };
    let shape = Shape::new(&inst, &params).unwrap();
    let ts = TableShape::new(&shape, &params);
    let t = Instant::now();
    let proof = prove_agg(inst.clone(), &params, w, [3; 32]).unwrap();
    let pt = t.elapsed();
    let t = Instant::now();
    verify_agg(&inst, &params, &proof).unwrap();
    let vt = t.elapsed();
    let bytes = proof.byte_len(&params);
    let open = proof.opening.byte_len();
    println!(
        "agg {} M={m}: committed {} lhat {} table 2^{} bits; aggregate {bytes} bytes (opening {open}), prove {pt:?}, verify {vt:?}; per leaf {} bytes, {:?} prove, {:?} verify",
        params.name,
        shape.ell,
        shape.lhat,
        ts.col_vars + ts.sel_vars,
        bytes / m,
        pt / m as u32,
        vt / m as u32
    );
    println!(
        "standalone {} leaf: {lbytes} bytes, prove {lpt:?}, verify {lvt:?}; x{m} = {} bytes",
        params.name,
        lbytes * m
    );
}
