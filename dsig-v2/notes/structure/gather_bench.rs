//! lane-structure experiment (dsig-v2/notes/structure.md, section on ports): what the pointer
//! link costs when the port index is a row variable. The same reads of an arena (pair records
//! indexed by the cell) are proved twice with `PointerLinkCo` as it is:
//!
//! * `ports`: one host of `2^lv` lanes with `P` ports each (today's shape: per port the proof
//!   carries `en`, the coordinates, and two values per pointer chunk);
//! * `rows`: one host of `2^(lv + ceil(log2 P))` lanes with one port each, holding the same
//!   `(en, addr, fst, snd)` tuples (the shape a sum-check over the port index gives; here the
//!   gathered columns are materialized as a segment, where the construct would claim them on the
//!   real host through a public gather).
//!
//! `cargo run --release -p dsig-slab --example gather_bench --features dsig-field/opcount -- <log_k> <P,lv> ..`

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::opcount::{OPS, snapshot};
use dsig_field::rng::XofRng;
use dsig_slab::{Bits, CoProver, CoVerifier, Layout, LinkHost, LinkPort, LinkTarget, PointerLinkCo, TargetPart};

fn delta(b: [u64; OPS.len()]) -> [u64; OPS.len()] {
    let a = snapshot();
    core::array::from_fn(|i| a[i] - b[i])
}

fn run(name: &str, log_k: usize, ports: usize, lane_vars: usize, live: usize, cells: &[usize]) {
    let pv = ports.next_power_of_two().trailing_zeros() as usize;
    let stride_vars = 6 + (4 * ports).next_power_of_two().trailing_zeros() as usize;
    let layout = Layout::new(&[("arena", 6 + log_k), ("host", lane_vars + stride_vars), ("ptr", lane_vars + 6 + pv)]).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let target = LinkTarget { parts: vec![TargetPart { seg: id("arena"), entry_vars: log_k - 1, slot_vars: 7, columns: vec![0, 64] }], indexed: true };
    let lp: Vec<LinkPort> = (0..ports).map(|p| LinkPort { en_word: 4 * p, addr_word: Some(4 * p + 1), val_words: vec![4 * p + 2, 4 * p + 3] }).collect();
    let host = LinkHost { seg: id("host"), lane_vars, stride_vars, ptr_seg: id("ptr"), ports: lp };
    let co = PointerLinkCo::new(&layout, target, vec![host]).unwrap();
    let mut words = vec![0u64; layout.words()];
    let mut rng = XofRng::from_seed([log_k as u8; 32]);
    let a_off = layout.word_range(id("arena")).start;
    for w in 0..1usize << log_k {
        words[a_off + w] = rng.next_u64();
    }
    let h_off = layout.word_range(id("host")).start;
    let lane_words = 1usize << (stride_vars - 6);
    for (i, &c) in cells.iter().enumerate().take(live) {
        let (lane, p) = (i / ports, i % ports);
        let lw = h_off + lane * lane_words + 4 * p;
        words[lw] = !0;
        words[lw + 1] = c as u64;
        words[lw + 2] = words[a_off + 2 * c];
        words[lw + 3] = words[a_off + 2 * c + 1];
    }
    co.fill_pointers(&layout, &mut words);
    let table = Bits { layout: &layout, words: &words };
    let mut t = BinTranscript::new(b"gather-bench");
    let mut prng = XofRng::from_seed([7; 32]);
    let b = snapshot();
    let t0 = std::time::Instant::now();
    let (proof, claims) = co.prove(&table, &mut prng, &mut t).expect("prove");
    let pms = t0.elapsed().as_secs_f64() * 1e3;
    let dp = delta(b);
    let mut tv = BinTranscript::new(b"gather-bench");
    let b = snapshot();
    let vclaims = co.verify(&layout, &proof, &mut tv).expect("verify");
    let dv = delta(b);
    assert_eq!(vclaims, claims);
    let bytes = proof.to_bytes().len();
    println!(
        "{name:<6} log_k {log_k} ports {ports:>4} lanes 2^{lane_vars:<2} reads {live:>6} | host 2^{} ptr 2^{} bits | proof {bytes:>7} B ({} elems) claims {} | prove ExtMul {:>9} P12 {:>6} {pms:>8.1} ms | verify ExtMul {:>8} BaseMul {:>6} P12 {:>5}",
        lane_vars + stride_vars, lane_vars + 6 + pv, bytes / 40, claims.len(), dp[0], dp[5], dv[0], dv[3], dv[5]
    );
    let _ = BinExt::ZERO;
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let log_k: usize = args[0].parse().unwrap();
    for spec in &args[1..] {
        let (p, lv) = spec.split_once(',').unwrap();
        let (ports, lane_vars): (usize, usize) = (p.parse().unwrap(), lv.parse().unwrap());
        let live = ports << lane_vars;
        let mut rng = XofRng::from_seed([ports as u8; 32]);
        let cells: Vec<usize> = (0..live).map(|_| (rng.next_u64() as usize) & ((1 << (log_k - 1)) - 1)).collect();
        run("ports", log_k, ports, lane_vars, live, &cells);
        let pv = ports.next_power_of_two().trailing_zeros() as usize;
        run("rows", log_k, 1, lane_vars + pv, live, &cells);
    }
}
