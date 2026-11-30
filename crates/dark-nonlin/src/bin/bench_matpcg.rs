//! Seed size, dealer time and per-party expansion time of the three-party matrix-triple PCG
//! (`dark_nonlin::matpcg`), single-threaded, plus the clear `n x n` product on the same core.
//!
//! Usage: `bench_matpcg [--m 7] [--e 8] [--c 2] [--t 64] [--json PATH]`.
//! Checks `sum_p C_p = (sum_p A_p)(sum_p B_p)` on slot 0 and on the last slot before reporting.

use dark_nonlin::field61::fp61_add;
use dark_nonlin::matpcg::{batch_mm_acc, expand, expand_weights, gen3, gen3_with_right, right_value, rows_mm_acc, sample_right, ExpandTimes, Params, Public};
use std::time::Instant;

/// Per-primitive costs on this core: raw and MMO AES, one Fp61 word reduced from 128 bits, VDPF full
/// evaluation per leaf word at several domain sizes, and the cuckoo scatter (three adds per index) at `|G|`.
fn micro(p: &Params) {
    use dark_nonlin::aes_ggm::{vdpf_eval_full_into, vdpf_gen, Aes128, AesGgm, VdpfScratch};
    use dark_nonlin::field61::fp61_reduce128;
    let g = AesGgm::new();
    let a = Aes128::new(&[3; 16]);
    let mut blocks = vec![[7u8; 16]; 1 << 16];
    let t0 = Instant::now();
    for _ in 0..64 {
        a.encrypt_blocks(&mut blocks);
    }
    let raw = t0.elapsed().as_secs_f64() * 1e9 / (64 << 16) as f64;
    let mut tmp = Vec::new();
    let t0 = Instant::now();
    for _ in 0..64 {
        a.mmo_blocks(&mut blocks, &mut tmp);
    }
    let mmo = t0.elapsed().as_secs_f64() * 1e9 / (64 << 16) as f64;
    let xs: Vec<u128> = (0..1u128 << 20).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835)).collect();
    let t0 = Instant::now();
    let red: u64 = xs.iter().fold(0, |acc, &x| acc ^ fp61_reduce128(x));
    let red_ns = t0.elapsed().as_secs_f64() * 1e9 / (1u64 << 20) as f64;
    println!("micro: backend {:?}  raw AES {raw:.2} ns/block  MMO {mmo:.2} ns/block  reduce128 {red_ns:.2} ns ({})", g.backend(), red & 1);
    for bits in [6usize, 9, 11, 14] {
        let (k0, _) = vdpf_gen(&g, bits, 1, &[5], [1; 16], [2; 16]);
        let mut out = vec![0u64; 1 << bits];
        let mut sc = VdpfScratch::new();
        let reps = (1usize << 22) >> bits;
        let t0 = Instant::now();
        for _ in 0..reps {
            vdpf_eval_full_into(&g, &k0, &mut out, &mut sc);
        }
        let generic = t0.elapsed().as_secs_f64() * 1e9 / (reps << bits) as f64;
        let mut sc1 = dark_nonlin::matpcg::Vdpf1Scratch::default();
        let t0 = Instant::now();
        for _ in 0..reps {
            dark_nonlin::matpcg::vdpf1_eval_full(&g, &k0, &mut out, &mut sc1);
        }
        let scalar = t0.elapsed().as_secs_f64() * 1e9 / (reps << bits) as f64;
        println!("micro: vdpf 2^{bits}: generic {generic:.2} ns/word, scalar {scalar:.2} ns/word");
    }
    let pb = Public::new(*p, [0x5a; 16]);
    let l = p.len();
    let words = pb.layout.eval_words();
    let buf: Vec<u64> = (0..words as u64).map(|i| i % 1_000_003).collect();
    let mut out = vec![0u64; l];
    let t0 = Instant::now();
    pb.layout.scatter_add_for_bench(&buf, &mut out);
    println!("micro: cuckoo scatter at |G| = 2^{}: {:.2} ns per index ({} leaf words)", p.bits(), t0.elapsed().as_secs_f64() * 1e9 / l as f64, words);
}

fn arg(args: &[String], k: &str, d: usize) -> usize {
    args.iter().position(|a| a == k).map(|i| args[i + 1].parse().expect(k)).unwrap_or(d)
}

/// The weight layout at one product `X W^T`: `X` is `rows x (2^e_i n)`, `W^T` is `(2^e_i n) x (2^e_j n)`, one
/// batch slot. Times every party's setup (`B_p`, once per weight), the dealer, and each party's per-batch
/// expansion; then the two `rows`-row passes over all slots that the protocol adds per batch (`A_p E` offline,
/// `D W_p` online, same shape), and checks `sum C_p = (sum A_p)(sum B_p)` on the first and last slot.
fn weights(p: &Params, rows: usize, json: Option<&str>) {
    let (n, nn, slots) = (p.n(), p.n() * p.n(), p.big_n());
    let (ej, ei) = p.split.unwrap();
    let (k, cols) = (n << ei, n << ej);
    eprintln!(
        "weight layout {p:?}: {} batches of X {rows} x {k}, W^T {k} x {cols}, {slots} slots; samples live in |G_L| = 2^{}, |G_R| = 2^{}",
        1usize << (p.e - ej - ei),
        2 * p.m + p.left_free().1,
        2 * p.m + p.right_free().1
    );
    let t0 = Instant::now();
    let pb = Public::new(*p, [0x5a; 16]);
    let public_s = t0.elapsed().as_secs_f64();
    let right = sample_right(p, [0x33; 16]);
    let t0 = Instant::now();
    let bv: Vec<Vec<u64>> = right.iter().map(|e| right_value(&pb, e)).collect();
    let setup_s = t0.elapsed().as_secs_f64() / 3.0;
    let t0 = Instant::now();
    let keys = gen3_with_right(&pb, &right, [0x17; 16]).expect("cuckoo placement failed; rerun with another dealer seed");
    let gen_s = t0.elapsed().as_secs_f64();
    let seed: Vec<usize> = keys.iter().map(|k| k.seed_bytes()).collect();
    let mut outs = Vec::new();
    let mut per = Vec::new();
    for (q, key) in keys.iter().enumerate() {
        let mut tm = ExpandTimes::default();
        let t0 = Instant::now();
        outs.push(expand_weights(&pb, key, &bv[q], rows, &mut tm));
        per.push((t0.elapsed().as_secs_f64(), tm));
        eprintln!("party {q}: {:.2} s {tm:?}", per[q].0);
    }
    let rn = rows * n;
    for l in [0, slots - 1] {
        let lc = l >> ej;
        let sum3 = |f: &dyn Fn(usize) -> Vec<u64>| -> Vec<u64> {
            let (x, y, z) = (f(0), f(1), f(2));
            (0..x.len()).map(|i| fp61_add(fp61_add(x[i], y[i]), z[i])).collect()
        };
        let a = sum3(&|q| outs[q].a[lc * rn..(lc + 1) * rn].to_vec());
        let b = sum3(&|q| bv[q][l * nn..(l + 1) * nn].to_vec());
        let c = sum3(&|q| outs[q].c[l * rn..(l + 1) * rn].to_vec());
        let mut ab = vec![0u64; rn];
        rows_mm_acc(rows, n, 1, |_| &a, |_| &b, &mut ab);
        assert_eq!(ab, c, "triple relation fails at slot {l}");
    }
    // One rows-row pass over every slot: the shape of A_p E (offline) and of D W_p (online).
    let mut z = vec![0u64; slots * rn];
    let (xa, wb) = (&outs[0].a, &bv[0]);
    let t0 = Instant::now();
    rows_mm_acc(rows, n, slots, |l| &xa[(l >> ej) * rn..((l >> ej) + 1) * rn], |l| &wb[l * nn..(l + 1) * nn], &mut z);
    let pass_s = t0.elapsed().as_secs_f64();
    let exp: Vec<f64> = per.iter().map(|x| x.0).collect();
    let mean = exp.iter().sum::<f64>() / 3.0;
    // Roofline: this core's raw AES block and lazy multiply-accumulate rates, the protocol's exact counts per party,
    // and the floor they imply, beside the measured split.
    let aes_ns = {
        let a = dark_nonlin::aes_ggm::Aes128::new(&[3; 16]);
        let mut blocks = vec![[7u8; 16]; 1 << 16];
        let t0 = Instant::now();
        for _ in 0..32 {
            a.encrypt_blocks(&mut blocks);
        }
        t0.elapsed().as_secs_f64() * 1e9 / (32 << 16) as f64
    };
    let mac_ns = pass_s * 1e9 / (slots * rows * n * n) as f64;
    let leaf_words = 2 * p.c * p.c * pb.layout.eval_words(); // two partners, c^2 sums
    let aes_blocks = leaf_words + leaf_words / 4; // one per leaf word, two per internal node (one node per leaf)
    let macs = p.c * p.c * slots * rows * n * n; // c^2 rows-row products per slot
    let psi_butterflies = p.c * p.c * p.len() * (p.m + p.e); // c^2 transforms over the m + e Walsh-Hadamard bits
    let floor_spfss = aes_blocks as f64 * aes_ns * 1e-9;
    let floor_mm = macs as f64 * mac_ns * 1e-9;
    let m0 = &per[0].1;
    eprintln!(
        "roofline (party 0): AES {aes_ns:.2} ns/block, MAC {mac_ns:.2} ns; ideal: {leaf_words} leaf words ({aes_blocks} AES blocks, floor {floor_spfss:.2} s) vs measured point functions {:.2} s; {macs} MACs (floor {floor_mm:.2} s) vs measured matmul {:.2} s; {psi_butterflies} Psi butterflies vs measured {:.2} s",
        m0.spfss, m0.matmul, m0.psi
    );
    let batches = 1usize << (p.e - ej - ei);
    let opened = 2 * rows * k * 8 * batches;
    println!("weights n {n} rows {rows} k {k} cols {cols} c {} t {}: seed/party {:.1} MB  gen {gen_s:.2} s  setup B_p {setup_s:.2} s  expand/party {mean:.2} s  one {rows}-row pass {pass_s:.3} s  expand/pass {:.1}  D bytes sent/party {opened}",
        p.c, p.t, seed[0] as f64 / 1e6, mean / pass_s);
    if let Some(path) = json {
        let times: Vec<String> = per.iter().map(|(s, t)| format!("{{\"total_s\":{s:.4},\"sparse_dense_s\":{:.4},\"spfss_s\":{:.4},\"psi_s\":{:.4},\"matmul_s\":{:.4}}}", t.sparse_dense, t.spfss, t.psi, t.matmul)).collect();
        let body = format!("{{\"bench\":\"bench_matpcg_weights\",\"m\":{},\"n\":{n},\"e_j\":{ej},\"e_i\":{ei},\"e_r\":{},\"rows\":{rows},\"k\":{k},\"cols\":{cols},\"c\":{},\"t\":{},\"threads\":1,\"public_s\":{public_s:.3},\"setup_right_value_s_per_party\":{setup_s:.3},\"gen_s\":{gen_s:.3},\"seed_bytes_per_party\":{seed:?},\"expand_s_per_party\":{exp:?},\"row_pass_s\":{pass_s:.4},\"d_bytes_sent_per_party\":{opened},\"parties\":[{}],\"relation_checked_slots\":[0,{}],\"buckets\":{},\"eval_words_per_product\":{},\"roofline\":{{\"aes_ns_per_block\":{aes_ns:.3},\"mac_ns\":{mac_ns:.3},\"leaf_words\":{leaf_words},\"aes_blocks\":{aes_blocks},\"macs\":{macs},\"psi_butterflies\":{psi_butterflies},\"floor_spfss_s\":{floor_spfss:.3},\"floor_matmul_s\":{floor_mm:.3}}}}}\n",
            p.m, p.e - ej - ei, p.c, p.t, times.join(","), slots - 1, pb.layout.buckets, pb.layout.eval_words());
        std::fs::write(path, body).unwrap();
        eprintln!("wrote {path}");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (m, c, t) = (arg(&args, "--m", 7), arg(&args, "--c", 2), arg(&args, "--t", 64));
    // --e E: independent triples over 2^E slots; --e-j J --e-i I --e-r R: the weight layout (2^J column blocks,
    // 2^I inner slices, 2^R batch slots; slot (r, i, j) holds A_{r,i} B_{i,j}).
    let p = if args.iter().any(|a| a == "--e-j") {
        Params::weights(m, arg(&args, "--e-j", 4), arg(&args, "--e-i", 0), arg(&args, "--e-r", 0), c, t)
    } else {
        Params::independent(m, arg(&args, "--e", 8), c, t)
    };
    p.validate().unwrap();
    let json = args.iter().position(|a| a == "--json").map(|i| args[i + 1].clone());
    if args.iter().any(|a| a == "--micro") {
        micro(&p);
        return;
    }
    if p.split.is_some() {
        weights(&p, arg(&args, "--rows", 48), json.as_deref());
        return;
    }
    let (n, nb) = (p.n(), p.big_n());
    let nn = n * n;
    eprintln!("params {p:?}: n = {n}, N = {nb}, |G| = 2^{}", p.bits());

    let t0 = Instant::now();
    let pb = Public::new(p, [0x5a; 16]);
    let public_s = t0.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let keys = gen3(&pb, [0x17; 16]).expect("cuckoo placement failed; rerun with another dealer seed");
    let gen_s = t0.elapsed().as_secs_f64();
    let seed: Vec<usize> = keys.iter().map(|k| k.seed_bytes()).collect();

    let mut shares = Vec::new();
    let mut per_party = Vec::new();
    for k in &keys {
        let mut tm = ExpandTimes::default();
        let t0 = Instant::now();
        shares.push(expand(&pb, k, &mut tm));
        per_party.push((t0.elapsed().as_secs_f64(), tm));
        eprintln!("party {} expanded in {:.2} s: {tm:?}", k.id, per_party.last().unwrap().0);
    }

    // Check the correlation on the first and last slot.
    let mut ok = true;
    for l in [0, nb - 1] {
        let sl = |v: &Vec<u64>| -> Vec<u64> { v[l * nn..(l + 1) * nn].to_vec() };
        let sum = |f: &dyn Fn(usize) -> Vec<u64>| -> Vec<u64> {
            let (x, y, z) = (f(0), f(1), f(2));
            (0..nn).map(|k| fp61_add(fp61_add(x[k], y[k]), z[k])).collect()
        };
        let a = sum(&|q| sl(&shares[q].a));
        let b = sum(&|q| sl(&shares[q].b));
        let c = sum(&|q| sl(&shares[q].c));
        let mut ab = vec![0u64; nn];
        batch_mm_acc(n, &a, &b, &mut ab);
        ok &= ab == c;
    }
    assert!(ok, "triple relation fails");

    // Clear n x n products on the same core (the batch kernel the expansion uses).
    let reps = 64.min(nb);
    let x: Vec<u64> = shares[0].a[..reps * nn].to_vec();
    let y: Vec<u64> = shares[0].b[..reps * nn].to_vec();
    let mut z = vec![0u64; reps * nn];
    let t0 = Instant::now();
    batch_mm_acc(n, &x, &y, &mut z);
    let mm_ms = t0.elapsed().as_secs_f64() * 1e3 / reps as f64;

    let exp_ms: Vec<f64> = per_party.iter().map(|(s, _)| s * 1e3 / nb as f64).collect();
    let mean_exp = exp_ms.iter().sum::<f64>() / 3.0;
    eprintln!("batch code: {} buckets, {} leaf words per product evaluation ({:.2} |G|)", pb.layout.buckets, pb.layout.eval_words(), pb.layout.eval_words() as f64 / p.len() as f64);
    println!("n {n} N {nb} c {} t {}  seed/party/triple {:.0} B  gen {:.2} s ({:.3} ms/triple)  expand/party {:.2} ms/triple  MM(n) {:.3} ms  ratio {:.1}",
        p.c, p.t, seed[0] as f64 / nb as f64, gen_s, gen_s * 1e3 / nb as f64, mean_exp, mm_ms, mean_exp / mm_ms);
    if let Some(path) = json {
        let times: Vec<String> = per_party
            .iter()
            .map(|(s, t)| format!("{{\"total_s\":{s:.4},\"sparse_dense_s\":{:.4},\"spfss_s\":{:.4},\"psi_s\":{:.4},\"matmul_s\":{:.4}}}", t.sparse_dense, t.spfss, t.psi, t.matmul))
            .collect();
        let body = format!(
            "{{\"bench\":\"bench_matpcg\",\"m\":{},\"e\":{},\"n\":{n},\"N\":{nb},\"c\":{},\"t\":{},\"threads\":1,\"public_s\":{public_s:.4},\"gen_s\":{gen_s:.4},\"seed_bytes_per_party\":{:?},\"seed_bytes_per_party_per_triple\":{:.1},\"expand_ms_per_triple_per_party\":{:?},\"clear_mm_ms\":{mm_ms:.4},\"expand_over_clear_mm\":{:.2},\"parties\":[{}],\"relation_checked_slots\":[0,{}],\"buckets\":{},\"eval_words_per_product\":{}}}\n",
            p.m, p.e, p.c, p.t, seed, seed[0] as f64 / nb as f64, exp_ms, mean_exp / mm_ms, times.join(","), nb - 1, pb.layout.buckets, pb.layout.eval_words()
        );
        std::fs::write(&path, body).unwrap();
        eprintln!("wrote {path}");
    }
}
