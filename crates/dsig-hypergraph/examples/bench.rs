//! `cargo run --release -p dsig-hypergraph --example bench [optic] [shout]`
//!
//! * `optic`: the reverse-adjoint proof on a `T`-step rank-one recurrence with readouts and on a
//!   layered circuit; committed cells against committing every wire.
//! * `shout`: Shout (`d = 2, 4, 16`) against committing the materialised `E` columns of LogUp,
//!   `N = 65,536` reads of a `K = 65,536` table.
//!
//! Every polynomial commitment is WHIR without zero knowledge; committed bytes are cells of the
//! committed table times 8 (the Reed-Solomon codeword is twice that in every case).

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, Transcript};
use dsig_hypergraph::optic_adjoint::input_vars;
use dsig_hypergraph::shout_lookup::{prove_reads, verify_reads};
use dsig_hypergraph::{Builder, OpenHypergraph, ShoutParams, Sort, WireId, prove_optic_adjoint, to_optic, verify_optic_adjoint};
use dsig_whir::{WhirParams, commit, stack_columns};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn recurrence(t_steps: usize, d: usize, alpha: Fp, readout: bool) -> OpenHypergraph {
    let mut b = Builder::new();
    let z = b.constant(Fp::ZERO);
    let mut s: Vec<WireId> = vec![z; d * d];
    let mut outs = Vec::new();
    for _ in 0..t_steps {
        let u: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
        let k: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
        s = b.rank_one_update(alpha, &s, &u, &k);
        if readout {
            let q: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
            outs.extend(b.var_mat_vec(d, d, false, &s, &q));
        }
    }
    if !readout {
        outs = s;
    }
    for w in outs {
        b.output(w);
    }
    b.finish()
}

fn layered(rng: &mut SplitMix64, width: usize, depth: usize) -> OpenHypergraph {
    let mut b = Builder::new();
    let mut layer: Vec<WireId> = (0..width).map(|_| b.input(Sort::Field)).collect();
    for _ in 0..depth {
        layer = (0..width)
            .map(|_| {
                let x = layer[(rng.next_u64() % width as u64) as usize];
                let y = layer[(rng.next_u64() % width as u64) as usize];
                if rng.next_u64() & 1 == 0 { b.add(x, y) } else { b.mul(x, y) }
            })
            .collect();
    }
    for w in layer {
        b.output(w);
    }
    b.finish()
}

fn optic_case(name: &str, g: &OpenHypergraph, seed: u64) {
    let mut rng = SplitMix64::new(seed);
    let x: Vec<Fp> = (0..g.inputs.len()).map(|_| rng.fp()).collect();
    let t0 = Instant::now();
    let (y, proof) = prove_optic_adjoint(g, &x, &mut Transcript::new(b"bench"), &mut XofRng::from_seed([1; 32])).expect("prove");
    let t_prove = ms(t0);
    let t1 = Instant::now();
    verify_optic_adjoint(g, &y, &proof, &mut Transcript::new(b"bench")).expect("verify");
    let t_verify = ms(t1);
    let committed = 1usize << input_vars(g);
    // Baseline: commit every wire of the trace.
    let wires = g.eval_wires(&x).expect("eval");
    let n_all = wires.len().next_power_of_two().trailing_zeros() as usize;
    let mut all = wires.clone();
    all.resize(1 << n_all, Fp::ZERO);
    let params = WhirParams::new(n_all, false).expect("schedule");
    let t2 = Instant::now();
    let _ = commit(&params, &all, &mut XofRng::from_seed([2; 32]));
    let t_commit_all = ms(t2);
    println!(
        "{name}: wires {} edges {} layers {} | adjoint: commits {} cells ({} KiB), prove {:.1} ms, verify {:.1} ms, proof {:.1} KiB, {} bilinear layers | commit-every-wire: {} cells ({} KiB), commit alone {:.1} ms",
        g.num_wires(),
        g.num_edges(),
        g.stratify_parallel_layers().unwrap().depth() - 1,
        committed,
        committed * 8 / 1024,
        t_prove,
        t_verify,
        proof.size_bytes() as f64 / 1024.0,
        proof.levels.len(),
        1usize << n_all,
        (8usize << n_all) / 1024,
        t_commit_all
    );
}

fn optic() {
    let (t, d) = (256, 32);
    let plain = recurrence(t, d, Fp::new(3), false);
    let optic = to_optic(&plain).unwrap();
    println!(
        "optic functor, S_t = 3 S_(t-1) + u_t k_t^T, T = {t}, d = {d}: {} forward residuals (2 d T = {}), against T d^2 = {} state cells; rev has {} edges",
        optic.residual_wires.len(),
        2 * d * t,
        t * d * d,
        optic.rev.num_edges()
    );
    optic_case(&format!("recurrence T={t} d={d} with readouts o_t = S_t q_t"), &recurrence(t, d, Fp::new(3), true), 1);
    let mut rng = SplitMix64::new(5);
    optic_case("layered circuit width 4096 depth 16", &layered(&mut rng, 4096, 16), 2);
}

fn shout() {
    let (log_n, log_k) = (16usize, 16usize);
    let (n, k) = (1usize << log_n, 1usize << log_k);
    let mut rng = SplitMix64::new(7);
    // A static automaton/ROM: entry `s` is the packed next state of state `s` on a fixed input.
    let table: Vec<Fp> = (0..k as u64).map(|s| Fp::new((s.wrapping_mul(0x9E37_79B9) ^ (s >> 3)) % k as u64)).collect();
    let addresses: Vec<u32> = (0..n).map(|_| (rng.next_u64() % k as u64) as u32).collect();
    let values: Vec<Fp> = addresses.iter().map(|a| table[*a as usize]).collect();
    println!("N = {n} reads, K = {k} table entries");

    // LogUp with materialised E columns: h_j = 1/(alpha - (a_j + beta v_j)),
    // t_k = m_k/(alpha - (k + beta T_k)), and the multiplicities m_k.
    let t0 = Instant::now();
    let mut tr = Transcript::new(b"logup");
    tr.absorb_fp(b"table", &table);
    let (alpha, beta) = (tr.challenge_ext(), tr.challenge_ext());
    let mut mult = vec![0u64; k];
    for a in &addresses {
        mult[*a as usize] += 1;
    }
    let read_dens: Vec<Ext5> = addresses.iter().zip(&values).map(|(a, v)| alpha - (beta.mul_base(*v) + Fp::new(*a as u64))).collect();
    let table_dens: Vec<Ext5> = (0..k).map(|i| alpha - (beta.mul_base(table[i]) + Fp::new(i as u64))).collect();
    let h = batch_inverse(&read_dens);
    let tcol: Vec<Ext5> = batch_inverse(&table_dens).iter().zip(&mult).map(|(x, m)| x.mul_base(Fp::new(*m))).collect();
    assert_eq!(h.iter().copied().sum::<Ext5>(), tcol.iter().copied().sum::<Ext5>(), "LogUp identity");
    let mut cols: Vec<Vec<Fp>> = Vec::new();
    for c in 0..5 {
        cols.push(h.iter().map(|x| x.0[c]).collect());
    }
    for c in 0..5 {
        cols.push(tcol.iter().map(|x| x.0[c]).collect());
    }
    cols.push(mult.iter().map(|m| Fp::new(*m)).collect());
    let refs: Vec<&[Fp]> = cols.iter().map(|c| c.as_slice()).collect();
    let stacked = stack_columns(&refs);
    let t_mat = ms(t0);
    let nv = stacked.len().trailing_zeros() as usize;
    let params = WhirParams::new(nv, false).expect("schedule");
    let t1 = Instant::now();
    let _ = commit(&params, &stacked, &mut XofRng::from_seed([3; 32]));
    let t_commit = ms(t1);
    println!(
        "LogUp, materialised E columns: 11 columns (5 + 5 E limbs, 1 multiplicity) = {} cells of data, stacked to {} cells ({} KiB) | materialise {:.1} ms, commit {:.1} ms",
        5 * n + 6 * k,
        stacked.len(),
        stacked.len() * 8 / 1024,
        t_mat,
        t_commit
    );

    for (d, log_b) in [(2usize, 8usize), (4, 4), (16, 1)] {
        let p = ShoutParams { d, log_b, log_n };
        assert_eq!(p.log_k(), log_k);
        let cells = p.committed_cells();
        // Commit alone, for the like-for-like comparison.
        let cols = p.indicators(&addresses);
        let mut st = vec![Fp::ZERO; cells];
        let per = 1usize << p.column_vars();
        for (i, col) in cols.iter().enumerate() {
            for (cell, v) in col {
                st[i * per + *cell as usize] = *v;
            }
        }
        let wp = p.whir().expect("schedule");
        let t2 = Instant::now();
        let _ = commit(&wp, &st, &mut XofRng::from_seed([4; 32]));
        let t_commit = ms(t2);
        drop(st);
        let t3 = Instant::now();
        let proof = prove_reads(&p, &table, &addresses, &mut Transcript::new(b"shout"), &mut XofRng::from_seed([5; 32])).expect("prove");
        let t_prove = ms(t3);
        let t4 = Instant::now();
        verify_reads(&p, &table, &values, &proof, &mut Transcript::new(b"shout")).expect("verify");
        let t_verify = ms(t4);
        println!(
            "Shout d = {d}, B = {}: {} indicator cells in {{0,1}} ({} KiB), nothing in E | commit {:.1} ms, full prove {:.1} ms, verify {:.1} ms, proof {:.1} KiB",
            1 << log_b,
            cells,
            cells * 8 / 1024,
            t_commit,
            t_prove,
            t_verify,
            proof.size_bytes() as f64 / 1024.0
        );
    }
}

fn batch_inverse(v: &[Ext5]) -> Vec<Ext5> {
    let mut prefix = Vec::with_capacity(v.len());
    let mut acc = Ext5::ONE;
    for x in v {
        prefix.push(acc);
        acc *= *x;
    }
    let mut inv = acc.inverse();
    let mut out = vec![Ext5::ZERO; v.len()];
    for i in (0..v.len()).rev() {
        out[i] = inv * prefix[i];
        inv *= v[i];
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let all = args.is_empty();
    if all || args.iter().any(|a| a == "optic") {
        optic();
    }
    if all || args.iter().any(|a| a == "shout") {
        shout();
    }
}
