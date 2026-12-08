//! Setup cost of the spline correlation: rotating dealer ([`vspline_deal`]) against dealer-free generation
//! ([`dark_nonlin::dpf_dkg3`]), per table shape of the 3-process Bonsai layer. Bytes are exact message lengths;
//! the dealer-free run is three threads over in-process channels (no network latency). The online gate is the
//! same in both cases because the keys are byte-identical.
//! Usage: `bench_dpf_dkg3 [--gates N] [--threads N] [--json PATH]` (`--threads`: per-role worker threads).

use dark_nonlin::aes_ggm::{vdpf_eval_full_into, AesGgm, VdpfScratch};
use dark_nonlin::dpf_dkg3::{dealer_cw_bytes_per_gate, run_helper, run_local, Chan3, LocalSeeds, Shape, ROLE_A, ROLE_B, ROLE_H};

/// Discards the helper's output, to time its local work alone.
struct Sink;
impl Chan3 for Sink {
    fn send(&mut self, _to: usize, msg: Vec<u8>) {
        black_box(msg);
    }
    fn recv(&mut self, _from: usize) -> Vec<u8> {
        unreachable!("without the sacrifice the helper never receives")
    }
}
use dark_nonlin::turboshake::turboshake256;
use dark_nonlin::vec_spline3pc::{vspline_deal, VecSplineTable};
use std::hint::black_box;
use std::time::Instant;

fn seed(tag: &[u8]) -> [u8; 32] {
    let mut s = [0u8; 32];
    turboshake256(tag, 0x1F, &mut s);
    s
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let gates: usize = arg("--gates").map(|s| s.parse().unwrap()).unwrap_or(4096);
    let json = arg("--json");
    let threads: usize = arg("--threads").map(|s| s.parse().unwrap()).unwrap_or(1);
    dark_nonlin::dpf_dkg3::set_threads(threads);
    let g = AesGgm::new();
    let shapes = [
        ("quad256", Shape { k_bits: 8, frac_bits: 14, payload_len: 3, mac_payload: false, u_hi_bits: 0 }),
        ("exp4096", Shape { k_bits: 12, frac_bits: 10, payload_len: 3, mac_payload: false, u_hi_bits: 0 }),
    ];
    let mut rows = Vec::new();
    for (name, sh) in shapes {
        let table = VecSplineTable::from_fn(sh.k_bits, sh.frac_bits, sh.payload_len - 1, 46, -1.0, 2.0, |x| x);
        let n = if sh.k_bits > 10 { gates / 4 } else { gates };
        // Dealer: key generation for n gates, single thread.
        let t = Instant::now();
        for i in 0..n {
            let mut s0 = [0u8; 16];
            s0[..8].copy_from_slice(&(i as u64).to_le_bytes());
            let mut s1 = s0;
            s1[8] = 1;
            black_box(vspline_deal(&g, &table, (i as u32).wrapping_mul(2654435761), s0, s1));
        }
        let dealer_us = t.elapsed().as_secs_f64() * 1e6 / n as f64;
        // Online reference: one EvalFull per evaluator per gate (unchanged by the setup).
        let (k0, _) = vspline_deal(&g, &table, 12345, [1; 16], [2; 16]);
        let mut out = vec![0u64; (1 << sh.k_bits) * sh.payload_len];
        let mut sc = VdpfScratch::new();
        let reps = 2000usize.max(n / 4);
        let t = Instant::now();
        for _ in 0..reps {
            vdpf_eval_full_into(&g, &k0, &mut out, &mut sc);
            black_box(&out);
        }
        let eval_full_us = t.elapsed().as_secs_f64() * 1e6 / reps as f64;
        let t = Instant::now();
        run_helper(&mut Sink, sh, 0, n, &seed(b"bench/AH"), &seed(b"bench/BH"), false);
        let helper_us = t.elapsed().as_secs_f64() * 1e6 / n as f64;
        // Dealer-free: three roles on three threads.
        let t = Instant::now();
        let (oa, _ob, tr) = run_local(sh, 0, n, LocalSeeds { a: seed(b"bench/A"), b: seed(b"bench/B"), ah: seed(b"bench/AH"), bh: seed(b"bench/BH"), ab: seed(b"bench/AB"), ka: 0, kb: 0 });
        let dkg_ms = t.elapsed().as_secs_f64() * 1e3;
        assert_eq!(oa.len(), n);
        let per = |b: u64| b as f64 / n as f64;
        let helper_b = per(tr[ROLE_H].sent_bytes[ROLE_A] + tr[ROLE_H].sent_bytes[ROLE_B]);
        let evals_b = per(tr[ROLE_A].sent_bytes[ROLE_B] + tr[ROLE_B].sent_bytes[ROLE_A]);
        let rounds = tr[ROLE_A].sent_msgs[ROLE_B];
        let dealer_b = dealer_cw_bytes_per_gate(&sh);
        println!(
            "{name}: n {n} | dealer: {dealer_us:.2} us/gate keygen, {dealer_b} B/gate (offline, d -> a, b) | dealer-free: {:.2} us/gate wall (3 threads), helper {helper_b:.0} B/gate (offline, input-independent), evaluators {evals_b:.0} B/gate, {rounds} evaluator rounds per batch, helper CPU {helper_us:.2} us/gate | online EvalFull {eval_full_us:.2} us/gate/evaluator",
            dkg_ms * 1e3 / n as f64
        );
        rows.push(format!(
            "    {{\"table\": \"{name}\", \"k_bits\": {}, \"frac_bits\": {}, \"payload_len\": {}, \"gates\": {n}, \"dealer_keygen_us_per_gate\": {dealer_us:.3}, \"dealer_offline_bytes_per_gate\": {dealer_b}, \"dealer_free_wall_us_per_gate\": {:.3}, \"dealer_free_helper_bytes_per_gate\": {helper_b:.1}, \"dealer_free_evaluator_bytes_per_gate\": {evals_b:.1}, \"dealer_free_evaluator_rounds_per_batch\": {rounds}, \"dealer_free_helper_cpu_us_per_gate\": {helper_us:.3}, \"online_eval_full_us_per_gate_per_evaluator\": {eval_full_us:.3}}}",
            sh.k_bits,
            sh.frac_bits,
            sh.payload_len,
            dkg_ms * 1e3 / n as f64
        ));
    }
    if let Some(p) = json {
        let body = format!(
            "{{\n  \"benchmark\": \"bench_dpf_dkg3\",\n  \"what\": \"setup of one vector-payload DPF spline correlation (mask shares, point, payload, VdpfKey pair): rotating dealer vs dealer-free 3-custodian generation with every commodity correlation sacrificed; keys are byte-identical, so the online gate is unchanged\",\n  \"transport\": \"three threads, in-process channels; no network latency in the dealer-free wall time\",\n  \"aes_backend\": \"{:?}\",\n  \"rows\": [\n{}\n  ]\n}}\n",
            g.backend(),
            rows.join(",\n")
        );
        std::fs::write(&p, body).expect("write json");
        println!("wrote {p}");
    }
}
