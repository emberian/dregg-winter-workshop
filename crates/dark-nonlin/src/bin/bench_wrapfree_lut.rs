//! Single-core compute per gate of the wrap-free table gate's arithmetic core (dealer key generation, then both
//! evaluators' `EvalFull` over 4,096 leaves and the rotated table dot product) against the 256-bucket quadratic
//! vector-payload spline gate the layer uses today (`VecSplineTable::quad256`, payload 3), at two gate counts.
//! The authentication the fused gate still needs (dealt and checked mask bits, point binding, MACs) is not timed;
//! its words are printed from `wrapfree_lut::CostModel`.
//! Usage: `bench_wrapfree_lut [--gates 4096,65536]`.

use dark_nonlin::aes_ggm::{AesGgm, VdpfKey, VdpfScratch};
use dark_nonlin::vec_spline3pc::{vspline_deal, vspline_eval_share, VecSplineScratch, VecSplineTable};
use dark_nonlin::wrapfree_lut::{deal, eval_share, lut_index, open, CostModel, MaskParts, WrapFreeTable, LUT_DOMAIN_BITS, LUT_ENTRIES};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let gl: Vec<usize> = args.iter().position(|a| a == "--gates").map(|i| args[i + 1].split(',').map(|s| s.parse().unwrap()).collect()).unwrap_or(vec![4096, 65536]);
    let g = AesGgm::new();
    let vals: Vec<i64> = (0..LUT_ENTRIES as i64).map(|i| (i % 1023) - 511).collect();
    let t = WrapFreeTable::from_values(&vals, 511);
    let quad = VecSplineTable::quad256(-8.0, 16.0, |x| x / (1.0 + (-x).exp()));
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for &n in &gl {
        // Fused gate core.
        let masks: Vec<MaskParts> = (0..n).map(|_| MaskParts::sample(&mut next)).collect();
        let gps: Vec<u64> = (0..n).map(|_| next() % (1 << 31)).collect();
        let t0 = Instant::now();
        let keys: Vec<(VdpfKey, VdpfKey)> = masks.iter().enumerate().map(|(i, m)| deal(&g, m, [(i % 251) as u8; 16], [(i % 241) as u8 ^ 0x5a; 16])).collect();
        let deal_ns = t0.elapsed().as_secs_f64() * 1e9 / n as f64;
        let (mut full, mut sc) = (Vec::new(), VdpfScratch::new());
        let t1 = Instant::now();
        let mut acc = 0u64;
        for i in 0..n {
            let g_hat = open(gps[i], &masks[i]).expect("retry has probability 2^-30");
            acc ^= eval_share(&g, &keys[i].0, g_hat, &t, &mut full, &mut sc);
            acc ^= eval_share(&g, &keys[i].1, g_hat, &t, &mut full, &mut sc);
            acc ^= lut_index(g_hat, masks[i].mid) as u64;
        }
        let eval_ns = t1.elapsed().as_secs_f64() * 1e9 / n as f64;
        black_box(acc);
        // Today's 256-bucket quadratic vector spline (payload 3).
        let t2 = Instant::now();
        let qkeys: Vec<_> = (0..n).map(|i| vspline_deal(&g, &quad, (next() as u32) & quad.ring_mask(), [(i % 251) as u8; 16], [(i % 241) as u8 ^ 0x5a; 16])).collect();
        let qdeal_ns = t2.elapsed().as_secs_f64() * 1e9 / n as f64;
        let mut qsc = VecSplineScratch::new();
        let t3 = Instant::now();
        let mut qacc = 0u64;
        for (i, (ka, kb)) in qkeys.iter().enumerate() {
            let hat = (gps[i] as u32) & quad.ring_mask();
            qacc ^= vspline_eval_share(&g, &quad, ka, hat, None, &mut qsc).0;
            qacc ^= vspline_eval_share(&g, &quad, kb, hat, None, &mut qsc).0;
        }
        let qeval_ns = t3.elapsed().as_secs_f64() * 1e9 / n as f64;
        black_box(qacc);
        let kb = VdpfKey::key_bytes(LUT_DOMAIN_BITS, 1);
        let qkb = VdpfKey::key_bytes(quad.k_bits, quad.payload_len());
        println!(
            "gates {n}: fused 4096x1 deal {deal_ns:.0} ns + 2 evals {eval_ns:.0} ns (key {kb} B) | quad256x3 deal {qdeal_ns:.0} ns + 2 evals {qeval_ns:.0} ns (key {qkb} B) | eval ratio {:.2}",
            eval_ns / qeval_ns
        );
        for (name, cm) in [
            ("bits 2+2 words, product 6", CostModel { words_per_dealt_bit: 2, words_per_bit_check: 2, words_per_product: 6 }),
            ("bits 2+4 words, product 8", CostModel { words_per_dealt_bit: 2, words_per_bit_check: 4, words_per_product: 8 }),
        ] {
            let (off, on) = cm.per_gate(kb);
            println!("  cost model ({name}): offline {off} words = {} B, online {on} words = {} B per gate", 8 * off, 8 * on);
        }
    }
}
