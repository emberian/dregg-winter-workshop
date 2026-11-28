use dark_nonlin::aes_ggm::*;
use dark_nonlin::vec_spline3pc::*;
use std::time::Instant;
fn silu(x: f64) -> f64 { x / (1.0 + (-x).exp()) }
fn main() {
    let g = AesGgm::new();
    let tab = VecSplineTable::quad256(-8.0, 16.0, silu);
    let n = 4000;
    let t = Instant::now();
    let mut keys = Vec::new();
    for i in 0..n { keys.push(vspline_deal(&g, &tab, (i * 2654435761usize) as u32, [i as u8; 16], [3; 16])); }
    println!("deal {:.3} us", t.elapsed().as_secs_f64() * 1e6 / n as f64);
    let t = Instant::now();
    let bt = OneHotBatch::derive(&[9; 16], 0, &cw_digest([&b"x"[..]]), 256); let mut chs = Vec::new();
    for (i, (ka, _)) in keys.iter().enumerate() { { let _ = ka; chs.push(bt.gate(i as u64, 3)); } }
    println!("challenge {:.3} us", t.elapsed().as_secs_f64() * 1e6 / n as f64);
    let mut sc = VecSplineScratch::new();
    let mut out = vec![0u64; 768];
    let mut vs = VdpfScratch::new();
    let t = Instant::now();
    for (ka, _) in &keys { vdpf_eval_full_into(&g, ka, &mut out, &mut vs); }
    println!("evalfull L3 {:.3} us", t.elapsed().as_secs_f64() * 1e6 / n as f64);
    let t = Instant::now();
    let mut acc = 0;
    for (i, (ka, _)) in keys.iter().enumerate() { acc ^= vspline_eval_share(&g, &tab, ka, i as u32, None, &mut sc).0; }
    println!("eval_share no check {:.3} us", t.elapsed().as_secs_f64() * 1e6 / n as f64);
    let t = Instant::now();
    for (i, (ka, _)) in keys.iter().enumerate() { acc ^= vspline_eval_share(&g, &tab, ka, i as u32, Some((&bt, &chs[i])), &mut sc).0; }
    println!("eval_share with check {:.3} us {acc}", t.elapsed().as_secs_f64() * 1e6 / n as f64);
}
