// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-token cost of the dark matmuls with PoUW, two ways, on the real layer-0 projections of Ternary Bonsai 27B
//! (`gate|up` stacked, `K 5120 x N 34816`, and `down`, `K 17408 x N 5120`, `lq = 12`). The token's layers are stood in
//! for by repeating those two projections; two sweep points, 1 and 8 layers (2 and 16 products).
//!
//! * `today`: per product, `Mlwe5` encryption, `mine_and_settle5_on` (header noise, mining to a winning tile, tile
//!   proof and block verification, denoise, CRT, lift, public settlement) and the distributed decryption. The
//!   randomized-weight setup that function times per call (`randomize_ms`, one-time per registered weight in a
//!   deployment) is subtracted.
//! * `epoch`: per product, the custodians' offline `lpn_mask` material (reported separately), masking, the miner's
//!   GEMM, probe partials and `Epoch::record`; per token, one `Epoch::finish` (folded check and ticket).
//!
//! Both outputs are checked exact against an independent `i64` product. The protocol ideal printed per product is the
//! plain integer product (`T K N` MACs).
//! Usage: `epoch_pouw_bench [--t 1,4] [--layers 1,8] [--threads N] [--json PATH]` (`BONSAI27B_DIR`).

use dark_pouw::bonsai_ternary_pouw::{distributed_decrypt5, mine_and_settle5_on, primes5, BonsaiPacked, Dec5Plan, Hint5, IntWeight, Mlwe5Key};
use dark_pouw::epoch_pouw::Epoch;
use dark_pouw::lpn_mask::{miner_product, share_input, LpnCorrection, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint, MaskedMsg, ProbePartial};
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::xof::SeedSource;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use hfhss_benches::P61;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

const D: usize = 5120;
const I: usize = 17408;
const LAYER: &str = "language_model.model.layers.0.";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn load(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<IntWeight, String> {
    let rd = |s: &str| sh.read_raw(&format!("{LAYER}{name}.{s}"));
    let u32s = |b: Vec<u8>| b.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect::<Vec<_>>();
    let u16s = |b: Vec<u8>| b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>();
    let (words, scales, biases) = (u32s(rd("weight")?), u16s(rd("scales")?), u16s(rd("biases")?));
    let (codes, sc) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
    Ok(IntWeight::from_ternary(name, &codes, &sc, rows, cols, LQ))
}

const LQ: u32 = 12;

fn exact(x: &[i8], t: usize, w: &IntWeight) -> Vec<i64> {
    let (k, n) = (w.k, w.n);
    par_map(t, |i| {
        let mut row = vec![0i64; n];
        for kk in 0..k {
            let xv = x[i * k + kk] as i64;
            for (o, &wv) in row.iter_mut().zip(&w.w[kk * n..(kk + 1) * n]) {
                *o += xv * wv as i64;
            }
        }
        row
    })
    .concat()
}

fn input(t: usize, k: usize, sigma: f64, seed: u64) -> Vec<i8> {
    let mut s = seed | 1;
    let mut u = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        ((s >> 11) as f64 + 0.5) / (1u64 << 53) as f64
    };
    (0..t * k).map(|_| ((-2.0 * u().ln()).sqrt() * (2.0 * std::f64::consts::PI * u()).cos() * sigma).round().clamp(-127.0, 127.0) as i8).collect()
}

struct Today {
    w: IntWeight,
    planes: Vec<Vec<u8>>,
    key: Mlwe5Key,
    hints: [Hint5; 3],
}

/// Today's path for one product; returns (online ms excluding the one-time randomizer, mining ms).
fn today_product(s: &Today, x: &[i8], t: usize) -> Result<(f64, f64), String> {
    let plan = Dec5Plan::for_weight(&s.w, t * s.w.n);
    let shares: Vec<[i128; 3]> = x.iter().map(|&v| [v as i128, 0, 0]).collect();
    let t0 = Instant::now();
    let (ct, _) = s.key.encrypt_3custodian_shares(&shares, t, &plan.jr, &SeedSource::OsEntropy).map_err(|e| format!("{e:?}"))?;
    let out = mine_and_settle5_on(&ct, &s.w, &s.planes, None, [5u8; 32]);
    let (dec, _, _) = distributed_decrypt5(&ct, &s.hints, &out.settled, &s.w, &plan, &SeedSource::OsEntropy).map_err(|e| format!("{e:?}"))?;
    let total = ms(t0) - out.stats.randomize_ms;
    let got: Vec<i64> = dec.iter().map(|v| {
        let s = ((v[0] as u128 + v[1] as u128 + v[2] as u128) % P61 as u128) as u64;
        if s > P61 / 2 { s as i64 - P61 as i64 } else { s as i64 }
    }).collect();
    if got != exact(x, t, &s.w) {
        return Err("today's path output differs from X W".into());
    }
    Ok((total, out.stats.solve_wall_ms + out.stats.denoise_ms))
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let ts: Vec<usize> = arg("--t").unwrap_or_else(|| "1,4".into()).split(',').map(|s| s.parse().unwrap()).collect();
    let layer_pts: Vec<usize> = arg("--layers").unwrap_or_else(|| "1,8".into()).split(',').map(|s| s.parse().unwrap()).collect();
    if let Some(n) = arg("--threads") {
        set_num_threads(n.parse().unwrap());
    }
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).map_err(|_| "set BONSAI27B_DIR".to_string())?;
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let gate = load(&sh, "mlp.gate_proj", I, D)?;
    let up = load(&sh, "mlp.up_proj", I, D)?;
    let ws = [IntWeight::hstack("gate|up", &[&gate, &up]), load(&sh, "mlp.down_proj", D, I)?];
    println!("epoch_pouw_bench: threads {}", num_threads());
    // One-time setup per weight, both paths (not in the per-token numbers).
    let ts0 = Instant::now();
    let today: Vec<Today> = ws.iter().map(|w| {
        let key = Mlwe5Key::keygen_3custodian(w.k, &SeedSource::OsEntropy);
        let hints = std::array::from_fn(|p| Hint5::precompute(&key, p, w));
        Today { w: w.clone(), planes: w.residue_planes(&primes5()), key, hints }
    }).collect();
    let today_setup = ms(ts0);
    let te0 = Instant::now();
    let pubs: Vec<LpnPublic> = ws.iter().map(|w| LpnPublic::generate(LpnParams::deployed(w.k), &SeedSource::OsEntropy.draw(b"epoch-bench/L"))).collect();
    let hints: Vec<LpnWeightHint> = ws.iter().zip(&pubs).map(|(w, p)| LpnWeightHint::precompute(p, Arc::new(w.clone())).map_err(|e| format!("{e:?}"))).collect::<Result<_, _>>()?;
    let keys: Vec<LpnSettleKey> = hints.iter().map(|h| LpnSettleKey::generate(h, &SeedSource::OsEntropy)).collect();
    let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &SeedSource::OsEntropy)).collect();
    let epoch_setup = ms(te0);
    println!("one-time setup: today {today_setup:.0} ms, epoch {epoch_setup:.0} ms");
    let mut rows = Vec::new();
    for &t in &ts {
        for &layers in &layer_pts {
            let products = 2 * layers;
            let (mut today_ms, mut mine_ms) = (0f64, 0f64);
            let (mut ep_online, mut ep_offline, mut ep_finish) = (0f64, 0f64, 0f64);
            let mut ideal_macs = 0u64;
            let mut ep = Epoch::new(layers as u64, &[0u8; 32]);
            let mut sealed_checks = Vec::with_capacity(products);
            for p in 0..products {
                let wi = p % 2;
                let w = &ws[wi];
                let sigma = (0.8 * Dec5Plan::for_weight(w, t * w.n).x_l2_max / (w.k as f64).sqrt()).min(32.0);
                let x = input(t, w.k, sigma, 0x51 + p as u64);
                ideal_macs += (t * w.k * w.n) as u64;
                let (tm, mm) = today_product(&today[wi], &x, t)?;
                today_ms += tm;
                mine_ms += mm;
                let to = Instant::now();
                let off: Vec<_> = cust.iter().map(|c| c.offline(&pubs[wi], &hints[wi], t)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
                ep_offline += ms(to);
                let tn = Instant::now();
                let si = share_input(&x, &SeedSource::OsEntropy);
                let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) = off.into_iter().zip(&si.shares).map(|(o, xc)| o.mask(&si.call, xc)).unzip();
                let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t, w);
                let parts: Vec<ProbePartial> = msgs.iter().map(|m| keys[wi].partial(m)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
                let corr: [LpnCorrection; 3] = corr.try_into().ok().unwrap();
                let sealed = ep.record_sealed(p as u32, &keys[wi], [&msgs[0], &msgs[1], &msgs[2]], [&parts[0], &parts[1], &parts[2]], corr, y, t).map_err(|e| format!("{e:?}"))?;
                ep_online += ms(tn);
                sealed_checks.push((sealed, exact(&x, t, w)));
            }
            let tf = Instant::now();
            let rc = ep.finish(&SeedSource::OsEntropy.draw(b"epoch-bench/fold")).map_err(|e| format!("{e:?}"))?;
            ep_finish = ep_finish.max(ms(tf));
            for (sealed, want) in sealed_checks {
                if rc.release(&sealed).map_err(|e| format!("{e:?}"))? != want {
                    return Err("epoch path output differs from X W".into());
                }
            }
            let gmacs_today = ideal_macs as f64 / (today_ms * 1e6);
            let gmacs_epoch = ideal_macs as f64 / ((ep_online + ep_finish) * 1e6);
            println!(
                "T {t} layers {layers} ({products} products, ideal {:.2} GMAC): today {today_ms:.1} ms (mining+denoise {mine_ms:.1}) = {gmacs_today:.2} GMAC/s | epoch online {ep_online:.1} ms + finish {ep_finish:.2} ms = {gmacs_epoch:.2} GMAC/s, offline {ep_offline:.1} ms | ticket {:016x} | online ratio {:.1}x",
                ideal_macs as f64 / 1e9, rc.ticket, today_ms / (ep_online + ep_finish)
            );
            rows.push(format!(
                "{{\"t\": {t}, \"layers\": {layers}, \"products\": {products}, \"ideal_macs\": {ideal_macs}, \"today_ms\": {today_ms:.2}, \"today_mining_denoise_ms\": {mine_ms:.2}, \"epoch_online_ms\": {ep_online:.2}, \"epoch_finish_ms\": {ep_finish:.3}, \"epoch_offline_ms\": {ep_offline:.2}, \"products_settled\": {}}}",
                rc.products
            ));
        }
    }
    if let Some(path) = arg("--json") {
        std::fs::write(&path, format!("{{\n  \"benchmark\": \"epoch_pouw_bench\",\n  \"threads\": {},\n  \"one_time_setup_ms\": {{\"today\": {today_setup:.1}, \"epoch\": {epoch_setup:.1}}},\n  \"rows\": [\n    {}\n  ]\n}}\n", num_threads(), rows.join(",\n    ")))
            .map_err(|e| format!("write {path}: {e}"))?;
        println!("wrote {path}");
    }
    Ok(())
}
