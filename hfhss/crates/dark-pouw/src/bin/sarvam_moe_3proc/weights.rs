//! Public weights of one MoE layer as integers at `2^FW`, from the stock FP8 checkpoint or synthetic.
//!
//! Sarvam-30B ships `F8_E4M3` expert weights with one `F32` scale per tensor (modelopt, per-tensor). An `e4m3` code is
//! exactly an integer multiple of `2^-9` (`fp8_int`), so the dequantized weight is `fp8_int * s / 2^9`. Every weight is
//! folded with its tensor's scale and rounded once to `2^FW`: `W' = round(fp8_int s 2^(FW - 9))`. Since a tensor has
//! one scale, `W'` is a function of the byte code alone: [`QMat`] keeps the codes and one 256-entry table per tensor
//! (a quarter of the memory of `i32` weights, the same integers). The router (`F32`, bf16-exact values) and the
//! selection bias are rounded to `2^FW` and `2^FS`. The cleartext reference ([`super::reference`]) uses the same
//! integers, so its only difference from the custodians is the gates' approximations.

use super::moe::{FS, FW};
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use std::path::Path;

/// Dimensions of one MoE layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MoeShape {
    pub d: usize,
    pub f: usize,
    pub e: usize,
    pub k: usize,
    /// shared expert intermediate size (`0`: no shared expert)
    pub fs: usize,
}

impl MoeShape {
    pub fn sarvam30b() -> Self {
        Self { d: 4096, f: 1024, e: 128, k: 6, fs: 1024 }
    }
    pub fn args(&self) -> String {
        format!("{},{},{},{},{}", self.d, self.f, self.e, self.k, self.fs)
    }
    pub fn parse(s: &str) -> Result<Self, String> {
        let v: Vec<usize> = s.split(',').map(|x| x.parse::<usize>().map_err(|e| format!("shape {s}: {e}"))).collect::<Result<_, _>>()?;
        if v.len() != 5 {
            return Err(format!("shape {s}: want d,f,e,k,fs"));
        }
        let sh = Self { d: v[0], f: v[1], e: v[2], k: v[3], fs: v[4] };
        if sh.k == 0 || sh.k > sh.e || sh.d == 0 || sh.f == 0 {
            return Err(format!("shape {s}: need 1 <= k <= e and d, f >= 1"));
        }
        // the i128 GEMM accumulators hold 2^35 terms
        if sh.d.max(sh.f).max(sh.fs) * sh.e.max(1) >= 1 << 35 {
            return Err(format!("shape {s}: a GEMM row would exceed the 2^35-term accumulator"));
        }
        Ok(sh)
    }
}

/// `rows x cols` public integers, one byte code each, decoded by the table of the code's block of `block` rows.
pub struct QMat {
    pub rows: usize,
    pub cols: usize,
    pub block: usize,
    pub codes: Vec<u8>,
    pub luts: Vec<[i32; 256]>,
}

impl QMat {
    /// Row `r`'s codes and table.
    #[inline]
    pub fn row(&self, r: usize) -> (&[u8], &[i32; 256]) {
        (&self.codes[r * self.cols..(r + 1) * self.cols], &self.luts[r / self.block])
    }
    #[inline]
    pub fn get(&self, r: usize, c: usize) -> i32 {
        self.luts[r / self.block][self.codes[r * self.cols + c] as usize]
    }
    /// Rows `lo..hi` decoded (`(hi - lo) x cols`).
    pub fn decode_rows(&self, lo: usize, hi: usize) -> Vec<i32> {
        (lo..hi).flat_map(|r| {
            let (c, l) = self.row(r);
            c.iter().map(move |&b| l[b as usize])
        })
        .collect()
    }
}

/// One layer's public weights. `gate_up`: `e 2f x d` rows (expert `x`'s `f` gate rows then its `f` up rows,
/// `block = f`); `down`: `e d x f` rows (expert `x`'s `W_down` at rows `x d..(x + 1) d`, `block = d`).
pub struct MoeWeights {
    pub sh: MoeShape,
    pub gate_up: QMat,
    pub down: QMat,
    pub router: Vec<i32>,
    pub bias: Vec<i64>,
    pub sh_gate_up: QMat,
    pub sh_down: QMat,
    /// `routed_scaling_factor` as `num / 16`
    pub scale16: i64,
}

/// `e4m3fn` code -> exact integer at `2^9` (`None` for NaN).
pub fn fp8_e4m3_int(b: u8) -> Option<i32> {
    let s = if b & 0x80 != 0 { -1 } else { 1 };
    let e = ((b >> 3) & 0xF) as i32;
    let m = (b & 7) as i32;
    if e == 15 && m == 7 {
        return None;
    }
    Some(s * if e == 0 { m } else { (8 + m) << (e - 1) })
}

/// The table of one tensor with scale `scale`: `round(fp8_int(code) scale 2^(FW - 9))` (NaN codes map to 0 and are
/// refused when the codes are read).
pub fn fold_lut(scale: f64) -> [i32; 256] {
    let f = scale * 2f64.powi(FW as i32 - 9);
    let mut l = [0i32; 256];
    for (b, v) in l.iter_mut().enumerate() {
        if let Some(q) = fp8_e4m3_int(b as u8) {
            let r = (q as f64 * f).round();
            assert!(r.abs() < (1u64 << 30) as f64, "weight {} does not fit the integer layout", q as f64 * f);
            *v = r as i32;
        }
    }
    l
}

fn fold(v: f64) -> i32 {
    let r = (v * (1u64 << FW) as f64).round();
    assert!(r.abs() < (1u64 << 30) as f64, "weight {v} does not fit the integer layout");
    r as i32
}

/// Every finite `e4m3` code, sorted by value (synthetic weights).
fn e4m3_sorted() -> Vec<(f64, u8)> {
    let mut v: Vec<(f64, u8)> = (0..=255u8).filter_map(|b| fp8_e4m3_int(b).map(|q| (q as f64 / 512.0, b))).collect();
    v.sort_by(|a, b| a.0.total_cmp(&b.0));
    v
}

fn nearest_code(tab: &[(f64, u8)], x: f64) -> u8 {
    let i = tab.partition_point(|p| p.0 < x);
    let cand = [i.saturating_sub(1), i.min(tab.len() - 1)];
    let j = cand.into_iter().min_by(|&a, &b| (tab[a].0 - x).abs().total_cmp(&(tab[b].0 - x).abs())).unwrap();
    tab[j].1
}

impl MoeWeights {
    /// Deterministic synthetic weights of the given shape with Sarvam-like magnitudes (tests): Gaussian weights
    /// rounded to the nearest `e4m3` code at a per-tensor scale.
    pub fn synthetic(sh: MoeShape, seed: u64) -> Self {
        let mut st = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut uni = move || {
            st ^= st << 13;
            st ^= st >> 7;
            st ^= st << 17;
            ((st >> 11) as f64 + 0.5) / (1u64 << 53) as f64
        };
        let mut gauss = move || (-2.0 * uni().ln()).sqrt() * (2.0 * std::f64::consts::PI * uni()).cos();
        let tab = e4m3_sorted();
        // a tensor of `rows x cols` with standard deviation `sd`, scaled so that 4 sd is the largest code (448)
        let mut tensor = |rows: usize, cols: usize, sd: f64, codes: &mut Vec<u8>, luts: &mut Vec<[i32; 256]>| {
            let scale = 4.0 * sd / 448.0;
            for _ in 0..rows * cols {
                codes.push(nearest_code(&tab, gauss() * sd / scale));
            }
            luts.push(fold_lut(scale));
        };
        let (d, f, e) = (sh.d, sh.f, sh.e);
        let sd_d = 1.0 / (d as f64).sqrt();
        let mut gate_up = QMat { rows: e * 2 * f, cols: d, block: f, codes: Vec::new(), luts: Vec::new() };
        let mut down = QMat { rows: e * d, cols: f, block: d, codes: Vec::new(), luts: Vec::new() };
        for _ in 0..e {
            tensor(f, d, 1.5 * sd_d, &mut gate_up.codes, &mut gate_up.luts);
            tensor(f, d, 1.5 * sd_d, &mut gate_up.codes, &mut gate_up.luts);
            tensor(d, f, 1.5 / (f as f64).sqrt(), &mut down.codes, &mut down.luts);
        }
        let mut sh_gate_up = QMat { rows: 2 * sh.fs, cols: d, block: sh.fs.max(1), codes: Vec::new(), luts: Vec::new() };
        let mut sh_down = QMat { rows: d, cols: sh.fs, block: d, codes: Vec::new(), luts: Vec::new() };
        if sh.fs > 0 {
            tensor(sh.fs, d, 1.5 * sd_d, &mut sh_gate_up.codes, &mut sh_gate_up.luts);
            tensor(sh.fs, d, 1.5 * sd_d, &mut sh_gate_up.codes, &mut sh_gate_up.luts);
            tensor(d, sh.fs, 1.5 / (sh.fs as f64).sqrt(), &mut sh_down.codes, &mut sh_down.luts);
        }
        let router = (0..e * d).map(|_| fold(gauss() * 1.5 * sd_d)).collect();
        let bias = (0..e).map(|_| ((uni() * 0.04 - 0.03) * (1u64 << FS) as f64).round() as i64).collect();
        Self { sh, gate_up, down, router, bias, sh_gate_up, sh_down, scale16: 40 }
    }

    /// Layer `layer` of the Sarvam-30B FP8 checkpoint in `dir` (all `*.safetensors` files there are searched).
    pub fn load_sarvam(dir: &Path, layer: usize) -> Result<Self, String> {
        let sh = MoeShape::sarvam30b();
        let mut shards = Vec::new();
        for ent in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let p = ent.map_err(|e| e.to_string())?.path();
            if p.extension().and_then(|x| x.to_str()) == Some("safetensors") {
                shards.push(SafetensorsShard::open(&p)?);
            }
        }
        if shards.is_empty() {
            return Err(format!("no safetensors shards in {}", dir.display()));
        }
        let find = |name: &str| -> Result<&SafetensorsShard, String> { shards.iter().find(|s| s.meta(name).is_ok()).ok_or_else(|| format!("tensor {name} not in checkpoint")) };
        let scalar = |name: &str| -> Result<f64, String> {
            let (_, v) = find(name)?.read_f32(name)?;
            if v.len() != 1 {
                return Err(format!("{name}: expected a per-tensor scale, got {} values", v.len()));
            }
            Ok(v[0] as f64)
        };
        // an `F8_E4M3` tensor `rows x cols` appended to `m` with its table
        let fp8 = |name: &str, rows: usize, cols: usize, m: &mut QMat| -> Result<(), String> {
            let wn = format!("{name}.weight");
            let s = find(&wn)?;
            let meta = s.meta(&wn)?;
            if meta.shape != vec![rows, cols] {
                return Err(format!("{wn}: shape {:?}, expected [{rows}, {cols}]", meta.shape));
            }
            let raw = s.read_raw(&wn)?;
            if raw.iter().any(|&b| fp8_e4m3_int(b).is_none()) {
                return Err(format!("{wn}: NaN code"));
            }
            m.codes.extend_from_slice(&raw);
            m.luts.push(fold_lut(scalar(&format!("{name}.weight_scale"))?));
            Ok(())
        };
        let pre = format!("model.layers.{layer}.mlp");
        let (d, f, e) = (sh.d, sh.f, sh.e);
        let mut gate_up = QMat { rows: e * 2 * f, cols: d, block: f, codes: Vec::with_capacity(e * 2 * f * d), luts: Vec::new() };
        let mut down = QMat { rows: e * d, cols: f, block: d, codes: Vec::with_capacity(e * d * f), luts: Vec::new() };
        for x in 0..e {
            fp8(&format!("{pre}.experts.{x}.gate_proj"), f, d, &mut gate_up)?;
            fp8(&format!("{pre}.experts.{x}.up_proj"), f, d, &mut gate_up)?;
            fp8(&format!("{pre}.experts.{x}.down_proj"), d, f, &mut down)?;
        }
        let rname = format!("{pre}.gate.weight");
        let (rs, rv) = find(&rname)?.read_f32(&rname)?;
        if rs != vec![e, d] {
            return Err(format!("{rname}: shape {rs:?}"));
        }
        let router = rv.iter().map(|&v| fold(v as f64)).collect();
        let bname = format!("{pre}.gate.expert_bias");
        let (_, bv) = find(&bname)?.read_f32(&bname)?;
        let bias = bv.iter().map(|&v| (v as f64 * (1u64 << FS) as f64).round() as i64).collect();
        let mut sh_gate_up = QMat { rows: 2 * sh.fs, cols: d, block: sh.fs, codes: Vec::new(), luts: Vec::new() };
        fp8(&format!("{pre}.shared_experts.gate_proj"), sh.fs, d, &mut sh_gate_up)?;
        fp8(&format!("{pre}.shared_experts.up_proj"), sh.fs, d, &mut sh_gate_up)?;
        let mut sh_down = QMat { rows: d, cols: sh.fs, block: d, codes: Vec::new(), luts: Vec::new() };
        fp8(&format!("{pre}.shared_experts.down_proj"), d, sh.fs, &mut sh_down)?;
        // the routing hyperparameters this layer is built for, read from the checkpoint's config (no default)
        let cfg = std::fs::read_to_string(dir.join("config.json")).map_err(|e| format!("{}: {e} (copy the checkpoint's config.json next to the shards)", dir.join("config.json").display()))?;
        let num = |key: &str| -> Result<f64, String> {
            let pat = format!("\"{key}\":");
            let i = cfg.find(&pat).ok_or_else(|| format!("config.json: no {key}"))? + pat.len();
            cfg[i..].trim_start().chars().take_while(|c| c.is_ascii_digit() || *c == '.' || *c == '-' || *c == 'e').collect::<String>().parse::<f64>().map_err(|e| format!("config.json {key}: {e}"))
        };
        let scale = num("routed_scaling_factor")?;
        let scale16 = (scale * 16.0).round() as i64;
        if (scale16 as f64 - scale * 16.0).abs() > 1e-9 {
            return Err(format!("routed_scaling_factor {scale} is not a multiple of 1/16"));
        }
        for (key, want) in [("num_experts", e as f64), ("num_experts_per_tok", sh.k as f64), ("hidden_size", d as f64), ("moe_intermediate_size", f as f64), ("n_group", 1.0)] {
            if num(key)? != want {
                return Err(format!("config.json {key} = {}, this layer expects {want}", num(key)?));
            }
        }
        if !cfg.contains("\"score_function\": \"sigmoid\"") && !cfg.contains("\"score_function\":\"sigmoid\"") {
            return Err("config.json: score_function is not sigmoid".into());
        }
        Ok(Self { sh, gate_up, down, router, bias, sh_gate_up, sh_down, scale16 })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn e4m3_codes_decode_to_the_ocp_values_times_512() {
        // 0x38 = 1.0, 0x7E = 448 (largest), 0x01 = 2^-9 (smallest subnormal), 0xC0 = -2.0, 0x7F = NaN
        assert_eq!(fp8_e4m3_int(0x38), Some(512));
        assert_eq!(fp8_e4m3_int(0x7E), Some(448 * 512));
        assert_eq!(fp8_e4m3_int(0x01), Some(1));
        assert_eq!(fp8_e4m3_int(0xC0), Some(-1024));
        assert_eq!(fp8_e4m3_int(0x7F), None);
        assert_eq!(fp8_e4m3_int(0x08), Some(8)); // smallest normal 2^-6 = 8 / 512
    }

    #[test]
    fn the_code_table_equals_folding_each_dequantized_weight() {
        let s = 0.000_837_053_64;
        let l = fold_lut(s);
        for b in 0..=255u8 {
            if let Some(q) = fp8_e4m3_int(b) {
                let deq = q as f64 / 512.0 * s;
                assert_eq!(l[b as usize], fold(deq), "code {b:#04x}");
            }
        }
    }
}
