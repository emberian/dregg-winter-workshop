//! Public weights of one MoE layer as integers at `2^FW`, from the stock FP8 checkpoint or synthetic.
//!
//! Sarvam-30B ships `F8_E4M3` expert weights with one `F32` scale per tensor (modelopt, per-tensor). An `e4m3` code is
//! exactly an integer multiple of `2^-9` (`fp8_int`), so the dequantized weight is `fp8_int * s / 2^9`. Every weight is
//! folded with its tensor's scale and rounded once to `2^FW` (`W' = round(fp8_int s 2^(FW - 9))`); the router (`F32`,
//! bf16-exact values) and the selection bias are rounded to `2^FW` and `2^FS`. The cleartext reference
//! ([`super::reference`]) uses the same integers, so its only difference from the custodians is the gates'
//! approximations.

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
        Ok(sh)
    }
}

/// One layer's public integer weights. Row-major; `gate_up` is `e x 2f x d` (each expert's `f` gate rows, then its `f`
/// up rows), `down` is `d x (e f)` (row `j` holds `W_down_e[j, :]` for every expert `e` in turn), so the all-expert
/// products are single GEMMs.
pub struct MoeWeights {
    pub sh: MoeShape,
    pub gate_up: Vec<i32>,
    pub down: Vec<i32>,
    pub router: Vec<i32>,
    pub bias: Vec<i64>,
    pub sh_gate_up: Vec<i32>,
    pub sh_down: Vec<i32>,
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

fn fold(v: f64) -> i32 {
    let r = (v * (1u64 << FW) as f64).round();
    assert!(r.abs() < (1u64 << 30) as f64, "weight {v} does not fit the integer layout");
    r as i32
}

impl MoeWeights {
    /// Deterministic synthetic weights of the given shape with Sarvam-like magnitudes (tests).
    pub fn synthetic(sh: MoeShape, seed: u64) -> Self {
        let mut st = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut nxt = move || {
            st ^= st << 13;
            st ^= st >> 7;
            st ^= st << 17;
            (st >> 11) as f64 / (1u64 << 53) as f64 * 2.0 - 1.0
        };
        let sd = 1.0 / (sh.d as f64).sqrt();
        let sf = 1.0 / (sh.f.max(1) as f64).sqrt();
        let gate_up = (0..sh.e * 2 * sh.f * sh.d).map(|_| fold(nxt() * 2.0 * sd)).collect();
        let down = (0..sh.d * sh.e * sh.f).map(|_| fold(nxt() * 2.0 * sf)).collect();
        let router = (0..sh.e * sh.d).map(|_| fold(nxt() * 3.0 * sd)).collect();
        let bias = (0..sh.e).map(|_| ((nxt() * 0.04 - 0.01) * (1u64 << FS) as f64).round() as i64).collect();
        let sh_gate_up = (0..2 * sh.fs * sh.d).map(|_| fold(nxt() * 2.0 * sd)).collect();
        let sh_down = (0..sh.d * sh.fs).map(|_| fold(nxt() * 2.0 / (sh.fs.max(1) as f64).sqrt())).collect();
        Self { sh, gate_up, down, router, bias, sh_gate_up, sh_down, scale16: 40 }
    }

    /// Layer `layer` of the Sarvam-30B FP8 checkpoint in `dir` (all `*.safetensors` shards are searched).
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
        // An `F8_E4M3` matrix `rows x cols`, folded with its scale.
        let fp8 = |name: &str, rows: usize, cols: usize| -> Result<Vec<i32>, String> {
            let s = find(&format!("{name}.weight"))?;
            let m = s.meta(&format!("{name}.weight"))?;
            if m.shape != vec![rows, cols] {
                return Err(format!("{name}.weight: shape {:?}, expected [{rows}, {cols}]", m.shape));
            }
            let raw = s.read_raw(&format!("{name}.weight"))?;
            let sc = scalar(&format!("{name}.weight_scale"))?;
            let f = sc * 2f64.powi(FW as i32 - 9);
            raw.iter()
                .map(|&b| {
                    let q = fp8_e4m3_int(b).ok_or_else(|| format!("{name}: NaN code"))?;
                    let r = (q as f64 * f).round();
                    Ok(r as i32)
                })
                .collect()
        };
        let pre = format!("model.layers.{layer}.mlp");
        let (d, f, e) = (sh.d, sh.f, sh.e);
        let mut gate_up = Vec::with_capacity(e * 2 * f * d);
        let mut down = vec![0i32; d * e * f];
        for x in 0..e {
            gate_up.extend(fp8(&format!("{pre}.experts.{x}.gate_proj"), f, d)?);
            gate_up.extend(fp8(&format!("{pre}.experts.{x}.up_proj"), f, d)?);
            let dn = fp8(&format!("{pre}.experts.{x}.down_proj"), d, f)?;
            for j in 0..d {
                down[j * e * f + x * f..j * e * f + (x + 1) * f].copy_from_slice(&dn[j * f..(j + 1) * f]);
            }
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
        let mut sh_gate_up = fp8(&format!("{pre}.shared_experts.gate_proj"), sh.fs, d)?;
        sh_gate_up.extend(fp8(&format!("{pre}.shared_experts.up_proj"), sh.fs, d)?);
        let sh_down = fp8(&format!("{pre}.shared_experts.down_proj"), d, sh.fs)?;
        Ok(Self { sh, gate_up, down, router, bias, sh_gate_up, sh_down, scale16: 40 })
    }

    /// `(row, col)` of expert `x`'s gate (`up = false`) or up row `j`.
    pub fn gu_row(&self, x: usize, up: bool, j: usize) -> &[i32] {
        let (d, f) = (self.sh.d, self.sh.f);
        let r = x * 2 * f + (up as usize) * f + j;
        &self.gate_up[r * d..(r + 1) * d]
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
}
