//! Cleartext full-model reference and calibration statistics for Ternary Bonsai 2.5 (`2B` & `27B`),
//! backed directly by the canonical [`crate::trunk::BonsaiTrunk`] forward pass.
#![allow(dead_code)]

use crate::model::*;
pub use crate::trunk::{
    argmax_margin, forward_chunk, full_forward, greedy, greedy_with, Block, BonsaiTrunk, ChunkOut,
    FullRef, Greedy, LayerState, Range, Recorder, Sites, TrunkCache,
};
use hfhss_benches::qwen35_bridge::Json;

pub const N_LAYERS: usize = 64;
pub const VOCAB: usize = 248_320;
/// Rotated dimensions per attention head: `partial_rotary_factor 0.25` of 256.
pub const ROT_DIM: usize = 64;
pub const ROPE_THETA: f64 = 10_000_000.0;

/// Canonical full-model cleartext trunk (type alias for [`crate::trunk::BonsaiTrunk`]).
pub type FullModel<P = PackedTernary> = BonsaiTrunk<P>;
/// Stateful chunk cache (type alias for [`crate::trunk::TrunkCache`]).
pub type Cache = TrunkCache;

// ------------------------------------------------------------------------------------------------------
// Calibration
// ------------------------------------------------------------------------------------------------------

/// Public calibration texts besides `CALIB` (each chat-templated as a user turn): the custodians' tables are public
/// parameters, so they are sized on public text only, never on a client's prompt.
pub const PUBLIC_CALIB_TEXTS: &[(&str, &str)] = &[
    (
        "code",
        "Review this function and say whether it is correct:\n\nfn merge_sorted(a: &[i64], b: &[i64]) -> Vec<i64> {\n    let (mut i, mut j) = (0, 0);\n    let mut out = Vec::with_capacity(a.len() + b.len());\n    while i < a.len() && j < b.len() {\n        if a[i] <= b[j] { out.push(a[i]); i += 1; } else { out.push(b[j]); j += 1; }\n    }\n    out.extend_from_slice(&a[i..]);\n    out.extend_from_slice(&b[j..]);\n    out\n}\n\nThen write a test that merges [1, 4, 9] with [2, 3, 10, 11] and checks the result.",
    ),
    (
        "numbers",
        "Here are the monthly rainfall totals in millimetres for one station over two years: 78.2, 64.9, 55.1, 41.7, 30.3, 12.8, 4.1, 6.6, 19.4, 47.0, 69.5, 88.3, 81.0, 59.2, 61.4, 38.8, 27.5, 15.1, 2.9, 8.0, 22.7, 51.3, 73.6, 92.4. Compute the yearly totals, the wettest and driest month of each year, and the mean of the 24 values, and list the months above 60 mm.",
    ),
    (
        "dialogue",
        "Continue this conversation between a librarian and a visitor.\nVisitor: Hi, I am looking for a book about the history of bridges, ideally with lots of drawings.\nLibrarian: We have a few. Are you interested in a particular period, like Roman aqueducts or modern suspension bridges?\nVisitor: Mostly the nineteenth century, iron and early steel. My grandfather worked on a railway viaduct.\nLibrarian: Then you might like the engineering shelf on the second floor. Do you know which viaduct it was?\nVisitor:",
    ),
];

#[derive(Clone, Debug, PartialEq)]
pub struct LayerCalib {
    pub layer: usize,
    /// `"gdn"` or `"attn"`.
    pub kind: String,
    pub sites: Sites,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Calib {
    pub commit: String,
    /// `(name, tokens)` of every calibration text.
    pub texts: Vec<(String, usize)>,
    pub layers: Vec<LayerCalib>,
    /// `final_ss` (rows entering the final norm), `final_normed`, `logits_last` (each text's last position).
    pub fin: Sites,
}

/// What a recorded site must stay within for the layer-0 block's tables and truncations (`layer.rs`, `Plan::new` and
/// `run_block_tree`), in real units.
#[derive(Clone, Copy, Debug)]
pub enum Bound {
    /// `max |x| < lim`.
    Abs(f64),
    /// `max x < lim`.
    Hi(f64),
    /// `min x > lim`.
    Lo(f64),
}

/// `(site, bound, what sets it)`. The `x_ss`, `h1`, `h1_ss` and MLP entries apply to both layer kinds (the attention
/// layers get the same input RMSNorm and the same MLP); the rest are Gated-DeltaNet sites.
pub const LIMITS: &[(&str, Bound, &str)] = &[
    ("x_ss", Bound::Hi(4.0 - 4.0 / 64.0), "rs_in table top (W = 4)"),
    ("x_ss", Bound::Lo(4.0 / 64.0), "rs_in table floor W/64 (2 Newton steps from rsqrt(W/64) below it)"),
    ("x_ss", Bound::Hi(4096.0), "sum of x0^2 at 2^48 below 2^60 in the 61-bit field"),
    ("xn1", Bound::Abs(64.0), "xn1 truncation vb 58 at 2^52"),
    ("conv", Bound::Abs(64.0), "silu64 window [-64, 64) on the conv output"),
    ("conv_act", Bound::Abs(128.0), "conv SiLU output, 7 integer bits"),
    ("q_ss", Bound::Hi(4096.0 - 64.0), "rs_qk table top (W = 4096)"),
    ("q_ss", Bound::Lo(1.0 / 256.0), "rs_qk output w^-1/2 below 2^4"),
    ("k_ss", Bound::Hi(4096.0 - 64.0), "rs_qk table top (W = 4096)"),
    ("k_ss", Bound::Lo(1.0 / 256.0), "rs_qk output w^-1/2 below 2^4"),
    ("a", Bound::Abs(32.0), "g table window [-32, 32)"),
    ("b", Bound::Abs(32.0), "sigmoid table window [-32, 32)"),
    ("g", Bound::Lo(-64.0), "g spline output, 6 integer bits"),
    ("dlt", Bound::Lo(-4092.0), "decay range check: honest dlt > -4092"),
    ("v_beta", Bound::Abs(64.0), "beta v truncation vb 46 at 2^40"),
    ("core_ss", Bound::Hi(128.0 - 2.0), "rs_g table top (W = 128)"),
    ("core_ss", Bound::Lo(1.0 / 16384.0), "rs_g output w^-1/2 below 2^7"),
    ("gnorm", Bound::Abs(16.0), "gated-norm truncation vb 56 at 2^52"),
    ("z", Bound::Abs(64.0), "silu64 window [-64, 64) on z"),
    ("silu_z", Bound::Abs(128.0), "SiLU(z) output, 7 integer bits"),
    ("gated", Bound::Abs(512.0), "gated truncation vb 49 at 2^40"),
    ("attn", Bound::Abs(64.0), "out_proj truncation vb 47 at 2^41"),
    ("h1", Bound::Abs(64.0), "h20 truncation vb 30 at 2^24"),
    ("h1_ss", Bound::Hi(2048.0 - 32.0), "rs_post table top (W = 2048)"),
    ("h1_ss", Bound::Lo(32.0), "rs_post table floor W/64 (2 Newton steps from rsqrt(W/64) below it)"),
    ("xn2", Bound::Abs(8.0), "xn2 truncation vb 55 at 2^52"),
    ("gate", Bound::Abs(16.0), "silu16 window [-16, 16)"),
    ("up", Bound::Abs(32.0), "up truncation vb 42 at 2^37"),
    ("act", Bound::Abs(32.0), "act truncation vb 49 at 2^44"),
    ("down", Bound::Abs(64.0), "down truncation vb 47 at 2^41"),
];

const SHARED_SITES: &[&str] = &["x_ss", "h1", "h1_ss", "xn2", "gate", "up", "act", "down"];

#[derive(Clone, Debug)]
pub struct Exceed {
    pub layer: usize,
    pub kind: String,
    pub site: &'static str,
    pub observed: f64,
    pub limit: f64,
    pub why: &'static str,
}

impl Calib {
    /// Every (layer, site) whose observed range leaves a layer-0 table window or truncation bound ([`LIMITS`]).
    pub fn exceedances(&self) -> Vec<Exceed> {
        let mut out = Vec::new();
        for l in &self.layers {
            for &(site, bound, why) in LIMITS {
                if l.kind == "attn" && !SHARED_SITES.contains(&site) {
                    continue;
                }
                let Some(r) = l.sites.get(site) else { continue };
                let (bad, observed, limit) = match bound {
                    Bound::Abs(lim) => (r.abs() >= lim, r.abs(), lim),
                    Bound::Hi(lim) => (r.hi >= lim, r.hi, lim),
                    Bound::Lo(lim) => (r.lo <= lim, r.lo, lim),
                };
                if bad {
                    out.push(Exceed { layer: l.layer, kind: l.kind.clone(), site, observed, limit, why });
                }
            }
        }
        out
    }

    /// Every `(layer, site)` of `other` (`None` for the final sites) outside this calibration's range widened by
    /// `factor`: a site this calibration saw only at `>= 0` (sums of squares, `beta`) must keep `max <= factor max` and
    /// `min >= min / factor`; a signed site must keep `max |.| <= factor max |.|`. A site this one never saw is outside.
    pub fn outside(&self, other: &Calib, factor: f64) -> Vec<(Option<usize>, String, String)> {
        let check = |l: Option<usize>, mine: &Sites, theirs: &Sites, out: &mut Vec<(Option<usize>, String, String)>| {
            for (k, r) in &theirs.0 {
                let Some(p) = mine.get(k) else {
                    out.push((l, k.clone(), "not in the public calibration".into()));
                    continue;
                };
                if p.lo >= 0.0 {
                    if r.hi > factor * p.hi {
                        out.push((l, k.clone(), format!("max {:e} > {factor} x public max {:e}", r.hi, p.hi)));
                    }
                    if r.lo < p.lo / factor {
                        out.push((l, k.clone(), format!("min {:e} < public min {:e} / {factor}", r.lo, p.lo)));
                    }
                } else if r.abs() > factor * p.abs() {
                    out.push((l, k.clone(), format!("max |.| {:e} > {factor} x public max |.| {:e}", r.abs(), p.abs())));
                }
            }
        };
        let mut out = Vec::new();
        for lt in &other.layers {
            match self.layers.iter().find(|l| l.layer == lt.layer) {
                Some(lm) => check(Some(lt.layer), &lm.sites, &lt.sites, &mut out),
                None => out.push((Some(lt.layer), "*".into(), "layer not in the public calibration".into())),
            }
        }
        check(None, &self.fin, &other.fin, &mut out);
        out
    }

    pub fn to_json(&self) -> String {
        let num = |v: f64| -> String {
            assert!(v.is_finite());
            format!("{v:e}")
        };
        let sites = |s: &Sites| -> String { format!("{{{}}}", s.0.iter().map(|(k, r)| format!("\"{k}\": [{}, {}]", num(r.lo), num(r.hi))).collect::<Vec<_>>().join(", ")) };
        let mut o = String::from("{\n");
        o += &format!("  \"commit\": \"{}\",\n", esc(&self.commit));
        o += &format!("  \"texts\": [{}],\n", self.texts.iter().map(|(n, t)| format!("{{\"name\": \"{}\", \"tokens\": {t}}}", esc(n))).collect::<Vec<_>>().join(", "));
        o += "  \"site_units\": \"real values; *_ss are per-row sums of squares (D = 5120 for x/h1/final, 128 per GDN head for q/k/core, 256 per attention head for q/k); [min, max] over every row, head and text\",\n";
        o += "  \"layers\": [\n";
        o += &self.layers.iter().map(|l| format!("    {{\"layer\": {}, \"kind\": \"{}\", \"sites\": {}}}", l.layer, l.kind, sites(&l.sites))).collect::<Vec<_>>().join(",\n");
        o += "\n  ],\n";
        o += &format!("  \"final\": {},\n", sites(&self.fin));
        o += "  \"limits_source\": \"layer.rs Plan::new and run_block_tree: layer-0 table windows and truncation bounds in real units\",\n";
        o += "  \"exceedances\": [\n";
        o += &self
            .exceedances()
            .iter()
            .map(|e| format!("    {{\"layer\": {}, \"kind\": \"{}\", \"site\": \"{}\", \"observed\": {}, \"limit\": {}, \"why\": \"{}\"}}", e.layer, e.kind, e.site, num(e.observed), num(e.limit), esc(e.why)))
            .collect::<Vec<_>>()
            .join(",\n");
        o += "\n  ]\n}";
        o
    }

    /// Parse [`Calib::to_json`]'s output, or an object holding it under `"calibration"`.
    pub fn from_json(s: &str) -> Result<Self, String> {
        let root = Json::parse(s.as_bytes())?;
        let c = root.get("calibration").unwrap_or(&root);
        let f = |j: &Json| -> Result<f64, String> {
            match j {
                Json::Num(s) => s.parse::<f64>().map_err(|e| format!("number {s}: {e}")),
                _ => Err("expected a number".into()),
            }
        };
        let sites = |j: &Json| -> Result<Sites, String> {
            let mut s = Sites::default();
            for (k, v) in j.as_obj().ok_or("sites: not an object")? {
                match v.as_arr() {
                    Some([lo, hi]) => {
                        s.0.insert(k.clone(), Range { lo: f(lo)?, hi: f(hi)? });
                    }
                    _ => return Err(format!("site {k}: expected [min, max]")),
                }
            }
            Ok(s)
        };
        let commit = c.get("commit").and_then(Json::as_str).ok_or("missing commit")?.to_string();
        let mut texts = Vec::new();
        for t in c.get("texts").and_then(Json::as_arr).ok_or("missing texts")? {
            texts.push((t.get("name").and_then(Json::as_str).ok_or("text name")?.to_string(), t.get("tokens").and_then(Json::as_u64).ok_or("text tokens")? as usize));
        }
        let mut layers = Vec::new();
        for l in c.get("layers").and_then(Json::as_arr).ok_or("missing layers")? {
            layers.push(LayerCalib {
                layer: l.get("layer").and_then(Json::as_u64).ok_or("layer index")? as usize,
                kind: l.get("kind").and_then(Json::as_str).ok_or("layer kind")?.to_string(),
                sites: sites(l.get("sites").ok_or("layer sites")?)?,
            });
        }
        let fin = sites(c.get("final").ok_or("missing final")?)?;
        Ok(Self { commit, texts, layers, fin })
    }
}

fn esc(s: &str) -> String {
    let mut o = String::new();
    for ch in s.chars() {
        match ch {
            '"' => o += "\\\"",
            '\\' => o += "\\\\",
            c if (c as u32) < 0x20 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o
}

/// Run every text from the empty state and record every site of every layer, the final norm's input and the last
/// position's logits. `commit` is left empty for the caller.
pub fn calibrate<P: Proj>(model: &FullModel<P>, texts_ids: &[Vec<u32>]) -> Result<Calib, String> {
    let mut rec = Recorder::default();
    let mut texts = Vec::new();
    for (i, ids) in texts_ids.iter().enumerate() {
        if ids.is_empty() {
            return Err(format!("calibration text {i} is empty"));
        }
        let mut one = Recorder::default();
        let mut c = Cache::new(model);
        let x0 = model.embed(ids)?;
        forward_chunk(model, &mut c, &x0, ids.len(), ids.len(), false, Some(&mut one));
        rec.layers.resize(one.layers.len(), Sites::default());
        for (a, b) in rec.layers.iter_mut().zip(&one.layers) {
            a.merge(b);
        }
        rec.fin.merge(&one.fin);
        texts.push((format!("text{i}"), ids.len()));
    }
    let layers = rec
        .layers
        .into_iter()
        .enumerate()
        .map(|(i, sites)| LayerCalib { layer: i, kind: if model.cfg.is_full_attention(i) { "attn" } else { "gdn" }.to_string(), sites })
        .collect();
    Ok(Calib { commit: String::new(), texts, layers, fin: rec.fin })
}

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::qwen35_bridge::SafetensorsShard;
    use std::path::{Path, PathBuf};

    const CALIB: &str = "Calibration text for public activation bounds: The quick brown fox jumps over the lazy dog while a committee of engineers reviews quarterly budgets, renewable energy contracts, and the maintenance schedule for regional rail lines, then drafts a memo summarizing risks, open questions, and next steps for each department.";

    fn dir() -> PathBuf {
        std::env::var("BONSAI27B_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B"))
    }

    fn prompt48(dir: &Path) -> Vec<u32> {
        let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&dir.join("tokenizer.json")).unwrap();
        let ids = tok.encode_with_specials(&chat_render(None, PROMPT)).unwrap();
        assert!(ids.len() >= 48, "the prompt has {} tokens", ids.len());
        ids[..48].to_vec()
    }

    /// First `(row, col)` where the packed codes differ from the `i8` codes, or a scale/sign/shape mismatch as row
    /// `usize::MAX`.
    fn first_code_mismatch(a: &TernaryProj, p: &PackedTernary) -> Option<(usize, usize)> {
        if (a.rows, a.cols) != (p.rows, p.cols) || a.scales != p.scales || a.signs != p.signs {
            return Some((usize::MAX, 0));
        }
        let mut row = vec![0i8; p.cols];
        for j in 0..p.rows {
            p.row_codes(j, &mut row);
            if let Some(c) = (0..p.cols).find(|&c| row[c] != a.codes[j * a.cols + c]) {
                return Some((j, c));
            }
        }
        None
    }

    #[test]
    #[ignore = "reads the pack's model.safetensors: run on the box with --ignored"]
    fn packed_ternary_codes_match_i8_codes_on_layer0() {
        let d = dir();
        let sh = SafetensorsShard::open(&d.join("model.safetensors")).unwrap();
        let a = Layer0::load_layer(&sh, 0).unwrap();
        let p = Layer0::<PackedTernary>::load_layer_as(&sh, 0).unwrap();
        // the refactored `Layer0::load` (layer0_real.safetensors) reads the same layer 0
        let old = Layer0::load(&d).unwrap();
        for (name, x, y, o) in [
            ("qkv", &a.qkv, &p.qkv, &old.qkv),
            ("z", &a.z, &p.z, &old.z),
            ("out", &a.out, &p.out, &old.out),
            ("gate", &a.gate, &p.gate, &old.gate),
            ("up", &a.up, &p.up, &old.up),
            ("down", &a.down, &p.down, &old.down),
        ] {
            assert_eq!(first_code_mismatch(x, y), None, "{name}: packed codes differ from the i8 codes");
            assert!(x.codes == o.codes && x.scales == o.scales && x.signs == o.signs, "{name}: model.safetensors layer 0 differs from layer0_real");
        }
        assert!(a.ln_in == old.ln_in && a.conv == old.conv && a.a.w == old.a.w && a.norm_w == old.norm_w && a.dt_bias == old.dt_bias);
        // the comparison sees a one-code change
        let mut bad = PackedTernary { words: p.z.words.clone(), scales: p.z.scales.clone(), signs: p.z.signs.clone(), rows: p.z.rows, cols: p.z.cols };
        bad.words[7 * bad.cols / 16 + 3] ^= 1 << 10;
        assert_eq!(first_code_mismatch(&a.z, &bad), Some((7, 3 * 16 + 5)));
        // and the packed apply is the i8 apply, bit for bit
        let t = 3;
        let x: Vec<f32> = (0..t * D).map(|i| ((i * 2654435761usize) % 1000) as f32 / 500.0 - 1.0).collect();
        assert_eq!(Proj::apply_rotated(&p.qkv, &x, t), a.qkv.apply_rotated(&x, t));
        let xi: Vec<f32> = (0..t * I).map(|i| ((i * 40503usize) % 997) as f32 / 498.5 - 1.0).collect();
        assert_eq!(Proj::apply_rotated(&p.down, &xi, t), a.down.apply_rotated(&xi, t));
    }

    #[test]
    #[ignore = "reads the pack's model.safetensors: run on the box with --ignored"]
    fn full_forward_layer0_equals_reference_forward_and_chunks_equal_one_pass() {
        let d = dir();
        let ids = prompt48(&d);
        let t = ids.len();
        // layers 0..4: three Gated-DeltaNet layers and the first full-attention layer
        let m = FullModel::<PackedTernary>::load_as(&d, 4).unwrap();
        let x0 = m.embed(&ids).unwrap();
        assert_eq!(x0, embed_rows(&d, &ids).unwrap(), "embedding rows from model.safetensors differ from embed_tokens.safetensors");
        let full = full_forward(&m, &x0, t);
        let r = reference_forward(&Layer0::load(&d).unwrap(), &x0, t);
        let diff = full.residuals[0].iter().zip(&r.y).map(|(a, b)| (a - b).abs()).fold(0f32, f32::max);
        println!("layer 0: max |full_forward - reference_forward| = {diff:e}");
        assert_eq!(full.residuals[0], r.y, "layer 0 of full_forward differs from reference_forward");
        // the same tokens in three chunks (40, 7, 1) through the cache give the same rows at every layer
        let mut c = Cache::new(&m);
        let mut rows: Vec<Vec<f32>> = vec![Vec::new(); 4];
        for (s, e) in [(0, 40), (40, 47), (47, 48)] {
            let o = forward_chunk(&m, &mut c, &x0[s * D..e * D], e - s, e - s, true, None);
            for (acc, y) in rows.iter_mut().zip(o.residuals) {
                acc.extend(y);
            }
        }
        for i in 0..4 {
            let diff = rows[i].iter().zip(&full.residuals[i]).map(|(a, b)| (a - b).abs()).fold(0f32, f32::max);
            println!("layer {i}: chunked vs one pass max |diff| = {diff:e}");
            assert_eq!(rows[i], full.residuals[i], "layer {i}: chunked forward differs from one pass");
        }
    }

    fn calib_of(sites: &[(&str, f64, f64)]) -> Calib {
        let mut s = Sites::default();
        for &(k, lo, hi) in sites {
            s.note(k, [lo, hi]);
        }
        Calib { commit: String::new(), texts: Vec::new(), layers: vec![LayerCalib { layer: 0, kind: "gdn".into(), sites: s }], fin: Sites::default() }
    }

    #[test]
    fn calib_outside_rejects_ranges_past_the_margin_and_round_trips() {
        let public = calib_of(&[("x_ss", 0.5, 3.0), ("gate", -10.0, 8.0)]);
        assert!(public.outside(&calib_of(&[("x_ss", 0.3, 6.0), ("gate", -20.0, 1.0)]), 2.0).is_empty());
        let names = |o: Vec<(Option<usize>, String, String)>| o.into_iter().map(|(_, s, _)| s).collect::<Vec<_>>();
        assert_eq!(names(public.outside(&calib_of(&[("x_ss", 0.5, 6.1)]), 2.0)), ["x_ss"]);
        assert_eq!(names(public.outside(&calib_of(&[("x_ss", 0.2, 1.0)]), 2.0)), ["x_ss"]);
        assert_eq!(names(public.outside(&calib_of(&[("gate", -20.5, 0.0)]), 2.0)), ["gate"]);
        assert_eq!(names(public.outside(&calib_of(&[("up", 0.0, 1.0)]), 2.0)), ["up"]);
        assert_eq!(Calib::from_json(&public.to_json()).unwrap(), public);
    }

    /// The baseline's greedy ids: `greedy.ids` (schema bonsai27b-plaintext-baseline/v1), else the first `greedy_ids`.
    fn find_greedy_ids(j: &Json) -> Option<Vec<u32>> {
        if let Some(a) = j.get("greedy").and_then(|g| g.get("ids")).and_then(Json::as_arr) {
            return a.iter().map(|v| v.as_u64().map(|x| x as u32)).collect();
        }
        find_greedy_ids_key(j)
    }

    fn find_greedy_ids_key(j: &Json) -> Option<Vec<u32>> {
        if let Some(a) = j.get("greedy_ids").and_then(Json::as_arr) {
            return a.iter().map(|v| v.as_u64().map(|x| x as u32)).collect();
        }
        match j {
            Json::Obj(kv) => kv.iter().find_map(|(_, v)| find_greedy_ids_key(v)),
            Json::Arr(a) => a.iter().find_map(find_greedy_ids_key),
            _ => None,
        }
    }

    /// The whole model: greedy continuation of the 48-token prompt (checked against a one-pass prefill and, when present,
    /// the plaintext baseline), then calibration on `CALIB` and [`PUBLIC_CALIB_TEXTS`] (written as JSON) and, as a check only, the prompt
    /// with its continuation against the public ranges at margin 2.
    #[test]
    #[ignore = "the whole 64-layer model: run on the box with --ignored (env BONSAI27B_COMMIT, optional BONSAI27B_CALIB_OUT, BONSAI27B_NEW)"]
    fn full_model_greedy_and_calibration() {
        let d = dir();
        let commit = std::env::var("BONSAI27B_COMMIT").expect("BONSAI27B_COMMIT: the commit this run is built from");
        let n_new: usize = std::env::var("BONSAI27B_NEW").ok().map(|s| s.parse().unwrap()).unwrap_or(32);
        let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&d.join("tokenizer.json")).unwrap();
        let tl = std::time::Instant::now();
        let m = FullModel::load(&d).unwrap();
        let load_s = tl.elapsed().as_secs_f64();
        println!("loaded {} layers in {load_s:.1} s, packed projections {:.2} GB, threads {}", m.layers.len(), m.packed_bytes() as f64 / 1e9, dark_3pc_core::par::num_threads());
        if let Block::Attn(a, _) = &m.layers[3] {
            let mean = |v: &[f32]| v.iter().map(|&x| x as f64).sum::<f64>() / v.len() as f64;
            println!("layer 3 q_norm mean {:.4}, k_norm mean {:.4} (MLX 1 + w: near 1)", mean(&a.q_norm), mean(&a.k_norm));
        }
        let prompt = prompt48(&d);
        let g = greedy_with(&m, &prompt, n_new).unwrap();
        let text: String = g.ids.iter().map(|&i| tok.token_text(i)).collect();
        let dec_mean = g.decode_s.iter().sum::<f64>() / g.decode_s.len().max(1) as f64;
        println!("prefill {} tokens: {:.2} s; decode {:.3} s/token over {} tokens", prompt.len(), g.prefill_s, dec_mean, g.decode_s.len());
        println!("greedy ids: {:?}", g.ids);
        println!("greedy margins: {:?}", g.margins.iter().map(|m| (m * 1000.0).round() / 1000.0).collect::<Vec<_>>());
        println!("greedy text: {text:?}");
        // the cached decode agrees with one pass over prompt + continuation
        let mut seq = prompt.clone();
        seq.extend_from_slice(&g.ids[..n_new - 1]);
        let tp = std::time::Instant::now();
        let mut c = Cache::new(&m);
        let o = forward_chunk(&m, &mut c, &m.embed(&seq).unwrap(), seq.len(), prompt.len() - 1, false, None);
        let onepass_s = tp.elapsed().as_secs_f64();
        let one: Vec<u32> = o.logits.chunks_exact(VOCAB).map(|l| argmax_margin(l).0).collect();
        assert_eq!(one, g.ids, "one-pass argmaxes differ from the cached greedy decode");
        // the plaintext baseline (lane rns-baseline), when present: equal ids up to the first near-tie
        let base_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_plaintext_baseline.json");
        let mut baseline = String::from("null");
        if let Ok(s) = std::fs::read_to_string(&base_path) {
            let b = find_greedy_ids(&Json::parse(s.as_bytes()).unwrap()).expect("baseline file has no greedy_ids");
            let agree = g.ids.iter().zip(&b).take_while(|(x, y)| x == y).count();
            println!("baseline greedy ids agree on the first {agree} of {} tokens", g.ids.len().min(b.len()));
            if agree < g.ids.len().min(b.len()) {
                assert!(g.margins[agree] < 0.1, "first disagreement with the baseline at token {agree}, where our top-1 margin is {} (not a near-tie)", g.margins[agree]);
            }
            baseline = format!("{{\"agree_prefix\": {agree}, \"compared\": {}}}", g.ids.len().min(b.len()));
        } else {
            println!("no plaintext baseline at validation/results/bonsai27b_plaintext_baseline.json yet");
        }
        // calibration on public texts only (the custodians' tables are public; the client's prompt is not)
        let mut pub_ids = vec![tok.encode_with_specials(&chat_render(None, CALIB)).unwrap()];
        for (_, text) in PUBLIC_CALIB_TEXTS {
            pub_ids.push(tok.encode_with_specials(&chat_render(None, text)).unwrap());
        }
        let tc = std::time::Instant::now();
        let mut cal = calibrate(&m, &pub_ids).unwrap();
        let calib_s = tc.elapsed().as_secs_f64();
        cal.commit = commit.clone();
        cal.texts[0].0 = "CALIB (chat template)".into();
        for (i, (name, _)) in PUBLIC_CALIB_TEXTS.iter().enumerate() {
            cal.texts[i + 1].0 = format!("{name} (chat template)");
        }
        // check only, not part of the sizing: the prompt and its continuation against the public ranges at margin 2
        let mut full_seq = prompt.clone();
        full_seq.extend_from_slice(&g.ids);
        let private = calibrate(&m, &[full_seq]).unwrap();
        let outside = cal.outside(&private, 2.0);
        println!("prompt + continuation: {} (layer, site) ranges outside 2x the public calibration", outside.len());
        for (l, site, why) in &outside {
            println!("  layer {l:?} {site}: {why}");
        }
        let check_json = format!(
            "{{\"text\": \"PROMPT first 48 tokens + {n_new} greedy tokens\", \"margin\": 2, \"outside\": [{}]}}",
            outside.iter().map(|(l, s, w)| format!("{{\"layer\": {}, \"site\": \"{s}\", \"why\": \"{}\"}}", l.map_or("null".to_string(), |x| x.to_string()), esc(w))).collect::<Vec<_>>().join(", ")
        );
        let back = Calib::from_json(&cal.to_json()).unwrap();
        assert_eq!(back.layers.len(), cal.layers.len());
        assert_eq!(back.to_json(), cal.to_json(), "Calib JSON does not round-trip");
        let ex = cal.exceedances();
        println!("{} exceedances of layer-0 windows / truncation bounds:", ex.len());
        for e in &ex {
            println!("  layer {:2} {:4} {:8} observed {:>12.4} limit {:>10.4}  ({})", e.layer, e.kind, e.site, e.observed, e.limit, e.why);
        }
        let ids_s = |v: &[u32]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
        let out = format!(
            "{{\n\"model\": \"Ternary-Bonsai-2.5-27B (64 layers, MLX pack, packed ternary projections)\",\n\"commit\": \"{commit}\",\n\"greedy\": {{\"prompt_ids\": [{}], \"ids\": [{}], \"text\": \"{}\", \"margins\": [{}], \"one_pass_agrees\": true, \"baseline\": {baseline}}},\n\"timing_s\": {{\"load\": {load_s:.2}, \"prefill_48\": {:.3}, \"decode_per_token_mean\": {dec_mean:.4}, \"one_pass_{}_tokens_with_{}_logit_rows\": {onepass_s:.3}, \"calibration\": {calib_s:.2}, \"threads\": {}}},\n\"private_check\": {check_json},\n\"calibration\": {}\n}}\n",
            ids_s(&prompt),
            ids_s(&g.ids),
            esc(&text),
            g.margins.iter().map(|m| format!("{m:.4}")).collect::<Vec<_>>().join(", "),
            g.prefill_s,
            seq.len(),
            n_new,
            dark_3pc_core::par::num_threads(),
            cal.to_json()
        );
        assert_eq!(Calib::from_json(&out).unwrap(), back);
        let path = std::env::var("BONSAI27B_CALIB_OUT").map(PathBuf::from).unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_full_model_calibration.json"));
        std::fs::write(&path, out).unwrap();
        println!("wrote {}", path.display());
    }
}
