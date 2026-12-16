//! How much independent data fits at a rotated projection input with the same
//! quantized value and scale? This measures local capacity and its erasure.
//!
//! With the standard Linux resource controls and a common debug target:
//! cargo build --locked -p dreggference-node -p bonsai-model --lib
//! rustc --edition=2021 -O -C overflow-checks=yes -L dependency=target/debug/deps \
//!     --extern dreggference_node=target/debug/libdreggference_node.rlib \
//!     --extern bonsai_model=target/debug/libbonsai_model.rlib scripts/epoch27/slack.rs
//! Also compile with --test for boundary and round-trip controls. Run
//! ./slack MODEL.gguf > result.json after checking SHA-256 of the public GGUF
//! e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431.
//!
//! At fixed positive row maximum M the stored values are round(x * (511/M))
//! clamped to +/-511. Multiplication and division use f32. Pin the first
//! saturated coordinate to +/-M. For each other coordinate q, the nonnegative
//! binary32 magnitudes mapping to |q| form a contiguous interval. Use the first
//! power-of-two-sized subset for rank coding. For q=0 restrict to positive
//! magnitudes with scaled value >= 1/4 to avoid a spurious near-zero windfall.
//! The decoder recovers M and the anchor from the coded row. The payload cannot
//! survive the quantizer. A compressed (q,scale) matrix interface has zero of
//! these bits, and the projection cannot authenticate the raw representative.
use bonsai_model::fast_lm_head::quantize_activations_absmax as quant;
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::path::Path;
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;
const TIP: &str = "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691";
const PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];

struct Cells {
    start: [u32; 513],
    max: f32,
    inv: f32,
}
impl Cells {
    fn from_row(x: &[f32]) -> Self {
        let max = x.iter().map(|v| v.abs()).fold(0f32, f32::max);
        let inv = 511. / max;
        assert!(max.is_finite() && max > 0. && inv.is_finite() && (max * inv).round() == 511.);
        let start = std::array::from_fn(|i| {
            let edge = if i == 0 { 0.25 } else { i as f32 - 0.5 };
            let (mut lo, mut hi) = (0, max.to_bits() + 1);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if f32::from_bits(mid) * inv < edge {
                    lo = mid + 1
                } else {
                    hi = mid
                }
            }
            lo
        });
        assert_eq!(start[512], max.to_bits() + 1);
        Self { start, max, inv }
    }
    fn q(&self, x: f32) -> i16 {
        (x * self.inv).round().clamp(-511., 511.) as i16
    }
    fn interval(&self, q: i16) -> (u32, u32) {
        let i = q.unsigned_abs() as usize;
        let w = self.start[i + 1] - self.start[i];
        assert!(w > 0);
        (self.start[i], w.ilog2())
    }
    fn code(&self, q: i16, word: u32) -> f32 {
        let (lo, b) = self.interval(q);
        let value = f32::from_bits(lo + (word & ((1 << b) - 1)));
        if q < 0 {
            -value
        } else {
            value
        }
    }
    fn decode(&self, x: f32) -> (u32, u32) {
        let (lo, b) = self.interval(self.q(x));
        let rank = x.abs().to_bits() - lo;
        assert!(rank < 1 << b);
        (rank, b)
    }
}
// Reproducible payload only. Decoding uses neither the original row nor seed.
fn payload(index: usize) -> u32 {
    let mut a = (index as u64).wrapping_add(0x9e3779b97f4a7c15);
    a = (a ^ (a >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    a = (a ^ (a >> 27)).wrapping_mul(0x94d049bb133111eb);
    (a ^ (a >> 31)) as u32
}
const LABELS: [&str; 16] = [
    "rows",
    "all_zero_rows",
    "coordinates",
    "anchors",
    "q_zero",
    "other_saturated",
    "lsb_flip_stays_in_cell",
    "uncarried",
    "decoded_payload_bits",
    "raw_words_changed",
    "adjacent_at_half",
    "adjacent_at_half_plus_1_over_1024",
    "adjacent_at_half_plus_1_over_32",
    "adjacent_at_half_plus_1_over_8",
    "projected_words_equal",
    "cross_cell_words_changed",
];
type Stats = [usize; LABELS.len()];
struct Probe {
    calls: usize,
    names: Vec<String>,
    layers: [Stats; 64],
    histogram: [usize; 32],
    substitutions: usize,
    carrier_controls: usize,
    cursor: usize,
}
impl Probe {
    fn encode(&mut self, x: &[f32], q: &[i16], s: &mut Stats) -> (Vec<f32>, Option<(usize, f32)>) {
        s[0] += 1;
        s[2] += x.len();
        s[4] += q.iter().filter(|&&v| v == 0).count();
        if x.iter().all(|v| *v == 0.) {
            s[1] += 1;
            s[7] += x.len();
            self.histogram[0] += x.len();
            self.cursor += x.len();
            return (x.to_vec(), None);
        }
        let c = Cells::from_row(x);
        let anchor = q.iter().position(|z| z.abs() == 511).unwrap();
        let offset = self.cursor;
        self.cursor += x.len();
        let mut encoded = vec![];
        let mut crossing = None;
        for (i, (&v, &z)) in x.iter().zip(q).enumerate() {
            assert_eq!(c.q(v), z);
            if i == anchor {
                encoded.push(c.max.copysign(v));
                self.histogram[0] += 1;
                s[3] += 1;
                s[7] += 1;
                continue;
            }
            // Hold the anchor fixed at M even when it was originally only a near-maximum.
            let flipped = f32::from_bits(v.to_bits() ^ 1);
            s[6] += usize::from(flipped.abs() <= c.max && c.q(flipped) == z);
            s[5] += usize::from(z.abs() == 511);
            let scaled = (v * c.inv) as f64;
            // Distance to the closest *other* legal integer. Ties would need
            // a changed rounding rule. The shipped rule admits one value.
            let neighbor = adjacent(z, scaled);
            let gap = (scaled - neighbor as f64).abs();
            for (j, e) in [0., 1. / 1024., 1. / 32., 1. / 8.].into_iter().enumerate() {
                s[10 + j] += usize::from(gap <= 0.5 + e);
            }
            if crossing.is_none() && z.abs() < 510 {
                let alternate = c.code(neighbor, 0);
                assert_eq!(c.q(alternate), neighbor);
                crossing = Some((i, alternate));
            }
            encoded.push(c.code(z, payload(offset + i)));
        }
        s[9] += encoded
            .iter()
            .zip(x)
            .filter(|(a, b)| a.to_bits() != b.to_bits())
            .count();
        let d = Cells::from_row(&encoded);
        assert_eq!(d.max.to_bits(), c.max.to_bits());
        let pin = encoded.iter().position(|&v| d.q(v).abs() == 511).unwrap();
        assert_eq!(pin, anchor);
        let mut tested = false;
        for (i, &v) in encoded.iter().enumerate() {
            if i == pin {
                continue;
            }
            let (rank, b) = d.decode(v);
            assert_eq!(rank, payload(offset + i) & ((1 << b) - 1));
            s[8] += b as usize;
            s[7] += usize::from(b == 0);
            self.histogram[b as usize] += 1;
            if !tested && b > 0 {
                // A reader of q and M cannot distinguish these two messages.
                let alt = d.code(d.q(v), rank ^ 1);
                assert_eq!(d.decode(alt), (rank ^ 1, b));
                assert_eq!(d.q(v), d.q(alt));
                self.carrier_controls += 1;
                tested = true;
            }
        }
        (encoded, crossing)
    }
}
impl BonsaiProjectionBackend for Probe {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let idx = self.calls % 256;
        assert_eq!(w.name, self.names[idx]);
        assert_eq!(rows, if self.calls < 256 { 5 } else { 1 });
        let mut s = [0; LABELS.len()];
        let orig = quant(x, rows, w.k, 10).unwrap();
        let mut wire = Vec::with_capacity(x.len());
        let mut cross = None;
        for (r, (row, q)) in x
            .chunks_exact(w.k)
            .zip(orig.data.chunks_exact(w.k))
            .enumerate()
        {
            let (coded, alt) = self.encode(row, q, &mut s);
            if r == 0 {
                cross = alt;
            }
            wire.extend(coded);
        }
        let check = quant(&wire, rows, w.k, 10).unwrap();
        assert_eq!(orig.data, check.data);
        assert!(orig
            .act_scales
            .iter()
            .zip(&check.act_scales)
            .all(|(a, b)| a.to_bits() == b.to_bits()));
        let expected = w.apply_col_quant_rows(x, rows, MODE, 10)?;
        let y = w.apply_col_quant_rows(&wire, rows, MODE, 10)?;
        assert_eq!(y.len(), rows * w.n);
        assert_eq!(expected.len(), y.len());
        assert!(expected
            .iter()
            .zip(&y)
            .all(|(a, b)| a.is_finite() && a.to_bits() == b.to_bits()));
        s[14] += y.len();
        if self.calls < 256 {
            // Cross one boundary on the first prefill row of each matrix.
            // This unrelated control never enters the accepted trajectory.
            if let Some((i, value)) = cross {
                wire[i] = value;
                let alt = quant(&wire[..w.k], 1, w.k, 10).unwrap();
                assert_eq!(orig.act_scales[0].to_bits(), alt.act_scales[0].to_bits());
                assert_eq!(
                    orig.data[..w.k]
                        .iter()
                        .zip(&alt.data)
                        .map(|(a, b)| a.abs_diff(*b) as usize)
                        .sum::<usize>(),
                    1
                );
                let z = w.apply_col_quant_rows(&wire[..w.k], 1, MODE, 10)?;
                s[15] += expected[..w.n]
                    .iter()
                    .zip(&z)
                    .filter(|(a, b)| a.to_bits() != b.to_bits())
                    .count();
                self.substitutions += 1;
            }
        }
        for (dst, n) in self.layers[idx / 4].iter_mut().zip(s) {
            *dst += n
        }
        self.calls += 1;
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

// Change only the rounding relation. Choose the other adjacent legal integer
// whenever it lies within 0.5 + slack units. This is a separate trajectory.
// Feed the fixed reference token prefixes to isolate numerical error from
// a different prompt. An untrusted evaluator is not presumed to pick at random.
struct Alternate {
    slack: f64,
    changed: usize,
    calls: usize,
}
fn adjacent(z: i16, scaled: f64) -> i16 {
    if z == 511 || (z > -511 && scaled < z as f64) {
        z - 1
    } else {
        z + 1
    }
}
impl BonsaiProjectionBackend for Alternate {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let mut modified = x.to_vec();
        let mut original = quant(x, rows, w.k, 10).unwrap();
        for (row, q) in modified
            .chunks_exact_mut(w.k)
            .zip(original.data.chunks_exact_mut(w.k))
        {
            if row.iter().all(|v| *v == 0.) {
                continue;
            }
            let c = Cells::from_row(row);
            for (v, z) in row.iter_mut().zip(q.iter_mut()) {
                let scaled = (*v * c.inv) as f64;
                let next = adjacent(*z, scaled);
                if (scaled - next as f64).abs() <= 0.5 + self.slack {
                    assert!(v.abs() < c.max);
                    *v = c.code(next, 0);
                    *z = next;
                    self.changed += 1;
                }
            }
        }
        let check = quant(&modified, rows, w.k, 10).unwrap();
        assert_eq!(check.data, original.data);
        assert_eq!(check.act_scales, original.act_scales);
        self.calls += 1;
        w.apply_col_quant_rows(&modified, rows, MODE, 10)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args().nth(1).ok_or("slack MODEL.gguf")?;
    let model = BonsaiGgufModel::load(Path::new(&path), true)?;
    let names: Vec<_> = model
        .worker_weights(false, false)
        .iter()
        .map(|w| w.name.clone())
        .collect();
    assert_eq!(
        (
            model.config.num_layers,
            model.config.hidden_size,
            names.len()
        ),
        (64, 5120, 256)
    );
    let mut probe = Probe {
        calls: 0,
        names,
        layers: [[0; LABELS.len()]; 64],
        histogram: [0; 32],
        substitutions: 0,
        carrier_controls: 0,
        cursor: 0,
    };
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let mode = VerifiableTokenMode::ChunkBuf;
    let chunk = cfg.try_chunk_buf_config()?;
    let mut transcript = VerifiablePassTranscript::new(
        model.verifiable_model_plan_digest(mode, chunk, 10, (MODE, 10)),
        None,
        0,
    );
    let mut state = BonsaiModelState::new_for_model(&model, chunk);
    let mut ids = PROMPT.to_vec();
    let mut tokens = vec![];
    let mut baseline = vec![];
    for _ in 0..5 {
        let pos = state.pos;
        let (_, logits, a, l) = forward_tokens_verifiable(
            &model,
            &mut probe,
            &mut state,
            &ids,
            mode,
            false,
            Some((MODE, 10)),
        )?;
        assert_eq!(logits.len(), 248320);
        assert!(logits.iter().all(|x| x.is_finite()));
        let next = argmax_f32(&logits);
        transcript.push_pass(pos as u64, *ids.last().unwrap(), a, l, next);
        baseline.push(logits);
        tokens.push(next);
        ids = vec![next];
    }
    assert_eq!(state.total_gdn_wraps(), 0);
    let digest = transcript
        .verify()?
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    assert_eq!(digest, TIP);
    assert_eq!(tokens, [11751, 13, 248046, 198, 248045]);
    drop(state);
    eprintln!("all carrier controls passed, pinned transcript {digest}");
    let mut counterfactual = vec![];
    for slack in [0., 1. / 1024., 1. / 32.] {
        let mut alt = Alternate {
            slack,
            changed: 0,
            calls: 0,
        };
        let mut state = BonsaiModelState::new_for_model(&model, chunk);
        let mut ids = PROMPT.to_vec();
        let mut draws = vec![];
        let mut changed = 0;
        let mut max_abs = 0f64;
        let mut sq = 0f64;
        for (t, reference) in baseline.iter().enumerate() {
            let (_, logits, _, _) = forward_tokens_verifiable(
                &model,
                &mut alt,
                &mut state,
                &ids,
                mode,
                false,
                Some((MODE, 10)),
            )?;
            assert_eq!(logits.len(), reference.len());
            for (&x, &y) in logits.iter().zip(reference) {
                assert!(x.is_finite());
                let e = x as f64 - y as f64;
                changed += usize::from(x.to_bits() != y.to_bits());
                sq += e * e;
                max_abs = max_abs.max(e.abs());
            }
            draws.push(argmax_f32(&logits));
            ids = vec![tokens[t]];
        }
        assert_eq!(state.total_gdn_wraps(), 0);
        assert_eq!(alt.calls, 1280);
        let rms = (sq / (248320. * 5.)).sqrt();
        let point = format!(
            r#"{{"slack": {slack}, "rounding_changes": {}, "changed_logits": {changed}, "max_abs": {max_abs}, "rmse": {rms}, "decisions": {draws:?}}}"#,
            alt.changed
        );
        eprintln!("{point}");
        counterfactual.push(point);
    }
    assert_eq!(probe.calls, 1280);
    let totals: Stats = std::array::from_fn(|i| probe.layers.iter().map(|s| s[i]).sum());
    assert_eq!(totals[0], 2304);
    assert!(probe.layers.iter().all(|s| s[0] == 36));
    assert_eq!(totals[2], probe.histogram.iter().sum::<usize>());
    assert_eq!(
        totals[8],
        probe
            .histogram
            .iter()
            .enumerate()
            .map(|(b, n)| b * n)
            .sum::<usize>()
    );
    // The garden prompt had a close second decision in native Vulkan.
    // Check both candidates on the same fixed history in this engine.
    let garden = [826, 2943, 2433, 1669, 303, 264, 13159, 13];
    let mut garden_results = vec![];
    for eps in [
        None,
        Some(0.),
        Some(1. / 1024.),
        Some(1. / 32.),
        Some(1. / 8.),
    ] {
        let mut alt = Alternate {
            slack: eps.unwrap_or(-1.),
            changed: 0,
            calls: 0,
        };
        let mut state = BonsaiModelState::new_for_model(&model, chunk);
        let mut draws = vec![];
        let mut gap = 0.;
        for ids in [&garden[..], &[271]] {
            let (_, logits, _, _) = forward_tokens_verifiable(
                &model,
                &mut alt,
                &mut state,
                ids,
                mode,
                false,
                Some((MODE, 10)),
            )?;
            assert_eq!(logits.len(), 248320);
            assert!(logits.iter().all(|v| v.is_finite()));
            draws.push(argmax_f32(&logits));
            gap = logits[248068] as f64 - logits[8160] as f64;
        }
        if eps.is_none() {
            assert_eq!(draws, [271, 248068]);
            assert_eq!(alt.changed, 0);
        }
        assert_eq!(state.total_gdn_wraps(), 0);
        assert_eq!(alt.calls, 512);
        let bound = eps.map_or_else(|| "null".to_string(), |v| v.to_string());
        let result = format!(
            r#"{{"slack": {bound}, "rounding_changes": {}, "decisions": {draws:?}, "logit_248068_minus_8160": {gap}}}"#,
            alt.changed
        );
        eprintln!("garden {result}");
        garden_results.push(result);
    }
    println!("{{");
    println!(
        r#"  "fixture": "Bonsai 2.5 27B PTQ1_0 MTP, 64 trunk layers, no drafting. ColMaxNorm7, 10-bit activations, ChunkBuf 8. Instrumented all 256 trunk projections, local vocabulary head.","#
    );
    println!(
        r#"  "prompt": {PROMPT:?}, "generated": {:?}, "transcript": "{digest}","#,
        tokens
    );
    println!(
        r#"  "scope": "The payload was decoded from freshly re-encoded f32 inputs at every projection. Requantization erases it. This is cumulative capacity at input buffers, not a surviving message, authenticity check or saved traffic. Each coded projection and its unmodified control produced identical f32 output words. The accepted transcript matches the pinned clear fixture.","#
    );
    println!(
        r#"  "coding": "Pin the first magnitude-511 coordinate at absmax M per nonzero row. For each other magnitude q take a power-of-two subset of positive binary32 ranks in that cell, bounded above by M. Restrict q=0 to scaled magnitudes at least 0.25. No subnormal windfall. Uncarried includes anchors and all-zero rows. LSB flips test the original non-anchor values with the anchor fixed to M. The histogram index is bits per coordinate.","#
    );
    println!(
        r#"  "controls": "Test one different in-cell payload per eligible row. Separately replace a single q by a neighboring integer on the first prefill row of each eligible matrix at the same absmax, without feeding it into generation. Adjacent columns count non-anchor coordinates whose next legal integer is within the stated error in quantizer units, measured after the f32 multiply. These are hypothetical changes to rounding. The production quantizer is deterministic.","#
    );
    println!(
        r#"  "swapped_payload_same_cell": {}, "single_integer_step_controls": {},"#,
        probe.carrier_controls, probe.substitutions
    );
    println!(r#"  "payload_bits_histogram": {:?},"#, probe.histogram);
    println!(
        r#"  "counterfactual": "Fixed input token prefixes as above. Separate full runs, flipping every available adjacent choice at error <= 1/2 + slack on the current trunk row. The trajectory changes, so these counts can differ from the original. Head rounding unchanged. Compare all 1241600 logits and decisions.","#
    );
    println!(
        r#"  "alternate_rounding": [{}],"#,
        counterfactual.join(", ")
    );
    println!(
        r#"  "garden": {{"prompt": {garden:?}, "scope": "A second nine-position path. The second draw always follows token 271. The signed gap compares the two IDs that disagreed under the native Vulkan batching stress. Null means unmodified rounding. All aggregates outside this object refer to the initial five-token fixture.", "results": [{}]}},"#,
        garden_results.join(", ")
    );
    println!(r#"  "columns": {LABELS:?}, "totals": {totals:?},"#);
    println!(r#"  "layers_zero_based": ["#);
    for (i, s) in probe.layers.iter().enumerate() {
        println!("    {s:?}{}", if i == 63 { "" } else { "," });
    }
    println!("  ]\n}}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_signed_cell_round_trips_through_the_engine_quantizer() {
        for amax in [0.019f32, 1., 10.7, 511., 21337.] {
            let cells = Cells::from_row(&[amax]);
            let mut wire = vec![amax];
            let mut wanted = vec![511i16];
            for z in -511i16..=511 {
                let (_, bits) = cells.interval(z);
                for word in [0, 1, (1 << bits) - 1] {
                    let coded = cells.code(z, word);
                    assert!(coded.abs() <= amax);
                    assert!(coded.is_normal());
                    assert_eq!(cells.decode(coded), (word, bits));
                    wire.push(coded);
                    wanted.push(z);
                }
            }
            let got = quant(&wire, 1, wire.len(), 10).unwrap();
            assert_eq!(got.data, wanted);
            assert_eq!(got.act_scales[0].to_bits(), (amax / 511.).to_bits());
        }
    }

    #[test]
    fn adjacent_distance_includes_half_ties_and_saturation() {
        for (x, z, other) in [
            (-511., -511, -510),
            (-510.5, -511, -510),
            (-0.5, -1, 0),
            (0.5, 1, 0),
            (510.5, 511, 510),
            (511., 511, 510),
        ] {
            let c = Cells::from_row(&[511., x]);
            assert_eq!(c.q(x), z);
            assert_eq!(adjacent(z, x as f64), other);
            assert_eq!(c.q(c.code(other, 0)), other);
        }
    }
}
