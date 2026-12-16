//! Trace a complete pinned 27B prompt + greedy generation and cross-check
//! the same inputs in one causal batch. See graph_trace.py for the graph join.
//! The process emits projection shapes and hashes, never raw activations.
//! Build on Linux with the node's ABI-matched debug dependencies in $deps.
//! rustc --edition=2021 -O -C overflow-checks=yes -L dependency="$deps" \
//!   --extern dreggference_node="$node" --extern blake3="$blake" \
//!   --extern bonsai_model="$bonsai" scripts/epoch27/graph_trace.rs -o "$private/graph_trace"
//! Check the GGUF's SHA-256 externally. Run graph_trace MODEL.gguf > trace.tsv.
use dreggference_node::{bonsai_engine::*, gguf_import::ScaleQuantMode, inference::InferenceError};
use std::path::Path;

const QUANT: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);
const INPUT: [u32; 5] = [760, 6511, 314, 9338, 369];
const GENERATED: [u32; 5] = [11751, 13, 248046, 198, 248045];
const TRANSCRIPT: &str = "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691";

fn hash_values(h: &mut blake3::Hasher, row: &[f32]) {
    h.update(&(row.len() as u64).to_le_bytes());
    for v in row {
        h.update(&v.to_bits().to_le_bytes());
    }
}
fn digest(row: &[f32]) -> String {
    assert!(row.iter().all(|v| v.is_finite()));
    let mut h = blake3::Hasher::new_derive_key("epoch27/graph_trace/f32/v1");
    hash_values(&mut h, row);
    h.finalize().to_hex().to_string()
}
fn equal(x: &[f32], y: &[f32]) {
    assert!(x
        .iter()
        .map(|v| v.to_bits())
        .eq(y.iter().map(|v| v.to_bits())));
}

#[derive(Default)]
struct Slot {
    x: Vec<f32>,
    y: Vec<f32>,
}

struct Observer<'a> {
    model: &'a BonsaiGgufModel,
    gate_up: Vec<f32>,
    serial: Vec<Slot>,
    step: usize,
    index: usize,
    rows: usize,
    hidden: Vec<f32>,
    activation: blake3::Hasher,
    batch: bool,
}

impl Observer<'_> {
    fn begin(&mut self, ids: &[u32], step: usize, emb: Vec<f32>) {
        self.rows = ids.len();
        self.index = 0;
        self.step = step;
        self.hidden = emb;
        assert_eq!(self.hidden.len(), 5120 * self.rows);
        self.activation =
            blake3::Hasher::new_derive_key("dreggference/verifiable-token/activations/v1");
        self.activation.update(&(ids.len() as u64).to_le_bytes());
        for id in ids {
            self.activation.update(&id.to_le_bytes());
        }
        hash_values(&mut self.activation, &self.hidden);
        if !self.batch {
            println!("embed\t{}\t{}\t{}", step, self.rows, digest(&self.hidden));
        }
    }
}

impl BonsaiProjectionBackend for Observer<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.index;
        assert!(i <= 256 && w.rotated);
        assert_eq!(rows, if i == 256 { 1 } else { self.rows });
        self.index += 1;
        assert_eq!(x.len(), w.k * rows);
        // Reconstruct the inputs before Hadamard rotation using the same
        // semantic primitives but the observed branch outputs and joins.
        // Mixer internals remain opaque. Compare their output projections
        // and the entire final recurrent state against the independent batch.
        let m = self.model;
        let norm = |state: &[f32], weights: &[f32]| {
            bonsai_model::trunk::rmsnorm_eps(state, weights, 5120, m.config.rms_norm_eps)
        };
        let plain = match i % 4 {
            0 if i == 256 => Some(norm(
                &self.hidden[self.hidden.len() - 5120..],
                &m.output_norm,
            )),
            0 => Some(norm(&self.hidden, &m.layers[i / 4].attn_norm)),
            1 => None,
            2 => Some(norm(&self.hidden, &m.layers[i / 4].post_attention_norm)),
            _ => {
                let mut act = Vec::with_capacity(x.len());
                for gate_up in self.gate_up.chunks_exact(2 * w.k) {
                    let (g, u) = gate_up.split_at(w.k);
                    act.extend(g.iter().zip(u).map(|(&a, &b)| {
                        (dreggference_node::verifiable_math::silu(a as f64) * b as f64) as f32
                    }));
                }
                self.gate_up.clear();
                Some(act)
            }
        };
        if let Some(unrotated) = &plain {
            equal(&m.rotate_forward(unrotated, rows, w.k), x);
        }
        let y = w.apply_col_quant_rows(x, rows, QUANT.0, QUANT.1)?;
        assert_eq!(y.len(), w.n * rows);
        if i % 4 == 2 {
            self.gate_up.clone_from(&y);
        }
        let slot = &mut self.serial[i];
        if self.batch {
            let offset = if i == 256 { 4 } else { 0 };
            equal(&slot.x[offset * w.k..], x);
            equal(&slot.y[offset * w.n..], &y);
        } else {
            slot.x.extend_from_slice(x);
            slot.y.extend_from_slice(&y);
        }
        // The two ordered residual additions for each complete layer.
        // Validate the reconstruction against the engine's own digest below.
        let mut residual = None;
        if i % 4 == 1 || i % 4 == 3 {
            assert_eq!(self.hidden.len(), y.len());
            for (v, d) in self.hidden.iter_mut().zip(&y) {
                *v += *d;
            }
            if i % 4 == 3 {
                hash_values(&mut self.activation, &self.hidden);
            }
            if !self.batch {
                residual = Some(digest(&self.hidden));
            }
        }
        if !self.batch {
            println!(
                "project\t{}\t{i}\t{rows}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                self.step,
                w.k,
                w.n,
                w.name,
                digest(x),
                digest(&y),
                residual.as_deref().unwrap_or("-"),
                plain.as_deref().map(digest).as_deref().unwrap_or("-")
            );
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args().nth(1).ok_or("missing GGUF")?;
    let model = BonsaiGgufModel::load(Path::new(&path), true)?;
    assert_eq!(
        (
            model.layers.len(),
            model.config.hidden_size,
            model.lm_head.n
        ),
        (64, 5120, 248320)
    );
    let weights = model.worker_weights(false, true);
    assert_eq!(weights.len(), 257);
    for (i, l) in model.layers.iter().enumerate() {
        let (kind, widths) = match &l.mixer {
            BonsaiMixerWeights::Gdn(g) => ("gdn", &g.in_proj.widths),
            BonsaiMixerWeights::FullAttn(a) => ("attention", &a.in_proj.widths),
        };
        println!("layer\t{i}\t{kind}\t{widths:?}\t{:?}", l.ffn_gate_up.widths);
    }
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let mut state = BonsaiModelState::new_for_model(&model, cfg);
    let mode = VerifiableTokenMode::ChunkBuf;
    let pin = model.verifiable_model_plan_digest(mode, cfg, 10, QUANT);
    let mut transcript = VerifiablePassTranscript::new(pin, None, 0);
    let mut observer = Observer {
        model: &model,
        gate_up: Vec::new(),
        serial: (0..257).map(|_| Slot::default()).collect(),
        step: 0,
        index: 0,
        rows: 0,
        hidden: vec![],
        activation: blake3::Hasher::new(),
        batch: false,
    };
    let mut all_ids = INPUT.to_vec();
    for (step, expected) in GENERATED.into_iter().enumerate() {
        let ids = &all_ids[state.pos..];
        let pos = state.pos;
        observer.begin(ids, step, model.embed(ids)?);
        let (last, logits, act, lg) = forward_tokens_verifiable(
            &model,
            &mut observer,
            &mut state,
            ids,
            mode,
            true,
            Some(QUANT),
        )?;
        equal(&observer.hidden[observer.hidden.len() - 5120..], &last);
        assert_eq!(
            (observer.index, observer.activation.finalize().as_bytes()),
            (257, &act)
        );
        assert_eq!(state.pos, pos + ids.len());
        let selected = argmax_f32(&logits);
        assert_eq!(selected, expected);
        transcript.push_pass(pos as u64, *ids.last().unwrap(), act, lg, selected);
        println!(
            "draw\t{step}\t{pos}\t{}\t{selected}\t{}\t{}\t{}",
            state.pos,
            blake3::Hash::from(act).to_hex(),
            blake3::Hash::from(lg).to_hex(),
            digest(&logits)
        );
        if step + 1 < GENERATED.len() {
            all_ids.push(selected);
        }
    }
    let tip = blake3::Hash::from(transcript.verify()?)
        .to_hex()
        .to_string();
    assert_eq!(tip, TRANSCRIPT);
    assert_eq!((state.pos, state.total_gdn_wraps()), (9, 0));
    // Re-evaluate in one nine-row trunk pass. The ordinary forward returns
    // only the final position's logit row. Compute the prior four rows from
    // the reconstructed, checked hidden trace using the local head.
    let mut batch = BonsaiModelState::new_for_model(&model, cfg);
    observer.batch = true;
    observer.begin(&all_ids, 0, model.embed(&all_ids)?);
    let (last, _, act, _) = forward_tokens_verifiable(
        &model,
        &mut observer,
        &mut batch,
        &all_ids,
        mode,
        true,
        Some(QUANT),
    )?;
    assert_eq!(
        (observer.index, observer.activation.finalize().as_bytes()),
        (257, &act)
    );
    equal(&observer.hidden[8 * 5120..], &last);
    assert!(
        state.state_bit_eq(&batch, false),
        "GDN or KV state differs after batching"
    );
    let all_hidden = &observer.hidden[4 * 5120..];
    let norm = bonsai_model::trunk::rmsnorm_eps(
        all_hidden,
        &model.output_norm,
        5120,
        model.config.rms_norm_eps,
    );
    equal(
        &model.rotate_forward(&norm, 5, 5120),
        &observer.serial[256].x,
    );
    let prefix = observer.hidden[4 * 5120..8 * 5120].to_vec();
    let logits = model.lm_head_rows(
        &mut observer,
        &prefix,
        4,
        &model.output_norm,
        false,
        Some(QUANT),
    )?;
    equal(&observer.serial[256].y[..logits.len()], &logits);
    let xs: usize = observer.serial[..256].iter().map(|s| s.x.len()).sum();
    let ys: usize = observer.serial[..256].iter().map(|s| s.y.len()).sum();
    println!(
        "checked\t{}\t{}\t{tip}\t{xs}\t{ys}\t{}",
        blake3::Hash::from(pin).to_hex(),
        blake3::Hash::from(act).to_hex(),
        observer.serial[256].y.len()
    );
    Ok(())
}
