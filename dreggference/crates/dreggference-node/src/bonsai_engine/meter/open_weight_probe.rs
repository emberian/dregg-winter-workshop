//! Offline costing only. No paid wire, nonce or entitlement is created here.
//! Per-projection OpenWeight checkpoints avoid the joint WHIR table size cap.
//! The model forward uses the real stapled integer path throughout.
use super::super::{
    forward_tokens_verifiable, pack_stapled_weight, stapled_projection, BonsaiModelState,
    BonsaiProjStats, BonsaiProjectionBackend, BonsaiPtq1Weight, InferenceError,
    SharedStapledWeightCache, VerifiableTokenMode,
};
use crate::paid_service::{config, PaidModel, REGISTERED};
use bonsai_model::four_russians_sumcheck::{
    eval_w_mle_point, fp_from_i128, fp_from_i64, prove_batched_prefill_four_russians_whir,
    prove_matmul_sumcheck_for_replay, verify_batched_prefill_four_russians_open_weight,
    verify_matmul_sumcheck_transcript_with_scales, ActivationBinding, ActivationOpening, B61Ext5,
    FourRussiansTranscript, PrefillProjection, ScaleTables, WeightAuth, WhirModelCheckpoint,
};
use std::{env, fs::File, path::PathBuf, time::Instant};

#[derive(Default, Debug)]
struct Cost {
    project_us: u128,
    prover_setup_us: u128,
    buyer_setup_us: u128,
    prove_us: u128,
    verify_us: u128,
    opened_bytes: usize,
    rejected: usize,
    registered_count: usize,
    registered_prove_us: u128,
    registered_verify_us: u128,
    registered_opening_bytes: usize,
    local_eval_us: u128,
}

struct Probe<'a> {
    cache: SharedStapledWeightCache,
    order: Vec<&'a BonsaiPtq1Weight>,
    idx: usize,
    compare_all: bool,
    local_only: bool,
    act_bits: u8,
    cost: Cost,
}

fn transcript(i: usize, w: &BonsaiPtq1Weight) -> FourRussiansTranscript {
    let mut tr = FourRussiansTranscript::new(b"dreggference/open-weight-cost-only/v1");
    tr.absorb_bytes(b"registration", &REGISTERED);
    tr.absorb_u64(b"index", i as u64);
    tr.absorb_bytes(b"layer_name", w.name.as_bytes());
    tr
}

impl BonsaiProjectionBackend for Probe<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }

    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats {
            projections: self.idx,
            ..Default::default()
        }
    }

    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        input: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let i = self.idx;
        assert_eq!(self.order[i].name, w.name);
        let (packed, root) = &self.cache[&w.name];
        let t = Instant::now();
        let actual = stapled_projection(packed, w, input, rows, self.act_bits)?;
        // Baseline uses the identical integer projection and sampled
        // execution regime, with no proof or activation serialization.
        if self.local_only {
            self.idx += 1;
            return Ok(actual.proved_out);
        }
        let x: Vec<_> = actual.x_i64.iter().copied().map(fp_from_i64).collect();
        let y: Vec<_> = actual.y_i128.iter().copied().map(fp_from_i128).collect();
        self.cost.project_us += t.elapsed().as_micros();

        let t = Instant::now();
        let prover = WhirModelCheckpoint::new(vec![packed.as_ref().clone()]).unwrap();
        self.cost.prover_setup_us += t.elapsed().as_micros();
        // Pack directly from the authenticated GGUF. Never source the buyer
        // checkpoint from the worker, its proof or the OuterLab71 row cache.
        let t = Instant::now();
        let buyer = WhirModelCheckpoint::new(vec![pack_stapled_weight(self.order[i])?]).unwrap();
        self.cost.buyer_setup_us += t.elapsed().as_micros();
        assert_eq!(buyer.open_weight_digest(), prover.open_weight_digest());

        let projection = PrefillProjection {
            matrix_idx: 0,
            t_tok: rows,
            x: &x,
            y: &y,
        };
        let tr = transcript(i, w);
        let mut pt = tr.clone();
        let t = Instant::now();
        let mut proof = prove_batched_prefill_four_russians_whir(
            &mut pt,
            &prover,
            &[projection],
            WeightAuth::OpenWeight,
            ActivationBinding::Opened,
        )
        .unwrap();
        let prove = t.elapsed().as_micros();
        assert_eq!(proof.weight_opening_bytes(), 0);
        assert_eq!(proof.projections.len(), 1);
        let ActivationOpening::Opened {
            x: opened_x,
            y: opened_y,
        } = &proof.activations
        else {
            panic!("missing activation openings")
        };
        assert!(opened_x.len() == 1 && opened_y.len() == 1 && opened_x[0] == x && opened_y[0] == y);
        assert_eq!(proof.projections[0].matrix_idx, 0);
        assert_eq!(proof.projections[0].t_tok, rows);
        let mut vt = tr.clone();
        // This production verifier calls eval_w_mle_point on the independent
        // packed matrix, after deriving its own Fiat-Shamir point.
        let t = Instant::now();
        verify_batched_prefill_four_russians_open_weight(&mut vt, &proof, &buyer).unwrap();
        let verify = t.elapsed().as_micros();
        assert_eq!(vt.digest(), pt.digest());
        self.cost.prove_us += prove;
        self.cost.verify_us += verify;
        self.cost.opened_bytes += proof.proof_bytes();
        eprintln!("open i={i} name={} n={} k={} rows={rows} prove_us={prove} verify_us={verify} opened_bytes={}",w.name,w.n,w.k,proof.proof_bytes());

        // Replace the verifier's own checkpoint with a different real
        // matrix of identical dimensions before touching the proof.
        if i == 1 {
            let other = self.order[2..]
                .iter()
                .find(|q| q.n == w.n && q.k == w.k)
                .unwrap();
            let wrong = WhirModelCheckpoint::new(vec![pack_stapled_weight(other)?]).unwrap();
            assert_ne!(wrong.open_weight_digest(), buyer.open_weight_digest());
            assert!(verify_batched_prefill_four_russians_open_weight(
                &mut tr.clone(),
                &proof,
                &wrong
            )
            .is_err());
        }
        // Mutation controls stay outside timing. A bad final evaluation can
        // already fail the end-of-sumcheck product before the weight check.
        proof.projections[0].eval_w = proof.projections[0].eval_w + B61Ext5::ONE;
        assert!(
            verify_batched_prefill_four_russians_open_weight(&mut tr.clone(), &proof, &buyer,)
                .is_err()
        );
        self.cost.rejected += 1;

        // Two trunk projections by default, or every projection when requested. OuterLab71 and OpenWeight use different
        // transcripts. Compare the exact same OuterLab71 claim at its verified point.
        if i < 2 || self.compare_all {
            let mut scales = ScaleTables::new();
            scales.insert_from_packed(buyer.matrix(0)).unwrap();
            let mut pt = tr.clone();
            let t = Instant::now();
            let mut pf =
                prove_matmul_sumcheck_for_replay(&mut pt, packed, *root, &x, y, rows).unwrap();
            let outerlab_prove = t.elapsed().as_micros();
            pf.x_vec = x;
            let mut vt = tr.clone();
            let t = Instant::now();
            let (_, rn, rk) =
                verify_matmul_sumcheck_transcript_with_scales(&mut vt, &pf, Some(&scales)).unwrap();
            let outerlab_verify = t.elapsed().as_micros();
            assert_eq!(pt.digest(), vt.digest());
            let t = Instant::now();
            let local = eval_w_mle_point(buyer.matrix(0), &rn, &rk);
            let local_eval = t.elapsed().as_micros();
            assert_eq!(pf.eval_w, local);
            self.cost.registered_count += 1;
            self.cost.registered_prove_us += outerlab_prove;
            self.cost.registered_verify_us += outerlab_verify;
            self.cost.local_eval_us += local_eval;
            self.cost.registered_opening_bytes += pf.weight_opening.wire_bytes();
            pf.eval_w = pf.eval_w + B61Ext5::ONE;
            assert_ne!(pf.eval_w, local);
            assert!(verify_matmul_sumcheck_transcript_with_scales(
                &mut tr.clone(),
                &pf,
                Some(&scales),
            )
            .is_err());
            eprintln!("Standard128 i={i} prove_us={outerlab_prove} verify_us={outerlab_verify} local_eval_us={local_eval} weight_opening_bytes={}",pf.weight_opening.wire_bytes());
        }
        self.idx += 1;
        Ok(actual.proved_out)
    }
}

#[test]
#[ignore = "requires pinned 2B GGUF and checked worker rows"]
fn registered_open_weight_probe() {
    dark_3pc_core::par::set_num_threads(2);
    let model_path = PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let rows = File::open(env::var_os("DREGG_OPEN_CACHE").unwrap()).unwrap();
    let t = Instant::now();
    let model = PaidModel::load(&model_path).unwrap().into_weights();
    let order = model.worker_weights(false, true);
    assert_eq!(order.len(), 97);
    eprintln!("authenticated GGUF load_us={}", t.elapsed().as_micros());
    let t = Instant::now();
    let (cache, rebuilt) =
        super::weight_cache::load_or_build(&order, REGISTERED, Ok(rows)).unwrap();
    assert!(!rebuilt, "expected checked worker rows");
    eprintln!("restore_us={}", t.elapsed().as_micros());
    let cfg = config();
    let mut probe = Probe {
        cache,
        order,
        idx: 0,
        local_only: false,
        compare_all: env::var("DREGG_OPEN_FULL").as_deref() == Ok("1"),
        act_bits: cfg.act_bits,
        cost: Cost::default(),
    };
    let mut state = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
    let (_, logits, _, digest) = forward_tokens_verifiable(
        &model,
        &mut probe,
        &mut state,
        &[760, 314],
        VerifiableTokenMode::ChunkBuf,
        true,
        None,
    )
    .unwrap();
    assert_eq!(probe.idx, 97);
    assert_eq!(probe.cost.rejected, 97);
    assert_eq!(
        probe.cost.registered_count,
        if probe.compare_all { 97 } else { 2 }
    );
    assert_eq!(logits.len(), model.config.vocab_size);
    eprintln!("open totals {:?} logit_digest={digest:02x?}", probe.cost);
    // Fresh sequence state each time. Only immutable registration and
    // packing are warm. The baseline has the whole model locally.
    probe.local_only = true;
    for pass in 0..3 {
        probe.idx = 0;
        let t = Instant::now();
        let mut local_state = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
        let (_, local, _, local_digest) = forward_tokens_verifiable(
            &model,
            &mut probe,
            &mut local_state,
            &[760, 314],
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )
        .unwrap();
        let elapsed = t.elapsed().as_micros();
        assert_eq!(probe.idx, 97);
        assert!(logits
            .iter()
            .map(|x| x.to_bits())
            .eq(local.iter().map(|x| x.to_bits())));
        assert_eq!(digest, local_digest);
        eprintln!(
            "local pass={pass} forward_us={elapsed} matched_logits={}",
            local.len()
        );
    }
}

#[cfg(test)]
mod cohort;
