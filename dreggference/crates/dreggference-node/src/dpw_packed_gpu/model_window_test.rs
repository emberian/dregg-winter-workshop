// CPU loopback with production cryptographic parameters and the registered
// public GGUF. Use an ephemeral cache, never a live purchase's cache or keys.
use super::*;
use crate::bonsai_engine::{
    forward_tokens_verifiable, BonsaiGgufModel, BonsaiModelState, VerifiableTokenMode,
};
use crate::dsketch::{build_dsketch_from_loaded, DsketchBuildSpec};
use crate::paid_service::{config, r1_group::evidence::GroupEvidence, PaidModel};
use crate::verifiable_math::sample_verifiable_token;

struct Audit<'a> {
    client: Option<&'a mut DpwPackedGpuClient>,
    evidence: Vec<GroupEvidence>,
    calls: usize,
}
impl BonsaiProjectionBackend for Audit<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        if let Some(c) = self.client.as_mut() {
            c.begin_step(rows)?;
        }
        Ok(())
    }
    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        let expected = weight.apply_col_quant_rows(x, rows, ScaleQuantMode::ColMaxNorm7, 10)?;
        let Some(c) = self.client.as_mut() else {
            return Ok(expected);
        };
        let y = c.project_rotated(weight, x, rows)?;
        assert!(
            y.iter()
                .map(|v| v.to_bits())
                .eq(expected.iter().map(|v| v.to_bits())),
            "{}",
            weight.name
        );
        let (receipt, payment) = c.take_verified_projection().unwrap();
        self.evidence[self.calls / 24]
            .push(receipt, payment)
            .unwrap();
        self.calls += 1;
        if self.calls % 24 == 0 {
            eprintln!("window projections {}", self.calls);
        }
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        self.client
            .as_ref()
            .map(|c| BonsaiProjectionBackend::stats(&**c))
            .unwrap_or_default()
    }
}

fn step(
    model: &BonsaiGgufModel,
    state: &mut BonsaiModelState,
    backend: &mut Audit<'_>,
    ids: &[u32],
) -> u32 {
    let (_, logits, _, _) = forward_tokens_verifiable(
        model,
        backend,
        state,
        ids,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some((ScaleQuantMode::ColMaxNorm7, 10)),
    )
    .unwrap();
    sample_verifiable_token(&logits, &[0; 32], 0, 0)
}

#[test]
#[ignore = "set DREGG_R1_MODEL to the registered 2B GGUF; full CPU setup and 96 signed projections"]
fn registered_r1_window() {
    let model = PaidModel::load(&PathBuf::from(std::env::var_os("DREGG_R1_MODEL").unwrap()))
        .unwrap()
        .into_weights();
    let weights = model.trunk_only_weights();
    assert_eq!(weights.len(), 96);
    let run = config();
    let params = run.stream_params();
    let spec = DsketchBuildSpec {
        params,
        crs: run.crs_seed,
        packed_rows: 1,
        tensors: weights
            .iter()
            .enumerate()
            .map(|(i, w)| (w.name.clone(), i as u64))
            .collect(),
    };
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("packed");
    let key = SketchMacKey::create(&dir.path().join("mac")).unwrap();
    let start = std::time::Instant::now();
    let report = build_dsketch_from_loaded(
        &model,
        &path,
        &key,
        &spec,
        &SeedSource::OsEntropy,
        None,
        false,
        Some(dir.path()),
    )
    .unwrap();
    eprintln!(
        "cache build {:?} bytes={}",
        start.elapsed(),
        report.file_bytes
    );
    let mut reader = DsketchReader::open(&path, &key).unwrap();
    let start = std::time::Instant::now();
    let mut prior = 0;
    let mut peak = 0;
    for w in &weights {
        let record = reader.load_packed(&w.name).unwrap();
        let bytes = record.decoded_residue_bytes();
        prior += bytes;
        peak = peak.max(bytes);
    }
    let scales = weights.iter().map(|w| w.n * 4).sum::<usize>();
    eprintln!(
        "record pass {:?} decoded={prior} peak={peak} scales={scales} pins={}",
        start.elapsed(),
        weights.len() * 32
    );
    let worker = [0x61; 57];
    let sk = Ed448SigningKey::from_seed(worker);
    let pk = sk.verifying_key().0;
    let pq = crate::receipt_pq::ReceiptPqKey::from_ed448(&sk).pk_hash();
    let channel = [0x77; 32];
    let cfg = DpwPackedGpuConfig {
        params,
        crs_seed: run.crs_seed,
        packed_rows: 1,
        expected_mldsa44_pk_hash: Some(pq),
        qauth: Some(DpwPackedQAuthConfig {
            channel,
            model_id: 1,
            fee_per_query: 0,
            client_ed448_sk: Ed448SigningKey::from_seed([0x72; 57]),
            current_slot: 5000,
            max_slot_skew: 64,
        }),
        ..Default::default()
    };
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let registerable = weights
        .iter()
        .map(|w| (w.name.clone(), w.to_col_max_norm7_int_weight().unwrap()))
        .collect();
    let peer = mock_dpw_packed_worker_multi(
        listener,
        worker,
        BTreeMap::new(),
        registerable,
        params,
        run.crs_seed,
        false,
    );
    let mut client = DpwPackedGpuClient::connect_pinned(&addr.to_string(), pk, cfg).unwrap();
    client.load_dsketch(&path, &key).unwrap();
    let start = std::time::Instant::now();
    let registered = client
        .register_cached_ptq1_batch(&weights, 0, dir.path(), 16)
        .unwrap();
    assert_eq!(registered.len(), 96);
    assert!(registered.iter().all(|(_, hit)| *hit));
    assert!(client
        .groups
        .values()
        .all(|g| matches!(g.verifier, RegisteredVerifier::Indexed { .. })));
    eprintln!("warm registration {:?}", start.elapsed());
    let mut state = BonsaiModelState::new_for_model(&model, run.try_chunk_buf_config().unwrap());
    let first = step(
        &model,
        &mut state,
        &mut Audit {
            client: None,
            evidence: vec![],
            calls: 0,
        },
        &[760, 6511, 314, 9338, 369],
    );
    let mut audit = Audit {
        client: Some(&mut client),
        evidence: (0..4)
            .map(|j| GroupEvidence::new(channel, pk, pq, 24 * j).unwrap())
            .collect(),
        calls: 0,
    };
    let start = std::time::Instant::now();
    let next = step(&model, &mut state, &mut audit, &[first]);
    assert_eq!((first, next), (11751, 13));
    assert_eq!(audit.calls, 96);
    for group in audit.evidence {
        assert_eq!(group.finish().unwrap().records().len(), 24);
    }
    assert_eq!(client.stats().dsketch_projection_reads, 96);
    assert_eq!(client.stats().dsketch_largest_projection_bytes, peak);
    assert_eq!(client.stats().packed_queries, 96);
    eprintln!("96 audited projections {:?}, next={next}", start.elapsed());
    drop(client);
    assert_eq!(peer.join().unwrap().pack_count, 96);
}
