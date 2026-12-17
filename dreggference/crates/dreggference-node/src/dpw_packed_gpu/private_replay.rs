//! Cold read of an R1 response. An owner checkpoint authorizes a read of
//! signed bytes, never a fresh submission or a tick. The query and KSK are
//! reconstructed locally. Neither the connection nor a sketch file survives.
use super::*;
use dark_pouw::stream_reinspire::PackedR1Opening;
use zeroize::Zeroizing;

type Before = dyn FnMut(u64, &[u8; 32], &[u8; 32], &[u8]) -> Result<(), InferenceError> + Send;
type After = dyn FnMut(u64, &[u8], &[u8]) -> Result<(), InferenceError> + Send;

pub(super) struct Hooks {
    before: Box<Before>,
    after: Box<After>,
    session: Option<(Digest, Zeroizing<Digest>)>,
}

// One encrypted pass over the 96 ordered matrices of the registered trunk.
fn matrix(seq: u64) -> Result<u32, InferenceError> {
    Ok((seq
        .checked_sub(1)
        .ok_or_else(|| client_err("missing R1 sequence"))?
        % 96) as u32)
}

fn profile(cfg: &DpwPackedGpuConfig) -> Result<(), InferenceError> {
    let paid = crate::paid_service::config();
    if cfg.params != paid.stream_params()
        || cfg.crs_seed != paid.crs_seed
        || cfg.packed_rows != 1
        || cfg.prestage_next_session
        || cfg.act_bits != 10
        || cfg.scale_mode != ScaleQuantMode::ColMaxNorm7
        || !cfg
            .qauth
            .as_ref()
            .is_some_and(|q| q.fee_per_query == 0 && q.model_id == 1 && q.max_slot_skew == 64)
    {
        return Err(client_err("owner recovery requires the paid R1 profile"));
    }
    Ok(())
}

// Same DWW/R1/REQUEST/v1 identity as the pre-dispatch custody record.
fn identity(auth: &[u8], query: &[u8], ksk: &[u8]) -> Digest {
    let mut hash = Sha256::new();
    hash.update(b"DWW/R1/REQUEST/v1");
    for field in [auth, query, ksk] {
        hash.update(
            u32::try_from(field.len())
                .expect("bounded R1 field")
                .to_le_bytes(),
        );
        hash.update(field);
    }
    hash.finalize().into()
}

impl DpwPackedGpuClient {
    /// Install once before the first step. Each group boundary first calls
    /// `before(sequence, private_key, request_sha256, qauth)`. The callback
    /// is the owner's persistence barrier. Keep the 32-byte secret in an
    /// encrypted owner-only record. It covers the whole token session.
    ///
    /// `after(sequence, full_receipt, response)` runs after both worker
    /// signatures are checked, before the sketch or decryption. Persist
    /// exactly one such arrival under the matching request. Arrival alone
    /// establishes neither a verified result nor authority to spend.
    pub fn set_recovery_hooks(
        &mut self,
        before: impl FnMut(u64, &[u8; 32], &[u8; 32], &[u8]) -> Result<(), InferenceError>
            + Send
            + 'static,
        after: impl FnMut(u64, &[u8], &[u8]) -> Result<(), InferenceError> + Send + 'static,
    ) -> Result<(), InferenceError> {
        profile(&self.cfg)?;
        if self.recovery.is_some()
            || self.active_prestaged.is_some()
            || self.next_prestaged.is_some()
        {
            return Err(client_err(
                "R1 recovery must be installed before the first step",
            ));
        }
        self.recovery = Some(Hooks {
            before: Box::new(before),
            after: Box::new(after),
            session: None,
        });
        Ok(())
    }
}

impl Hooks {
    pub(super) fn start(
        &mut self,
        cfg: &DpwPackedGpuConfig,
        rows: usize,
    ) -> Result<StreamSession, InferenceError> {
        profile(cfg)?;
        if rows != 1 {
            return Err(client_err("R1 recovery expects one row"));
        }
        let (session, key) = StreamSession::new_recoverable_single(&cfg.params, &cfg.crs_seed)?;
        let root = session
            .packed_ksk_root()
            .ok_or_else(|| client_err("missing R1 key commitment"))?;
        self.session = Some((root, key));
        Ok(session)
    }

    pub(super) fn pending(
        &mut self,
        auth: &WorkerQueryAuth,
        session: &StreamSession,
        query: &[u8],
        layer: u64,
    ) -> Result<(), InferenceError> {
        if layer != u64::from(matrix(auth.seq)?) {
            return Err(client_err("R1 order changed"));
        }
        if auth.seq % 24 != 0 {
            return Ok(());
        }
        let (root, key) = self
            .session
            .as_ref()
            .ok_or_else(|| client_err("no R1 session for recovery"))?;
        if *root != auth.ksk_root {
            return Err(client_err("unexpected R1 session"));
        }
        let upload = session
            .upload()
            .first()
            .ok_or_else(|| client_err("missing staged R1 upload"))?;
        let qauth = auth.to_bytes();
        let digest = identity(&qauth, query, &upload.to_bytes(session.params()));
        (self.before)(auth.seq, key, &digest, &qauth)
    }

    pub(super) fn arrived(
        &mut self,
        seq: u64,
        receipt: &WorkerStreamReceipt,
        response: &[u8],
    ) -> Result<(), InferenceError> {
        if seq % 24 == 0 {
            (self.after)(seq, &receipt.to_bytes(), response)?;
        }
        Ok(())
    }
}

/// Public bindings from an authenticated owner checkpoint. The slot is the
/// original receipt observation, not the time the holder comes back online.
pub struct R1Pins {
    pub request_sha256: [u8; 32],
    pub channel: [u8; 32],
    pub worker_ed448: [u8; 57],
    pub mldsa44_pin: [u8; 32],
    pub seq: u64,
    pub observed_slot: u64,
    pub expiry_slot: u64,
}

/// Reopen one signed projection at an owner-pinned group boundary. The
/// caller must authenticate the model, prompt and decoder prefix: the
/// encrypted query commits to the quantized input, not its floating scale.
/// The fresh sketch replaces the live scratch file. No key or record from
/// this operation can authorize a payment.
pub fn recover_projection(
    key: &[u8; 32],
    pins: &R1Pins,
    qauth: &[u8],
    receipt: &[u8],
    response: &[u8],
    weight: &BonsaiPtq1Weight,
    x_rot: &[f32],
) -> Result<Vec<f32>, InferenceError> {
    let idx = matrix(pins.seq)?;
    if pins.seq % 24 != 0
        || pins.observed_slot >= pins.expiry_slot
        || x_rot.len() != weight.k
        || weight.k == 0
        || weight.n == 0
        || x_rot.iter().any(|x| !x.is_finite())
    {
        return Err(client_err("invalid R1 recovery point"));
    }
    let auth = WorkerQueryAuth::from_bytes(qauth).ok_or_else(|| client_err("invalid R1 QAUTH"))?;
    if auth.seq != pins.seq
        || auth.channel != pins.channel
        || auth.fee != 0
        || auth.min_slot > pins.observed_slot
        || auth.to_bytes() != qauth
        || !auth.verify()
    {
        return Err(client_err("R1 authorization differs from selected order"));
    }
    let signed = WorkerStreamReceipt::from_bytes(receipt)
        .ok_or_else(|| client_err("invalid full R1 receipt"))?;
    if signed.issued_slot >= pins.expiry_slot || signed.to_bytes() != receipt {
        return Err(client_err("invalid R1 receipt time or encoding"));
    }
    let outputs = u32::try_from(weight.n).map_err(|_| client_err("R1 projection too large"))?;
    if response.len() < 40
        || response[..4] != 1u32.to_le_bytes()
        || response[4..8] != outputs.to_le_bytes()
    {
        return Err(client_err("unexpected R1 response shape"));
    }
    let answer = PackedStreamResponse::from_bytes(response)
        .ok_or_else(|| client_err("invalid packed R1 response"))?;
    if answer.to_bytes() != response {
        return Err(client_err("noncanonical R1 response"));
    }
    let expected = ReceiptExpectation {
        expected_worker_pk: pins.worker_ed448,
        expected_model_id: 1,
        expected_matrix_idx: idx,
        expected_m_rows: 1,
        non_zero_mldsa44_pin: pins.mldsa44_pin,
        max_slot_skew: 64,
    };
    VerifiedReceipt::verify(
        &signed,
        expected,
        &auth,
        &answer,
        &SlotClock::manual(pins.observed_slot),
    )
    .map_err(|e| client_err(e.to_string()))?;
    let cfg = crate::paid_service::config();
    let params = cfg.stream_params();
    let iw = weight.to_col_max_norm7_int_weight()?;
    let cols = default_packed_block_cols(params.n, weight.k, 1)
        .ok_or_else(|| client_err("invalid R1 geometry"))?;
    let (server, mask, sketch) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
        &params,
        &cfg.crs_seed,
        u64::from(idx),
        &iw,
        1,
        cols,
        &SeedSource::OsEntropy,
    )?;
    let activation = quantize_activations_absmax(x_rot, 1, weight.k, 10)?;
    let (limit, count, base) =
        public_balanced_radix_plan_i16(&server.public.base, activation.q_max)?;
    if count != 1 {
        return Err(client_err("R1 recovery requires one fused limb"));
    }
    let limb = Zeroizing::new(split_balanced_radix_i16(
        &activation.data,
        1,
        weight.k,
        limit,
        count,
        base,
    )?);
    let opening = PackedR1Opening {
        activation: &limb,
        query_root: auth.query_root,
        ksk_root: auth.ksk_root,
        response: &answer,
        layer: &server.public,
        mask: &mask,
        sketch: &sketch,
    };
    let integers = Zeroizing::new(
        opening
            .reopen(key, |query, upload| {
                identity(qauth, &query.to_bytes(), &upload.to_bytes(&params)) == pins.request_sha256
            })
            .map_err(InferenceError::StreamRejected)?,
    );
    // Match the live client's rounding, including the original f64
    // intermediates. Return decrypted values, never the reference buffer.
    let scale = f64::from(activation.act_scales[0]);
    let out: Vec<f32> = integers
        .iter()
        .zip(&iw.col_scale)
        .map(|(&v, &cs)| (v as f64 * scale * f64::from(cs)) as f32)
        .collect();
    let local =
        Zeroizing::new(weight.apply_col_quant_rows(x_rot, 1, ScaleQuantMode::ColMaxNorm7, 10)?);
    if out.len() != weight.n
        || out.len() != local.len()
        || out
            .iter()
            .zip(local.iter())
            .any(|(x, y)| x.to_bits() != y.to_bits())
    {
        return Err(client_err("decrypted projection differs from local matrix"));
    }
    Ok(out)
}
