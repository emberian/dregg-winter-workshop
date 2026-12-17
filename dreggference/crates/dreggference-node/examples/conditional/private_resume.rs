//! Resume one outstanding encrypted answer. The recovery secret covers
//! the entire original R1 session. Keep it in owner custody. The resume
//! command has no signer, lease opening, transport or voucher authority.
//!
//! The owner pins the exact query capsule *before* dispatch. Native
//! callers provide a private directory separate from the worker and
//! payment journal. The browser seals this in its unlocked vault.
use super::*;
use dreggference_wire::receipt::sha256;
use private_replay::{recover_projection, R1Pins};

const QUERY: &[u8; 8] = b"DRGPRV01";
const ANSWER: &[u8; 8] = b"DRGANS01";
const QAUTH: usize = 291;
const RECEIPT: usize = 4135;
const QUERY_SIZE: usize = 8 + 32 + 8 + 32 + 32 + 8 + 57 + 32 + QAUTH + 32;
const LIMIT: usize = 2 << 20;

// Quantization can erase a difference in clear scale. The authenticated
// owner checkpoint covers the exact float inputs and every earlier decoded
// output. No activation is stored. The final frame is X96, before dispatch.
fn frame(previous: &[u8; 32], kind: u8, seq: u64, values: &[f32]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(b"DWW/R1/TRACE/v1");
    h.update(previous);
    h.update([kind]);
    h.update(seq.to_le_bytes());
    h.update((values.len() as u64).to_le_bytes());
    for v in values {
        h.update(v.to_bits().to_le_bytes());
    }
    h.finalize().into()
}

#[derive(Clone)]
pub(super) struct Trace(std::sync::Arc<std::sync::Mutex<[u8; 32]>>);
impl Trace {
    fn lock(&self) -> std::result::Result<std::sync::MutexGuard<'_, [u8; 32]>, InferenceError> {
        self.0
            .lock()
            .map_err(|_| InferenceError::Gguf("lost private trace".into()))
    }
    pub(super) fn input(&self, seq: u64, x: &[f32]) -> std::result::Result<(), InferenceError> {
        let mut h = self.lock()?;
        *h = frame(&h, b'X', seq, x);
        Ok(())
    }
    pub(super) fn output(&self, seq: u64, y: &[f32]) -> std::result::Result<(), InferenceError> {
        let mut h = self.lock()?;
        *h = frame(&h, b'Y', seq, y);
        Ok(())
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn store(dir: &Path, name: &str, bytes: &[u8]) -> io::Result<()> {
    let owner = fs::symlink_metadata(dir)?;
    if !owner.is_dir() || owner.mode() & 0o077 != 0 || owner.uid() != unsafe { libc::geteuid() } {
        return Err(io::Error::other("expected a private owner directory"));
    }
    let mut staged = tempfile::NamedTempFile::new_in(dir)?;
    staged.write_all(bytes)?;
    staged.as_file().sync_all()?;
    staged.persist_noclobber(dir.join(name))?;
    fs::File::open(dir)?.sync_all()
}

pub(super) fn install(
    client: &mut DpwPackedGpuClient,
    lease: &Lease,
    prompt: &[u32],
    worker: [u8; 57],
    pq: [u8; 32],
) -> Result<Trace> {
    let channel = lease.leaf;
    let expiry = lease.payer.terms().expiry_slot;
    let trace = Trace(std::sync::Arc::new(std::sync::Mutex::new(
        stapled_prompt_digest_for_tokens(prompt),
    )));
    let capture = trace.clone();
    #[cfg(not(target_arch = "wasm32"))]
    let dir = PathBuf::from(env::var_os("DWW_PRIVATE_DIR").ok_or("missing DWW_PRIVATE_DIR")?);
    #[cfg(not(target_arch = "wasm32"))]
    let answer_dir = dir.clone();

    client.set_recovery_hooks(
        move |seq, key, request, qauth| {
            if seq != PROJECTIONS {
                return Ok(());
            }
            if qauth.len() != QAUTH {
                return Err(InferenceError::Gguf("wrong signed query size".into()));
            }
            let mut data = Zeroizing::new(Vec::with_capacity(QUERY_SIZE));
            let prefix = *capture.lock()?;
            for part in [
                QUERY.as_slice(),
                &channel,
                &seq.to_le_bytes(),
                &prefix,
                request,
                &expiry.to_le_bytes(),
                &worker,
                &pq,
                qauth,
                key,
            ] {
                data.extend_from_slice(part);
            }
            #[cfg(target_arch = "wasm32")]
            crate::save_query(&data).map_err(InferenceError::Gguf)?;
            #[cfg(not(target_arch = "wasm32"))]
            store(&dir, "query", &data).map_err(|e| InferenceError::Gguf(e.to_string()))?;
            Ok(())
        },
        move |seq, receipt, response| {
            if seq != PROJECTIONS {
                return Ok(());
            }
            if receipt.len() != RECEIPT
                || response.is_empty()
                || response.len() > LIMIT - RECEIPT - 8
            {
                return Err(InferenceError::Gguf("wrong final receipt size".into()));
            }
            let data = [ANSWER.as_slice(), receipt, response].concat();
            #[cfg(target_arch = "wasm32")]
            crate::save_reply(&data).map_err(InferenceError::Gguf)?;
            #[cfg(not(target_arch = "wasm32"))]
            store(&answer_dir, "reply", &data).map_err(|e| InferenceError::Gguf(e.to_string()))?;
            Ok(())
        },
    )?;
    Ok(trace)
}

// This backend cannot open a connection or release payment. The first
// 95 activations are computed from the owner's prompt and pinned model.
// The last projection MUST consume the original authenticated answer.
struct Returning<'a> {
    trace: [u8; 32],
    committed: [u8; 32],
    pins: R1Pins,
    key: &'a [u8; 32],
    qauth: &'a [u8],
    receipt: &'a [u8],
    response: &'a [u8],
    count: u64,
}
impl BonsaiProjectionBackend for Returning<'_> {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> std::result::Result<(), InferenceError> {
        Ok(())
    }
    fn begin_step(&mut self, rows: usize) -> std::result::Result<(), InferenceError> {
        if rows != 1 || self.count != 0 {
            return Err(InferenceError::Gguf("not the pending step".into()));
        }
        Ok(())
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> std::result::Result<Vec<f32>, InferenceError> {
        if rows != 1 || self.count >= PROJECTIONS {
            return Err(InferenceError::Gguf("unexpected R1 boundary".into()));
        }
        self.count += 1;
        self.trace = frame(&self.trace, b'X', self.count, x);
        if self.count == self.pins.seq {
            if self.trace != self.committed {
                return Err(InferenceError::Gguf(
                    "prompt or private projection history differs from the original buyer".into(),
                ));
            }
            recover_projection(
                self.key,
                &self.pins,
                self.qauth,
                self.receipt,
                self.response,
                w,
                x,
            )
        } else {
            let y = w.apply_col_quant_rows(x, rows, MODE, 10)?;
            self.trace = frame(&self.trace, b'Y', self.count, &y);
            Ok(y)
        }
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn load(dir: &Path, name: &str, limit: usize) -> Result<Zeroizing<Vec<u8>>> {
    let mut data = Zeroizing::new(Vec::with_capacity(limit + 1));
    let file = fs::File::open(dir.join(name))?;
    file.take(limit as u64 + 1).read_to_end(&mut data)?;
    if data.len() > limit {
        return Err("oversized private record".into());
    }
    Ok(data)
}

pub(super) fn resume(model: &BonsaiGgufModel, prompt: &[u32], dir: &Path) -> Result<()> {
    let query = load(dir, "query", QUERY_SIZE)?;
    let pin_digest = pin::<32>("DWW_RESUME_PIN")?;
    if query.len() != QUERY_SIZE || sha256(&[&query]) != pin_digest {
        return Err("not the retained private query".into());
    }
    let mut fields = query.as_slice();
    if read_fixed::<8>(&mut fields)? != *QUERY {
        return Err("unknown recovery profile".into());
    }
    let channel = read_fixed::<32>(&mut fields)?;
    let seq = u64::from_le_bytes(read_fixed(&mut fields)?);
    let committed = read_fixed::<32>(&mut fields)?;
    let request_sha256 = read_fixed::<32>(&mut fields)?;
    let expiry_slot = u64::from_le_bytes(read_fixed(&mut fields)?);
    let worker_ed448 = read_fixed::<57>(&mut fields)?;
    let mldsa44_pin = read_fixed::<32>(&mut fields)?;
    let qauth = read_fixed::<QAUTH>(&mut fields)?;
    let key: &[u8; 32] = fields.try_into()?;
    let observed_slot = u64::from_le_bytes(qauth[104..112].try_into()?);
    if channel != pin::<32>("DWW_RESUME_CHANNEL")?
        || seq != PROJECTIONS
        || seq != env::var("DWW_RESUME_SEQ")?.parse::<u64>()?
        || worker_ed448 != pin::<57>("DPW_WORKER_ED448_PK")?
        || mldsa44_pin != pin::<32>("DPW_WORKER_MLDSA44_HASH")?
        || observed_slot >= expiry_slot
    {
        return Err("different private order or worker".into());
    }
    let reply = load(dir, "reply", LIMIT)?;
    if !reply.starts_with(ANSWER)
        || reply.len() <= 8 + RECEIPT
        || sha256(&[&reply]) != pin::<32>("DWW_RESUME_REPLY_PIN")?
    {
        return Err("different or incomplete signed reply".into());
    }
    let (receipt, response) = reply[8..].split_at(RECEIPT);
    let mut replay = Returning {
        trace: stapled_prompt_digest_for_tokens(prompt),
        committed,
        pins: R1Pins {
            channel,
            seq,
            observed_slot,
            expiry_slot,
            worker_ed448,
            mldsa44_pin,
            request_sha256,
        },
        key,
        qauth: &qauth,
        receipt,
        response,
        count: 0,
    };
    let mut decoder = Decoder::prefill(model, &mut Generation::default(), prompt)?;
    let mut reference = decoder.clone();
    let token = [decoder
        .transcript
        .passes
        .last()
        .ok_or("missing prefill")?
        .token_id];
    decoder.step(model, &mut replay, &token)?;
    if replay.count != seq {
        return Err("encrypted answer was never consumed".into());
    }
    reference.step(model, &mut Generation::default(), &token)?;
    if decoder.transcript != reference.transcript {
        return Err("resumed decoder transcript mismatch".into());
    }
    decoder.transcript.verify()?;
    let record = Prefix::create(model, prompt, &decoder.transcript, 1, 1, channel, [0; 32])?;
    let receipt_digest = sha256(&[b"DRGCHN/SRCPT/v2", &receipt[..289]]);
    println!(
        "{}",
        serde_json::json!({"tokens":record.tokens,"text":record.text,"channel":hex(&channel),
        "seq":seq,"receipt_digest":hex(&receipt_digest),"request_sha256":hex(&request_sha256),
        "tip":hex(&record.tip),"query_pin":hex(&pin_digest)})
    );
    Ok(())
}
