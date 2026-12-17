//! The parent sends the channel opening over a private pipe and supplies
//! the public funding snapshot. The worker independently opens the expected note.
use super::{config, model, QUOTE, TEMP};
use dreggference_node::bonsai_engine::{
    meter::{GenerationHandoff, VrfServerCommitment, WorkerJournal, WorkerMeter},
    STAPLED_REPLAY_MAGIC,
};
use dreggference_wire::{
    pool5_payword::Pool5PayWordChannelTerms,
    tab_voucher::{TabTickFrame, TAB_TICK_WIRE_BYTES as FRAME},
};
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use std::{
    env,
    io::{self, Read, Write},
    path::Path,
    process::{Child, Command, Stdio},
};

// Fixed-width requests except a bounded continuation. Replies echo the opcode
// followed by a little-endian u32 length and payload. Refusals carry no data.
const MAGIC: &[u8; 8] = b"DRGINFR2";
const OPEN: u8 = 1;
const OFFER: u8 = 2;
const RESPOND: u8 = 3;
const ACK: u8 = 4;
const VOUCHER: u8 = 5;
const PENDING: u8 = 6;
const REFUSED: u8 = 255;
const HANDOFF: u8 = 7;
// A handoff includes at most 255 token IDs, five digests and a short header.
// Reject oversized lengths before allocating or reading the payload.
const MAX_HANDOFF: usize = 2048;
// The local four-layer model's compact proofs are under 2 MiB.
fn limit() -> usize {
    (if model::real() { 64 } else { 4 }) * 1024 * 1024
}

fn read<const N: usize>(input: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn pipe_error(err: io::Error) -> String {
    format!("worker pipe: {}", err.kind())
}

pub struct Worker {
    child: Child,
}

impl Worker {
    /// The fixture operator number selects local test custody. Never send a
    /// real PRF secret via argv. The opening itself uses the private pipe.
    #[allow(clippy::too_many_arguments)]
    pub fn start(
        path: &Path,
        scope: [u8; 32],
        leaf: [u8; 32],
        terms: Pool5PayWordChannelTerms,
        secret: &[u8; 32],
        salt: [u8; 24],
        operator_prf: u8,
        expected: Option<u32>,
    ) -> Result<Self, String> {
        if !matches!(operator_prf, 43 | 44) {
            return Err("unknown worker fixture identity".into());
        }
        let child = Command::new(env::current_exe().map_err(pipe_error)?)
            .arg("--worker")
            .arg(path)
            .arg(operator_prf.to_string())
            .env_clear()
            .envs(env::var_os(model::PATH).map(|path| (model::PATH, path)))
            .envs(env::var_os("DREGG_INFERENCE_CENSUS").map(|v| ("DREGG_INFERENCE_CENSUS", v)))
            .env("DSIG_THREADS", "2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(pipe_error)?;
        let mut worker = Self { child };
        let mut init = MAGIC.to_vec();
        init.extend_from_slice(&scope);
        init.extend_from_slice(&leaf);
        init.extend_from_slice(secret);
        init.extend_from_slice(&salt);
        init.extend_from_slice(&terms.pay_root);
        init.extend_from_slice(&terms.max_ticks.to_le_bytes());
        init.extend_from_slice(&terms.unit_price.to_le_bytes());
        init.extend_from_slice(&terms.expiry_slot.to_le_bytes());
        init.extend_from_slice(&terms.payee_owner_root);
        init.extend_from_slice(&terms.payer_refund_owner_root);
        init.push(u8::from(expected.is_some()));
        init.extend_from_slice(&expected.unwrap_or(0).to_le_bytes());
        worker.call(OPEN, &init)?;
        Ok(worker)
    }

    pub fn pid(&self) -> u32 {
        self.child.id()
    }

    fn call(&mut self, op: u8, payload: &[u8]) -> Result<Vec<u8>, String> {
        if op == OFFER {
            super::http::preparing();
        }
        if op == RESPOND {
            super::http::proving();
        }
        let tx = self.child.stdin.as_mut().ok_or("worker pipe closed")?;
        tx.write_all(&[op]).map_err(pipe_error)?;
        tx.write_all(payload).map_err(pipe_error)?;
        tx.flush().map_err(pipe_error)?;
        // A deadlocked child must not strand every action on the local
        // controller. Kill only this lease's worker to unblock its pipe.
        let budget = if model::real() && matches!(op, OFFER | RESPOND) {
            1800
        } else {
            120
        };
        let mut rx = self.child.stdout.take().ok_or("worker pipe closed")?;
        let result = std::thread::scope(|scope| {
            let (tx, result) = std::sync::mpsc::sync_channel(1);
            let reader = &mut rx;
            scope.spawn(move || {
                let _ = tx.send(Self::read_reply(reader, op));
            });
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(budget);
            loop {
                match result.recv_timeout(std::time::Duration::from_millis(100)) {
                    Ok(reply) => break reply,
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout)
                        if std::time::Instant::now() < deadline && !super::http::stopping() =>
                    {
                        continue
                    }
                    Err(_) => {
                        let _ = self.child.kill();
                        let reason = if super::http::stopping() {
                            "Worker stopped during the proof."
                        } else {
                            "Worker timed out."
                        };
                        break Err(format!("{reason} Resume to finish the same request."));
                    }
                }
            }
        });
        self.child.stdout = Some(rx);
        result
    }

    fn read_reply(rx: &mut impl Read, op: u8) -> Result<Vec<u8>, String> {
        let [reply] = read(rx).map_err(pipe_error)?;
        let len = u32::from_le_bytes(read(rx).map_err(pipe_error)?) as usize;
        if reply == REFUSED && len == 0 {
            return Err(match op {
                OPEN => "worker rejected funding or journal",
                OFFER => "worker cannot offer another pass",
                RESPOND => "worker rejected the inference step",
                ACK => "worker rejected payment",
                HANDOFF => "worker rejected handoff",
                _ => "worker has no verified payment",
            }
            .into());
        }
        let valid = match op {
            OPEN | ACK | HANDOFF => len == 0,
            OFFER => len == 32,
            RESPOND | PENDING => (8..=limit()).contains(&len),
            VOUCHER => len == FRAME,
            _ => false,
        };
        if reply != op || !valid {
            return Err("invalid worker reply header".into());
        }
        let mut bytes = vec![0; len];
        rx.read_exact(&mut bytes).map_err(pipe_error)?;
        if matches!(op, RESPOND | PENDING) && !bytes.starts_with(STAPLED_REPLAY_MAGIC) {
            return Err("expected compact Bonsai proof".into());
        }
        Ok(bytes)
    }

    /// The caller supplies a controller-authenticated pin independently of
    /// the packet. Forward only the authorized prefix, never its source lease.
    #[allow(dead_code)] // Only the service_network example transfers a paid prefix.
    pub fn handoff(&mut self, packet: &[u8], pin: [u8; 32]) -> Result<(), String> {
        if packet.is_empty() || packet.len() > MAX_HANDOFF {
            return Err("invalid handoff payload length".into());
        }
        let mut body = Vec::with_capacity(34 + packet.len());
        body.extend_from_slice(&pin);
        body.extend_from_slice(&(packet.len() as u16).to_le_bytes());
        body.extend_from_slice(packet);
        self.call(HANDOFF, &body).map(|_| ())
    }

    pub fn offer(&mut self) -> Result<VrfServerCommitment, String> {
        let bytes = self.call(OFFER, &[])?;
        Ok(VrfServerCommitment(
            bytes.try_into().map_err(|_| "invalid offer")?,
        ))
    }

    pub fn respond(&mut self, nonce: [u8; 32]) -> Result<Vec<u8>, String> {
        self.call(RESPOND, &nonce)
    }

    pub fn pending_response(&mut self) -> Result<Vec<u8>, String> {
        self.call(PENDING, &[])
    }

    pub fn ack(&mut self, frame: &[u8]) -> Result<(), String> {
        if frame.len() != FRAME {
            return Err("invalid payment frame length".into());
        }
        self.call(ACK, frame).map(|_| ())
    }

    pub fn voucher(&mut self) -> Result<[u8; FRAME], String> {
        self.call(VOUCHER, &[])?
            .try_into()
            .map_err(|_| "invalid worker voucher".into())
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        // Close both directions before waiting, including after partial frames.
        drop(self.child.stdin.take());
        drop(self.child.stdout.take());
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

fn admit(input: &mut impl Read, path: &Path, operator_prf: u8) -> io::Result<WorkerMeter> {
    let invalid = || io::Error::from(io::ErrorKind::InvalidInput);
    if read::<1>(input)? != [OPEN] || read::<8>(input)? != *MAGIC {
        return Err(invalid());
    }
    let scope = read(input)?;
    let leaf = read(input)?;
    let secret = read(input)?;
    let salt = read(input)?;
    let terms = Pool5PayWordChannelTerms {
        pay_root: read(input)?,
        max_ticks: u64::from_le_bytes(read(input)?),
        unit_price: u64::from_le_bytes(read(input)?),
        expiry_slot: u64::from_le_bytes(read(input)?),
        payee_owner_root: read(input)?,
        payer_refund_owner_root: read(input)?,
    };
    let [mode] = read(input)?;
    let expected = u32::from_le_bytes(read(input)?);
    if terms.max_ticks != 5 || terms.unit_price != 2 || terms.expiry_slot != 500 {
        return Err(invalid());
    }
    let journal = match (mode, expected) {
        (0, 0) => WorkerJournal::Create(path),
        (1, 0..=5) => WorkerJournal::ResumeAt(path, expected),
        _ => return Err(invalid()),
    };
    let owner = WasmPool5Vault::open([operator_prf; 32], None)
        .map_err(|_| invalid())?
        .owner_root();
    WorkerMeter::open(scope, leaf, QUOTE, owner, 2, terms, &secret, salt, journal)
        .map_err(|_| invalid())
}

fn reply(output: &mut impl Write, op: u8, bytes: &[u8]) -> io::Result<()> {
    if bytes.len() > limit() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    output.write_all(&[op])?;
    output.write_all(&(bytes.len() as u32).to_le_bytes())?;
    output.write_all(bytes)?;
    output.flush()
}

fn run(path: &Path, operator_prf: u8) -> io::Result<()> {
    let slot = if operator_prf == 43 { 400 } else { 405 };
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let Ok(mut meter) = admit(&mut input, path, operator_prf) else {
        return reply(&mut output, REFUSED, &[]);
    };
    reply(&mut output, OPEN, &[])?;

    // Recovery and collection never need the model. Only an offer starts
    // generation. An interrupted offer reuses its journaled commitment.
    let model = std::cell::OnceCell::new();
    let mut generation = None;
    loop {
        let mut opcode = [0];
        if input.read(&mut opcode)? == 0 {
            return Ok(());
        }
        let op = opcode[0];
        let response = match op {
            HANDOFF => {
                let pin = read(&mut input)?;
                let len = u16::from_le_bytes(read(&mut input)?) as usize;
                if !(1..=MAX_HANDOFF).contains(&len) {
                    return Err(io::ErrorKind::InvalidData.into());
                }
                let mut packet = vec![0; len];
                input.read_exact(&mut packet)?;
                if generation.is_some() {
                    None
                } else {
                    GenerationHandoff::from_bytes(&packet, pin)
                        .and_then(|h| meter.accept_handoff(&h))
                        .ok()
                        .map(|_| Vec::new())
                }
            }
            OFFER => {
                if generation.is_none() {
                    let weights = model
                        .get_or_init(model::load)
                        .as_ref()
                        .map_err(|e| io::Error::other(e.clone()))?;
                    let ready = if model::real() {
                        meter.registered_generation(
                            weights,
                            &config(),
                            model::prompt(),
                            TEMP,
                            model::REGISTERED,
                            &path.with_extension("outerlab"),
                        )
                    } else {
                        meter.generation(weights, &config(), model::prompt(), TEMP)
                    };
                    generation = Some(ready.map_err(|e| {
                        io::Error::other(format!("initialize Bonsai generation: {e:?}"))
                    })?);
                }
                if generation.is_some() {
                    meter
                        .pending_offer()
                        .or_else(|| meter.offer(slot).ok())
                        .map(|commit| commit.0.to_vec())
                } else {
                    None
                }
            }
            RESPOND => {
                let nonce = read(&mut input)?;
                generation.as_mut().and_then(|active| {
                    active
                        .respond(&mut meter, nonce, slot)
                        .inspect_err(|e| eprintln!("Bonsai response failed: {e:?}"))
                        .ok()
                        .map(|(_, bytes)| bytes)
                })
            }
            ACK => meter
                .acknowledge(&read::<FRAME>(&mut input)?)
                .ok()
                .map(|_| Vec::new()),
            PENDING => meter.pending_response().ok(),
            VOUCHER => {
                let v = meter.voucher();
                (v.tick > 0).then(|| {
                    TabTickFrame {
                        tab_id: v.tab_id,
                        allowance_id: v.allowance_id,
                        tick: v.tick,
                        preimage: v.preimage,
                    }
                    .to_wire_bytes()
                    .to_vec()
                })
            }
            _ => return Err(io::ErrorKind::InvalidData.into()),
        };
        match response {
            Some(bytes) => reply(&mut output, op, &bytes)?,
            None => reply(&mut output, REFUSED, &[])?,
        }
    }
}

pub fn serve() -> Result<(), String> {
    let path = env::args_os().nth(2).ok_or("missing worker journal path")?;
    let id = env::args_os().nth(3);
    let operator_prf = match id.as_deref().and_then(|s| s.to_str()) {
        Some("43") => 43,
        Some("44") => 44,
        _ => return Err("unsupported worker fixture identity".into()),
    };
    run(Path::new(&path), operator_prf).map_err(pipe_error)
}
