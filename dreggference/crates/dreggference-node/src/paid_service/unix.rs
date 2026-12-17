//! Bounded, synchronous local transport for the actual paid worker protocol.
pub mod frontier;
pub mod funding_peer;
pub mod transport;
use crate::{
    bonsai_engine::meter::VrfServerCommitment,
    market_network::{MarketClock, Schedule},
    paid_service::{
        purchase::{ServingWorker, WorkerPaymentHistory},
        session::{SessionChallenge, SessionResponse},
        LiveLease, PaidWorker,
    },
};
use dreggference_sdk::provider_market::{Acceptance, ReservationRequest};
use dreggference_wire::{
    pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS, tab_voucher::TabTickVoucher,
};
use std::{os::unix::net::UnixStream, path::Path, time::Instant};
use transport::{is_disconnect, recv, send};

const SESSION: u8 = 32;
const OFFER: u8 = 33;
const RESPONSE: u8 = 34;
const HISTORY: u8 = 35;
const PAYMENT: u8 = 36;
const FINISH: u8 = 37;
const ERROR: u8 = 255;
const REQUEST_LIMIT: usize = 4096;
const PROOF_LIMIT: usize = 64 * 1024 * 1024;
const VOUCHER_BYTES: usize = 108;
const HISTORY_HEADER: usize = 32 + 8 + VOUCHER_BYTES + 4;
const HISTORY_LIMIT: usize = HISTORY_HEADER + 4 * POOL5_PAYWORD_DEFAULT_MAX_STEPS;
/// Aggregate timings only. Payloads, prompts and journal contents remain private.
#[derive(Clone, Copy, Debug)]
pub struct Measurement {
    pub phase: &'static str,
    pub elapsed: std::time::Duration,
    pub proof_bytes: usize,
    pub success: bool,
}

fn phase(tag: u8) -> &'static str {
    match tag {
        SESSION => "session",
        OFFER => "offer",
        RESPONSE => "response",
        HISTORY => "history",
        PAYMENT => "payment",
        FINISH => "finish",
        _ => "invalid",
    }
}

pub struct Remote {
    stream: UnixStream,
    disconnected: bool,
    observe: fn(Measurement),
}
impl Remote {
    pub fn new(stream: UnixStream) -> Self {
        Self {
            stream,
            disconnected: false,
            observe: |_| {},
        }
    }
    pub fn with_observer(mut self, observe: fn(Measurement)) -> Self {
        self.observe = observe;
        self
    }
    pub fn is_disconnected(&self) -> bool {
        self.disconnected
    }
    pub fn finish(&mut self) -> Result<(), String> {
        self.exchange(FINISH, &[], 0).map(|_| ())
    }
    fn exchange(&mut self, tag: u8, data: &[u8], limit: usize) -> Result<Vec<u8>, String> {
        if self.disconnected {
            return Err("purchase transport already disconnected".into());
        }
        let started = Instant::now();
        let result: Result<Vec<u8>, String> = (|| {
            send(&mut self.stream, tag, data)?;
            let (reply, payload) = recv(&mut self.stream, limit.max(REQUEST_LIMIT))?;
            if reply == ERROR {
                return Err("purchase refused by peer".into());
            }
            if reply != tag || payload.len() > limit {
                return Err("unexpected worker reply".into());
            }
            Ok(payload)
        })();
        if let Err(error) = &result {
            self.disconnected = is_disconnect(error);
        }
        let proof_bytes = if tag == RESPONSE {
            result.as_ref().map_or(0, |v| v.len())
        } else {
            0
        };
        (self.observe)(Measurement {
            phase: phase(tag),
            elapsed: started.elapsed(),
            proof_bytes,
            success: result.is_ok(),
        });
        result
    }
}
impl ServingWorker for Remote {
    fn authenticate_session(
        &mut self,
        challenge: &SessionChallenge,
    ) -> Result<SessionResponse, String> {
        let data = self.exchange(SESSION, &challenge.wire(), REQUEST_LIMIT)?;
        SessionResponse::from_bytes(&data)
    }
    fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, String> {
        let data = self.exchange(OFFER, &slot.to_le_bytes(), 32)?;
        Ok(VrfServerCommitment(
            data.try_into().map_err(|_| "invalid offer length")?,
        ))
    }
    fn respond(&mut self, nonce: [u8; 32], slot: u64) -> Result<Vec<u8>, String> {
        let mut request = [0; 40];
        request[..32].copy_from_slice(&nonce);
        request[32..].copy_from_slice(&slot.to_le_bytes());
        self.exchange(RESPONSE, &request, PROOF_LIMIT)
    }
    fn payment_history(&mut self) -> Result<WorkerPaymentHistory, String> {
        decode_history(&self.exchange(HISTORY, &[], HISTORY_LIMIT)?)
    }
    fn reconcile_payment(
        &mut self,
        frame: &[u8],
        expected_tick: u32,
        digest: [u8; 32],
    ) -> Result<bool, String> {
        if frame.len() > REQUEST_LIMIT - 36 {
            return Err("oversized payment frame".into());
        }
        let mut request = Vec::with_capacity(36 + frame.len());
        request.extend(expected_tick.to_le_bytes());
        request.extend(digest);
        request.extend(frame);
        match self.exchange(PAYMENT, &request, 1)?.as_slice() {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err("invalid payment acknowledgement".into()),
        }
    }
}
fn encode_history(history: WorkerPaymentHistory) -> Result<Vec<u8>, String> {
    if history.accepted_tokens.len() > POOL5_PAYWORD_DEFAULT_MAX_STEPS {
        return Err("oversized worker history".into());
    }
    let mut data = Vec::with_capacity(HISTORY_HEADER + 4 * history.accepted_tokens.len());
    data.extend(history.leaf);
    data.extend(history.index.to_le_bytes());
    data.extend(history.voucher.to_wire_bytes());
    data.extend((history.accepted_tokens.len() as u32).to_le_bytes());
    for token in history.accepted_tokens {
        data.extend(token.to_le_bytes());
    }
    Ok(data)
}
fn decode_history(data: &[u8]) -> Result<WorkerPaymentHistory, String> {
    if data.len() < HISTORY_HEADER {
        return Err("short worker history".into());
    }
    let count = u32::from_le_bytes(data[148..152].try_into().unwrap()) as usize;
    if count > POOL5_PAYWORD_DEFAULT_MAX_STEPS || data.len() != HISTORY_HEADER + 4 * count {
        return Err("invalid worker history length".into());
    }
    Ok(WorkerPaymentHistory {
        leaf: data[..32].try_into().unwrap(),
        index: u64::from_le_bytes(data[32..40].try_into().unwrap()),
        voucher: TabTickVoucher::from_wire_bytes(&data[40..148])
            .map_err(|e| format!("invalid worker voucher: {e:?}"))?,
        accepted_tokens: data[HISTORY_HEADER..]
            .chunks_exact(4)
            .map(|v| u32::from_le_bytes(v.try_into().unwrap()))
            .collect(),
    })
}

/// Serve one independently admitted lease. The caller supplies the
/// operator's network clock and schedule, the accepted reservation and the
/// exclusive journal path. The buyer names the slot of each request. The
/// operator rereads its own clock for every request and serves only a slot
/// within the stated skew of it, so a lease that expires during a long
/// response is not served again.
/// The observer runs after the effect is durable and before transmission.
/// Returning an error closes this connection without discarding the journal.
#[allow(clippy::too_many_arguments)]
pub fn serve(
    stream: &mut UnixStream,
    worker: &mut PaidWorker<'_>,
    reservation: &ReservationRequest,
    acceptance: &Acceptance,
    lease: &LiveLease,
    journal_file: &Path,
    schedule: &Schedule,
    clock: &MarketClock,
    mut observe: impl FnMut(Measurement) -> Result<(), String>,
) -> Result<(), String> {
    let mut authenticated = false;

    loop {
        let (tag, request) = recv(stream, REQUEST_LIMIT)?;
        let started = Instant::now();
        let now = clock.now();
        let result = (|| -> Result<Vec<u8>, String> {
            if tag == SESSION {
                let challenge = SessionChallenge::receive(
                    &request,
                    reservation,
                    acceptance,
                    lease,
                    schedule,
                    now,
                )?;
                let response = worker.authenticate_session(&challenge)?;
                authenticated = true;
                return Ok(response.to_bytes().to_vec());
            }
            if !authenticated {
                return Err("serving session required".into());
            }
            match tag {
                FINISH => {
                    if !request.is_empty() || worker.voucher().tick == 0 {
                        return Err("finish requires acknowledged service".into());
                    }
                    Ok(Vec::new())
                }
                OFFER => {
                    let slot: [u8; 8] = request
                        .as_slice()
                        .try_into()
                        .map_err(|_| "invalid offer clock")?;
                    let slot = schedule.peer_slot(now, u64::from_le_bytes(slot))?;
                    Ok(worker.offer(slot)?.0.to_vec())
                }
                RESPONSE => {
                    if request.len() != 40 {
                        return Err("invalid response request".into());
                    }
                    let slot = u64::from_le_bytes(request[32..].try_into().unwrap());
                    let slot = schedule.peer_slot(now, slot)?;
                    let nonce = request[..32].try_into().unwrap();
                    let proof = worker.respond(nonce, slot)?;
                    if proof.len() > PROOF_LIMIT {
                        return Err("oversized worker proof".into());
                    }
                    Ok(proof)
                }
                HISTORY => {
                    if !request.is_empty() {
                        return Err("unexpected history payload".into());
                    }
                    encode_history(ServingWorker::payment_history(worker)?)
                }
                PAYMENT => {
                    if request.len() <= 36 {
                        return Err("short payment request".into());
                    }
                    let tick = u32::from_le_bytes(request[..4].try_into().unwrap());
                    let digest = request[4..36].try_into().unwrap();
                    let changed = frontier::commit_payment(
                        worker,
                        journal_file,
                        &request[36..],
                        tick,
                        digest,
                    )?;
                    Ok(vec![u8::from(changed)])
                }
                _ => Err("unknown paid worker operation".into()),
            }
        })();
        let size = if tag == RESPONSE {
            result.as_ref().map_or(0, Vec::len)
        } else {
            0
        };
        observe(Measurement {
            phase: phase(tag),
            elapsed: started.elapsed(),
            proof_bytes: size,
            success: result.is_ok(),
        })?;
        match result {
            Ok(payload) => {
                let transfer = Instant::now();
                send(stream, tag, &payload)?;
                if tag == RESPONSE {
                    observe(Measurement {
                        phase: "proof_transfer",
                        elapsed: transfer.elapsed(),
                        proof_bytes: size,
                        success: true,
                    })?;
                }
                if tag == FINISH {
                    return Ok(());
                }
            }
            Err(error) => {
                let _ = send(stream, ERROR, &[]);
                return Err(error);
            }
        }
    }
}
