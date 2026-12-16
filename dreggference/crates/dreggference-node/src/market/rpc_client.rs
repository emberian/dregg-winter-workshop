//! Synchronous bridge to one authenticated iroh connection. Only the buyer
//! may reauthenticate and replace a dropped connection; never reconnect
//! a pending call behind the controller's back.
use dreggference_node::{
    bonsai_engine::meter::VrfServerCommitment,
    paid_service::{
        market_rpc::{self as rpc, MarketProtocol, ProofPart},
        purchase::{ServingWorker, WorkerPaymentHistory},
        session::{SessionChallenge, SessionResponse},
    },
};
use dreggference_wire::{
    pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    receipt::sha256,
    tab_voucher::{TabTickVoucher, TAB_TICK_WIRE_BYTES},
};
use iroh::{endpoint::Connection, Endpoint};
use irpc::{channel::mpsc, Client};
use std::{
    future::Future,
    io,
    time::{Duration, Instant},
};
use tokio::runtime::Runtime;

const CONTROL: Duration = Duration::from_secs(30);
const GENERATE: Duration = Duration::from_secs(30 * 60);
pub(super) const MAX_PROOF: usize = 64 << 20;
// Limit per-message work as well as bytes. Allow variable chunk sizes
// and modest fragmentation beyond the canonical server's 512 chunks.
const MAX_PARTS: usize = 2 * MAX_PROOF.div_ceil(rpc::PROOF_CHUNK_BYTES);

/// A remote refusal is terminal even if the peer immediately disconnects.
/// Never treat an untrusted message string as a reconnect instruction.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Failure {
    Interrupted,
    Refused,
    Invalid,
}
impl From<irpc::Error> for Failure {
    fn from(error: irpc::Error) -> Self {
        use irpc::rpc::ErrorCode;
        // Encoding and framing errors cannot be repaired by redelivery.
        if matches!(
            error.remote_code(),
            Some(
                ErrorCode::RequestMaxSizeExceeded
                    | ErrorCode::MessageMaxSizeExceeded
                    | ErrorCode::RequestDecodeFailed
                    | ErrorCode::RequestEncodeFailed
                    | ErrorCode::MessageDecodeFailed
                    | ErrorCode::MessageEncodeFailed
            )
        ) {
            return Self::Invalid;
        }
        let error = io::Error::from(error);
        match error.kind() {
            io::ErrorKind::InvalidData | io::ErrorKind::InvalidInput => Self::Invalid,
            _ => Self::Interrupted,
        }
    }
}

pub(super) struct PeerWorker {
    client: Client<MarketProtocol>,
    // Drop the connection and endpoint before dropping their runtime.
    connection: Connection,
    _endpoint: Endpoint,
    runtime: Runtime,
    disconnected: bool,
}

impl PeerWorker {
    pub(super) fn new(runtime: Runtime, endpoint: Endpoint, connection: Connection) -> Self {
        Self {
            client: Client::boxed(connection.clone()),
            connection,
            _endpoint: endpoint,
            runtime,
            disconnected: false,
        }
    }

    pub(super) fn is_disconnected(&self) -> bool {
        self.disconnected
    }

    fn wait<T>(
        &mut self,
        phase: &'static str,
        deadline: Duration,
        fut: impl Future<Output = Result<T, Failure>>,
    ) -> Result<T, String> {
        if self.disconnected {
            return Err("iroh purchase requires a fresh authenticated connection".into());
        }
        let start = Instant::now();
        let reply = self.runtime.block_on(async {
            tokio::time::timeout(deadline, fut)
                .await
                .unwrap_or(Err(Failure::Interrupted))
        });
        eprintln!(
            "Buyer iroh phase={phase} elapsed_ms={} success={}",
            start.elapsed().as_millis(),
            reply.is_ok()
        );
        match reply {
            Ok(value) => Ok(value),
            Err(Failure::Interrupted) => {
                self.disconnected = true;
                self.connection.close(0u32.into(), b"interrupted purchase");
                Err(format!("iroh {phase} interrupted"))
            }
            Err(Failure::Invalid) => Err(format!("invalid iroh {phase} reply")),
            Err(Failure::Refused) => Err(format!("operator refused {phase}")),
        }
    }

    fn unary<T>(
        &mut self,
        phase: &'static str,
        deadline: Duration,
        fut: impl Future<Output = irpc::Result<Result<T, String>>>,
    ) -> Result<T, String> {
        self.wait(phase, deadline, async move {
            fut.await?.map_err(|_| Failure::Refused)
        })
    }

    pub(super) fn finish(&mut self) -> Result<(), String> {
        self.unary("finish", CONTROL, self.client.rpc(rpc::Finish {}))
    }
}

impl ServingWorker for PeerWorker {
    fn authenticate_session(
        &mut self,
        challenge: &SessionChallenge,
    ) -> Result<SessionResponse, String> {
        let response = self.unary(
            "session",
            CONTROL,
            self.client.rpc(rpc::Authenticate {
                challenge: challenge.wire().to_vec(),
            }),
        )?;
        SessionResponse::from_bytes(&response)
    }

    fn offer(&mut self, slot: u64) -> Result<VrfServerCommitment, String> {
        // Opening a new model can require cold weight preparation.
        self.unary("offer", GENERATE, self.client.rpc(rpc::Offer { slot }))
            .map(VrfServerCommitment)
    }

    fn respond(&mut self, nonce: [u8; 32], slot: u64) -> Result<Vec<u8>, String> {
        let incoming = self.client.server_streaming(rpc::Prove { nonce, slot }, 2);
        let proof = self.wait("response", GENERATE, async move {
            receive_proof(incoming.await?).await
        })?;
        eprintln!("Buyer iroh proof_bytes={}", proof.len());
        Ok(proof)
    }

    fn payment_history(&mut self) -> Result<WorkerPaymentHistory, String> {
        let tip = self.unary("history", CONTROL, self.client.rpc(rpc::History {}))?;
        if tip.tokens.len() > POOL5_PAYWORD_DEFAULT_MAX_STEPS
            || tip.voucher.len() != TAB_TICK_WIRE_BYTES
        {
            return Err("invalid operator history size".into());
        }
        let voucher = TabTickVoucher::from_wire_bytes(&tip.voucher)
            .map_err(|_| "invalid operator voucher")?;
        if voucher.tick as usize != tip.tokens.len() {
            return Err("operator history differs from voucher tick".into());
        }
        Ok(WorkerPaymentHistory {
            leaf: tip.leaf,
            index: tip.index,
            voucher,
            accepted_tokens: tip.tokens,
        })
    }

    fn reconcile_payment(
        &mut self,
        frame: &[u8],
        tick: u32,
        digest: [u8; 32],
    ) -> Result<bool, String> {
        if frame.len() != TAB_TICK_WIRE_BYTES {
            return Err("invalid outbound payment length".into());
        }
        self.unary(
            "payment",
            CONTROL,
            self.client.rpc(rpc::Pay {
                frame: frame.to_vec(),
                tick,
                digest,
            }),
        )
    }
}

async fn receive_proof(
    mut rx: mpsc::Receiver<Result<ProofPart, String>>,
) -> Result<Vec<u8>, Failure> {
    let mut bytes = Vec::new();
    let mut parts = 0;
    while let Some(part) = rx.recv().await.map_err(irpc::Error::from)? {
        match part.map_err(|_| Failure::Refused)? {
            ProofPart::Chunk(chunk) => {
                rpc::check_chunk(&chunk).map_err(|_| Failure::Invalid)?;
                parts += 1;
                if parts > MAX_PARTS || chunk.len() > MAX_PROOF - bytes.len() {
                    return Err(Failure::Invalid);
                }
                if bytes.is_empty() {
                    bytes = chunk;
                } else {
                    bytes.extend_from_slice(&chunk);
                }
            }
            ProofPart::End { len, digest } => {
                if bytes.is_empty()
                    || len != bytes.len() as u64
                    || sha256(&[&bytes]) != digest
                    || rx.recv().await.map_err(irpc::Error::from)?.is_some()
                {
                    return Err(Failure::Invalid);
                }
                return Ok(bytes);
            }
        }
    }
    // The producer can drop the channel after saving the response, before
    // delivering any bytes. Retry the original nonce on a fresh session.
    Err(Failure::Interrupted)
}

#[cfg(test)]
mod tests {
    use super::*;

    async fn collect(parts: Vec<Result<ProofPart, String>>) -> Result<Vec<u8>, Failure> {
        let (tx, rx) = mpsc::channel(parts.len().max(1));
        for part in parts {
            tx.send(part).await.unwrap();
        }
        drop(tx);
        receive_proof(rx).await
    }

    #[test]
    fn excess_fragments_stop_without_waiting_for_eof() {
        tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .build()
            .unwrap()
            .block_on(async {
                let (tx, rx) = mpsc::channel(2);
                let (result, ()) = tokio::time::timeout(Duration::from_secs(2), async {
                    tokio::join!(receive_proof(rx), async {
                        for _ in 0..=MAX_PARTS {
                            tx.send(Ok(ProofPart::Chunk(vec![1]))).await.unwrap();
                        }
                    })
                })
                .await
                .expect("a peer keeping the stream open cannot extend a rejected response");
                assert_eq!(result, Err(Failure::Invalid));
                drop(tx);
            });
    }

    #[test]
    fn proof_stream_distinguishes_lost_reply_from_refusal_and_corruption() {
        tokio::runtime::Builder::new_current_thread()
            .build()
            .unwrap()
            .block_on(async {
                let data = vec![3; rpc::PROOF_CHUNK_BYTES + 1];
                let end = || {
                    Ok(ProofPart::End {
                        len: data.len() as u64,
                        digest: sha256(&[&data]),
                    })
                };
                let body = || {
                    rpc::proof_chunks(&data)
                        .map(|b| Ok(ProofPart::Chunk(b.to_vec())))
                        .collect::<Vec<_>>()
                };
                let mut valid = body();
                valid.push(end());
                assert_eq!(collect(valid).await.unwrap(), data);
                assert_eq!(collect(vec![]).await, Err(Failure::Interrupted));
                assert_eq!(collect(body()).await, Err(Failure::Interrupted));
                let mut refused = body();
                refused.push(Err("connection closed".into()));
                assert_eq!(collect(refused).await, Err(Failure::Refused));
                let mut corrupted = body();
                corrupted.push(Ok(ProofPart::End {
                    len: data.len() as u64,
                    digest: [0; 32],
                }));
                assert_eq!(collect(corrupted).await, Err(Failure::Invalid));
                let mut truncated = body();
                truncated.pop();
                truncated.push(end());
                assert_eq!(collect(truncated).await, Err(Failure::Invalid));
                let mut trailing = body();
                trailing.extend([end(), end()]);
                assert_eq!(collect(trailing).await, Err(Failure::Invalid));
            });
    }
}
