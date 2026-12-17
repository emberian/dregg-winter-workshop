//! A connection admits one lease. Inference runs on the service thread,
//! leaving the runtime threads free to drive QUIC during proof production.
pub(super) use super::rpc_bids::{bids, reserve};
use super::{
    access, directory, frontier, funding, operator_claim, resident::Provider,
    rpc_client::PeerWorker, LiveLease, PaidWorker, Request, ReservationRequest,
    ServingWorker, SessionChallenge,
};
use dreggference_node::paid_service::{
    market_rpc::{self as wire, MarketMessage as Call, MarketProtocol, ProofPart},
    peer,
};
use dreggference_sdk::{dreggfi_router::draw_os_bytes, provider_market::Acceptance};
use dreggference_wire::receipt::sha256;
use iroh::{endpoint::Connection, Endpoint};
use irpc::rpc::read_request;
use std::{
    fs::{self, File},
    os::unix::fs::DirBuilderExt,
    path::Path,
    time::{Duration, Instant},
};
use tokio::runtime::Runtime;
pub(super) use wire::ALPN;
pub(super) trait MarketPeer: ServingWorker {
    fn is_disconnected(&self) -> bool;
    fn finish(&mut self) -> Result<(), String>;
}
impl MarketPeer for PeerWorker {
    fn is_disconnected(&self) -> bool {
        self.is_disconnected()
    }
    fn finish(&mut self) -> Result<(), String> {
        self.finish()
    }
}
impl MarketPeer for super::remote::Remote {
    fn is_disconnected(&self) -> bool {
        self.is_disconnected()
    }
    fn finish(&mut self) -> Result<(), String> {
        self.finish()
    }
}
fn next(rt: &Runtime, conn: &Connection, seconds: u64) -> super::Result<Call> {
    rt.block_on(async {
        tokio::time::timeout(
            Duration::from_secs(seconds),
            read_request::<MarketProtocol>(conn),
        )
        .await
        .map_err(|_| "market RPC deadline")?
        .map_err(|e| e.to_string())?
        .ok_or_else(|| "peer disconnected".into())
    })
}
macro_rules! respond {
    ($rt:expr,$tx:expr,$result:expr) => {
        respond!($rt, $tx, $result, String)
    };
    ($rt:expr,$tx:expr,$result:expr,$error:ty) => {{
        let reply: Result<_, $error> = $result;
        let refused = reply.as_ref().err().map(|e| format!("market request refused: {e:?}"));
        $rt.block_on(async {
            tokio::time::timeout(Duration::from_secs(10), $tx.send(reply)).await
        })
        .map_err(|_| "RPC send expired")?
        .map_err(|_| "RPC response lost")?;
        if let Some(reason) = refused {
            return Err(reason.into());
        }
    }};
}
// Accept and parse the first typed call independently of the serial model.
// Never queue a second activation behind a multi-minute proof.
async fn accept(endpoint: Endpoint, queue: std::sync::mpsc::SyncSender<(Connection, Call)>) {
    let permits = std::sync::Arc::new(tokio::sync::Semaphore::new(32));
    while let Some(incoming) = endpoint.accept().await {
        let Ok(permit) = permits.clone().try_acquire_owned() else {
            incoming.refuse();
            continue;
        };
        let queue = queue.clone();
        tokio::spawn(async move {
            let _permit = permit;
            let Ok(Ok(conn)) = tokio::time::timeout(Duration::from_secs(5), incoming).await else {
                return;
            };
            if conn.alpn() != ALPN {
                return;
            }
            let Ok(Ok(Some(first))) = tokio::time::timeout(
                Duration::from_secs(5),
                read_request::<MarketProtocol>(&conn),
            )
            .await
            else {
                return;
            };
            if let Err(e) = queue.try_send((conn, first)) {
                let (conn, request) = match e {
                    std::sync::mpsc::TrySendError::Full(pair)
                    | std::sync::mpsc::TrySendError::Disconnected(pair) => pair,
                };
                let busy = Err(wire::AdmissionError::Busy);
                match request {
                    Call::Quote(m) => {
                        let _ = m.tx.send(busy).await;
                    }
                    Call::Reserve(m) => {
                        let _ = m.tx.send(busy).await;
                    }
                    Call::Identify(_) => {
                        conn.close(1u32.into(), b"operator busy");
                    }
                    _ => {}
                }
                let _ = tokio::time::timeout(Duration::from_millis(350), conn.closed()).await;
            }
        });
    }
}
pub(super) fn listen(
    provider: &mut Provider,
    rt: &Runtime,
    endpoint: &Endpoint,
    jobs: usize,
) -> super::Result<()> {
    let (tx, rx) = std::sync::mpsc::sync_channel(0);
    let listener = rt.spawn(accept(endpoint.clone(), tx));
    let mut completed = 0;
    while completed < jobs {
        let (conn, first) = rx.recv().map_err(|_| "operator listener stopped")?;
        match dispatch(provider, rt, &conn, first, jobs - completed) {
            Ok(true) => completed += 1,
            Ok(false) => (),
            Err(e) => eprintln!("Operator RPC ended: {e}"),
        }
        let drain = async move {
            let _ = tokio::time::timeout(Duration::from_millis(500), conn.closed()).await;
        };
        let progress = provider.holds.check_jobs(jobs - completed);
        if completed == jobs || progress.is_err() {
            rt.block_on(drain);
            if let Err(e) = progress {
                listener.abort();
                return Err(e.into());
            }
        } else {
            rt.spawn(drain);
        }
    }
    listener.abort();
    Ok(())
}
fn dispatch(
    p: &mut Provider,
    rt: &Runtime,
    conn: &Connection,
    first: Call,
    remaining: usize,
) -> super::Result<bool> {
    let net = p.net;
    let clock = net.clock()?;
    // Holds and replay pairs whose window has closed free their place first.
    p.holds.expire(clock.now())?;
    let identify = match first {
        Call::Quote(m) => {
            let reply = (|| -> super::Result<_> {
                let request = Request::from_bytes(&m.inner.request)?;
                if request.model_plan != p.plan {
                    return Err("unsupported registered model".into());
                }
                if !p.holds.available() {
                    p.holds.reconcile(&p.ledger)?;
                    p.holds.check_jobs(remaining)?;
                }
                Ok(
                    directory::bid_reply(net, request, &p.seller, p.price, p.capacity, &p.holds)?
                        .to_bytes()
                        .to_vec(),
                )
            })();
            respond!(
                rt,
                m.tx,
                reply.map_err(|_| wire::AdmissionError::Declined),
                wire::AdmissionError
            );
            return Ok(false);
        }
        Call::Reserve(m) => {
            let reply = (|| -> super::Result<_> {
                let r = ReservationRequest::from_bytes(&m.inner.reservation)?;
                if r.plan.request.model_plan != p.plan {
                    return Err("unsupported plan".into());
                }
                Ok(
                    directory::hold_reply(net, &r, p.seller.key(), p.price, p.capacity, &mut p.holds)?
                        .to_vec(),
                )
            })();
            respond!(
                rt,
                m.tx,
                reply.map_err(|_| wire::AdmissionError::Declined),
                wire::AdmissionError
            );
            return Ok(false);
        }
        Call::Identify(m) => m,
        _ => return Err("expected quote, reservation or identity request".into()),
    };
    let body = identify.inner.reservation;
    let checked = (|| -> super::Result<_> {
        let r = ReservationRequest::from_bytes(&body)?;
        if r.plan.request.model_plan != p.plan {
            return Err("unsupported model plan".into());
        }
        let acceptance = directory::accepted(net, &r, p.seller.key(), p.price, p.capacity)?;
        let domain = b"dreggference/operator-opening/v1";
        let statement = sha256(&[domain, &peer::binding(conn)?, &body]);
        let sig = p
            .seller
            .key()
            .sign_message(&statement, domain)
            .ok_or("signing failed")?;
        Ok((r, acceptance, sig))
    })();
    let (r, acceptance, sig) = match checked {
        Ok(v) => v,
        Err(e) => {
            let _ = rt.block_on(identify.tx.send(Err("reservation refused".into())));
            return Err(e);
        }
    };
    respond!(rt, identify.tx, Ok(sig.to_vec()));
    let Call::Activate(m) = next(rt, conn, 15)? else {
        return Err("expected funded activation".into());
    };
    let a = m.inner;
    let admitted = (|| -> super::Result<_> {
        let (lease, obs, grant) = match super::pool5::deployment() {
            Some(_) => {
                let (lease, obs, grant) = super::pool5::admit(&r, &a)?;
                (lease, obs, Some(grant))
            }
            None => {
                let (lease, obs) = funding::remote(&p.ledger, &r, &a)?;
                (lease, obs, None)
            }
        };
        let challenge = SessionChallenge::receive(
            &a.challenge,
            &r,
            &acceptance,
            &lease,
            &net.schedule,
            clock.now(),
        )?;
        let signature = challenge.answer(p.seller.key())?.to_bytes().to_vec();
        let nonce = draw_os_bytes().map_err(|_| "operator entropy unavailable")?;
        Ok((lease, obs, grant, challenge, signature, nonce))
    })();
    let (lease, obs, grant, challenge, signature, nonce) = match admitted {
        Ok(v) => v,
        Err(e) => {
            let _ = rt.block_on(m.tx.send(Err("funding or session refused".into())));
            return Err(e);
        }
    };
    respond!(rt, m.tx, Ok(wire::Activation { signature, nonce }));
    let Call::Begin(m) = next(rt, conn, 15)? else {
        return Err("expected buyer authentication".into());
    };
    let authorization = access::verify(&r, challenge.digest(), &nonce, &m.inner.proof)
        .map_err(|_| "buyer authorization refused".to_string())
        .and_then(|_| p.holds.activate_funded(&r, obs, clock.now()));
    respond!(rt, m.tx, authorization);
    let Call::Prompt(m) = next(rt, conn, 15)? else {
        return Err("expected prompt".into());
    };
    let opened = (|| -> super::Result<_> {
        let tokens = m.inner.tokens;
        if tokens.is_empty() || tokens.len() > 4096 {
            return Err("invalid prompt length".into());
        }
        let temperature = m.inner.temperature;
        let open = m
            .inner
            .open
            .map(|o| open_run(&p.state, p.net, &r, &acceptance, o))
            .transpose()?;
        let path = p
            .state
            .join("jobs")
            .join(bs58::encode(r.leaf).into_string());
        let file = path.join("worker");
        if !path.try_exists()? {
            fs::DirBuilder::new().mode(0o700).create(&path)?;
            File::open(p.state.join("jobs"))?.sync_all()?;
        }
        operator_claim::retain(&path, &r, &a.secret, &a.salt)?;
        // On a Pool5 network the job keeps the buyer's grant: the worker
        // collects the channel from it (`market-node retain`).
        if let Some(grant) = &grant {
            dreggference_node::inference_funding::wallet::save(&path, "grant.json", grant, false)
                .or_else(|e| match fs::read(path.join("grant.json")) {
                    Ok(held) if held == *grant => Ok(()),
                    _ => Err(e),
                })?;
        }
        let mut input = temperature.to_le_bytes().to_vec();
        for t in &tokens {
            input.extend_from_slice(&t.to_le_bytes());
        }
        if let Some((lease, draws)) = &open {
            input.extend_from_slice(lease);
            for (client, server) in draws {
                input.extend_from_slice(client);
                input.extend_from_slice(server);
            }
        }
        let job_digest = sha256(&[b"registered-resident-job/v1", &a.pin, &body, &input]);
        let journal =
            frontier::reopen(&file, &lease, r.terms.payee_owner_root, p.price, job_digest)?;
        let worker = PaidWorker::open(
            &p.model,
            &lease,
            r.terms.payee_owner_root,
            p.price,
            &tokens,
            temperature,
            journal,
            &p.state.join("rows"),
        )?
        .with_session_key(p.seller.receipt_key());
        let worker = match open {
            Some((lease, draws)) => worker.with_open_run(lease, draws),
            None => super::serving_profile(worker),
        };
        Ok((worker, file))
    })();
    let (mut worker, file) = match opened {
        Ok(v) => v,
        Err(e) => {
            let _ = rt.block_on(m.tx.send(Err("job admission refused".into())));
            return Err(e);
        }
    };
    respond!(rt, m.tx, Ok(()));
    paid(
        rt,
        conn,
        &mut worker,
        &file,
        &r,
        &acceptance,
        &lease,
        net,
        &mut p.holds,
        &mut p.drop_once,
        &mut p.drop_payment,
    )
}

/// Admit a buyer agent's open run: its spending grant from the buyer must give the agent
/// `PURCHASE` on this market's model, and the reservation's amount must fit what is left of the
/// grant's cap after every purchase this operator has admitted under it (`PurchaseBook`, kept in
/// `state/purchases.bin`). The purchase names the operator's acceptance as the offer and the
/// run's lease with the reservation as the order, so one tag pays for one run of one order.
/// Returns the lease and draws the worker serves.
fn open_run(
    state: &Path,
    net: &dreggference_node::market_network::Deployment,
    r: &ReservationRequest,
    acceptance: &Acceptance,
    o: wire::OpenRun,
) -> super::Result<([u8; 32], Vec<([u8; 32], [u8; 32])>)> {
    use dreggference_node::market_authority::PurchaseBook;
    if o.draws.is_empty() || o.draws.len() > 4096 {
        return Err("open run needs one draw per step".into());
    }
    let agent: [u8; dreggference_wire::mldsa44::MLDSA44_PK_LEN] =
        o.agent.as_slice().try_into().map_err(|_| "agent key is not an ML-DSA-44 key")?;
    let grant = dregg_authmesh::GrantRecord::from_bytes(&o.grant).map_err(|e| format!("spending grant: {e:?}"))?;
    let purchase = super::open_run::OpenRunSpec::purchase(&o.lease, r, acceptance)?;
    let path = state.join("purchases.bin");
    let mut book: PurchaseBook = match fs::read(&path) {
        Ok(bytes) => bincode::deserialize(&bytes)?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => PurchaseBook::default(),
        Err(e) => return Err(e.into()),
    };
    let host = dreggference_wire::service_offer::authority::host_id(&net.domain.program, &net.domain.genesis);
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs();
    book.admit(&host, &o.buyer, &agent, &grant, &purchase, &o.tag, now)?;
    let temp = path.with_extension("bin.tmp");
    fs::write(&temp, bincode::serialize(&book)?)?;
    File::open(&temp)?.sync_all()?;
    fs::rename(&temp, &path)?;
    Ok((o.lease, o.draws))
}

#[allow(clippy::too_many_arguments)]
fn paid(
    rt: &Runtime,
    conn: &Connection,
    worker: &mut PaidWorker<'_>,
    file: &Path,
    r: &ReservationRequest,
    acceptance: &Acceptance,
    lease: &LiveLease,
    net: &dreggference_node::market_network::Deployment,
    holds: &mut super::capacity::Capacity,
    drop_response: &mut bool,
    drop_payment: &mut bool,
) -> super::Result<bool> {
    let mut authenticated = false;
    let clock = net.clock()?;
    loop {
        let msg = next(rt, conn, 180)?;
        // Each request is served at the operator's clock as it reads now.
        // The buyer names the slot, which must lie within the stated skew.
        let now = clock.now();
        match msg {
            Call::Authenticate(m) => {
                let answer =
                    SessionChallenge::receive(
                        &m.inner.challenge,
                        r,
                        acceptance,
                        lease,
                        &net.schedule,
                        now,
                    )
                        .and_then(|challenge| worker.authenticate_session(&challenge))
                        .map(|response| response.to_bytes().to_vec());
                respond!(rt, m.tx, answer);
                authenticated = true;
            }
            _ if !authenticated => return Err("session required".into()),
            Call::Offer(m) => {
                let answer = net
                    .schedule
                    .peer_slot(now, m.inner.slot)
                    .and_then(|slot| worker.offer(slot))
                    .map(|v| v.0);
                respond!(rt, m.tx, answer);
            }
            Call::Prove(m) => {
                let tx = m.tx;
                let start = Instant::now();
                let result = net
                    .schedule
                    .peer_slot(now, m.inner.slot)
                    .and_then(|slot| worker.respond(m.inner.nonce, slot));
                let bytes = match result.and_then(|data| {
                    if (1..=super::rpc_client::MAX_PROOF).contains(&data.len()) {
                        Ok(data)
                    } else {
                        Err("proof outside transfer bounds".to_string())
                    }
                }) {
                    Ok(data) => data,
                    Err(e) => {
                        let _ = rt.block_on(async {
                            tokio::time::timeout(
                                Duration::from_secs(10),
                                tx.send(Err("worker refused response".into())),
                            )
                            .await
                        });
                        return Err(e.into());
                    }
                };
                eprintln!(
                    "Operator proved or reopened {} bytes in {} ms",
                    bytes.len(),
                    start.elapsed().as_millis()
                );
                if std::mem::take(drop_response) {
                    if std::env::var_os("DREGG_STOP_AFTER_RESPONSE").is_some() {
                        std::process::exit(75);
                    }
                    conn.close(1u32.into(), b"interrupted");
                    return Ok(false);
                }
                let end = ProofPart::End {
                    len: bytes.len() as u64,
                    digest: sha256(&[&bytes]),
                };
                rt.block_on(async {
                    tokio::time::timeout(Duration::from_secs(120), async {
                        for chunk in wire::proof_chunks(&bytes) {
                            tx.send(Ok(ProofPart::Chunk(chunk.to_vec())))
                                .await
                                .map_err(|_| "proof stream interrupted")?;
                        }
                        tx.send(Ok(end))
                            .await
                            .map_err(|_| "proof completion interrupted")
                    })
                    .await
                    .map_err(|_| "proof transfer deadline")?
                })?;
            }
            Call::History(m) => {
                let h = worker.payment_history()?;
                respond!(
                    rt,
                    m.tx,
                    Ok(wire::Tip {
                        leaf: h.leaf,
                        index: h.index,
                        voucher: h.voucher.to_wire_bytes().to_vec(),
                        tokens: h.accepted_tokens
                    })
                );
            }
            Call::Pay(m) => {
                let wire::Pay {
                    frame,
                    tick,
                    digest,
                } = m.inner;
                let accepted = frontier::commit_payment(worker, file, &frame, tick, digest);
                if accepted.is_ok() && std::mem::take(drop_payment) {
                    conn.close(1u32.into(), b"interrupted");
                    return Ok(false);
                }
                respond!(rt, m.tx, accepted);
            }
            Call::Finish(m) => {
                let closed = if worker.voucher().tick == 0 {
                    Err("no service acknowledged".to_string())
                } else {
                    holds.finish(r)
                };
                // A durable close counts even if the buyer misses its ACK.
                // A refusal is a reply, never a silently dropped sender.
                let reply = closed
                    .as_ref()
                    .map(|_| ())
                    .map_err(|_| "finish refused".to_string());
                let _ = rt.block_on(async {
                    tokio::time::timeout(Duration::from_secs(10), m.tx.send(reply)).await
                });
                closed?;
                return Ok(true);
            }
            _ => return Err("request outside active service".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use irpc::Client;

    #[test]
    fn busy_operator_refuses_bids_without_queuing_work() {
        peer::runtime().unwrap().block_on(async {
            tokio::time::timeout(Duration::from_secs(10), async {
                let addr = "127.0.0.1:0".parse().unwrap();
                let server = peer::bind(addr, None, ALPN).await.unwrap();
                let route = peer::descriptor(&server).unwrap();
                let client = peer::bind(addr, None, ALPN).await.unwrap();
                // Keep the receiver alive but occupied, as during proving.
                let (tx, rx) = std::sync::mpsc::sync_channel(0);
                let listener = tokio::spawn(accept(server.clone(), tx));
                let conn = peer::connect(&client, &route, ALPN).await.unwrap();
                let rpc = Client::<MarketProtocol>::boxed(conn.clone());
                let refusal = rpc.rpc(wire::Quote { request: vec![] }).await.unwrap();
                assert_eq!(refusal.unwrap_err(), wire::AdmissionError::Busy);
                assert!(matches!(
                    rx.try_recv(),
                    Err(std::sync::mpsc::TryRecvError::Empty)
                ));
                conn.close(0u32.into(), b"done");
                listener.abort();
                client.close().await;
                server.close().await;
            })
            .await
            .expect("a busy operator must answer independent discovery promptly");
        });
    }
}
