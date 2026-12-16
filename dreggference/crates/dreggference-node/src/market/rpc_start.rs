//! One buyer handshake on a pinned iroh connection. An interrupted attempt
//! returns to the purchase controller for a fresh challenge. Explicit refusals
//! and invalid signatures are terminal, regardless of any text from the peer.
use super::{
    access, codec,
    rpc_client::{Failure, PeerWorker},
    LiveLease, ReservationRequest, Result, SessionChallenge, QUOTE,
};
use dreggference_node::paid_service::{
    market_rpc::{self as rpc, MarketProtocol},
    peer,
    session::{SessionResponse, VerifiedSession},
};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use irpc::Client;
use std::{fs::File, future::Future, io::Read, path::Path, time::Duration};

const DOMAIN: &[u8] = b"dreggference/operator-opening/v1";
const INTERRUPTED: &str = "interrupted iroh activation";

pub(super) fn is_disconnect(error: &str) -> bool {
    error == INTERRUPTED
}

async fn receive<T>(
    operation: impl Future<Output = irpc::Result<std::result::Result<T, String>>>,
) -> Result<T> {
    let reply = tokio::time::timeout(Duration::from_secs(30), operation)
        .await
        .map_err(|_| Failure::Interrupted)
        .and_then(|r| r.map_err(Failure::from))
        .and_then(|r| r.map_err(|_| Failure::Refused));
    match reply {
        Ok(value) => Ok(value),
        Err(Failure::Interrupted) => Err(INTERRUPTED.into()),
        Err(Failure::Invalid) => Err("invalid activation reply".into()),
        Err(Failure::Refused) => Err("operator refused activation".into()),
    }
}

fn verify_operator(
    reservation: &ReservationRequest,
    binding: [u8; 32],
    signature: &[u8],
) -> Result<()> {
    let sig: &[u8; MLDSA44_SIG_LEN] = signature
        .try_into()
        .map_err(|_| "invalid operator signature size")?;
    let message = sha256(&[DOMAIN, &binding, &reservation.to_bytes()?]);
    if !mldsa44_verify(&reservation.offer.attestation.pk, &message, DOMAIN, sig) {
        return Err("operator signature does not match this iroh connection and order".into());
    }
    Ok(())
}

fn opening(
    dir: &Path,
    r: &ReservationRequest,
    challenge: &SessionChallenge,
) -> Result<rpc::Activate> {
    let (o, t) = codec::read_opening(
        dir,
        r.terms.max_ticks,
        r.terms.unit_price,
        r.terms.expiry_slot,
    )?;
    let amount = t
        .registered_amount()
        .map_err(|_| "invalid reservation amount")?;
    if t != r.terms
        || o.scope != r.plan.request.scope
        || r.plan.request.asset != QUOTE
        || t.channel_note(QUOTE, amount, &o.secret, o.salt)
            .commitment()
            != r.leaf
    {
        return Err("opening differs from accepted channel".into());
    }
    let mut pin = [0; 32];
    let mut source = File::open(dir.join("funded.pin"))?;
    source.read_exact(&mut pin)?;
    if source.read(&mut [0])? != 0 || pin == [0; 32] {
        return Err("invalid funded ledger pin".into());
    }
    Ok(rpc::Activate {
        pin,
        index: u64::from(o.index),
        secret: o.secret,
        salt: o.salt,
        challenge: challenge.wire().to_vec(),
    })
}

// A buyer killed between checkpoint and Prove leaves no FIN. Negotiate
// transport silence independently of the application deadline: iroh keeps
// sending heartbeats while either participant is persisting or proving.
pub(super) fn session_options(heartbeat: Duration) -> iroh::endpoint::ConnectOptions {
    let transport = iroh::endpoint::QuicTransportConfig::builder()
        .keep_alive_interval(heartbeat)
        .default_path_keep_alive_interval(heartbeat)
        .max_idle_timeout(Some(
            (heartbeat * 5).try_into().expect("short QUIC timeout"),
        ))
        .build();
    iroh::endpoint::ConnectOptions::new().with_transport_config(transport)
}

pub(super) fn start(
    socket: &Path,
    dir: &Path,
    reservation: &ReservationRequest,
    challenge: SessionChallenge,
    lease: &LiveLease,
    prompt: &[u32],
    temp: u32,
) -> Result<(PeerWorker, VerifiedSession)> {
    if prompt.is_empty() || prompt.len() > 4096 {
        return Err("invalid prompt length".into());
    }
    let remote = socket.to_str().ok_or("invalid endpoint name")?;
    let endpoint_addr = peer::parse(remote)?;
    let dest = endpoint_addr
        .ip_addrs()
        .next()
        .copied()
        .ok_or("missing operator address")?;
    let runtime = peer::runtime()?;
    let endpoint = runtime.block_on(peer::bind(peer::local_addr(dest)?, None, rpc::ALPN))?;
    let result: Result<_> = runtime.block_on(async {
        let connection = peer::connect_with(
            &endpoint,
            remote,
            rpc::ALPN,
            session_options(Duration::from_secs(2)),
        )
        .await
        .map_err(|e| {
            if e == peer::INTERRUPTED {
                INTERRUPTED.to_owned()
            } else {
                e
            }
        })?;
        let client = Client::<MarketProtocol>::boxed(connection.clone());
        let identity = receive(client.rpc(rpc::Identify {
            reservation: reservation.to_bytes()?,
        }))
        .await?;
        verify_operator(reservation, peer::binding(&connection)?, &identity)?;
        let activation = receive(client.rpc(opening(dir, reservation, &challenge)?)).await?;
        let session = challenge.verify(&SessionResponse::from_bytes(&activation.signature)?, 20)?;
        session.check_lease(lease, reservation.plan.request.model_plan, 20)?;
        let proof = access::answer(dir, reservation, session.digest(), &activation.nonce)?;
        receive(client.rpc(rpc::Begin { proof })).await?;
        receive(client.rpc(rpc::Prompt {
            tokens: prompt.to_vec(),
            temperature: temp,
        }))
        .await?;
        Ok((connection, session))
    });
    match result {
        Ok((connection, session)) => Ok((PeerWorker::new(runtime, endpoint, connection), session)),
        Err(error) => {
            runtime.block_on(endpoint.close());
            Err(error)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_node::{paid_service::market_rpc::MarketMessage, receipt_pq::ReceiptPqKey};
    use std::{sync::mpsc, thread};

    #[test]
    fn heartbeats_preserve_idle_work_but_detect_a_silent_buyer() {
        // Park a current-thread buyer runtime to simulate abrupt loss without
        // closing its connection. The operator runs on independent threads.
        let operator = peer::runtime().unwrap();
        let buyer = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let addr = "127.0.0.1:0".parse().unwrap();
        let server = operator
            .block_on(peer::bind(addr, None, rpc::ALPN))
            .unwrap();
        let route = peer::descriptor(&server).unwrap();
        let incoming = operator.spawn(async move {
            let conn = server.accept().await.unwrap().await.unwrap();
            (server, conn)
        });
        let (client, conn) = buyer.block_on(async {
            let client = peer::bind(addr, None, rpc::ALPN).await.unwrap();
            let conn = peer::connect_with(
                &client,
                &route,
                rpc::ALPN,
                session_options(Duration::from_millis(200)),
            )
            .await
            .unwrap();
            // More than one negotiated idle window with no application calls.
            tokio::time::sleep(Duration::from_millis(1600)).await;
            let mut tx = conn.open_uni().await.unwrap();
            tx.write_all(b"alive").await.unwrap();
            tx.finish().unwrap();
            tx.stopped().await.unwrap();
            (client, conn)
        });
        operator.block_on(async {
            let (server, active) = incoming.await.unwrap();
            let mut rx = active.accept_uni().await.unwrap();
            assert_eq!(rx.read_to_end(16).await.unwrap(), b"alive");
            let reason = tokio::time::timeout(Duration::from_secs(6), active.closed())
                .await
                .expect("silent buyer retained the operator");
            assert!(
                matches!(reason, iroh::endpoint::ConnectionError::TimedOut),
                "{reason:?}"
            );
            server.close().await;
        });
        drop(conn);
        buyer.block_on(client.close());
    }

    #[test]
    fn opening_signature_binds_exact_order_and_connection() -> Result<()> {
        let root = tempfile::tempdir()?;
        let (mut order, _, _, _) =
            super::super::prompt_tests::order(&root.path().join("order"), [42; 32]);
        let operator = ReceiptPqKey::from_xi(&[61; 32]);
        let signature = operator
            .sign_message(&sha256(&[DOMAIN, &[7; 32], &order.to_bytes()?]), DOMAIN)
            .unwrap();
        verify_operator(&order, [7; 32], &signature)?;
        assert!(verify_operator(&order, [8; 32], &signature).is_err());
        order.leaf[0] ^= 1;
        assert!(verify_operator(&order, [7; 32], &signature).is_err());
        Ok(())
    }

    #[test]
    fn invalid_identity_and_explicit_refusal_stop_before_opening() -> Result<()> {
        let root = tempfile::tempdir()?;
        let dir = root.path().join("order");
        let (r, lease, _, acceptance) = super::super::prompt_tests::order(&dir, [42; 32]);
        let (send, receive) = mpsc::sync_channel(1);
        let server = thread::spawn(move || {
            peer::runtime().unwrap().block_on(async {
                tokio::time::timeout(Duration::from_secs(15), async {
                    let ep = peer::bind("127.0.0.1:0".parse().unwrap(), None, rpc::ALPN)
                        .await
                        .unwrap();
                    send.send(peer::descriptor(&ep).unwrap()).unwrap();
                    for malformed in [false, true] {
                        let conn = ep.accept().await.unwrap().await.unwrap();
                        let MarketMessage::Identify(request) =
                            irpc::rpc::read_request::<MarketProtocol>(&conn)
                                .await
                                .unwrap()
                                .unwrap()
                        else {
                            panic!("expected operator identity request")
                        };
                        let reply = if malformed {
                            Ok(vec![0; MLDSA44_SIG_LEN])
                        } else {
                            Err(INTERRUPTED.into())
                        };
                        request.tx.send(reply).await.unwrap();
                        conn.closed().await;
                    }
                    ep.close().await;
                })
                .await
                .expect("identity checks should not require inference")
            })
        });
        let endpoint = receive.recv_timeout(Duration::from_secs(5))?;
        // The order deliberately has no opening on disk. Either failure must
        // precede local opening access and must never be retried as EOF.
        for (nonce, expected) in [
            (1, "operator refused activation"),
            (2, "operator signature does not match"),
        ] {
            let challenge =
                SessionChallenge::for_lease(&r, &acceptance, &lease, 20, 20, [nonce; 32])?;
            let err = match start(
                Path::new(&endpoint),
                &dir,
                &r,
                challenge,
                &lease,
                &[8],
                65536,
            ) {
                Err(e) => e.to_string(),
                Ok(_) => panic!("accepted invalid operator"),
            };
            assert!(err.starts_with(expected), "{err}");
            assert!(!is_disconnect(&err));
        }
        server.join().unwrap();
        Ok(())
    }
}
