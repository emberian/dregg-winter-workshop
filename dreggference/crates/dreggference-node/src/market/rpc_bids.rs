//! Typed price requests and durable holds. A single buyer runtime fans out
//! over one ephemeral endpoint per local route. Directory order is retained
//! across refusals, timeouts and differing response times.
use dreggference_node::paid_service::{
    market_rpc::{MarketProtocol, Quote, Reserve, ALPN},
    peer,
};
use dreggference_sdk::provider_market::{
    Acceptance, Request, ReservationRequest, SignedOffer, MAX_BIDDERS,
};
use iroh::Endpoint;
use irpc::Client;
use std::{
    collections::BTreeMap,
    net::SocketAddr,
    path::{Path, PathBuf},
    time::Duration,
};
use tokio::{
    task::JoinSet,
    time::{timeout, timeout_at, Instant},
};

const BID_WINDOW: Duration = Duration::from_secs(5);
const RESERVATION_WINDOW: Duration = Duration::from_secs(5);

fn route(path: &Path) -> Result<(&str, SocketAddr), String> {
    let address = path.to_str().ok_or("invalid provider address")?;
    let peer_addr = peer::parse(address)?;
    let dest = peer_addr
        .ip_addrs()
        .next()
        .copied()
        .ok_or("missing direct provider address")?;
    Ok((address, peer::local_addr(dest)?))
}

async fn quote(endpoint: Endpoint, remote: String, request: Request) -> Option<SignedOffer> {
    let conn = peer::connect(&endpoint, &remote, ALPN).await.ok()?;
    let client = Client::<MarketProtocol>::boxed(conn.clone());
    let reply = client
        .rpc(Quote {
            request: request.to_bytes().to_vec(),
        })
        .await;
    conn.close(0u32.into(), b"quote");
    // The shared ranking pass checks signature, tender, payout and budget.
    SignedOffer::from_bytes(&reply.ok()?.ok()?).ok()
}

pub(super) fn bids(
    endpoints: &[PathBuf],
    tender: Request,
) -> Result<Vec<Option<SignedOffer>>, String> {
    if endpoints.is_empty() || endpoints.len() > MAX_BIDDERS {
        return Err("invalid iroh roster size".into());
    }
    peer::runtime()?.block_on(async {
        let mut replies = vec![None; endpoints.len()];
        let deadline = Instant::now() + BID_WINDOW;
        let mut routes = BTreeMap::<SocketAddr, Endpoint>::new();
        let mut requests = JoinSet::new();
        for (index, path) in endpoints.iter().enumerate() {
            let Ok((remote, src)) = route(path) else {
                continue;
            };
            let endpoint = match routes.entry(src) {
                std::collections::btree_map::Entry::Occupied(e) => e.get().clone(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let Ok(Ok(bound)) = timeout_at(deadline, peer::bind(src, None, ALPN)).await
                    else {
                        continue;
                    };
                    e.insert(bound).clone()
                }
            };
            let remote = remote.to_owned();
            requests.spawn(async move {
                let response = timeout_at(deadline, quote(endpoint, remote, tender))
                    .await
                    .ok()
                    .flatten();
                (index, response)
            });
        }
        while let Some(result) = requests.join_next().await {
            let (index, bid) = result.map_err(|_| "market bid task failed")?;
            replies[index] = bid;
        }
        // Drop the clients and allow all route endpoints to flush concurrently.
        let mut closing = JoinSet::new();
        for ep in routes.into_values() {
            closing.spawn(async move { ep.close().await });
        }
        while closing.join_next().await.is_some() {}
        Ok(replies)
    })
}

enum Attempt {
    Interrupted,
    Complete(Result<Acceptance, String>),
}

async fn reserve_once(endpoint: &Endpoint, remote: &str, bytes: &[u8]) -> Attempt {
    let Ok(conn) = peer::connect(endpoint, remote, ALPN).await else {
        return Attempt::Interrupted;
    };
    let client = Client::<MarketProtocol>::boxed(conn.clone());
    let response = client
        .rpc(Reserve {
            reservation: bytes.to_vec(),
        })
        .await;
    conn.close(0u32.into(), b"reservation");
    match response {
        Ok(Ok(data)) => Attempt::Complete(
            data.try_into()
                .map_err(|_| "wrong acceptance length".into()),
        ),
        Ok(Err(_)) => Attempt::Complete(Err("operator declined reservation".into())),
        Err(error) => {
            use irpc::rpc::ErrorCode;
            let interrupted = matches!(
                error.remote_code(),
                None | Some(ErrorCode::RequestAborted | ErrorCode::MessageAborted)
            );
            let kind = std::io::Error::from(error).kind();
            if interrupted
                && !matches!(
                    kind,
                    std::io::ErrorKind::InvalidInput | std::io::ErrorKind::InvalidData
                )
            {
                Attempt::Interrupted
            } else {
                Attempt::Complete(Err("invalid reservation reply".into()))
            }
        }
    }
}

pub(super) fn reserve(socket: &Path, r: &ReservationRequest) -> Result<Acceptance, String> {
    let (remote, src) = route(socket)?;
    let bytes = r.to_bytes().map_err(|e| e.to_string())?;
    peer::runtime()?.block_on(async {
        let endpoint = peer::bind(src, None, ALPN).await?;
        let mut reply = Err("operator reservation interrupted".into());
        // The exact same authenticated reservation may recover a lost reply.
        // Never reissue after a refusal, malformed response or bad signature.
        for _ in 0..3 {
            if let Ok(Attempt::Complete(outcome)) =
                timeout(RESERVATION_WINDOW, reserve_once(&endpoint, remote, &bytes)).await
            {
                reply = outcome;
                break;
            }
        }
        endpoint.close().await;
        reply
    })
}

#[cfg(test)]
mod tests {
    use super::super::{capacity::Capacity, directory};
    use super::*;
    use dreggference_node::{paid_service::market_rpc::MarketMessage, receipt_pq::ReceiptPqKey};
    use dreggference_sdk::provider_market::{BuyerPolicy, Reservation};
    use dreggference_wire::pool5::pool5_scope;
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
    use std::{fs, sync::mpsc, thread};

    #[test]
    fn iroh_reservation_redelivers_after_lost_acceptance() -> super::super::Result<()> {
        let tmp = tempfile::tempdir()?;
        let roster = tmp.path().join("providers");
        let key = ReceiptPqKey::from_xi(&[11; 32]);
        let operator = key.pk_hash();
        let mut holds = Capacity::open(tmp.path(), operator, false)?;
        let (send, receive) = mpsc::sync_channel(1);
        let listener = thread::spawn(move || {
            peer::runtime().unwrap().block_on(async move {
                timeout(Duration::from_secs(20), async move {
                    let local = "127.0.0.1:0".parse().unwrap();
                    let ep = peer::bind(local, None, ALPN).await.unwrap();
                    send.send(peer::descriptor(&ep).unwrap()).unwrap();
                    let mut original = None;
                    for index in 0..3 {
                        let conn = ep.accept().await.unwrap().await.unwrap();
                        let request = irpc::rpc::read_request::<MarketProtocol>(&conn)
                            .await
                            .unwrap()
                            .unwrap();
                        match request {
                            MarketMessage::Quote(msg) => {
                                assert_eq!(index, 0);
                                let tender = Request::from_bytes(&msg.inner.request).unwrap();
                                let reply =
                                    directory::bid_reply(tender, &key, 2, 4, &holds).unwrap();
                                msg.tx.send(Ok(reply.to_bytes().to_vec())).await.unwrap();
                            }
                            MarketMessage::Reserve(msg) => {
                                let r =
                                    ReservationRequest::from_bytes(&msg.inner.reservation).unwrap();
                                let sig =
                                    directory::hold_reply(&r, &key, 2, 4, &mut holds).unwrap();
                                if index == 1 {
                                    original = Some((msg.inner.reservation, sig));
                                    conn.close(0u32.into(), b"response lost");
                                    continue;
                                }
                                assert_eq!(index, 2);
                                assert_eq!(original.take().unwrap(), (msg.inner.reservation, sig));
                                msg.tx.send(Ok(sig.to_vec())).await.unwrap();
                            }
                            _ => panic!("unexpected operation"),
                        }
                        conn.closed().await;
                    }
                    assert!(!holds.available());
                    ep.close().await;
                })
                .await
                .expect("bounded iroh test")
            })
        });
        let remote = receive.recv_timeout(Duration::from_secs(5))?;
        let payee = super::super::escrow::worker_root()?;
        fs::write(
            &roster,
            format!(
                "{} {} {}\n",
                remote,
                bs58::encode(operator).into_string(),
                bs58::encode(payee).into_string()
            ),
        )?;
        let tender = Request {
            id: [1; 32],
            model_plan: [2; 32],
            policy: super::super::policy_digest(),
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            asset: super::super::QUOTE,
            buyer: [42; 32],
            deadline: 500,
        };
        let policy = BuyerPolicy {
            ticks: 3,
            cap: 9,
            max_price: 3,
            incumbent: None,
            switch_cost: 0,
        };
        let (path, plan, offer) = directory::ranked(&roster, tender, policy)?.pop().unwrap();
        let terms =
            Pool5PayWordChannelTerms::open_from_seed(&[14; 32], 3, 2, 500, payee, tender.buyer)
                .unwrap();
        let leaf = terms
            .channel_note(tender.asset, 6, &[15; 32], [17; 24])
            .commitment();
        let r = ReservationRequest::new(
            &plan,
            0,
            Reservation {
                operator,
                offer: &offer,
                terms,
                leaf,
                activate_before: 21,
            },
        )?;
        let sig = directory::reserve(&path, &r)?;
        plan.verify_reservations(&[r.reservation()], &[sig], 20)?;
        listener.join().unwrap();
        Ok(())
    }
}
