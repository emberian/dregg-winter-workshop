//! Typed price requests and durable holds. A single buyer runtime fans out
//! over one ephemeral endpoint per local route. Directory order is retained
//! across refusals, timeouts and differing response times.
use dreggference_node::paid_service::{
    market_rpc::{AdmissionError, MarketProtocol, Quote, Reserve, ALPN},
    peer,
};
use dreggference_sdk::provider_market::{
    Acceptance, Request, ReservationRequest, MAX_BIDDERS,
};
use dreggference_node::market_authority::ServedBid;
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
/// Through a relay a client first joins the relay, then the operator's
/// handshake crosses it: both windows grow.
const RELAYED_WINDOW: Duration = Duration::from_secs(30);

fn window(direct: Duration) -> Result<Duration, String> {
    Ok(if peer::reach()?.relayed() {
        RELAYED_WINDOW
    } else {
        direct
    })
}
// A zero-capacity handoff can miss the instant the service thread returns
// to recv(). Allow two short retries without queueing behind generation.
const BACKOFF: [Duration; 2] = [Duration::from_millis(10), Duration::from_millis(40)];

fn route(path: &Path) -> Result<(&str, SocketAddr), String> {
    let address = path.to_str().ok_or("invalid provider address")?;
    Ok((address, peer::source(&peer::parse(address)?)))
}

async fn quote(endpoint: Endpoint, remote: String, request: Request) -> Option<ServedBid> {
    let bytes = request.to_bytes();
    for pause in BACKOFF.into_iter().map(Some).chain([None]) {
        let conn = peer::connect(&endpoint, &remote, ALPN).await.ok()?;
        let client = Client::<MarketProtocol>::boxed(conn.clone());
        let reply = client
            .rpc(Quote {
                request: bytes.to_vec(),
            })
            .await;
        conn.close(0u32.into(), b"quote");
        match reply.ok()? {
            // The shared ranking pass checks signature, tender, payout and budget.
            Ok(raw) => return ServedBid::from_bytes(&raw).ok(),
            Err(AdmissionError::Declined) => return None,
            Err(AdmissionError::Busy) => tokio::time::sleep(pause?).await,
        }
    }
    None
}

pub(super) fn bids(
    endpoints: &[PathBuf],
    tender: Request,
) -> Result<Vec<Option<ServedBid>>, String> {
    if endpoints.is_empty() || endpoints.len() > MAX_BIDDERS {
        return Err("invalid iroh roster size".into());
    }
    peer::runtime()?.block_on(async {
        let mut replies = vec![None; endpoints.len()];
        let deadline = Instant::now() + window(BID_WINDOW)?;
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
    let conn = match peer::connect(endpoint, remote, ALPN).await {
        Ok(conn) => conn,
        Err(e) if e == peer::INTERRUPTED => return Attempt::Interrupted,
        Err(e) => return Attempt::Complete(Err(e)),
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
        Ok(Err(AdmissionError::Busy)) => Attempt::Interrupted,
        Ok(Err(AdmissionError::Declined)) => {
            Attempt::Complete(Err("operator declined reservation".into()))
        }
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
    let budget = window(RESERVATION_WINDOW)?;
    let bytes = r.to_bytes().map_err(|e| e.to_string())?;
    peer::runtime()?.block_on(async {
        let endpoint = peer::bind(src, None, ALPN).await?;
        let mut reply = Err("operator reservation interrupted".into());
        // The exact same authenticated reservation may recover a lost reply.
        // Never reissue after a refusal, malformed response or bad signature.
        for pause in BACKOFF.into_iter().map(Some).chain([None]) {
            if let Ok(Attempt::Complete(outcome)) =
                timeout(budget, reserve_once(&endpoint, remote, &bytes)).await
            {
                reply = outcome;
                break;
            }
            if let Some(pause) = pause {
                tokio::time::sleep(pause).await;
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
    use dreggference_node::paid_service::market_rpc::MarketMessage;
    use dreggference_sdk::provider_market::{BuyerPolicy, Reservation};
    use dreggference_wire::pool5::pool5_scope;
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
    use std::{fs, sync::mpsc, thread};

    #[test]
    fn iroh_reservation_redelivers_after_lost_acceptance() -> super::super::Result<()> {
        let tmp = tempfile::tempdir()?;
        let roster = tmp.path().join("providers");
        let seller = dreggference_node::market_authority::Seller::workshop(
            [11; 57],
            dreggference_node::market_authority::local_endpoint("/operator.sock")?,
            4_000_000_000,
        )?;
        let key = seller.receipt_key();
        let operator = key.pk_hash();
        let net = super::super::net();
        let mut holds = Capacity::open(tmp.path(), operator, false, net.schedule)?;
        let (send, receive) = mpsc::sync_channel(1);
        let listener = thread::spawn(move || {
            peer::runtime().unwrap().block_on(async move {
                timeout(Duration::from_secs(20), async move {
                    let local = "127.0.0.1:0".parse().unwrap();
                    let ep = peer::bind(local, None, ALPN).await.unwrap();
                    send.send(peer::descriptor(&ep).unwrap()).unwrap();
                    let mut original = None;
                    let mut offer_request = None;
                    let mut hold_request = None;
                    for index in 0..6 {
                        let conn = ep.accept().await.unwrap().await.unwrap();
                        let request = irpc::rpc::read_request::<MarketProtocol>(&conn)
                            .await
                            .unwrap()
                            .unwrap();
                        match request {
                            MarketMessage::Quote(msg) => {
                                if index == 0 {
                                    offer_request = Some(msg.inner.request.clone());
                                    msg.tx.send(Err(AdmissionError::Busy)).await.unwrap();
                                    conn.closed().await;
                                    continue;
                                }
                                assert_eq!(index, 1);
                                assert_eq!(offer_request.take().unwrap(), msg.inner.request);
                                let tender = Request::from_bytes(&msg.inner.request).unwrap();
                                let reply =
                                    directory::bid_reply(net, tender, &seller, 2, 4, &holds).unwrap();
                                msg.tx.send(Ok(reply.to_bytes().to_vec())).await.unwrap();
                            }
                            MarketMessage::Reserve(msg) => {
                                if index == 2 {
                                    hold_request = Some(msg.inner.reservation.clone());
                                    msg.tx.send(Err(AdmissionError::Busy)).await.unwrap();
                                    conn.closed().await;
                                    continue;
                                }
                                assert_eq!(hold_request.as_ref().unwrap(), &msg.inner.reservation);
                                if index == 5 {
                                    msg.tx.send(Err(AdmissionError::Declined)).await.unwrap();
                                    conn.closed().await;
                                    break;
                                }
                                let r =
                                    ReservationRequest::from_bytes(&msg.inner.reservation).unwrap();
                                let sig =
                                    directory::hold_reply(net, &r, &key, 2, 4, &mut holds).unwrap();
                                if index == 3 {
                                    original = Some((msg.inner.reservation, sig));
                                    conn.close(0u32.into(), b"response lost");
                                    continue;
                                }
                                assert_eq!(index, 4);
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
            asset: super::super::quote(),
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
        let (path, plan, offer) = directory::ranked(net, &roster, tender, policy)?.pop().unwrap();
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
        let sig = directory::reserve(net, &path, &r)?;
        plan.verify_reservations(&[r.reservation()], &[sig], 20)?;
        assert_eq!(
            directory::reserve(net, &path, &r).unwrap_err(),
            "operator declined reservation"
        );
        listener.join().unwrap();
        Ok(())
    }
}
