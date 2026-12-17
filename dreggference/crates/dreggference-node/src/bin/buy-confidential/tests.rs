//! Local checks only: no keypair, RPC or live worker. `registry` stands in for the Devnet
//! registry: it holds two enrolled workers and accepts exactly their correctly signed offers.
//! What the registry itself checks (identity, bond, model, endpoints, serving grant) is tested by
//! dreggference-wire's service_offer tests and the full_system enrolment test.
use super::*;
use dregg_id::ed448::Ed448SigningKey;
use dreggference_wire::operator_endpoint::{kind, push_entry};
use dreggference_wire::service_offer::{OfferSigner, ServiceOffer, Settlement};
use sha2::{Digest, Sha256};
use std::os::unix::fs::PermissionsExt;

/// The enrolled workers' seeds, and one the registry does not hold.
const WORKER: [u8; 57] = [0x5a; 57];
const SECOND: [u8; 57] = [0x6b; 57];
const UNREGISTERED: [u8; 57] = [0x11; 57];
const PAYEE: [u8; 32] = [0x1e; 32];

fn unhex(s: &str) -> Option<Vec<u8>> {
    (s.len() % 2 == 0).then_some(())?;
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(s.get(i..i + 2)?, 16).ok()).collect()
}

fn bytes32(v: &Value) -> [u8; 32] {
    unhex(v.as_str().unwrap()).unwrap().try_into().unwrap()
}

fn base58(key: &str) -> [u8; 32] {
    description()["solana"][key].as_str().unwrap().parse::<solana_address::Address>().unwrap().to_bytes()
}

/// The hex wire form of an offer by the worker with `seed`, on the pinned terms, issued at
/// `issued`, after `edit`.
fn signed(seed: &[u8; 57], issued: u64, edit: impl FnOnce(&mut ServiceOffer)) -> String {
    let terms = pins();
    let mut endpoints = Vec::new();
    push_entry(&mut endpoints, kind::SESSION, format!("wss://{HOST}/bonsai").as_bytes()).unwrap();
    let mut offer = ServiceOffer {
        program_id: base58("program"),
        cluster_genesis: base58("genesis"),
        operator: [seed[0]; 32],
        model_id: 1,
        model_root: [4; 32],
        model_sha256: bytes32(&terms["model_sha256"]),
        endpoints,
        settlement: Settlement::SolanaPool5 {
            pool: bytes32(&description()["solana"]["pool_id"]),
            asset: bytes32(&terms["asset"]),
        },
        payee_owner: PAYEE,
        unit_price: 1,
        max_ticks: 16,
        ticks_per_token: 4,
        worker_ed448_pk: Ed448SigningKey::from_seed(*seed).verifying_key().0,
        issued_unix_s: issued,
        expires_unix_s: issued + 60,
        quote: None,
    };
    edit(&mut offer);
    hex(&OfferSigner::from_ed448_seed(seed).sign(offer).unwrap().to_bytes())
}

/// A ready worker report carrying `offer`, observed at `observed`.
fn report(offer: &str, observed: i64) -> Vec<u8> {
    serde_json::to_vec(&json!({
        "version": 2, "status": "ready", "available": true, "observed_unix_s": observed, "offer": offer,
    }))
    .unwrap()
}

/// The enrolled worker's offer issued and observed at 500.
fn ready() -> Vec<u8> {
    report(&signed(&WORKER, 500, |_| {}), 500)
}

fn registry(raw: &[u8], _now: u64) -> Result<SignedServiceOffer, OfferRefusal> {
    let refused = |m: &str| OfferRefusal::Refused(m.to_owned());
    let report: Value = serde_json::from_slice(raw).map_err(|_| refused("report"))?;
    let wire = report["offer"].as_str().and_then(unhex).ok_or_else(|| refused("no offer"))?;
    let offer = SignedServiceOffer::from_bytes(&wire).map_err(|e| refused(&format!("{e:?}")))?;
    offer.verify_signature().map_err(|e| refused(&format!("{e:?}")))?;
    let enrolled = [WORKER, SECOND].map(|seed| <[u8; 32]>::from(Sha256::digest(OfferSigner::from_ed448_seed(&seed).pk())));
    if !enrolled.contains(&offer.mldsa44_pk_hash()) {
        return Err(refused("Identity"));
    }
    Ok(offer)
}

#[test]
fn only_a_registered_offer_on_the_pinned_terms_is_accepted() {
    let payee = hex(&PAYEE);
    let accepted = check_offer(&ready(), Some(&payee), 559, &registry).unwrap();
    assert_eq!(accepted["worker_owner"], json!(payee));
    assert_eq!(accepted["endpoint"], json!(format!("wss://{HOST}/bonsai")));
    assert_eq!(accepted["worker_ed448_pk"], json!(hex(&Ed448SigningKey::from_seed(WORKER).verifying_key().0)));
    assert_eq!(accepted["operator"], json!(hex(&[0x5a; 32])));

    // Signed by an enrolled worker, on other terms.
    let other_pool = Settlement::SolanaPool5 { pool: [0xee; 32], asset: bytes32(&pins()["asset"]) };
    let other_asset = Settlement::SolanaPool5 { pool: bytes32(&description()["solana"]["pool_id"]), asset: [0xee; 32] };
    let ethereum =
        Settlement::Ethereum { chain_id: 11155111, escrow: [1; 20], worker: [2; 20], p12: [3; 20], early_ticks: 0, asset: [0; 32] };
    fn edit(f: impl FnOnce(&mut ServiceOffer) + 'static) -> Box<dyn FnOnce(&mut ServiceOffer)> {
        Box::new(f)
    }
    let edits: Vec<(&str, Box<dyn FnOnce(&mut ServiceOffer)>)> = vec![
        ("price", edit(|o| o.unit_price = 2)),
        ("lease", edit(|o| o.max_ticks = 4)),
        ("groups", edit(|o| o.ticks_per_token = 2)),
        ("model", edit(|o| o.model_sha256 = [0xee; 32])),
        ("pool", edit(move |o| o.settlement = other_pool)),
        ("asset", edit(move |o| o.settlement = other_asset)),
        ("ethereum", edit(move |o| o.settlement = ethereum)),
        ("plain socket", edit(|o| {
            o.endpoints.clear();
            push_entry(&mut o.endpoints, kind::SESSION, b"ws://fi-demo.dregg.pro/bonsai").unwrap();
        })),
    ];
    for (name, edit) in edits {
        assert!(check_offer(&report(&signed(&WORKER, 500, edit), 500), None, 559, &registry).is_err(), "{name}");
    }
    // A key the registry does not hold, and a changed signature.
    assert!(check_offer(&report(&signed(&UNREGISTERED, 500, |_| {}), 500), None, 559, &registry).is_err());
    let wire = signed(&WORKER, 500, |_| {});
    let resigned = format!("{}{}", &wire[..wire.len() - 2], if wire.ends_with("00") { "01" } else { "00" });
    assert!(check_offer(&report(&resigned, 500), None, 559, &registry).is_err());
    // Stale or from another clock: issued a minute before now, observed after now, issued after
    // it was observed.
    assert!(check_offer(&report(&signed(&WORKER, 440, |_| {}), 500), None, 500, &registry).is_err());
    assert!(check_offer(&ready(), None, 499, &registry).is_err());
    assert!(check_offer(&report(&signed(&WORKER, 501, |_| {}), 500), None, 501, &registry).is_err());

    let base = ready();
    let duplicate = [&base[..base.len() - 1], br#","available":true}"#].concat();
    assert!(check_offer(&duplicate, None, 500, &registry).is_err());
    let oversized = [&[b' '; OFFER_LIMIT + 1][..], &base].concat();
    assert!(check_offer(&oversized, None, 500, &registry).is_err());
    assert!(check_offer(&base, Some(&"cc".repeat(32)), 500, &registry).is_err());
    assert!(matches!(check_offer(br#"{"available":false}"#, None, 0, &registry), Err(Refusal::Unavailable)));
    let busy = br#"{"version":2,"status":"busy","available":true,"observed_unix_s":500}"#;
    assert!(matches!(check_offer(busy, None, 500, &registry), Err(Refusal::Refused(_))));
}

/// Records every process the purchase would start.
#[derive(Default)]
struct Recorder {
    calls: Vec<Vec<String>>,
    offer: Option<Vec<u8>>,
    next: Vec<Vec<u8>>,
    leases: Vec<(u64, u64)>,
}

impl Host for Recorder {
    fn buyer(&mut self, args: &[&OsStr]) -> Result<()> {
        self.calls
            .push(std::iter::once("buyer".to_owned()).chain(args.iter().map(|a| a.to_string_lossy().into_owned())).collect());
        Ok(())
    }
    fn tab(&mut self, action: &str, dir: &Path, args: &[&OsStr], helius: bool) -> Result<Vec<u8>> {
        let mut call = vec!["tab".to_owned(), action.to_owned(), dir.display().to_string()];
        call.extend(args.iter().map(|a| a.to_string_lossy().into_owned()));
        if helius {
            call.push("--helius".into());
        }
        self.calls.push(call);
        Ok(b"{}".to_vec())
    }
    fn offer(&mut self, _: Option<&Path>, owner: Option<&str>) -> Result<Map<String, Value>, Refusal> {
        let o = if self.next.is_empty() { self.offer.clone() } else { Some(self.next.remove(0)) };
        let o = o.ok_or(Refusal::Unavailable)?;
        check_offer(&o, owner, 559, &registry)
    }
    fn purchase(&mut self, order: &mut Order<'_>) -> Result<()> {
        // Drive the same lease schedule as the live purchase.
        let tokens = order.args.tokens;
        let mut offset = 0;
        while offset < tokens {
            let count = (tokens - offset).min(4);
            if offset > 0 {
                order.next_lease(self, offset, count)?;
            }
            self.leases.push((offset, count));
            offset += count;
        }
        Ok(())
    }
}

fn private_tmp() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    // SAFETY: the tests that read this variable all set it to a private
    // directory they own, and none removes it.
    unsafe { env::set_var("PRIVATE_SKETCH_DIR", tmp.path()) };
    tmp
}

fn args(list: &[&str]) -> Args {
    parse(&list.iter().map(OsString::from).collect::<Vec<_>>()).unwrap()
}

#[test]
fn existing_purchase_or_unavailable_worker_never_funds() {
    let tmp = private_tmp();
    let d = tmp.path().join("order");
    let owner = hex(&PAYEE);
    let order = args(&[
        "buy", "prompt", d.to_str().unwrap(), "--devnet-payer", "unused", "--max-lamports", "4",
        "--worker-owner", &owner,
    ]);
    let mut host = Recorder::default();
    assert!(run(&order, &mut host).is_err());
    assert!(!d.exists());
    assert_eq!(host.calls, vec![vec!["buyer".to_owned(), "prepare".into(), tmp.path().parent().map(|_| order.prompt.as_ref().unwrap().display().to_string()).unwrap()]]);
    fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
    let mut host = Recorder { offer: Some(ready()), ..Default::default() };
    assert!(run(&order, &mut host).is_err());
    assert!(host.calls.is_empty());
    fs::create_dir(d.join("outbox")).unwrap();
    let mut reuse = order;
    reuse.action = Action::UseFunded;
    assert!(run(&reuse, &mut host).is_err());
    assert!(host.calls.is_empty());
}

#[test]
fn whole_order_cap_precedes_any_deposit() {
    let tmp = private_tmp();
    let d = tmp.path().join("order");
    for (count, cap) in [("5", "19"), ("0", "4"), ("65", "260"), ("4", "-1")] {
        let order = args(&[
            "buy", "prompt", d.to_str().unwrap(), "--devnet-payer", "unused", "--tokens", count,
            "--max-lamports", cap,
        ]);
        let mut host = Recorder { offer: Some(ready()), ..Default::default() };
        assert!(run(&order, &mut host).is_err(), "{count} {cap}");
        assert!(host.calls.is_empty());
    }
    fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
    let reuse = args(&["use-funded", "prompt", d.to_str().unwrap(), "--tokens", "5"]);
    let mut host = Recorder { offer: Some(ready()), ..Default::default() };
    assert!(run(&reuse, &mut host).is_err());
    assert!(host.calls.is_empty());
}

#[test]
fn each_deposit_is_exactly_one_lease() {
    let tmp = private_tmp();
    let d = tmp.path().join("order");
    let order = args(&[
        "buy", "prompt", d.to_str().unwrap(), "--devnet-payer", "unused", "--tokens", "9",
        "--max-lamports", "36", "--helius",
    ]);
    let mut host = Recorder { offer: Some(ready()), ..Default::default() };
    run(&order, &mut host).unwrap();
    assert_eq!(host.leases, [(0, 4), (4, 4), (8, 1)]);
    let funds: Vec<_> = host.calls.iter().filter(|c| c[0] == "tab" && c[1] == "fund").collect();
    let dirs: Vec<_> = funds.iter().map(|c| PathBuf::from(&c[2])).collect();
    assert_eq!(dirs, [d.clone(), d.join("lease-2"), d.join("lease-3")]);
    let tails: Vec<_> = funds.iter().map(|c| c[c.len() - 4..].to_vec()).collect();
    assert_eq!(
        tails,
        [["16", "--tokens", "4", "--helius"], ["16", "--tokens", "4", "--helius"], ["4", "--tokens", "1", "--helius"]]
    );
    let last = host.calls.last().unwrap();
    assert_eq!(last[..2], ["buyer".to_owned(), "verify".to_owned()]);
}

#[test]
fn changed_worker_prevents_follow_on_funding() {
    let tmp = private_tmp();
    let d = tmp.path().join("order");
    let order = args(&[
        "buy", "prompt", d.to_str().unwrap(), "--devnet-payer", "unused", "--tokens", "5",
        "--max-lamports", "20",
    ]);
    // The second lease's offer is from another enrolled operator on the same terms.
    let other = report(&signed(&SECOND, 500, |_| {}), 500);
    let mut host = Recorder { offer: Some(ready()), next: vec![ready(), other], ..Default::default() };
    assert!(run(&order, &mut host).is_err());
    let funds = host.calls.iter().filter(|c| c[0] == "tab" && c[1] == "fund").count();
    assert_eq!(funds, 1);
}

async fn serve(handler: impl FnOnce(WebSocketStream<TcpStream>) -> tokio::task::JoinHandle<()> + Send + 'static) -> String {
    let listener = TcpListener::bind(("127.0.0.1", 0)).await.unwrap();
    let addr = listener.local_addr().unwrap();
    tokio::spawn(async move {
        let (tcp, _) = listener.accept().await.unwrap();
        let ws = tokio_tungstenite::accept_async(tcp).await.unwrap();
        handler(ws).await.unwrap();
    });
    format!("ws://{addr}")
}

#[tokio::test]
async fn keepalive_and_exact_ack() {
    let url = serve(|mut ws| {
        tokio::spawn(async move {
            ws.send(Message::Ping(b"ping".to_vec().into())).await.unwrap();
            for data in [Message::binary(vec![0]), Message::binary(vec![1, 1]), Message::text("1"), Message::binary(vec![2])] {
                ws.send(data).await.unwrap();
            }
            // The client answered the ping while waiting for its replies.
            let mut ponged = false;
            while let Some(Ok(m)) = ws.next().await {
                ponged |= matches!(m, Message::Pong(_));
            }
            assert!(ponged);
        })
    })
    .await;
    let mut ws = channel(&format!("{url}/control"), CONTROL_LIMIT).await.unwrap();
    acknowledge(&mut ws, 0).await.unwrap();
    for _ in 0..3 {
        assert!(acknowledge(&mut ws, 1).await.is_err());
    }
    ws.close(None).await.ok();
}

#[tokio::test]
async fn tunnel_admits_only_the_buyer_secret_and_preserves_bytes() {
    let nonce: [u8; 32] = std::array::from_fn(|i| i as u8 + 1);
    let mut payload = vec![0u8; 131075];
    OsRng.fill_bytes(&mut payload);
    for supplied in [[0xaa; 32], nonce] {
        let (seen_tx, seen_rx) = tokio::sync::oneshot::channel();
        let total = payload.len();
        let url = serve(move |mut ws| {
            tokio::spawn(async move {
                let mut seen = Vec::new();
                let mut count = 0;
                while let Some(Ok(Message::Binary(d))) = ws.next().await {
                    if !seen.is_empty() {
                        count += d.len();
                        ws.send(Message::binary(d.clone())).await.unwrap();
                    }
                    seen.push(d.to_vec());
                    if count >= total {
                        // A worker ends its stream with a close frame.
                        ws.close(None).await.ok();
                        break;
                    }
                }
                seen_tx.send(seen).ok();
            })
        })
        .await;
        let listener = TcpListener::bind(("127.0.0.1", 0)).await.unwrap();
        let addr = listener.local_addr().unwrap();
        let task = tokio::spawn(async move { tunnel(&listener, nonce, &url).await.map_err(|e| e.to_string()) });
        let mut local = TcpStream::connect(addr).await.unwrap();
        local.write_all(&supplied[..10]).await.unwrap();
        local.write_all(&supplied[10..]).await.unwrap();
        if supplied != nonce {
            assert_eq!(task.await.unwrap().unwrap_err(), "Local buyer mismatch");
            continue;
        }
        local.write_all(&payload).await.unwrap();
        let mut echoed = vec![0u8; payload.len()];
        local.read_exact(&mut echoed).await.unwrap();
        assert_eq!(echoed, payload);
        drop(local);
        task.await.unwrap().unwrap();
        let seen = seen_rx.await.unwrap();
        assert_eq!(seen[0], nonce);
        assert_eq!(seen[1..].concat(), payload);
        assert!(seen.iter().all(|f| f.len() <= COMPUTE_LIMIT));
    }
}

/// The argument shapes the Compute page copies for each action
/// (dreggference/web/src/flows/service.ts) parse, and flags outside an
/// action's own set are refused.
#[test]
fn page_command_shapes_parse() {
    let owner = hex(&PAYEE);
    let p = |l: &[&str]| parse(&l.iter().map(OsString::from).collect::<Vec<_>>());
    let prepare = p(&["prepare", "/j/prompt.json", "--ids"]).unwrap();
    assert!(prepare.action == Action::Prepare && prepare.ids && prepare.directory.is_none());
    let buy = p(&[
        "buy", "/j/prompt.txt", "/j/purchase", "--helius", "--devnet-payer", "/k.json", "--tokens", "17",
        "--max-lamports", "68", "--worker-owner", &owner,
    ])
    .unwrap();
    assert!(buy.helius && !buy.ids && buy.tokens == 17 && buy.max_lamports == 68);
    assert_eq!(buy.owner.as_deref(), Some(owner.as_str()));
    assert_eq!(buy.directory.as_deref(), Some(Path::new("/j/purchase")));
    let reuse = p(&["use-funded", "/j/restart.txt", "/j/purchase/lease-5", "--tokens", "1", "--worker-owner", &owner])
        .unwrap();
    assert_eq!((reuse.action, reuse.tokens), (Action::UseFunded, 1));
    for (line, action) in [
        (&["status", "/j/purchase/lease-5", "--helius"][..], Action::Status),
        (&["verify", "/j/prompt.json", "/j/purchase", "--ids"][..], Action::Verify),
        (&["refund", "/j/purchase"][..], Action::Refund),
    ] {
        assert_eq!(p(line).unwrap().action, action);
    }
    for bad in [
        &["status", "/j/purchase", "--tokens", "2"][..],
        &["verify", "/j/prompt.txt", "/j/purchase", "--helius"][..],
        &["buy", "/j/prompt.txt", "/j/purchase", "--tokens", "2"][..],
        &["buy", "/j/prompt.txt", "/j/purchase", "--devnet-payer", "/k", "--max-lamports", "8", "--ids", "--ids"][..],
        &["prepare", "/j/prompt.txt", "/j/extra"][..],
    ] {
        assert!(p(bad).is_err(), "{bad:?}");
    }
}
