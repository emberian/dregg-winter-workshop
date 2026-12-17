//! Local checks only: no keypair, RPC or live worker.
use super::*;
use std::os::unix::fs::PermissionsExt;

fn offer() -> Map<String, Value> {
    let mut o = pins();
    o.insert("available".into(), json!(true));
    o.insert("checked_unix_s".into(), json!(500));
    o.insert("observed_unix_s".into(), json!(500));
    o.insert("status".into(), json!("ready"));
    o
}

fn raw(o: &Map<String, Value>) -> Vec<u8> {
    serde_json::to_vec(o).unwrap()
}

#[test]
fn untrusted_offer_cannot_change_pins_or_terms() {
    let o = offer();
    let owner = o["worker_owner"].as_str().unwrap().to_owned();
    assert_eq!(check_offer(&raw(&o), Some(&owner), 559).unwrap(), o);
    for (field, value) in &o {
        let alt = match field.as_str() {
            "version" => json!(true),
            "available" => json!(1),
            "checked_unix_s" => json!(440),
            "observed_unix_s" => json!(501),
            _ => match value {
                Value::Number(n) => json!(n.as_u64().unwrap() + 1),
                Value::String(s) => {
                    let first = if s.starts_with('0') { "1" } else { "0" };
                    json!(format!("{first}{}", &s[1..]))
                }
                _ => unreachable!(),
            },
        };
        let mut changed = o.clone();
        changed.insert(field.clone(), alt);
        assert!(check_offer(&raw(&changed), None, 500).is_err(), "{field}");
    }
    let base = raw(&o);
    let duplicate = [&base[..base.len() - 1], br#","available":true}"#].concat();
    assert!(check_offer(&duplicate, None, 500).is_err());
    let oversized = [&[b' '; OFFER_LIMIT + 1][..], &base].concat();
    assert!(check_offer(&oversized, None, 500).is_err());
    assert!(check_offer(&base, Some(&"cc".repeat(32)), 500).is_err());
    assert!(check_offer(&base, None, 499).is_err());
    assert!(matches!(
        check_offer(br#"{"available":false}"#, None, 0),
        Err(Refusal::Unavailable)
    ));
}

/// Records every process the purchase would start.
#[derive(Default)]
struct Recorder {
    calls: Vec<Vec<String>>,
    offer: Option<Map<String, Value>>,
    next: Vec<Map<String, Value>>,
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
        check_offer(&raw(&o), owner, 559)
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
    let owner = pins()["worker_owner"].as_str().unwrap().to_owned();
    let order = args(&[
        "buy", "prompt", d.to_str().unwrap(), "--devnet-payer", "unused", "--max-lamports", "4",
        "--worker-owner", &owner,
    ]);
    let mut host = Recorder::default();
    assert!(run(&order, &mut host).is_err());
    assert!(!d.exists());
    assert_eq!(host.calls, vec![vec!["buyer".to_owned(), "prepare".into(), tmp.path().parent().map(|_| order.prompt.as_ref().unwrap().display().to_string()).unwrap()]]);
    fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
    let mut host = Recorder { offer: Some(offer()), ..Default::default() };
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
        let mut host = Recorder { offer: Some(offer()), ..Default::default() };
        assert!(run(&order, &mut host).is_err(), "{count} {cap}");
        assert!(host.calls.is_empty());
    }
    fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
    let reuse = args(&["use-funded", "prompt", d.to_str().unwrap(), "--tokens", "5"]);
    let mut host = Recorder { offer: Some(offer()), ..Default::default() };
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
    let mut host = Recorder { offer: Some(offer()), ..Default::default() };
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
    let mut other = offer();
    other.insert("worker_owner".into(), json!("99".repeat(32)));
    let mut host = Recorder { offer: Some(offer()), next: vec![offer(), other], ..Default::default() };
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
    let owner = pins()["worker_owner"].as_str().unwrap().to_owned();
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
