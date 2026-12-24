use super::*;
use ed25519_dalek::{Signer, SigningKey};
use sponsor::{Step, CHALLENGE, CLAIMS, SETTLED};
use std::{io::Write, os::unix::fs::symlink};
use tokio_tungstenite::{
    client_async,
    tungstenite::{client::IntoClientRequest, Error},
};

fn put(path: &Path, bytes: impl AsRef<[u8]>) {
    let mut f = OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .unwrap();
    f.write_all(bytes.as_ref()).unwrap();
}
fn fixture() -> (tempfile::TempDir, Arc<Service>) {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("operator");
    make_dir(&root).unwrap();
    make_dir(&root.join("leases")).unwrap();
    make_dir(&temp.path().join("bin")).unwrap();
    // A zero exit without wallet output must never authorize a grant.
    symlink("/bin/true", temp.path().join("bin/inference-tab")).unwrap();
    put(&root.join("owner.prf"), [9; 32]);
    put(&root.join("worker.key"), [8; 57]);
    put(&root.join("offer.json"), offer::test_terms().to_string());
    offer::put_test_grant(&root, now() + 86_400);
    put(
        &root.join("deployment.json"),
        json!({
            "max_ticks":16,"unit_price":1,"pool_id":solana::POOL_ID,
            "worker_owner":"12".repeat(32),"rpc":"PRIVATE",
            "sponsor_key":hex::encode(sponsor_key().verifying_key().to_bytes())
        })
        .to_string(),
    );
    let service = restart(&root);
    capacity(&service);
    (temp, service)
}
fn sponsor_key() -> SigningKey {
    SigningKey::from_bytes(&[7; 32])
}
fn desk(s: &Service) -> &sponsor::Desk {
    &s.bank.sponsored().unwrap().desk
}
// One request as the fee payer sends it: a fresh nonce, then the signature.
fn signed(s: &Service, route: &str, mut body: Value) -> (String, Vec<u8>) {
    let Step::Reply(challenge) = desk(s).request("GET", CHALLENGE, None, &[]) else {
        unreachable!()
    };
    body["nonce"] = serde_json::from_slice::<Value>(&challenge.body).unwrap()["nonce"].clone();
    body["worker_owner"] = json!("12".repeat(32));
    let raw = body.to_string().into_bytes();
    let signature = sponsor_key().sign(&sponsor::signing_bytes(route, &raw));
    (hex::encode(signature.to_bytes()), raw)
}
fn capacity(s: &Service) {
    let (signature, body) = signed(s, CLAIMS, json!({"capacity":true,"fetch":null}));
    let Step::Reply(reply) = desk(s).request("POST", CLAIMS, Some(&signature), &body) else {
        unreachable!()
    };
    assert_eq!(reply.status, 200);
}
fn restart(root: &Path) -> Arc<Service> {
    let worker = Worker {
        key: root.join("worker.key"),
        model: root.join("model"),
        binary: root.join("worker"),
        probe: Mutex::default(),
    };
    let files = ["deployment.json", "offer.json", "serve.grant", "owner.prf", "worker.key"]
        .into_iter()
        .map(|s| {
            let p = root.join(s);
            (p.clone(), fingerprint(&p).unwrap())
        })
        .collect();
    Arc::new(Service {
        keep_final_reply: false,
        origins: vec![SITE.to_owned()],
        root: root.to_owned(),
        worker,
        files,
        pins: json!({}),
        seller: offer::Seller::open(root, &root.join("worker.key")).unwrap(),
        bank: Backend::Solana(solana::Backend::open(root.to_owned()).unwrap()),
        job: Semaphore::new(1),
        pending: Default::default(),
        recovering: AtomicBool::new(true),
        checked: AtomicU64::new(0),
    })
}

#[tokio::test]
async fn child_holds_gpu_after_parent_descriptor_closes() -> Result<()> {
    let (_temp, s) = fixture();
    let gpu = s.worker.reserve()?;
    let mut cmd = Command::new("/bin/cat");
    inherit_gpu(&mut cmd, &gpu)?;
    let mut child = cmd
        .kill_on_drop(true)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()?;
    drop(cmd);
    drop(gpu);
    assert!(!s.worker.free());
    assert!(s.worker.reserve().is_err());
    drop(child.stdin.take());
    ensure!(timeout(2 * SEC, child.wait()).await??.success());
    // Here the last close lets go, and a program another test is starting may
    // hold a copy until its exec: wait for the lock itself.
    let gpu = File::open(&s.worker.key)?;
    let (sender, freed) = oneshot::channel();
    std::thread::spawn(move || sender.send(gpu.lock().map(|()| gpu)));
    Worker::release(timeout(2 * SEC, freed).await???)?;
    assert!(s.worker.free());
    Ok(())
}

// A program between fork and exec has a copy of every descriptor of this
// process. Hold one there and let go of the GPU meanwhile.
#[tokio::test]
async fn released_gpu_is_free_while_another_program_starts() -> Result<()> {
    use std::{io::Read, os::unix::process::CommandExt};
    let (_temp, s) = fixture();
    s.refresh().await?;
    let gpu = s.worker.reserve()?;
    let control = s.root.join("owner.prf");
    let closed = File::open(&control)?;
    closed.try_lock()?;

    let (mut here, there) = std::os::unix::net::UnixStream::pair()?;
    here.set_read_timeout(Some(10 * SEC))?;
    there.set_read_timeout(Some(10 * SEC))?;
    let mut cmd = std::process::Command::new("/bin/cat");
    cmd.stdin(Stdio::null());
    // SAFETY: the child only calls async-signal-safe write and read on a
    // descriptor owned by this closure, with a byte on its own stack.
    unsafe {
        cmd.pre_exec(move || {
            let mut byte = 0u8;
            let (fd, at) = (there.as_raw_fd(), (&raw mut byte).cast());
            if libc::write(fd, at, 1) != 1 || libc::read(fd, at, 1) != 1 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let starting = std::thread::spawn(move || cmd.status());
    here.read_exact(&mut [0])?;

    // The copies are there: a lock that is only closed stays held.
    drop(closed);
    assert!(File::open(&control)?.try_lock().is_err());
    assert_eq!(s.status(), "busy");
    Worker::release(gpu)?;
    assert_eq!(s.status(), "ready");
    Worker::release(s.worker.reserve()?)?;

    here.write_all(&[0])?;
    ensure!(starting.join().unwrap()?.success());
    Ok(())
}

#[tokio::test]
async fn publish_requires_wallet_credit_and_exclusive_gpu() -> Result<()> {
    let (temp, s) = fixture();
    s.refresh().await?;
    assert_eq!(s.status(), "ready");
    let report = s.offer();
    assert!(!report.to_string().contains("PRIVATE"));
    // The ready report carries the offer signed for the registry entry in offer.json, with the
    // bank's terms and the check time it rests on.
    let signed = offer::read_signed(&report)?;
    assert_eq!(signed.offer.payee_owner, [0x12; 32]);
    assert_eq!(signed.offer.issued_unix_s, s.checked.load(SeqCst));
    assert_eq!(signed.offer.session(), Some("wss://worker.example/bonsai"));
    assert!(matches!(
        signed.offer.settlement,
        dreggference_wire::service_offer::Settlement::SolanaPool5 { asset, .. } if asset == [0; 32]
    ));
    let staging = temp.path().join("staging");
    make_dir(&staging)?;
    let name = "aa".repeat(32);
    let staged = staging.join(&name);
    make_dir(&staged)?;
    let credit = staged.join("credit");
    put(&credit, [0; 33]);
    assert!(s.publish(&staging, name.clone(), 4).is_err());
    put(&credit, [vec![0xaa; 32], vec![0]].concat());
    let shared = temp.path().join("hardlink");
    fs::hard_link(&s.worker.key, &shared)?;
    // Pin the hard links as they would exist at startup. A restarted
    // supervisor has heard no capacity statement from the sponsor.
    let s = restart(&s.root);
    assert!(s.publish(&staging, name.clone(), 4).is_err());
    assert!(staged.exists());
    capacity(&s);
    s.refresh().await?;
    let other = File::open(shared)?;
    other.try_lock()?;
    assert_eq!(s.status(), "busy");
    assert!(s.offer().get("offer").is_none());
    assert!(s.publish(&staging, name.clone(), 4).is_err());
    assert!(staged.exists());
    other.unlock()?;
    let (dest, _, lock) = s.publish(&staging, name.clone(), 4)?;
    assert!(s.worker.reserve().is_err());
    Worker::release(lock)?;
    assert!(!staged.exists());
    assert!(verify_credit(&dest, 1).is_err());
    let cold = restart(&s.root);
    assert_eq!(cold.status(), "settlement_pending");
    capacity(&cold);
    cold.refresh().await?;
    assert_eq!(cold.status(), "ready");
    let grant = json!({"request":{"commitment":name,"max_ticks":"4"}});
    let refusal = cold.admit(grant.to_string().as_bytes()).await.unwrap_err();
    assert_eq!(refusal.to_string(), "already admitted");
    put(&cold.root.join("deployment.json"), b"{}");
    assert_eq!(cold.offer()["status"], "offline");
    Ok(())
}

#[tokio::test]
async fn caps_and_wallet_refusal_precede_gpu_start() -> Result<()> {
    let (_temp, s) = fixture();
    s.refresh().await?;
    let name = "e1".repeat(32);
    for bad in [
        json!(4),
        json!(null),
        json!("+4"),
        json!("04"),
        json!("3"),
        json!("20"),
    ] {
        let grant = json!({"request":{"commitment":name,"max_ticks":bad}});
        assert!(s.admit(grant.to_string().as_bytes()).await.is_err());
    }
    for cap in TICK_CAPS {
        let grant = json!({"request":{"commitment":name,"max_ticks":cap.to_string()}});
        let error = s.admit(grant.to_string().as_bytes()).await.unwrap_err();
        // /bin/true can also close stdin before the grant is written.
        assert!(
            error.to_string() == "invalid wallet admission"
                || error
                    .downcast_ref::<io::Error>()
                    .is_some_and(|e| e.kind() == io::ErrorKind::BrokenPipe)
        );
        assert_eq!(s.status(), "ready");
        assert!(!s.root.join("leases").join(&name).exists());
    }
    Ok(())
}

#[tokio::test]
async fn cold_earned_claim_requires_package_then_chain_read_then_fresh_capacity() -> Result<()> {
    let (_temp, s) = fixture();
    let lease = s.root.join("leases").join("34".repeat(32));
    make_dir(&lease)?;
    put(&lease.join("earned"), [42; 108]);
    assert!(s.refresh().await.is_err());
    assert_eq!(s.status(), "settlement_pending");
    put(&lease.join("settlement.json"), b"{}");
    assert!(s.refresh().await.is_err());
    let record = lease.join("settled.signature");
    let paid = "A".repeat(85);
    let report = || {
        let claim = sponsor::claim_id(b"{}");
        signed(&s, SETTLED, json!({"claim":claim,"signature":paid}))
    };
    // The sponsor's report is a request to look. This wallet is /bin/true
    // and reads no chain, so the report settles nothing.
    let (signature, body) = report();
    let bank = s.bank.sponsored().unwrap();
    let reply = bank.sponsor("POST", SETTLED, Some(&signature), &body).await;
    assert_eq!(reply.body, br#"{"settled":false}"#);
    assert!(!record.exists());
    assert_eq!(s.status(), "settlement_pending");
    // The supervisor's own reading decides: nothing executed, another
    // transaction executed, then the reported one.
    for (executed, settled) in [
        (None, false),
        (Some("B".repeat(85)), false),
        (Some(paid.clone()), true),
    ] {
        let (signature, body) = report();
        let Step::Read {
            lease: dir,
            signature: reported,
        } = desk(&s).request("POST", SETTLED, Some(&signature), &body)
        else {
            panic!("expected a chain read");
        };
        assert_eq!(dir, lease);
        let reply = desk(&s).observed(&dir, &reported, executed.as_deref());
        assert_eq!(reply.body, json!({"settled":settled}).to_string().as_bytes());
        assert_eq!(record.exists(), settled);
    }
    assert_eq!(fs::read(&record)?, format!("{paid}\n").as_bytes());
    // The capacity statement made before this settlement no longer counts.
    assert_eq!(s.status(), "sponsor_waiting");
    assert!(s.refresh().await.is_err());
    capacity(&s);
    s.refresh().await?;
    assert_eq!(s.status(), "ready");
    // A record that is not a private regular file is no record. The desk
    // lists the claim again and a verified report replaces the link.
    let old = s.root.join("old");
    fs::rename(&record, &old)?;
    symlink(&old, &record)?;
    let cold = restart(&s.root);
    capacity(&cold);
    assert!(cold.refresh().await.is_err());
    assert_eq!(cold.status(), "settlement_pending");
    let (signature, body) = signed(&cold, CLAIMS, json!({"capacity":false,"fetch":null}));
    let Step::Reply(listed) = desk(&cold).request("POST", CLAIMS, Some(&signature), &body) else {
        unreachable!()
    };
    assert_eq!(
        listed.body,
        json!({"pending":[sponsor::claim_id(b"{}")]}).to_string().as_bytes()
    );
    Ok(())
}

#[test]
fn only_an_executed_worker_collection_names_a_settlement() {
    let paid = "A".repeat(85);
    let inspection = |status: &str, signature: Value| {
        json!({"status":status,"max_ticks":16,"paid_ticks":5,"refund_lamports":11,
            "slot":9,"expiry_slot":10,"signature":signature})
        .to_string()
        .into_bytes()
    };
    for status in ["paid", "partial"] {
        let found = solana::executed_claim(&inspection(status, json!(paid)));
        assert_eq!(found.as_deref(), Some(paid.as_str()));
    }
    for status in ["refunded", "live", "expired", "spent_unknown"] {
        assert_eq!(solana::executed_claim(&inspection(status, json!(paid))), None);
    }
    assert_eq!(solana::executed_claim(&inspection("paid", json!(null))), None);
    assert_eq!(solana::executed_claim(&inspection("paid", json!("0".repeat(85)))), None);
    assert_eq!(solana::executed_claim(b""), None);
}

const SITE: &str = "https://fi-demo.dregg.pro";
// One HTTP request handled as if it had arrived on `door`.
async fn exchange(s: &Service, door: Door, request: Vec<u8>) -> Result<String> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
    let mut client = TcpStream::connect(listener.local_addr()?).await?;
    client.write_all(&request).await?;
    let (stream, _) = listener.accept().await?;
    let _ = s.handle(stream, door).await;
    let mut response = String::new();
    client.read_to_string(&mut response).await?;
    Ok(response)
}
fn post(route: &str, signature: Option<&str>, body: &[u8]) -> Vec<u8> {
    let header = signature.map_or(String::new(), |s| format!("X-Sponsor-Signature: {s}\r\n"));
    let head = format!(
        "POST {route} HTTP/1.1\r\nHost: worker\r\n{header}Content-Length: {}\r\n\r\n",
        body.len()
    );
    [head.as_bytes(), body].concat()
}

#[tokio::test]
async fn sponsor_routes_need_the_fee_payer_signature_on_the_sponsor_port() -> Result<()> {
    let (_temp, s) = fixture();
    let s = restart(&s.root);
    let (signature, body) = signed(&s, CLAIMS, json!({"capacity":true,"fetch":null}));
    // Unsigned, signed by another key, and signed for the other route.
    let other = SigningKey::from_bytes(&[8; 32]).sign(&sponsor::signing_bytes(CLAIMS, &body));
    let crossed = sponsor_key().sign(&sponsor::signing_bytes(SETTLED, &body));
    for wrong in [None, Some(other), Some(crossed)] {
        let wrong = wrong.map(|s| hex::encode(s.to_bytes()));
        let response = exchange(&s, Door::Sponsor, post(CLAIMS, wrong.as_deref(), &body)).await?;
        assert!(response.starts_with("HTTP/1.1 401"), "{response}");
        assert!(!response.contains("pending"));
    }
    assert!(!desk(&s).live());
    assert_eq!(s.status(), "settlement_pending");
    s.recovering.store(false, SeqCst);
    assert_eq!(s.status(), "sponsor_waiting");
    // The same signed bytes on the buyers' port reach no desk.
    let response = exchange(&s, Door::Buyer, post(CLAIMS, Some(&signature), &body)).await?;
    assert!(response.starts_with("HTTP/1.1 404"), "{response}");
    assert!(!desk(&s).live());
    let response = exchange(&s, Door::Sponsor, post(CLAIMS, Some(&signature), &body)).await?;
    assert!(response.starts_with("HTTP/1.1 200"), "{response}");
    assert!(response.ends_with(r#"{"pending":[]}"#), "{response}");
    assert!(desk(&s).live());
    // A nonce is accepted once.
    let response = exchange(&s, Door::Sponsor, post(CLAIMS, Some(&signature), &body)).await?;
    assert!(response.starts_with("HTTP/1.1 401"), "{response}");
    // The sponsor's port serves no buyer route, and the buyers' port no
    // sponsor route.
    let offer = b"GET /v1/inference/offer HTTP/1.1\r\nHost: worker\r\n\r\n".to_vec();
    let response = exchange(&s, Door::Sponsor, offer.clone()).await?;
    assert!(response.starts_with("HTTP/1.1 404"), "{response}");
    let response = exchange(&s, Door::Buyer, offer).await?;
    assert!(response.starts_with("HTTP/1.1 200"), "{response}");
    let challenge = format!("GET {CHALLENGE} HTTP/1.1\r\nHost: worker\r\n\r\n").into_bytes();
    let response = exchange(&s, Door::Buyer, challenge.clone()).await?;
    assert!(response.starts_with("HTTP/1.1 404"), "{response}");
    let response = exchange(&s, Door::Sponsor, challenge).await?;
    assert!(response.contains(r#"{"nonce":""#), "{response}");
    Ok(())
}

#[test]
fn origins_are_exactly_what_a_browser_sends() {
    for good in [SITE, "https://fi.example.org:8443", "http://127.0.0.1:5173"] {
        assert_eq!(origin(good.to_owned()).unwrap(), good);
    }
    for bad in [
        "https://fi-demo.dregg.pro/",
        "https://fi-demo.dregg.pro/bonsai",
        "https://FI-DEMO.dregg.pro",
        "https://fi-demo.dregg.pro:443",
        "wss://fi-demo.dregg.pro",
        "null",
        "",
    ] {
        assert!(origin(bad.to_owned()).is_err(), "{bad}");
    }
}

fn frame(opcode: u32, payload: Vec<u8>) -> Vec<u8> {
    let mut data = Vec::new();
    Frame { opcode, payload }.write(&mut data).unwrap();
    data
}

#[test]
fn no_advance_for_setup_partial_or_unanswered_frames() -> Result<()> {
    let p = Progress::default();
    let mut up = Frames::default();
    let mut down = Frames::default();
    for op in [1, 14, 18].into_iter().chain([19; 24]) {
        for chunk in frame(op, vec![0; 42]).chunks(3) {
            up.feed(chunk, |frame| p.request(frame.opcode))?;
        }
    }
    let bytes = frame(100, vec![1; 125]).repeat(27);
    for chunk in bytes[..bytes.len() - 1].chunks(439) {
        let n = p.replies(&mut down, chunk)?;
        p.answered.fetch_add(n, SeqCst);
    }
    assert!(p.at_tick(1).is_err());
    let last = p.replies(&mut down, &bytes[bytes.len() - 1..])?;
    assert!(p.at_tick(1).is_err());
    p.answered.fetch_add(last, SeqCst);
    assert_eq!(p.at_tick(1)?, 24);
    assert!(p.at_tick(2).is_err());
    assert!(p.replies(&mut down, &frame(100, vec![0])).is_err());
    assert!(p.request(15).is_err());
    assert!(up
        .feed(&[0u8; 16], |frame| p.request(frame.opcode))
        .is_err());
    for _ in 0..128 {
        p.request(19)?
    }
    assert!(p.request(19).is_err());
    assert!(p
        .replies(&mut Frames::default(), &frame(99, vec![0]))
        .is_err());
    Ok(())
}

#[tokio::test]
async fn hello_requires_vulkan_and_key_digest() -> Result<()> {
    let key = [6; 1312];
    for (backend, digest, ok) in [
        ("Vulkan", Sha256::digest(key).to_vec(), true),
        ("cpu", Sha256::digest(key).to_vec(), false),
        ("Vulkan", vec![0; 32], false),
    ] {
        let (mut host, mut gpu) = UnixStream::pair()?;
        let body = [
            (backend.len() as u32).to_le_bytes().as_slice(),
            backend.as_bytes(),
            &[0; 57 + 32],
            &digest,
            &key,
        ]
        .concat();
        gpu.write_all(&frame(100, body)).await?;
        assert_eq!(hello(&mut host).await.is_ok(), ok);
        let mut request = [0u8; 20];
        gpu.read_exact(&mut request).await?;
        assert_eq!(request.as_slice(), frame(1, 1u32.to_le_bytes().to_vec()));
    }
    Ok(())
}

async fn connect(
    addr: std::net::SocketAddr,
    path: &str,
    origins: &[&str],
) -> std::result::Result<Ws, Error> {
    let mut request = format!("ws://{addr}{path}").into_client_request()?;
    for value in origins {
        request
            .headers_mut()
            .append("origin", value.parse().unwrap());
    }
    let stream = TcpStream::connect(addr).await?;
    Ok(client_async(request, stream).await?.0)
}
async fn refuse(addr: std::net::SocketAddr, path: &str, origins: &[&str], code: u16) {
    let Err(Error::Http(response)) = connect(addr, path, origins).await else {
        panic!("expected refusal")
    };
    assert_eq!(response.status(), code);
}

pub(super) async fn socket_pair() -> Result<(Ws, Ws)> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
    let addr = listener.local_addr()?;
    let accept = async {
        let (tcp, _) = listener.accept().await?;
        tokio_tungstenite::accept_async(tcp).await
    };
    Ok(tokio::try_join!(accept, connect(addr, "/", &[]))?)
}

#[tokio::test]
async fn closed_worker_only_waits_for_a_completed_group() -> Result<()> {
    let (_temp, s) = fixture();
    for count in [23, 24] {
        let (mut control, mut buyer) = socket_pair().await?;
        let (compute, mut client) = socket_pair().await?;
        let (worker, mut gpu) = UnixStream::pair()?;
        let test = async {
            let requests = frame(19, vec![0]).repeat(count);
            let replies = frame(100, vec![1]).repeat(count);
            client.send(Message::binary(requests.clone())).await?;
            let mut data = vec![0; requests.len()];
            gpu.read_exact(&mut data).await?;
            ensure!(data == requests);
            gpu.write_all(&replies).await?;
            let mut received = Vec::new();
            while received.len() < replies.len() {
                received.extend(binary(&mut client).await?)
            }
            ensure!(received == replies);
            drop(gpu);
            if count == 24 {
                // Delay the final voucher until after EOF. Wrong length
                // must still reach the control-side voucher parser.
                sleep(Duration::from_millis(25)).await;
                buyer.send(Message::binary(vec![0; 107])).await?;
            }
            Ok::<_, anyhow::Error>(())
        };
        let run = s.stream(
            &mut control,
            &s.root,
            4,
            compute,
            worker,
            tokio::time::Instant::now() + 300 * SEC,
        );
        let (result, transport) = timeout(2 * SEC, async { tokio::join!(run, test) }).await?;
        transport?;
        let expected = if count == 24 {
            "invalid voucher length"
        } else {
            "voucher does not match progress"
        };
        assert_eq!(result.unwrap_err().to_string(), expected);
    }
    Ok(())
}

#[tokio::test]
async fn websocket_admission_origin_single_nonce_and_offer() -> Result<()> {
    let (_temp, s) = fixture();
    s.refresh().await?;
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
    let addr = listener.local_addr()?;
    let service = s.clone();
    let server =
        tokio::spawn(async move { service.listen(listener, Door::Buyer).await });
    let mut http = TcpStream::connect(addr).await?;
    http.write_all(b"GET /v1/inference/offer HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .await?;
    let mut response = String::new();
    http.read_to_string(&mut response).await?;
    assert!(response.starts_with("HTTP/1.1 200") && response.contains("no-store"));
    assert!(!response.contains("PRIVATE"));
    let [_, control, compute] = s.routes();
    refuse(addr, compute, &[], 503).await;
    let site = SITE;
    for path in [control, compute] {
        for origin in [
            "null",
            "",
            "http://fi-demo.dregg.pro",
            "https://fi-demo.dregg.pro/",
            "https://dregg.pro",
        ] {
            refuse(addr, path, &[origin], 403).await;
        }
        refuse(addr, path, &[site, site], 403).await;
    }
    let mut unauthorized = connect(addr, control, &[site]).await?;
    unauthorized.send(Message::binary(vec![0; 64])).await?;
    assert!(
        matches!(unauthorized.next().await,Some(Ok(Message::Close(Some(frame)))) if frame.code==CloseCode::Policy)
    );
    let (sender, received) = oneshot::channel();
    *s.pending.lock().unwrap() = Some(Attachment {
        nonce: [2; 32],
        sender,
    });
    let mut wrong = connect(addr, compute, &[]).await?;
    wrong.send(Message::binary(vec![3; 32])).await?;
    assert!(binary(&mut wrong).await.is_err());
    let mut good = connect(addr, compute, &[site]).await?;
    good.send(Message::binary(vec![2; 32])).await?;
    let mut attached = timeout(2 * SEC, received).await??;
    refuse(addr, compute, &[], 503).await;
    good.send(Message::binary(vec![1, 2, 3])).await?;
    assert_eq!(binary(&mut attached).await?, [1, 2, 3]);
    server.abort();
    Ok(())
}

// Opt in only under the private workshop GPU reservation. No deployment,
// external network, funded bank, wallet, or existing identity is required.
#[tokio::test]
#[ignore = "requires DWW_TEST_GPU_WORKER and DREGG_BONSAI_2B_GGUF"]
async fn native_vulkan_identity_and_private_lease_socket() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let worker = Worker {
        binary: env::var("DWW_TEST_GPU_WORKER")?.into(),
        model: env::var("DREGG_BONSAI_2B_GGUF")?.into(),
        key: temp.path().join("worker.key"),
        probe: Mutex::default(),
    };
    let pins = worker.identify().await?;
    let dir = temp.path().join("ab".repeat(32));
    make_dir(&dir)?;
    put(&dir.join("credit"), [vec![0xab; 32], vec![0]].concat());
    let lock = worker.reserve()?;
    for ticks in [4, 8, 12] {
        let (mut child, mut stream) = worker.spawn(Some((&dir, ticks)), Some(&lock))?;
        assert_eq!(timeout(30 * SEC, hello(&mut stream)).await??, pins);
        drop(stream);
        stop(&mut child).await;
    }
    // Exercise the production control and compute sockets after an
    // isolated publication. A successful HELLO cannot earn a voucher.
    let (_payment, mut service) = fixture();
    let s = Arc::get_mut(&mut service).unwrap();
    s.worker = worker;
    s.pins = pins;
    // Do not open an offer. This test begins at the worker boundary.
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
    let addr = listener.local_addr()?;
    let client = async {
        let mut ctl = connect(addr, "/bonsai/control", &[]).await?;
        ensure!(binary(&mut ctl).await? == [0], "admission ack");
        let mut dpw = connect(addr, "/bonsai/compute", &[]).await?;
        dpw.send(Message::binary(vec![4; 32])).await?;
        let mut capture = Capture::new();
        let request = hello_request();
        capture.request(&request)?;
        let mut bytes = vec![];
        request.write(&mut bytes)?;
        for chunk in bytes.chunks(5) {
            dpw.send(Message::binary(chunk.to_vec())).await?;
        }
        let mut reply = vec![];
        loop {
            reply.extend(binary(&mut dpw).await?);
            if reply.len() >= 16 && reply.len() >= 16 + frame_size(reply[..16].try_into()?)? {
                break;
            }
        }
        capture.reply(&Frame::read(&mut reply.as_slice())?)?;
        ensure!(hex::encode(capture.identity()?.0) == service.pins["worker_ed448_pk"]);
        ctl.send(Message::binary(vec![0; 108])).await?;
        ensure!(binary(&mut ctl).await.is_err(), "unexpected voucher ack");
        Ok::<_, anyhow::Error>(())
    };
    let server = async {
        let (tcp, _) = listener.accept().await?;
        let mut ctl = tokio_tungstenite::accept_async(tcp).await?;
        let run = service.run_worker(&mut ctl, &dir, 16, [4; 32], &lock);
        let attach = async {
            let (tcp, _) = listener.accept().await?;
            service.handle(tcp, Door::Buyer).await
        };
        let (result, connected) = tokio::join!(run, attach);
        connected?;
        assert_eq!(
            result.unwrap_err().to_string(),
            "voucher does not match progress"
        );
        verify_credit(&dir, 0)?;
        ensure!(!dir.join("earned").try_exists()?);
        Ok::<_, anyhow::Error>(())
    };
    timeout(45 * SEC, async { tokio::try_join!(server, client) }).await??;
    Ok(())
}
