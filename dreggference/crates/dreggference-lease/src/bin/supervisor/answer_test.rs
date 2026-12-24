//! Delay the final signed reply on the worker socket until the supervisor
//! forwarded the entire query and both WebSockets and the buyer are gone.
use super::{local_chain, reopen};
use crate::{
    answer, binary, frame_size, hello, make_dir, tests::socket_pair, verify_credit, Worker, SEC,
    WS_LIMIT,
};
use anyhow::{ensure, Context, Result};
use dreggference_lease::eth::{self, encode};
use futures_util::{SinkExt, StreamExt};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    net::Ipv4Addr,
    process::Stdio,
    sync::atomic::{AtomicU32, Ordering::SeqCst},
    time::Duration,
};
use tokio::{
    io::{AsyncRead, AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, UnixStream},
    process::Command,
    sync::oneshot,
    time::{sleep, timeout, Instant},
};
use tokio_tungstenite::tungstenite::Message;

async fn frame(reader: &mut (impl AsyncRead + Unpin)) -> Result<Vec<u8>> {
    let mut h = [0; 16];
    reader.read_exact(&mut h).await?;
    let mut frame = h.to_vec();
    frame.resize(16 + frame_size(&h)?, 0);
    reader.read_exact(&mut frame[16..]).await?;
    Ok(frame)
}

async fn delay_final(
    proxy: UnixStream,
    worker: UnixStream,
    notify: oneshot::Sender<()>,
    gone: oneshot::Receiver<()>,
) -> Result<()> {
    let (mut from_supervisor, mut into_supervisor) = proxy.into_split();
    let (mut from_worker, mut into_worker) = worker.into_split();
    let stop_at = AtomicU32::new(0);
    let requests = async {
        let mut queries = 0;
        for number in 1.. {
            let bytes = frame(&mut from_supervisor).await?;
            if bytes[4..8] == 19u32.to_le_bytes() {
                queries += 1;
            }
            if queries == 96 {
                stop_at.store(number, SeqCst);
            }
            into_worker.write_all(&bytes).await?;
            if queries == 96 {
                break;
            }
        }
        Ok::<_, anyhow::Error>(())
    };
    let replies = async {
        for number in 1.. {
            let reply = frame(&mut from_worker).await?;
            if number == stop_at.load(SeqCst) {
                notify.send(()).unwrap();
                gone.await?;
                sleep(Duration::from_millis(80)).await;
                for part in reply.chunks(997) {
                    into_supervisor.write_all(part).await?;
                    sleep(Duration::from_millis(1)).await;
                }
                break;
            }
            into_supervisor.write_all(&reply).await?;
        }
        Ok::<_, anyhow::Error>(())
    };
    tokio::try_join!(requests, replies)?;
    Ok(())
}

#[tokio::test]
#[ignore = "requires Vulkan, pinned model, private buyer, Anvil, solc and warm sketches"]
async fn both_sockets_gone_before_signed_answer() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let owner = tmp.path().join("owner");
    make_dir(&owner)?;
    let root = tmp.path().join("operator");
    let model = env::var("DREGG_BONSAI_2B_GGUF")?;
    let binary_path = env::var("DWW_BUYER")?;
    let (code, kernel) = local_chain::artifacts()?;
    let chain = local_chain::Chain::new()?;
    let (order, secret, bank) = chain.fund_order(&root, &code, &kernel)?;
    fs::rename(
        root.join("native-deployment.json"),
        root.join("deployment.json"),
    )?;
    let mut service = reopen(&root)?;
    service.worker.model = model.clone().into();
    service.worker.binary = env::var("DWW_TEST_GPU_WORKER")?.into();
    service.keep_final_reply = true;
    service.refresh().await?;
    let grant = json!({"version":1,"network":"ethereum-anvil","escrow":encode(&bank.contract),"channel":encode(&order.channel),"admissionSecret":encode(&secret)});
    let (dir, ticks, lock) = service.admit(&serde_json::to_vec(&grant)?).await?;
    let (mut gpu, mut worker) = service.worker.spawn(Some((&dir, ticks)), Some(&lock))?;
    let pins = timeout(30 * SEC, hello(&mut worker)).await??;
    let ed = pins["worker_ed448_pk"]
        .as_str()
        .context("missing Ed448 pin")?;
    let pq = pins["worker_mldsa44_hash"]
        .as_str()
        .context("missing ML-DSA pin")?;
    let prompt = tmp.path().join("prompt");
    fs::write(&prompt, "The capital of France is")?;
    let outbox = tmp.path().join("outbox");
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
    let mut buyer = Command::new(&binary_path)
        .arg("buy")
        .arg(&prompt)
        .arg(&outbox)
        .args(["--tokens", "1"])
        .env("POOL5_PORT", listener.local_addr()?.port().to_string())
        .env("DPW_WORKER_ED448_PK", ed)
        .env("DPW_WORKER_MLDSA44_HASH", pq)
        .env("DWW_PRIVATE_DIR", &owner)
        .env("DWW_SAVE_PRIVATE", "1")
        .env_remove("DWW_CONDITIONAL_AUTH_SOCK")
        .kill_on_drop(true)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = buyer.stdin.take().context("buyer stdin")?;
    input.write_all(&order.opening).await?;
    let mut output = buyer.stdout.take().context("buyer stdout")?;
    let (mut native, _) = timeout(90 * SEC, listener.accept()).await??;
    native.set_nodelay(true)?;
    let mut nonce = [0; 32];
    native.read_exact(&mut nonce).await?;
    ensure!(nonce == order.session);
    let (mut control, mut ui_control) = socket_pair().await?;
    let (compute, ui_compute) = socket_pair().await?;
    let (upstream, proxy) = UnixStream::pair()?;
    let (notify, inflight) = oneshot::channel();
    let (dropped, gone) = oneshot::channel();

    let browser = async move {
        let (mut to_compute, mut from_compute) = ui_compute.split();
        let (mut from_buyer, mut to_buyer) = native.into_split();
        let forward = async {
            let mut data = vec![0; WS_LIMIT];
            loop {
                let n = from_buyer.read(&mut data).await?;
                if n == 0 {
                    return Err::<(), _>(anyhow::anyhow!("buyer closed early"));
                }
                to_compute.send(Message::binary(data[..n].to_vec())).await?;
            }
        };
        let responses = async {
            while let Some(frame) = from_compute.next().await {
                let Message::Binary(bytes) = frame? else {
                    anyhow::bail!("unexpected compute message")
                };
                to_buyer.write_all(&bytes).await?;
            }
            Err::<(), _>(anyhow::anyhow!("early disconnect"))
        };
        let transfer = async {
            for tick in 1..=3 {
                let mut voucher = [0; 108];
                output.read_exact(&mut voucher).await?;
                ui_control.send(Message::binary(voucher.to_vec())).await?;
                ensure!(binary(&mut ui_control).await? == [tick]);
                input.write_all(&[tick]).await?;
            }
            inflight.await?;
            Ok::<_, anyhow::Error>(())
        };
        tokio::select! {r=forward=>r?,r=responses=>r?,r=transfer=>r?}
        buyer.kill().await?;
        drop((to_compute, from_compute, ui_control));
        dropped.send(()).unwrap();
        Ok::<_, anyhow::Error>(())
    };
    let run = service.stream(
        &mut control,
        &dir,
        ticks,
        compute,
        upstream,
        Instant::now() + 120 * SEC,
    );
    let (result, bridge, user) = timeout(150 * SEC, async {
        tokio::join!(run, delay_final(proxy, worker, notify, gone), browser)
    })
    .await?;
    user?;
    bridge?;
    ensure!(result.is_err(), "no control connection or voucher survived");
    let _ = gpu.kill().await;
    Worker::release(lock)?;
    verify_credit(&dir, 3)?;
    service.bank.collect(&dir).await?;
    drop(service);
    let query = fs::read(owner.join("query"))?;
    let request = hex::encode(&query[80..112]);
    let channel = hex::encode(order.channel);
    let path = owner.join("reply");
    ensure!(!path.try_exists()? && !outbox.join("step-1").try_exists()?);
    answer::export(
        [
            "--root".into(),
            root.display().to_string(),
            "--channel".into(),
            channel.clone(),
            "--request".into(),
            request.clone(),
            "--output".into(),
            path.display().to_string(),
        ]
        .into_iter(),
    )?;

    let reply = fs::read(&path)?;
    let result = Command::new(binary_path)
        .arg("resume")
        .arg(prompt)
        .arg(&owner)
        .env_clear()
        .env("DREGG_BONSAI_2B_GGUF", model)
        .env("DWW_RESUME_CHANNEL", channel)
        .env("DWW_RESUME_SEQ", "96")
        .env("DWW_RESUME_PIN", hex::encode(Sha256::digest(query)))
        .env("DWW_RESUME_REPLY_PIN", hex::encode(Sha256::digest(reply)))
        .env("DPW_WORKER_ED448_PK", ed)
        .env("DPW_WORKER_MLDSA44_HASH", pq)
        .env("RAYON_NUM_THREADS", "2")
        .env("DSIG_THREADS", "2")
        .output()
        .await?;
    ensure!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let read: Value = serde_json::from_slice(&result.stdout)?;
    ensure!(read["request_sha256"] == request && read["tokens"] == json!([11751, 13]));
    let settled: Value = serde_json::from_slice(&fs::read(dir.join("settled.json"))?)?;
    let mut hash = [0; 32];
    hex::decode_to_slice(
        settled["hash"].as_str().unwrap().trim_start_matches("0x"),
        &mut hash,
    )?;
    let payment = eth::statement(&bank, &order.channel, &hash, 3, bank.price)?;
    ensure!(chain.count(order.signer)? == 1 && payment.refundable_wei == local_chain::PRICE);
    println!("Fresh buyer recovered the original signed response after both WebSockets disappeared. Three paid ticks, one refundable, one nonce.");
    Ok(())
}
