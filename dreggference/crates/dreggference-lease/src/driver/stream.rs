//! The real native buyer writes QAUTH before its private computation frame.
//! The bridge cannot substitute a request authorized for another projection.
use super::{
    directory, local_chain::Order, now, private_return, put_json, Case, ChildGuard, Paths,
};
use crate::{
    authority::{self, Context as Offer, Mandate},
    capture::{hello_request, Authorization, Capture, Frame},
    eth::{self, Bank, Word},
};
use anyhow::{bail, ensure, Context as _, Result};
use std::{
    fs,
    io::{ErrorKind, Read, Write},
    net::{TcpListener, TcpStream},
    os::{
        fd::OwnedFd,
        unix::{
            net::{UnixListener, UnixStream},
            process::ExitStatusExt,
        },
    },
    path::Path,
    process::{Command, Stdio},
    thread::sleep,
    time::{Duration, Instant},
};

const TIMEOUT: Duration = Duration::from_secs(90);
const PROMPT: &[u8] = b"The capital of France is";

fn wait_accept<T>(
    proc: &mut ChildGuard,
    mut open: impl FnMut() -> std::io::Result<T>,
) -> Result<T> {
    let end = Instant::now() + TIMEOUT;
    loop {
        match open() {
            Ok(item) => return Ok(item),
            Err(e) if e.kind() == ErrorKind::WouldBlock => (),
            Err(e) => return Err(e.into()),
        }
        if let Some(status) = proc.0.try_wait()? {
            bail!("native buyer exited before callback ({status})");
        }
        ensure!(Instant::now() < end, "native buyer callback timeout");
        sleep(Duration::from_millis(2));
    }
}

fn launch(
    paths: &Paths,
    root: &Path,
    credit: Option<&Path>,
    fault: Option<u64>,
) -> Result<(ChildGuard, UnixStream)> {
    let (host, child) = UnixStream::pair()?;
    let mut cmd = Command::new(&paths.worker);
    cmd.arg("--private-socket")
        .arg("--model")
        .arg(&paths.model)
        .arg("--key-file")
        .arg(root.join("worker.key"))
        .args([
            "--mode",
            "stream",
            "--model-id",
            "1",
            "--threads",
            "2",
            "--max-packed-groups",
            "96",
            "--max-frame-mb",
            "8",
            "--handshake-timeout-ms",
            "60000",
        ])
        .stdin(Stdio::from(OwnedFd::from(child)))
        .stdout(Stdio::null());
    if let Some(path) = credit {
        cmd.arg("--pool5-window")
            .arg(path)
            .args(["--pool5-ticks", "4"]);
    }
    if let Some(seq) = fault {
        cmd.arg("--inject-fault-call").arg(seq.to_string());
    }
    host.set_read_timeout(Some(TIMEOUT))?;
    host.set_write_timeout(Some(TIMEOUT))?;
    Ok((ChildGuard(cmd.spawn()?), host))
}

fn assert_not_sent(stream: &TcpStream) -> Result<()> {
    stream.set_read_timeout(Some(Duration::from_millis(45)))?;
    let result = stream.peek(&mut [0u8; 1]);
    stream.set_read_timeout(Some(TIMEOUT))?;
    ensure!(
        matches!(result,Err(ref e) if matches!(e.kind(),ErrorKind::WouldBlock|ErrorKind::TimedOut)),
        "query sent or connection closed before signed custody acknowledgement"
    );
    Ok(())
}

fn stop(proc: &mut ChildGuard) -> Result<()> {
    proc.0.kill()?;
    ensure!(
        proc.0.wait()?.signal() == Some(libc::SIGKILL),
        "native buyer unexpectedly returned"
    );
    Ok(())
}

fn wait_exit(proc: &mut ChildGuard) -> Result<bool> {
    let start = Instant::now();
    loop {
        if let Some(status) = proc.0.try_wait()? {
            return Ok(status.success());
        }
        ensure!(start.elapsed() < TIMEOUT, "buyer did not exit");
        sleep(Duration::from_millis(10));
    }
}

/// Return only after all compute/authorization sockets have gone away.
pub(super) fn session(p: &Paths, o: &Order, bank: &Bank, case: Case, obs: &Word) -> Result<()> {
    let worker_dir = p.lease();
    let (ed, ml) = {
        let (_child, mut worker) = launch(p, &p.operator, None, None)?;
        let hello = hello_request();
        let mut captured = Capture::new();
        captured.request(&hello)?;
        hello.write(&mut worker)?;
        let response = Frame::read(&mut worker)?;
        captured.reply(&response)?;
        captured.identity()?
    };
    crate::setup(&p.operator, &p.verifier, &ed, &ml)?;
    let offer = Offer {
        channel: o.channel,
        session: o.session,
        job: rand::random(),
        worker_ed448: ed,
        mldsa44_pin: ml,
        observer: authority::observer_public(obs),
        deadline: o.expiry - 600,
    };
    let lease = bank.lease(&o.channel)?;
    let seq = if case.conditional() { p.tick * 24 } else { 96 };
    let (_server, mut worker) = launch(
        p,
        &p.operator,
        Some(&worker_dir.join("credit")),
        (case == Case::Fault).then_some(seq),
    )?;
    let prompt = p.dir.join("prompt");
    let outbox = p.dir.join("outbox");
    let owner = p.dir.join("owner");
    eth::atomic_write(&prompt, PROMPT)?;
    let payments = outbox.join("lease-1/authorized");
    let uds = p.dir.join("payer.sock");
    let auth_socket = UnixListener::bind(&uds)?;
    auth_socket.set_nonblocking(true)?;
    let listener = TcpListener::bind(("127.0.0.1", 0))?;
    listener.set_nonblocking(true)?;
    let mut buyer = Command::new(&p.buyer);
    buyer
        .arg("buy")
        .arg(&prompt)
        .arg(&outbox)
        .args(["--tokens", "1"])
        .env("POOL5_PORT", listener.local_addr()?.port().to_string())
        .env("DREGG_BONSAI_2B_GGUF", &p.model)
        .env("DPW_WORKER_ED448_PK", hex::encode(ed))
        .env("DPW_WORKER_MLDSA44_HASH", hex::encode(ml))
        .env_remove("DWW_CONDITIONAL_AUTH_SOCK")
        .env_remove("DWW_CONDITIONAL_AUTH_TICK")
        .env_remove("DWW_SAVE_PRIVATE")
        .env_remove("DWW_PRIVATE_DIR")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    if case.conditional() {
        buyer
            .env("DWW_CONDITIONAL_AUTH_SOCK", &uds)
            .env("DWW_CONDITIONAL_AUTH_TICK", p.tick.to_string());
    } else {
        directory(&owner)?;
        buyer
            .env("DWW_SAVE_PRIVATE", "1")
            .env("DWW_PRIVATE_DIR", &owner);
    }
    let mut buyer = ChildGuard(buyer.spawn()?);
    let mut tx = buyer.0.stdin.take().context("buyer stdin")?;
    let mut rx = buyer.0.stdout.take().context("buyer stdout")?;
    tx.write_all(&o.opening)?;
    let (mut user, _) = wait_accept(&mut buyer, || listener.accept())?;
    user.set_nodelay(true)?;
    user.set_read_timeout(Some(TIMEOUT))?;
    user.set_write_timeout(Some(TIMEOUT))?;
    let mut nonce = [0; 32];
    user.read_exact(&mut nonce)?;
    ensure!(nonce == o.session, "buyer session mismatch");
    let mut capture = Capture::new();
    let mut armed: Option<Mandate> = None;
    let mut answered = 0u64;
    // Count framed DPW traffic only, excluding the session binding and
    // control stream, like the browser transport.
    let (mut bytes_in, mut bytes_out) = (0usize, 0usize);

    loop {
        // Queries are adaptive. The next outbound op19 cannot be assembled
        // until the native decoder has verified the preceding signed answer.
        if case.conditional() && answered + 1 == seq {
            let (mut controller, _) = wait_accept(&mut buyer, || auth_socket.accept())?;
            controller.set_read_timeout(Some(TIMEOUT))?;
            let auth = Authorization::read(&mut controller)?;
            ensure!(
                auth.prefix == capture.prefix() && u64::from(auth.tick) == p.tick,
                "wrong accepted prefix or tick"
            );
            ensure!(capture.identity()? == (ed, ml));
            let grant = authority::arm(
                &p.custody,
                &worker_dir,
                bank,
                &lease,
                &offer,
                &o.payer_key,
                &auth,
                now()?,
            )?;
            ensure!(authority::load(&p.custody, &worker_dir, bank, &lease, &o.channel)? == grant);
            let personal = std::env::var_os("DWW_PERSONAL_CHARGE")
                .context("set DWW_PERSONAL_CHARGE to the native Bushel companion")?;
            dreggference_lease::suspend(
                &p.operator,
                &p.custody,
                &crate::capture::Request::parse(&auth.request)?,
                Path::new(&personal),
            )?;
            assert_not_sent(&user)?;
            if matches!(case, Case::NoAck | Case::WrongAck) {
                if case == Case::WrongAck {
                    let mut ack = Vec::new();
                    auth.ack(&mut ack)?;
                    ack[1] ^= 1;
                    controller.write_all(&ack)?;
                }
                drop(controller);
                ensure!(!wait_exit(&mut buyer)?, "buyer accepted bad callback reply");
                ensure!(
                    user.read(&mut [0; 1])? == 0,
                    "query bytes arrived without ACK"
                );
                ensure!(answered + 1 == seq);
                return Ok(());
            }
            armed = Some(grant);
            auth.ack(&mut controller)?;
        }
        let frame = Frame::read(&mut user).context("read native buyer frame")?;
        let request = capture.request(&frame)?;
        if let Some(q) = request.as_ref() {
            ensure!(
                q.seq == answered + 1 && q.channel()? == o.channel,
                "wrong request sequence or channel"
            );
            if case.conditional() && q.seq == seq {
                let grant = armed.as_ref().context("no preauthorization")?;
                ensure!(
                    grant.request == q.digest()?,
                    "wallet and DPW request differ"
                );
                put_json(&p.capture.join("request.json"), q)?;
            } else if case.conditional() && q.seq + 1 == seq {
                put_json(&p.capture.join("prior-request.json"), q)?;
            } else if !case.conditional() && q.seq == 96 {
                private_return::dispatch(
                    &owner,
                    &q.digest()?,
                    &o.channel,
                    &ed,
                    &ml,
                    (bytes_in, bytes_out),
                )?;
                if case == Case::Before {
                    // The original buyer exits before even the worker has
                    // the last query. Only the bridge can receive its answer.
                    stop(&mut buyer)?;
                }
            }
        }
        frame.write(&mut worker)?;
        bytes_out += 16 + frame.payload.len();
        if case.conditional() && request.as_ref().is_some_and(|q| q.seq == seq) {
            // Kill the buyer even before the bridge reads the final reply.
            stop(&mut buyer)?;
        }
        let reply_frame = Frame::read(&mut worker).context("read worker frame")?;
        let reply = capture.reply(&reply_frame)?;
        if let Some(ref answer) = reply {
            answered += 1;
            ensure!(answer.seq == answered && capture.identity()? == (ed, ml));
            if case.conditional() && answered + 1 == seq {
                put_json(&p.capture.join("prior-receipt.json"), answer)?;
            }
            if answered == seq {
                if case.conditional() {
                    let observed = now()?;
                    put_json(&p.capture.join("receipt.json"), answer)?;
                    authority::observe(
                        &p.capture,
                        armed.as_ref().context("not armed")?,
                        obs,
                        answer,
                        observed,
                    )?;
                    return Ok(());
                }
                private_return::arrival(&owner, answer, case == Case::Before)?;
                if case == Case::Before {
                    break;
                }
            }
        }
        reply_frame.write(&mut user)?;
        bytes_in += 16 + reply_frame.payload.len();
        if reply.is_none() || !answered.is_multiple_of(24) {
            continue;
        }
        let mut voucher = [0u8; 108];
        rx.read_exact(&mut voucher)?;
        ensure!(
            fs::read(&payments)? == voucher,
            "native buyer outbox changed"
        );
        if answered == 96 && case == Case::After {
            stop(&mut buyer)?;
            break;
        }
        let tick = eth::deliver(bank, &worker_dir, &o.channel, &voucher, answered)?;
        ensure!(tick == answered / 24, "wrong delivery ACK");
        tx.write_all(&[tick as u8])?;
        if answered == 96 {
            let mut end = [0; 8];
            rx.read_exact(&mut end)?;
            ensure!(end == *b"LEASEOK1" && wait_exit(&mut buyer)?);
            break;
        }
    }
    let after = case != Case::Before;
    let result = Command::new(&p.buyer)
        .arg("verify")
        .arg(&prompt)
        .arg(&outbox)
        .env("DREGG_BONSAI_2B_GGUF", &p.model)
        .output()?;
    ensure!(outbox.join("step-1").exists() == after);
    ensure!(result.status.success() == after);
    if after {
        let output: serde_json::Value = serde_json::from_slice(&result.stdout)?;
        ensure!(output["complete"] == true && output["tokens"] == serde_json::json!([11751, 13]));
        let record: serde_json::Value =
            serde_json::from_slice(&fs::read(outbox.join("step-1/result.json"))?)?;
        let tip: [u8; 32] = serde_json::from_value(record["tip"].clone())?;
        let pins = owner.join("pins.json");
        let mut saved: serde_json::Value = serde_json::from_slice(&fs::read(&pins)?)?;
        saved["live"] = serde_json::json!({"tokens":record["tokens"],"text":record["text"],"tip":hex::encode(tip)});
        put_json(&pins, &saved)?;
    } else {
        ensure!(result.stdout.is_empty());
    }
    let authorized = if after { 4 } else { 3 };
    lease.verify(&fs::read(&payments)?, authorized, &bank.owner)?;
    println!("R1 answers={answered} authorized={authorized} recovered={after}");
    Ok(())
}
