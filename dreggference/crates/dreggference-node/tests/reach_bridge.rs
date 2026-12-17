// SPDX-License-Identifier: AGPL-3.0-or-later
//! `reach-bridge` carries a TCP service between two endpoints that share no
//! route: both run with `relay_only`, so neither has a UDP socket and every
//! byte crosses a public relay. The dialer reaches the service by the
//! endpoint ID the operator would sign, and only that endpoint.
#![cfg(unix)]

#[path = "relay/mod.rs"]
mod relay;

use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    net::{Ipv4Addr, TcpListener, TcpStream},
    path::Path,
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

const BRIDGE: &str = env!("CARGO_BIN_EXE_reach-bridge");
const ALPN: &str = "/dreggference/test/bridge/1";

struct Held(Child);
impl Drop for Held {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn bridge(reach: &str) -> Command {
    let mut c = Command::new(BRIDGE);
    c.env("DREGG_REACH", reach).stdin(Stdio::null());
    c
}

fn key(dir: &Path, name: &str) -> String {
    let out = bridge("{}").arg("key").arg(dir.join(name)).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

fn free_port() -> u16 {
    TcpListener::bind((Ipv4Addr::LOCALHOST, 0))
        .unwrap()
        .local_addr()
        .unwrap()
        .port()
}

/// One request line through the dialer at `port`, or `None` if the bridge
/// closes the connection without an answer.
fn ask(port: u16, line: &str, within: Duration) -> Option<String> {
    let start = Instant::now();
    loop {
        if let Ok(mut s) = TcpStream::connect((Ipv4Addr::LOCALHOST, port)) {
            s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
            s.write_all(format!("{line}\n").as_bytes()).unwrap();
            let mut reply = String::new();
            let _ = s.read_to_string(&mut reply);
            return (!reply.is_empty()).then_some(reply);
        }
        assert!(start.elapsed() < within, "dialer never listened");
        std::thread::sleep(Duration::from_millis(50));
    }
}

#[test]
fn a_service_is_reached_through_a_relay_by_its_endpoint_id_alone() {
    let reach = relay::reach();
    let dir = tempfile::tempdir().unwrap();

    // The service: answers each line, then closes.
    let service = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let target = service.local_addr().unwrap();
    std::thread::spawn(move || {
        for stream in service.incoming().map_while(Result::ok) {
            let mut line = String::new();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            if reader.read_line(&mut line).is_ok() {
                let _ = (&stream).write_all(format!("pong:{}", line.trim()).as_bytes());
            }
        }
    });

    let id = key(dir.path(), "worker.key");
    let ready = dir.path().join("route");
    let _serve = Held(
        bridge(&reach)
            .args(["serve"])
            .arg(dir.path().join("worker.key"))
            .args([ALPN, &target.to_string()])
            .arg(&ready)
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let start = Instant::now();
    let route = loop {
        if let Ok(text) = fs::read_to_string(&ready) {
            if text.ends_with('\n') {
                break text.trim().to_owned();
            }
        }
        assert!(start.elapsed() < Duration::from_secs(60), "no route");
        std::thread::sleep(Duration::from_millis(50));
    };
    // The route names the endpoint and its relay, and no network address.
    assert!(route.starts_with(&format!("iroh://{id}?relay=")), "{route}");
    relay::relay_only(&route);
    let relays = route.split_once('?').unwrap().1;

    let port = free_port();
    let _dial = Held(
        bridge(&reach)
            .args(["dial", &format!("127.0.0.1:{port}"), &route, ALPN])
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    assert_eq!(
        ask(port, "ping", Duration::from_secs(60)).as_deref(),
        Some("pong:ping")
    );
    // A second connection reuses the same session.
    assert_eq!(
        ask(port, "again", Duration::from_secs(5)).as_deref(),
        Some("pong:again")
    );

    // A route with another endpoint's ID reaches nothing, though it names
    // the same relay: the relay forwards only to the key it authenticated.
    let other = key(dir.path(), "other.key");
    let port = free_port();
    let _elsewhere = Held(
        bridge(&reach)
            .args([
                "dial",
                &format!("127.0.0.1:{port}"),
                &format!("iroh://{other}?{relays}"),
                ALPN,
            ])
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    assert_eq!(ask(port, "ping", Duration::from_secs(60)), None);

    // A service for one known caller admits that caller's key and no other.
    let sponsor = key(dir.path(), "sponsor.key");
    let ready = dir.path().join("sponsor-route");
    let _private = Held(
        bridge(&reach)
            .args(["serve"])
            .arg(dir.path().join("other.key"))
            .args([ALPN, &target.to_string()])
            .arg(&ready)
            .args(["--allow", &sponsor])
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let start = Instant::now();
    let private = loop {
        if let Ok(text) = fs::read_to_string(&ready) {
            if text.ends_with('\n') {
                break text.trim().to_owned();
            }
        }
        assert!(start.elapsed() < Duration::from_secs(60), "no route");
        std::thread::sleep(Duration::from_millis(50));
    };
    let (known, unknown) = (free_port(), free_port());
    let _known = Held(
        bridge(&reach)
            .args(["dial", &format!("127.0.0.1:{known}"), &private, ALPN, "--key"])
            .arg(dir.path().join("sponsor.key"))
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let _unknown = Held(
        bridge(&reach)
            .args(["dial", &format!("127.0.0.1:{unknown}"), &private, ALPN])
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    assert_eq!(
        ask(known, "report", Duration::from_secs(60)).as_deref(),
        Some("pong:report")
    );
    assert_eq!(ask(unknown, "report", Duration::from_secs(60)), None);

    // A dialer that may also use direct UDP, and finds the endpoint by its
    // ID alone through address lookup, reaches the same service.
    let port = free_port();
    let open = serde_json::json!({ "relays": "n0" }).to_string();
    let _mixed = Held(
        bridge(&open)
            .args(["dial", &format!("127.0.0.1:{port}"), &format!("iroh://{id}"), ALPN])
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    assert_eq!(
        ask(port, "mixed", Duration::from_secs(60)).as_deref(),
        Some("pong:mixed")
    );
}
