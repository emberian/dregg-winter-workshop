// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the real HTTP boundary without a node or any payments.
use super::*;
use std::io::{BufRead, Read, Write};
use std::net::{TcpListener, TcpStream};

const BUSY: &str = "the network is busy: try again in a minute";

fn denied() -> Value {
    json!({"error":BUSY,"renewal":"notForwarded","retryAfter":10})
}

#[tokio::test]
async fn only_the_admitting_front_can_mark_a_renewal_as_not_forwarded() {
    use http_body_util::BodyExt as _;
    use hyper::StatusCode;
    async fn read(reply: crate::net::Reply) -> Value {
        assert_eq!(reply.status(), StatusCode::TOO_MANY_REQUESTS);
        let bytes = reply.into_body().collect().await.unwrap().to_bytes();
        serde_json::from_slice(&bytes).unwrap()
    }
    let refused = crate::front::post_busy("/renew", BUSY);
    assert_eq!(refused.headers()["retry-after"], "10");
    let marker = read(refused).await;
    assert_eq!(marker, denied());
    assert_eq!(read(crate::front::post_busy("/swap", BUSY)).await, json!({"error":BUSY}));
    for body in [marker, json!({"error":BUSY})] {
        let forwarded = crate::front::post_answer("/renew", StatusCode::TOO_MANY_REQUESTS, body.to_string().into());
        let v = read(forwarded).await;
        assert!(v.get("renewal").is_none());
        assert!(v["error"].as_str().unwrap().starts_with(crate::core::MAY_HAVE_RUN));
    }
}

fn journey() -> (tempfile::TempDir, Journey) {
    let dir = tempfile::tempdir().unwrap();
    let made = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, tickets: 0,
        ..crate::cli::KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let j = Journey::open(&made.network, &made.keys_dir.join("payer.key"), Duration::from_secs(3)).unwrap();
    (dir, j)
}

fn pending() -> Renewal {
    Renewal::new(1, Returned { cm: [7; 32], nf: [3; 32], amount: 100 }, false,
        json!({"spend":"aabb", "kept":{"commitment":"07".repeat(32)}, "rest":{}}))
}

/// With one response per connection, an unexpected resend has no listener
/// and an unexpected skipped send is detected at join.
fn front(j: &mut Journey, replies: Vec<Option<(u16, Value)>>) -> std::thread::JoinHandle<Vec<Vec<u8>>> {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    j.m.light_client_url = format!("http://{}", listener.local_addr().unwrap());
    listener.set_nonblocking(true).unwrap();
    std::thread::spawn(move || {
        let mut posts = Vec::new();
        for reply in replies {
            let start = Instant::now();
            let mut socket: TcpStream = loop {
                match listener.accept() {
                    Ok((s, _)) => break s,
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && start.elapsed() < Duration::from_secs(8) =>
                        std::thread::sleep(Duration::from_millis(2)),
                    Err(e) => panic!("waiting for renewal body: {e}"),
                }
            };
            socket.set_read_timeout(Some(Duration::from_secs(4))).unwrap();
            let mut r = std::io::BufReader::new(&socket);
            let mut line = String::new();
            r.read_line(&mut line).unwrap();
            assert!(line.starts_with("POST /renew "));
            let mut length = None;
            for h in r.by_ref().lines() {
                let h = h.unwrap();
                if h.is_empty() { break; }
                if let Some(n) = h.to_ascii_lowercase().strip_prefix("content-length:") {
                    length = Some(n.trim().parse::<usize>().unwrap());
                }
            }
            let mut body = vec![0; length.unwrap()];
            r.read_exact(&mut body).unwrap();
            posts.push(body);
            if let Some((status, v)) = reply {
                let b = v.to_string();
                write!(socket, "HTTP/1.1 {status} reply\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{b}", b.len()).unwrap();
            }
        }
        posts
    })
}

#[test]
fn busy_before_admission_preserves_one_renewal_across_backoff() {
    let (_dir, mut j) = journey();
    let busy = Some((429, denied()));
    let server = front(&mut j, vec![busy.clone(), busy, Some((200, json!({"ok":{"seq":"9"}})))]);
    let mut p = pending();
    let original = p.unsent.clone().unwrap();
    for _ in 0..2 {
        let now = Instant::now();
        assert!(p.send(&j).unwrap_err().contains("before admission"));
        assert!(p.next >= now + Duration::from_secs(10));
        assert_eq!(p.unsent.as_ref(), Some(&original));
        assert_eq!(j.least.load(Ordering::Relaxed), 0);
        p.send(&j).unwrap(); // Still inside the backoff.
        assert!(p.unsent.is_some());
        p.next = Instant::now();
    }
    p.send(&j).unwrap();
    assert!(p.unsent.is_none());
    assert_eq!(j.least.load(Ordering::Relaxed), 10);
    assert_eq!((p.note.cm, p.note.nf, p.note.amount), ([7; 32], [3; 32], 100));
    p.send(&j).unwrap();
    assert_eq!(server.join().unwrap(), vec![original.into_bytes(); 3]);
}

#[test]
fn uncertain_renewal_never_grants_another_send() {
    let (_dir, mut j) = journey();
    let answers = vec![
        None,
        Some((429, json!({"error":BUSY}))),
        Some((502, denied())),
        Some((200, denied())),
        Some((429, json!({"error":BUSY,"renewal":"notForwarded","retryAfter":0}))),
        Some((429, json!({"error":BUSY,"renewal":"notForwarded","retryAfter":11,"ok":{}}))),
        Some((429, json!({"error":"it may have run","renewal":"notForwarded","retryAfter":10}))),
        Some((429, json!({"error":BUSY,"renewal":"forwarded","retryAfter":10}))),
        Some((502, json!({"error":BUSY}))),
        Some((400, json!({"error":BUSY}))),
        Some((429, json!({"error":BUSY,"pending":true}))),
        Some((429, json!({"error":BUSY,"ok":{"seq":"9"}}))),
        Some((429, json!({"error":format!("it may have run: {BUSY}")}))),
        Some((429, json!({"error":"unknown busy reason"}))),
        Some((202, json!({"pending":true}))),
    ];
    for response in answers {
        let server = front(&mut j, vec![Some((429, denied())), response]);
        let mut p = pending();
        assert!(p.send(&j).is_err());
        p.next = Instant::now();
        assert!(p.send(&j).is_err());
        assert!(p.unsent.is_none());
        p.next = Instant::now();
        p.send(&j).unwrap();
        let posts = server.join().unwrap();
        assert_eq!(posts.len(), 2);
        assert_eq!(posts[0], posts[1]);
        assert_eq!(j.least.load(Ordering::Relaxed), 0);
    }
}
