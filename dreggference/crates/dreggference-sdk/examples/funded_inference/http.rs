//! A single local controller owns the demo. No concurrent state transitions.
use std::{
    io::{self, Read, Write},
    net::{Ipv4Addr, TcpListener, TcpStream},
    time::{Duration, Instant},
};

use std::sync::{
    atomic::{AtomicU8, Ordering},
    mpsc,
};

// Only the current worker computation can be interrupted. Payment,
// verification and settlement are serialized on the controller thread.
const IDLE: u8 = 0;
const PREPARING: u8 = 1;
const PROVING: u8 = 2;
const STOPPING: u8 = 3;
const VERIFYING: u8 = 4;
static STAGE: AtomicU8 = AtomicU8::new(IDLE);

pub fn preparing() {
    STAGE.store(PREPARING, Ordering::Release);
}
pub fn proving() {
    STAGE.store(PROVING, Ordering::Release);
}
pub fn stopping() -> bool {
    STAGE.load(Ordering::Acquire) == STOPPING
}
pub fn verifying() -> Result<(), String> {
    if STAGE.swap(VERIFYING, Ordering::AcqRel) == STOPPING {
        return Err("Stopped before verification".into());
    }
    Ok(())
}

struct Active {
    operation: String,
    version: Option<String>,
    started: Instant,
    result: mpsc::Receiver<String>,
}
struct Web {
    snapshot: String,
    active: Option<Active>,
    queue: mpsc::Sender<(String, Option<String>, mpsc::Sender<String>)>,
}

impl Web {
    fn handle(
        &mut self,
        stream: &mut TcpStream,
        path: &str,
        version: Option<&str>,
    ) -> io::Result<()> {
        if let Some(active) = &self.active {
            match active.result.try_recv() {
                Ok(result) => {
                    self.snapshot = result;
                    self.active = None;
                }
                Err(mpsc::TryRecvError::Empty) => {}
                Err(mpsc::TryRecvError::Disconnected) => {
                    return Err(io::ErrorKind::BrokenPipe.into())
                }
            }
        }
        if self.active.is_none() && !matches!(path, "state" | "stop") {
            let (tx, rx) = mpsc::channel();
            STAGE.store(IDLE, Ordering::Release);
            self.queue
                .send((path.to_owned(), version.map(str::to_owned), tx))
                .map_err(|_| io::ErrorKind::BrokenPipe)?;
            self.active = Some(Active {
                operation: path.to_owned(),
                version: version.map(str::to_owned),
                started: Instant::now(),
                result: rx,
            });
        }
        if let Some(active) = &self.active {
            if path == "stop" && version.is_some() && active.version.as_deref() == version {
                // A cancellation racing a finished proof must never undo a
                // decision that has entered the verifier.
                let _ =
                    STAGE.compare_exchange(PROVING, STOPPING, Ordering::AcqRel, Ordering::Acquire);
            }
            let phase = match STAGE.load(Ordering::Acquire) {
                PREPARING => "preparing",
                PROVING => "proving",
                STOPPING => "stopping",
                VERIFYING => "verifying",
                _ => "working",
            };
            let body = format!(
                r#"{{"busy":"{}","stage":"{phase}","elapsedMs":{},"snapshot":{}}}"#,
                active.operation,
                active.started.elapsed().as_millis(),
                self.snapshot
            );
            return reply(stream, "202 Accepted", "application/json", &body);
        }
        reply(stream, "200 OK", "application/json", &self.snapshot)
    }
}

pub fn run(mut handler: impl FnMut(&str, Option<&str>) -> String) -> Result<(), String> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).map_err(|e| e.to_string())?;
    let (queue, jobs) = mpsc::channel();
    let web = Web {
        snapshot: handler("state", None),
        active: None,
        queue,
    };
    let server = std::thread::spawn(move || listen(listener, web));
    for (op, expected, reply) in jobs {
        let _ = reply.send(handler(&op, expected.as_deref()));
    }
    server
        .join()
        .map_err(|_| "local HTTP thread exited".to_string())?
}

fn listen(listener: TcpListener, mut web: Web) -> Result<(), String> {
    let addr = listener.local_addr().map_err(|e| e.to_string())?;
    let origin = format!("http://{addr}");
    println!("{origin}/");
    io::stdout().flush().map_err(|e| e.to_string())?;
    for stream in listener.incoming() {
        let mut stream = match stream {
            Ok(s) => s,
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::Interrupted | io::ErrorKind::ConnectionAborted
                ) =>
            {
                continue
            }
            Err(e) => return Err(e.to_string()),
        };
        // Losing the browser connection must not interrupt or retry a purchase.
        let _ = serve(&mut stream, &origin, &mut web);
    }
    Ok(())
}

fn serve(stream: &mut TcpStream, origin: &str, web: &mut Web) -> io::Result<()> {
    stream.set_write_timeout(Some(Duration::from_secs(2)))?;
    let mut buf = [0; 8192];
    let mut used = 0;
    let deadline = Instant::now() + Duration::from_secs(2);
    let head = loop {
        // Browsers may preconnect a second socket without sending a request.
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Ok(());
        }
        stream.set_read_timeout(Some(if used == 0 {
            left.min(Duration::from_millis(300))
        } else {
            left
        }))?;
        let n = stream.read(&mut buf[used..])?;
        if n == 0 {
            return Ok(());
        }
        used += n;
        if let Some(end) = buf[..used].windows(4).position(|b| b == b"\r\n\r\n") {
            break &buf[..end];
        }
        if used == buf.len() {
            return reply(
                stream,
                "431 Request Header Fields Too Large",
                "application/json",
                "{}",
            );
        }
    };
    let Some((method, path, version)) = parse(head, origin) else {
        return reply(
            stream,
            "403 Forbidden",
            "application/json",
            r#"{"error":"Invalid local request"}"#,
        );
    };
    match (method, path) {
        ("GET", "favicon.ico") => reply(stream, "204 No Content", "image/x-icon", ""),
        ("GET", "") => reply(stream, "200 OK", "text/html", include_str!("index.html")),
        ("GET", "state")
        | (
            "POST",
            "fund" | "step" | "drop" | "stop" | "disconnect" | "resume" | "collect" | "refund"
            | "reset",
        ) => web.handle(stream, path, version),
        _ => reply(stream, "404 Not Found", "application/json", "{}"),
    }
}

fn parse<'a>(head: &'a [u8], origin: &str) -> Option<(&'a str, &'a str, Option<&'a str>)> {
    let mut lines = std::str::from_utf8(head).ok()?.split("\r\n");
    let (method, path) = lines.next()?.strip_suffix(" HTTP/1.1")?.split_once(" /")?;
    let mut version = None;
    let (mut host, mut source, mut workshop) = (None, None, None);
    for line in lines {
        let (name, value) = line.split_once(':')?;
        let value = value.trim();
        let field = match name.to_ascii_lowercase().as_str() {
            "host" => &mut host,
            "origin" => &mut source,
            "x-workshop" => &mut workshop,
            "x-workshop-version" => &mut version,
            "transfer-encoding" => return None,
            "content-length" if value != "0" => return None,
            _ => continue,
        };
        if field.replace(value).is_some() {
            return None;
        }
    }
    if host? != origin.strip_prefix("http://")? || source.is_some_and(|s| s != origin) {
        return None;
    }
    if method == "POST" && (source != Some(origin) || workshop != Some("local")) {
        return None;
    }
    Some((method, path, version))
}

fn reply(stream: &mut TcpStream, status: &str, mime: &str, body: &str) -> io::Result<()> {
    write!(
        stream,
        "HTTP/1.1 {status}\r\nContent-Type: {mime}; charset=utf-8\r\n\
        Content-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\
        X-Content-Type-Options: nosniff\r\nCross-Origin-Resource-Policy: same-origin\r\n\
        Content-Security-Policy: default-src 'self'; script-src 'self' 'unsafe-inline'; \
        style-src 'self' 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'\r\n\r\n{body}",
        body.len()
    )
}
