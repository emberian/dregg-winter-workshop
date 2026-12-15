//! A single local controller owns the demo. No concurrent state transitions.
use std::{
    io::{self, Read, Write},
    net::{Ipv4Addr, TcpListener, TcpStream},
    time::{Duration, Instant},
};

pub fn run(mut handler: impl FnMut(&str, Option<&str>) -> String) -> Result<(), String> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).map_err(|e| e.to_string())?;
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
        let _ = serve(&mut stream, &origin, &mut handler);
    }
    Ok(())
}

fn serve(
    stream: &mut TcpStream,
    origin: &str,
    handler: &mut impl FnMut(&str, Option<&str>) -> String,
) -> io::Result<()> {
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
            "fund" | "step" | "drop" | "disconnect" | "resume" | "collect" | "refund" | "reset",
        ) => reply(
            stream,
            "200 OK",
            "application/json",
            &handler(path, version),
        ),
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
