// SPDX-License-Identifier: Apache-2.0 OR MIT
//! HTTP/1 at the two demo service boundaries. The relay accepts a single
//! length-delimited request. Reject unsupported framing before forwarding.
use std::{
    io::{self, BufRead, BufReader, Cursor, Read, Write},
    net::TcpStream,
    time::Duration,
};

const MAX_HEADERS: u64 = 32 * 1024;
pub const MAX_BODY: usize = 8 * 1024 * 1024;
pub const CHUNK: usize = 64 * 1024;
pub const JSON: &str = "application/json";

pub struct Request {
    pub method: String,
    pub target: String,
    pub content_type: String,
    pub body: Vec<u8>,
}

pub struct Response {
    pub status: u16,
    pub content_type: String,
    pub cache: Option<&'static str>,
    pub location: Option<&'static str>,
    pub extra_headers: &'static [(&'static str, &'static str)],
    pub length: Option<u64>,
    pub body: Box<dyn Read>,
}

fn reason(code: u16) -> &'static str {
    match code {
        200 => "OK",
        301 => "Moved Permanently",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        410 => "Gone",
        413 => "Payload Too Large",
        417 => "Expectation Failed",
        431 => "Request Header Fields Too Large",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        _ => "",
    }
}

impl Response {
    pub fn bytes(status: u16, body: Vec<u8>) -> Self {
        Self {
            status,
            content_type: JSON.into(),
            cache: Some("no-store"),
            location: None,
            extra_headers: &[],
            length: Some(body.len() as u64),
            body: Box::new(Cursor::new(body)),
        }
    }

    pub fn error(code: u16) -> Self {
        let message = match code {
            410 => "Use the native paid client",
            503 => "Sepolia history is unavailable",
            _ => reason(code),
        };
        Self::bytes(code, format!(r#"{{"error":"{message}"}}"#).into_bytes())
    }

    // After sending headers, a short or interrupted stream can only close
    // the connection. A second HTTP response would corrupt the first body.
    pub fn write(self, out: &mut impl Write, head: bool, reuse: bool) -> io::Result<bool> {
        let keep = reuse && self.length.is_some();
        write!(
            out,
            "HTTP/1.1 {} {}\r\nContent-Type: {}\r\n",
            self.status,
            reason(self.status),
            self.content_type
        )?;
        if let Some(size) = self.length {
            write!(out, "Content-Length: {size}\r\n")?;
        }
        if let Some(cache) = self.cache {
            write!(out, "Cache-Control: {cache}\r\n")?;
        }
        if let Some(location) = self.location {
            write!(out, "Location: {location}\r\n")?;
        }
        for (name, value) in self.extra_headers {
            write!(out, "{name}: {value}\r\n")?;
        }
        if !keep {
            out.write_all(b"Connection: close\r\n")?;
        }
        out.write_all(b"\r\n")?;
        if !head {
            let mut body = self.body.take(self.length.unwrap_or(u64::MAX));
            let mut buf = [0; CHUNK];
            loop {
                let n = body.read(&mut buf)?;
                if n == 0 {
                    break;
                }
                out.write_all(&buf[..n])?;
            }
            if self.length.is_some() && body.limit() != 0 {
                return Ok(false);
            }
        }
        Ok(keep)
    }
}

// Admission returns whether this endpoint supports multiple requests per
// connection. A refusal closes immediately, without waiting for a body.
type Admit = fn(&str, &str) -> Result<bool, u16>;

pub fn exchange(
    input: &mut impl BufRead,
    out: &mut impl Write,
    allow: Admit,
    respond: &impl Fn(&Request) -> Response,
) -> io::Result<bool> {
    let mut buf = Vec::new();
    let mut limited = input.by_ref().take(MAX_HEADERS);
    loop {
        if limited.limit() == 0 {
            return Response::error(431).write(out, false, false);
        }
        if limited.read_until(b'\n', &mut buf)? == 0 {
            return Ok(false);
        }
        if buf.ends_with(b"\r\n\r\n") {
            break;
        }
    }
    let mut headers = [httparse::EMPTY_HEADER; 128];
    let mut parsed = httparse::Request::new(&mut headers);
    // No bare LF, obsolete folding, or extra bytes after the header block.
    if !matches!(parsed.parse(&buf), Ok(httparse::Status::Complete(n)) if n==buf.len())
        || buf.windows(2).any(|s| s[1] == b'\n' && s[0] != b'\r')
    {
        return Response::error(400).write(out, false, false);
    }
    let method = parsed.method.unwrap();
    let target = parsed.path.unwrap();
    let head = method == "HEAD";
    let reject = |code, out: &mut _| Response::error(code).write(out, head, false);
    if !target.starts_with('/') || target.contains(['#', '\\']) {
        return reject(400, out);
    }
    let reusable = match allow(method, target) {
        Ok(value) => value,
        Err(code) => return reject(code, out),
    };
    let mut length = None;
    let mut content_type = JSON;
    let mut reuse = reusable && parsed.version == Some(1);
    let mut expect = false;
    for h in parsed.headers.iter() {
        let value = || std::str::from_utf8(h.value).ok().map(str::trim);
        if h.name.eq_ignore_ascii_case("Transfer-Encoding") {
            return reject(400, out);
        }
        if h.name.eq_ignore_ascii_case("Content-Length") {
            if length.is_some() || h.value.is_empty() || !h.value.iter().all(u8::is_ascii_digit) {
                return reject(400, out);
            }
            let Some(n) = value()
                .and_then(|v| v.parse::<usize>().ok())
                .filter(|&n| n <= MAX_BODY)
            else {
                return reject(413, out);
            };
            length = Some(n);
        } else if h.name.eq_ignore_ascii_case("Content-Type") {
            let Some(v) = value() else {
                return reject(400, out);
            };
            content_type = v;
        } else if h.name.eq_ignore_ascii_case("Connection") {
            if value()
                .unwrap_or("")
                .split(',')
                .any(|v| v.trim().eq_ignore_ascii_case("close"))
            {
                reuse = false;
            }
        } else if h.name.eq_ignore_ascii_case("Expect") {
            if !value().unwrap_or("").eq_ignore_ascii_case("100-continue") {
                return reject(417, out);
            }
            expect = true;
        }
    }
    if expect {
        out.write_all(b"HTTP/1.1 100 Continue\r\n\r\n")?;
    }
    let mut body = vec![0; length.unwrap_or(0)];
    if input.read_exact(&mut body).is_err() {
        return reject(400, out);
    }
    respond(&Request {
        method: method.into(),
        target: target.into(),
        content_type: content_type.into(),
        body,
    })
    .write(out, head, reuse)
}

pub fn serve(
    mut socket: TcpStream,
    timeout: Duration,
    allow: Admit,
    respond: impl Fn(&Request) -> Response,
) -> io::Result<()> {
    socket.set_read_timeout(Some(timeout))?;
    socket.set_write_timeout(Some(timeout))?;
    let mut input = BufReader::new(socket.try_clone()?);
    while exchange(&mut input, &mut socket, allow, &respond)? {}
    Ok(())
}
