//! Record-framed loopback transport and the HTTP/1.1 subset the demo servers speak.
//!
//! A message is a sequence of TLS-style records `type (1) | length (2, big-endian) | payload`
//! of type [`RECORD_DATA`] (`23`, at most [`MAX_RECORD`] bytes each) closed by one empty
//! [`RECORD_CLOSE`] (`21`) record. This is TLS *record framing* only: nothing is encrypted or
//! authenticated on the wire. In a deployment the notary would be the TLS endpoint; here every
//! hop runs over plaintext `127.0.0.1` TCP so that the notary's view is the server's bytes.

use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::Duration;

pub const RECORD_DATA: u8 = 23;
pub const RECORD_CLOSE: u8 = 21;
pub const MAX_RECORD: usize = 1 << 14;
/// Largest message either side accepts.
pub const MAX_MESSAGE: usize = 1 << 20;

pub fn write_message(stream: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    let mut buf = Vec::with_capacity(bytes.len() + 5 * (bytes.len() / MAX_RECORD + 2));
    for chunk in bytes.chunks(MAX_RECORD) {
        buf.push(RECORD_DATA);
        buf.extend_from_slice(&(chunk.len() as u16).to_be_bytes());
        buf.extend_from_slice(chunk);
    }
    buf.extend_from_slice(&[RECORD_CLOSE, 0, 0]);
    stream.write_all(&buf)?;
    stream.flush()
}

pub fn read_message(stream: &mut impl Read) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    loop {
        let mut head = [0u8; 3];
        stream.read_exact(&mut head)?;
        let len = u16::from_be_bytes([head[1], head[2]]) as usize;
        match head[0] {
            RECORD_CLOSE if len == 0 => return Ok(out),
            RECORD_DATA if len <= MAX_RECORD && out.len() + len <= MAX_MESSAGE => {
                let at = out.len();
                out.resize(at + len, 0);
                stream.read_exact(&mut out[at..])?;
            }
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "bad record")),
        }
    }
}

/// One request / response exchange with the server at `addr`.
pub fn exchange(addr: SocketAddr, request: &[u8]) -> io::Result<Vec<u8>> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(5))?;
    s.set_read_timeout(Some(Duration::from_secs(10)))?;
    write_message(&mut s, request)?;
    read_message(&mut s)
}

/// A parsed HTTP/1.1 message: start line, headers, body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpMessage {
    pub start: Vec<u8>,
    pub headers: Vec<(Vec<u8>, Vec<u8>)>,
    pub body: Vec<u8>,
    /// Byte offset of the body within the raw message.
    pub body_at: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HttpError {
    Malformed,
    /// `Content-Length` disagrees with the bytes received (a truncated or padded body).
    Length { declared: usize, received: usize },
}

impl HttpMessage {
    pub fn parse(raw: &[u8]) -> Result<Self, HttpError> {
        let end = raw.windows(4).position(|w| w == b"\r\n\r\n").ok_or(HttpError::Malformed)?;
        let mut lines = raw[..end].split(|&b| b == b'\n').map(|l| l.strip_suffix(b"\r").unwrap_or(l));
        let start = lines.next().ok_or(HttpError::Malformed)?.to_vec();
        let mut headers = Vec::new();
        for l in lines {
            let colon = l.iter().position(|&b| b == b':').ok_or(HttpError::Malformed)?;
            let value = l[colon + 1..].strip_prefix(b" ").unwrap_or(&l[colon + 1..]);
            headers.push((l[..colon].to_ascii_lowercase(), value.to_vec()));
        }
        let body_at = end + 4;
        let body = raw[body_at..].to_vec();
        let msg = Self { start, headers, body, body_at };
        let declared = match msg.header(b"content-length") {
            Some(v) => core::str::from_utf8(v).ok().and_then(|s| s.parse().ok()).ok_or(HttpError::Malformed)?,
            None => 0,
        };
        if declared != msg.body.len() {
            return Err(HttpError::Length { declared, received: msg.body.len() });
        }
        Ok(msg)
    }

    pub fn header(&self, name: &[u8]) -> Option<&[u8]> {
        let name = name.to_ascii_lowercase();
        let mut it = self.headers.iter().filter(|(n, _)| *n == name);
        let first = it.next()?;
        if it.next().is_some() {
            return None;
        }
        Some(&first.1)
    }
}

/// `HTTP/1.1 <status>` response with a body.
pub fn http_response(status: &str, content_type: &str, body: &[u8]) -> Vec<u8> {
    let mut out = format!("HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\n\r\n", body.len()).into_bytes();
    out.extend_from_slice(body);
    out
}

/// A loopback server answering a fixed number of exchanges with `handler`.
pub struct MockServer {
    pub addr: SocketAddr,
    /// Every request the server received, verbatim.
    pub received: Arc<Mutex<Vec<Vec<u8>>>>,
    handle: Option<JoinHandle<io::Result<()>>>,
}

impl MockServer {
    pub fn spawn(
        exchanges: usize,
        handler: impl Fn(&[u8]) -> Vec<u8> + Send + 'static,
    ) -> io::Result<Self> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let addr = listener.local_addr()?;
        let received = Arc::new(Mutex::new(Vec::new()));
        let log = Arc::clone(&received);
        let handle = std::thread::spawn(move || {
            for _ in 0..exchanges {
                let (mut s, _) = listener.accept()?;
                s.set_read_timeout(Some(Duration::from_secs(10)))?;
                let req = read_message(&mut s)?;
                let resp = handler(&req);
                log.lock().unwrap().push(req);
                write_message(&mut s, &resp)?;
            }
            Ok(())
        });
        Ok(Self { addr, received, handle: Some(handle) })
    }

    /// Wait for the server thread to finish its exchanges.
    pub fn join(mut self) -> io::Result<Vec<Vec<u8>>> {
        if let Some(h) = self.handle.take() {
            h.join().map_err(|_| io::Error::other("server thread panicked"))??;
        }
        Ok(core::mem::take(&mut *self.received.lock().unwrap()))
    }
}
