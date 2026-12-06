//! Framed TCP for the condenser triad: `u32` little-endian length prefix, `TCP_NODELAY`, and after the
//! handshake ChaCha20-Poly1305 under directional keys derived from an X25519 exchange.

use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::time::{Duration, Instant};

use chacha20poly1305::aead::{Aead, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Nonce};
use dragons_breath_core::field::Mat;
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey, StaticSecret};

pub const MAX_FRAME: usize = 256 << 20;
/// A peer that stays silent this long is treated as dead.
pub const IO_TIMEOUT: Duration = Duration::from_secs(120);

fn invalid(m: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, m.to_string())
}

/// 32 bytes from the operating system.
pub fn os_random() -> [u8; 32] {
    let mut b = [0u8; 32];
    getrandom::getrandom(&mut b).expect("operating system entropy source");
    b
}

pub fn configure(s: &TcpStream) -> io::Result<()> {
    s.set_nodelay(true)?;
    s.set_read_timeout(Some(IO_TIMEOUT))?;
    s.set_write_timeout(Some(IO_TIMEOUT))
}

pub fn connect(addr: SocketAddr) -> io::Result<TcpStream> {
    let s = TcpStream::connect_timeout(&addr, Duration::from_secs(20))?;
    configure(&s)?;
    Ok(s)
}

/// `accept` that gives up after [`IO_TIMEOUT`].
pub fn accept(l: &TcpListener) -> io::Result<TcpStream> {
    l.set_nonblocking(true)?;
    let t = Instant::now();
    let out = loop {
        match l.accept() {
            Ok((s, _)) => break Ok(s),
            Err(e) if e.kind() == io::ErrorKind::WouldBlock && t.elapsed() < IO_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(2));
            }
            Err(e) => break Err(e),
        }
    };
    l.set_nonblocking(false)?;
    let s = out?;
    s.set_nonblocking(false)?;
    configure(&s)?;
    Ok(s)
}

pub fn write_frame(w: &mut impl Write, body: &[u8]) -> io::Result<()> {
    if body.len() > MAX_FRAME {
        return Err(invalid("oversized frame"));
    }
    let mut out = Vec::with_capacity(4 + body.len());
    out.extend_from_slice(&(body.len() as u32).to_le_bytes());
    out.extend_from_slice(body);
    w.write_all(&out)
}

pub fn read_frame(r: &mut impl Read) -> io::Result<Vec<u8>> {
    let mut l = [0u8; 4];
    r.read_exact(&mut l)?;
    let n = u32::from_le_bytes(l) as usize;
    if n > MAX_FRAME {
        return Err(invalid("oversized frame"));
    }
    let mut b = Vec::new();
    r.take(n as u64).read_to_end(&mut b)?;
    if b.len() != n {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(b)
}

pub struct Keypair {
    secret: StaticSecret,
    pub public: [u8; 32],
}

impl Keypair {
    pub fn generate() -> Keypair {
        let secret = StaticSecret::from(os_random());
        let public = PublicKey::from(&secret).to_bytes();
        Keypair { secret, public }
    }

    /// The channel to the holder of `peer` over `stream`. Only the two key holders can produce or read its
    /// frames, so a successful [`Channel::recv`] authenticates the other end.
    pub fn channel(&self, stream: TcpStream, peer: &[u8; 32], session: &[u8; 32]) -> io::Result<Channel> {
        let shared = self.secret.diffie_hellman(&PublicKey::from(*peer));
        if !shared.was_contributory() {
            return Err(invalid("degenerate peer key"));
        }
        let key = |from: &[u8; 32], to: &[u8; 32]| {
            let mut h = Sha256::new();
            h.update(b"DRAGONSBREATH/CONDENSER/CHANNEL/v1");
            h.update(shared.as_bytes());
            h.update(session);
            h.update(from);
            h.update(to);
            ChaCha20Poly1305::new(&h.finalize())
        };
        Ok(Channel {
            tx: Sealer { stream: stream.try_clone()?, cipher: key(&self.public, peer), counter: 0 },
            rx: Opener { stream, cipher: key(peer, &self.public), counter: 0 },
        })
    }
}

fn nonce(counter: u64) -> Nonce {
    let mut n = [0u8; 12];
    n[..8].copy_from_slice(&counter.to_le_bytes());
    n.into()
}

pub struct Sealer {
    stream: TcpStream,
    cipher: ChaCha20Poly1305,
    counter: u64,
}

impl Sealer {
    pub fn send(&mut self, body: &[u8]) -> io::Result<()> {
        let ct = self.cipher.encrypt(&nonce(self.counter), body).map_err(|_| invalid("seal"))?;
        self.counter += 1;
        write_frame(&mut self.stream, &ct)
    }

    pub fn try_clone_stream(&self) -> io::Result<TcpStream> {
        self.stream.try_clone()
    }
}

pub struct Opener {
    stream: TcpStream,
    cipher: ChaCha20Poly1305,
    counter: u64,
}

impl Opener {
    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        let ct = read_frame(&mut self.stream)?;
        let pt = self.cipher.decrypt(&nonce(self.counter), ct.as_slice()).map_err(|_| invalid("frame failed authentication"))?;
        self.counter += 1;
        Ok(pt)
    }
}

/// An authenticated duplex link; the two halves can be used from different threads.
pub struct Channel {
    pub tx: Sealer,
    pub rx: Opener,
}

impl Channel {
    pub fn send(&mut self, body: &[u8]) -> io::Result<()> {
        self.tx.send(body)
    }
    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        self.rx.recv()
    }
}

// ---------------------------------------------------------------------------------------------
// Byte codec
// ---------------------------------------------------------------------------------------------

#[derive(Default)]
pub struct Writer(pub Vec<u8>);

impl Writer {
    pub fn tagged(tag: u8) -> Writer {
        Writer(vec![tag])
    }
    pub fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    pub fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    pub fn raw(&mut self, v: &[u8]) {
        self.0.extend_from_slice(v);
    }
    pub fn bytes(&mut self, v: &[u8]) {
        self.u64(v.len() as u64);
        self.raw(v);
    }
    pub fn u32s(&mut self, v: &[u32]) {
        self.u64(v.len() as u64);
        v.iter().for_each(|x| self.0.extend_from_slice(&x.to_le_bytes()));
    }
    pub fn mat(&mut self, m: &Mat) {
        self.u64(m.r as u64);
        self.u64(m.c as u64);
        m.d.iter().for_each(|x| self.0.extend_from_slice(&x.to_le_bytes()));
    }
}

pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn raw(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if n > self.0.len() {
            return Err(invalid("message truncated"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    pub fn array<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        Ok(self.raw(N)?.try_into().unwrap())
    }
    pub fn u8(&mut self) -> io::Result<u8> {
        Ok(self.raw(1)?[0])
    }
    pub fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    pub fn size(&mut self) -> io::Result<usize> {
        let v = self.u64()?;
        if v > MAX_FRAME as u64 {
            return Err(invalid("length out of range"));
        }
        Ok(v as usize)
    }
    pub fn bytes(&mut self) -> io::Result<&'a [u8]> {
        let n = self.size()?;
        self.raw(n)
    }
    fn words(&mut self, n: usize) -> io::Result<Vec<u32>> {
        let b = self.raw(n.checked_mul(4).ok_or_else(|| invalid("length overflow"))?)?;
        Ok(b.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
    }
    pub fn u32s(&mut self) -> io::Result<Vec<u32>> {
        let n = self.size()?;
        self.words(n)
    }
    /// A matrix of canonical `M31` elements.
    pub fn mat(&mut self) -> io::Result<Mat> {
        let (r, c) = (self.size()?, self.size()?);
        let d = self.words(r.checked_mul(c).ok_or_else(|| invalid("shape overflow"))?)?;
        if d.iter().any(|&v| v >= dragons_breath_core::field::P) {
            return Err(invalid("element outside the field"));
        }
        Ok(Mat { r, c, d })
    }
    pub fn end(self) -> io::Result<()> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(invalid("trailing bytes"))
        }
    }
}
