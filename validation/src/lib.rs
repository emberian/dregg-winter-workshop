pub mod biometric;
pub mod custody;
pub mod epoch;
pub mod isolation;
pub mod matrix;

use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

pub const P: u64 = (127 << 54) + 1;
pub const DELTA: u64 = 1 << 27;
pub const LOW: u64 = DELTA - 1;
pub const HALF: u64 = DELTA / 2;
pub fn add(a: u64, b: u64) -> u64 {
    let v = a + b;
    if v >= P {
        v - P
    } else {
        v
    }
}
pub fn sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        P - (b - a)
    }
}
pub fn mul(a: u64, b: u64) -> u64 {
    (a as u128 * b as u128 % P as u128) as u64
}
pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut v = 1;
    while e > 0 {
        if e & 1 == 1 {
            v = mul(v, a);
        }
        a = mul(a, a);
        e >>= 1;
    }
    v
}

pub struct Entropy(BufReader<File>);
impl Entropy {
    pub fn open() -> io::Result<Self> {
        Ok(Self(BufReader::new(File::open("/dev/urandom")?)))
    }
    pub fn word(&mut self) -> u64 {
        let mut b = [0; 8];
        self.0.read_exact(&mut b).expect("OS entropy");
        u64::from_le_bytes(b)
    }
    pub fn field(&mut self) -> u64 {
        loop {
            let x = self.word() >> 3;
            if x < P {
                return x;
            }
        }
    }
    pub fn shares(&mut self, x: u64) -> [u64; 3] {
        let a = self.field();
        let b = self.field();
        [a, b, sub(sub(x, a), b)]
    }
}
pub fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg)
}
pub fn ensure(ok: bool, msg: &str) -> io::Result<()> {
    if ok {
        Ok(())
    } else {
        Err(invalid(msg))
    }
}

pub fn encode(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|v| v.to_le_bytes()).collect()
}
pub fn decode(bytes: &[u8]) -> io::Result<Vec<u64>> {
    ensure(bytes.len().is_multiple_of(8), "partial word")?;
    Ok(bytes
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect())
}
pub fn send(w: &mut impl Write, words: &[u64]) -> io::Result<usize> {
    let mut bytes = Vec::with_capacity(8 + 8 * words.len());
    bytes.extend_from_slice(&(words.len() as u64).to_le_bytes());
    for x in words {
        bytes.extend_from_slice(&x.to_le_bytes());
    }
    w.write_all(&bytes)?;
    Ok(bytes.len())
}
pub fn recv(r: &mut impl Read) -> io::Result<Vec<u64>> {
    let mut len = [0; 8];
    r.read_exact(&mut len)?;
    let n = u64::from_le_bytes(len);
    ensure(n <= 16 * 1024 * 1024, "oversized frame")?;
    let mut bytes = vec![0; n as usize * 8];
    r.read_exact(&mut bytes)?;
    decode(&bytes)
}
// Install a complete record. A process death can leave only the old or new name visible.
pub fn durable(dir: &Path, name: &str, data: &[u8]) -> io::Result<()> {
    let tmp = dir.join(format!("{name}.new"));
    let mut f = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&tmp)?;
    f.write_all(data)?;
    f.sync_all()?;
    fs::rename(tmp, dir.join(name))?;
    File::open(dir)?.sync_all()
}
