//! Local framing only. The application authenticates the worker and lease.
//! Discard the connection on any error. A peer message must never become a log.
use std::{
    io::{Read, Write},
    os::unix::net::UnixStream,
    path::Path,
    time::Duration,
};

const MAGIC: &[u8; 8] = b"DRGPURCH";
const VERSION: u8 = 1;
const HEADER: usize = 14;
const MAX: usize = 64 << 20;
const REFUSED: u8 = 255;
const TIMEOUT: Duration = Duration::from_secs(30 * 60);

const WRITE_FAILED: &str = "purchase frame write failed";
const HEADER_READ_FAILED: &str = "incomplete purchase header";
const PAYLOAD_READ_FAILED: &str = "incomplete purchase payload";

/// Only an interrupted exchange on an established stream can be retried.
/// Protocol errors and explicit refusals must reach the caller unchanged.
pub fn is_disconnect(error: &str) -> bool {
    matches!(
        error,
        WRITE_FAILED | HEADER_READ_FAILED | PAYLOAD_READ_FAILED
    )
}

pub fn connect(path: &Path) -> Result<UnixStream, String> {
    let stream = UnixStream::connect(path).map_err(|_| "cannot connect to local operator")?;
    stream
        .set_read_timeout(Some(TIMEOUT))
        .map_err(|_| "cannot set operator read timeout")?;
    stream
        .set_write_timeout(Some(TIMEOUT))
        .map_err(|_| "cannot set operator write timeout")?;
    Ok(stream)
}

fn header(tag: u8, len: usize) -> Result<[u8; HEADER], String> {
    if len > MAX {
        return Err("outgoing purchase frame too large".into());
    }
    let mut bytes = [0; HEADER];
    bytes[..8].copy_from_slice(MAGIC);
    bytes[8] = VERSION;
    bytes[9] = tag;
    bytes[10..].copy_from_slice(&(len as u32).to_le_bytes());
    Ok(bytes)
}

pub fn send(stream: &mut UnixStream, tag: u8, data: &[u8]) -> Result<(), String> {
    let bytes = header(tag, data.len())?;
    stream
        .write_all(&bytes)
        .and_then(|_| stream.write_all(data))
        .map_err(|_| WRITE_FAILED.into())
}

pub fn recv(stream: &mut UnixStream, limit: usize) -> Result<(u8, Vec<u8>), String> {
    let mut bytes = [0; HEADER];
    stream
        .read_exact(&mut bytes)
        .map_err(|_| HEADER_READ_FAILED)?;
    if &bytes[..8] != MAGIC || bytes[8] != VERSION {
        return Err("unsupported purchase protocol".into());
    }
    let tag = bytes[9];
    if tag == REFUSED {
        return Err("purchase refused by peer".into());
    }
    let len = u32::from_le_bytes(bytes[10..].try_into().unwrap()) as usize;
    if len > limit.min(MAX) {
        return Err("incoming purchase frame too large".into());
    }
    let mut data = vec![0; len];
    stream
        .read_exact(&mut data)
        .map_err(|_| PAYLOAD_READ_FAILED)?;
    Ok((tag, data))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::net::UnixListener;

    #[test]
    fn version_and_size_checked_before_payload_read() {
        assert_eq!(&header(7, MAX).unwrap()[10..], &(MAX as u32).to_le_bytes());
        assert!(header(7, MAX + 1).is_err());
        assert!(header(7, usize::MAX).is_err());
        let mut bytes = header(7, 4).unwrap();
        let reject = |raw: &[u8], limit| {
            let (mut tx, mut rx) = UnixStream::pair().unwrap();
            tx.write_all(raw).unwrap();
            drop(tx);
            recv(&mut rx, limit).unwrap_err()
        };
        assert_eq!(reject(&bytes, 3), "incoming purchase frame too large");
        bytes[10..].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            reject(&bytes, usize::MAX),
            "incoming purchase frame too large"
        );
        bytes[8] += 1;
        assert_eq!(reject(&bytes, usize::MAX), "unsupported purchase protocol");
        bytes[8] = VERSION;
        bytes[0] ^= 1;
        assert_eq!(reject(&bytes, usize::MAX), "unsupported purchase protocol");
    }

    #[test]
    fn torn_frames_and_private_peer_errors_fail_closed() {
        let mut bytes = header(4, 3).unwrap().to_vec();
        bytes.extend_from_slice(b"abc");
        for end in 0..bytes.len() {
            let (mut tx, mut rx) = UnixStream::pair().unwrap();
            tx.write_all(&bytes[..end]).unwrap();
            drop(tx);
            assert!(is_disconnect(&recv(&mut rx, 3).unwrap_err()));
        }
        let (mut tx, mut rx) = UnixStream::pair().unwrap();
        send(&mut tx, 255, b"private diagnostic").unwrap();
        assert_eq!(recv(&mut rx, 0).unwrap_err(), "purchase refused by peer");
    }

    #[test]
    fn only_interrupted_io_permits_reconnect() {
        let (mut tx, rx) = UnixStream::pair().unwrap();
        drop(rx);
        assert!(is_disconnect(&send(&mut tx, 1, b"x").unwrap_err()));
        for error in [
            "unsupported purchase protocol",
            "incoming purchase frame too large",
            "outgoing purchase frame too large",
            "purchase refused by peer",
            "unexpected tag",
        ] {
            assert!(!is_disconnect(error));
        }
    }

    #[test]
    fn local_stream_preserves_frame_boundaries() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("sock");
        let listener = UnixListener::bind(&path).unwrap();
        let mut tx = connect(&path).unwrap();
        assert_eq!(tx.read_timeout().unwrap(), Some(TIMEOUT));
        assert_eq!(tx.write_timeout().unwrap(), Some(TIMEOUT));
        let (mut rx, _) = listener.accept().unwrap();
        send(&mut tx, 1, &[]).unwrap();
        send(&mut tx, 2, b"abc").unwrap();
        assert_eq!(recv(&mut rx, 0).unwrap(), (1, Vec::new()));
        assert_eq!(recv(&mut rx, 3).unwrap(), (2, b"abc".to_vec()));
    }
}
