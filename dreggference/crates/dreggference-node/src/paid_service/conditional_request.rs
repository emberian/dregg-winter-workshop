//! One buyer-owned authorization before transmitting a packed R1 query.
//!
//! The native buyer owns the PayWord seed and exact prepared query. The wallet
//! controller supplies an EIP-191 payer signature and durable deputy custody.
//! One byte plus the exact SHA-256 digest acknowledges publication by the
//! same-UID controller in a buyer-owned directory. The controller is trusted
//! to check payer authority and fsync custody before ACK. A missing reply
//! stops the connection before the query reaches the worker.
use dreggference_wire::{pool5_payword::ShieldedPayWordPayer, receipt::sha256};
use std::{
    collections::HashMap,
    fs,
    io::{Read, Write},
    os::unix::{
        fs::{FileTypeExt, MetadataExt},
        net::UnixStream,
    },
    path::PathBuf,
    sync::{Arc, Mutex},
    time::Duration,
};

const DOMAIN: &[u8] = b"DWW/R1/REQUEST/v1";
const PREFIX: &[u8] = b"DWW/R1/PREFIX/v1";
const MAGIC: &[u8; 8] = b"DWWCRQ01";
pub type Accepted = Arc<Mutex<(u64, [u8; 32])>>;

pub fn initial() -> Accepted {
    Arc::new(Mutex::new((0, sha256(&[b"DWW/R1/ACCEPTED/v1"]))))
}

pub fn record(accepted: &Accepted, number: u64, receipt_digest: &[u8; 32]) -> Result<(), String> {
    let mut state = accepted
        .lock()
        .map_err(|_| "accepted receipt state poisoned")?;
    if state.0 + 1 != number {
        return Err("accepted receipt out of sequence".into());
    }
    let next = sha256(&[PREFIX, &state.1, receipt_digest]);
    state.1 = next;
    state.0 = number;
    Ok(())
}

fn get<const N: usize>(src: &[u8], at: usize) -> Result<[u8; N], String> {
    src.get(at..at + N)
        .ok_or_else(|| "short packed frame".to_string())?
        .try_into()
        .map_err(|_| "short packed frame".to_string())
}

fn u32_at(src: &[u8], at: usize) -> Result<usize, String> {
    Ok(u32::from_le_bytes(get(src, at)?) as usize)
}
fn u64_at(src: &[u8], at: usize) -> Result<u64, String> {
    Ok(u64::from_le_bytes(get(src, at)?))
}

fn request_wire(qauth: &[u8], query: &[u8], ksk: &[u8]) -> Result<Vec<u8>, String> {
    let mut result = DOMAIN.to_vec();
    for part in [qauth, query, ksk] {
        if part.is_empty() || part.len() > (1 << 20) {
            return Err("invalid conditional request part".into());
        }
        result.extend_from_slice(&(part.len() as u32).to_le_bytes());
        result.extend_from_slice(part);
    }
    Ok(result)
}

pub struct NativeConditionalRequest {
    socket: PathBuf,
    payer: ShieldedPayWordPayer,
    accepted: Accepted,
    stages: HashMap<u64, Vec<u8>>,
    queries: u64,
    target_tick: u32,
}

impl NativeConditionalRequest {
    pub fn new(
        socket: PathBuf,
        payer: ShieldedPayWordPayer,
        accepted: Accepted,
        target_tick: u32,
    ) -> Result<Self, String> {
        if !matches!(target_tick, 1 | 2) {
            return Err("conditional tick must be 1 or 2".into());
        }
        Ok(Self {
            socket,
            payer,
            accepted,
            stages: HashMap::new(),
            queries: 0,
            target_tick,
        })
    }

    pub fn before_send(&mut self, opcode: u32, payload: &[u8]) -> Result<(), String> {
        match opcode {
            14 => {
                let sid = u64_at(payload, 0)?;
                let ksk = payload.get(61..).ok_or("short KSK stage")?;
                if ksk.is_empty() || self.stages.insert(sid, ksk.to_vec()).is_some() {
                    return Err("invalid or duplicate KSK stage".into());
                }
                Ok(())
            }
            19 => self.query(payload),
            _ => Ok(()),
        }
    }

    fn query(&mut self, payload: &[u8]) -> Result<(), String> {
        self.queries += 1;
        if self.queries != u64::from(self.target_tick) * 24 {
            return Ok(());
        }
        if payload.get(..4) != Some(&[0u8, 1, 0, 0][..])
            || u64_at(payload, 4)? != 0
            || u32_at(payload, 12)? + 16 != payload.len()
        {
            return Err("conditional request must be one zero-fee R1 query".into());
        }
        let inner = &payload[16..];
        if inner.len() < 323 || inner[19] & 3 != 3 {
            return Err("conditional query lacks inline QAUTH and R1 slice".into());
        }
        let sid = u64_at(inner, 0)?;
        let qauth = &inner[20..311];
        if u64_at(qauth, 32)? != self.queries
            || u32_at(inner, 311)? != 0
            || u32_at(inner, 315)? != 1
            || u32_at(inner, 319)? + 323 != inner.len()
        {
            return Err("conditional query identity or geometry mismatch".into());
        }
        let ksk = self.stages.get(&sid).ok_or("missing staged KSK")?;
        let request = request_wire(qauth, &inner[323..], ksk)?;
        let expected = sha256(&[&request]);
        let prefix = {
            let state = self
                .accepted
                .lock()
                .map_err(|_| "accepted state poisoned")?;
            if state.0 + 1 != self.queries {
                return Err("missing accepted predecessor".into());
            }
            state.1
        };
        let tick = (self.queries / 24) as u32;
        let voucher = self
            .payer
            .issue_tick(tick)
            .map_err(|_| "conditional PayWord already spent or invalid")?
            .to_wire_bytes();
        let parent = self
            .socket
            .parent()
            .ok_or("conditional socket has no parent")?;
        let directory = fs::symlink_metadata(parent).map_err(|e| e.to_string())?;
        let endpoint = fs::symlink_metadata(&self.socket).map_err(|e| e.to_string())?;
        // SAFETY: geteuid takes no arguments. A same-UID process inside this
        // private directory is the trusted wallet controller for this run.
        let owner = unsafe { libc::geteuid() };
        if !directory.is_dir()
            || directory.mode() & 0o077 != 0
            || directory.uid() != owner
            || !endpoint.file_type().is_socket()
            || endpoint.uid() != owner
        {
            return Err("conditional controller socket is not buyer-owned".into());
        }
        let mut stream = UnixStream::connect(&self.socket).map_err(|e| e.to_string())?;
        stream
            .set_read_timeout(Some(Duration::from_secs(8)))
            .map_err(|e| e.to_string())?;
        stream
            .set_write_timeout(Some(Duration::from_secs(8)))
            .map_err(|e| e.to_string())?;
        let len = u32::try_from(request.len()).map_err(|_| "conditional request too large")?;
        stream.write_all(MAGIC).map_err(|e| e.to_string())?;
        stream
            .write_all(&tick.to_le_bytes())
            .map_err(|e| e.to_string())?;
        stream
            .write_all(&len.to_le_bytes())
            .map_err(|e| e.to_string())?;
        stream.write_all(&request).map_err(|e| e.to_string())?;
        stream.write_all(&voucher).map_err(|e| e.to_string())?;
        stream.write_all(&prefix).map_err(|e| e.to_string())?;
        stream.flush().map_err(|e| e.to_string())?;
        let mut response = [0u8; 33];
        stream
            .read_exact(&mut response)
            .map_err(|e| e.to_string())?;
        if response[0] != 1 || response[1..] != expected {
            return Err("conditional controller did not commit exact request".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_request_distinguishes_valid_queries_and_parts() {
        let qauth = [7; 291];
        let a = request_wire(&qauth, &[1, 2, 3], &[4, 5]).unwrap();
        let b = request_wire(&qauth, &[1, 2], &[3, 4, 5]).unwrap();
        assert_ne!(a, b);
        assert_ne!(sha256(&[&a]), sha256(&[&b]));
    }

    #[test]
    fn predecessor_digest_changes_exactly_once() {
        let state = initial();
        record(&state, 1, &[7; 32]).unwrap();
        assert!(record(&state, 1, &[7; 32]).is_err());
        assert!(record(&state, 3, &[8; 32]).is_err());
        record(&state, 2, &[8; 32]).unwrap();
        assert_eq!(state.lock().unwrap().0, 2);
    }
}
