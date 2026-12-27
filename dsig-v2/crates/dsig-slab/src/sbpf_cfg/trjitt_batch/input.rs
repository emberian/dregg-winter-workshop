// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transaction capture and the replayed VM record have different
//! granularity. EXECWIT1 is a replay input. It does not contain the ELF,
//! per-instruction memory mapping, or VM syscall byte tapes as such.
use super::{InvocationWitness, Registration};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

// fd_hash(0, bytes, len), as specified by fd_zk_execwit.h (XXH64).
fn capture_checksum(bytes: &[u8]) -> u64 {
    const P1: u64 = 11400714785074694791;
    const P2: u64 = 14029467366897019727;
    const P3: u64 = 1609587929392839161;
    const P4: u64 = 9650029242287828579;
    const P5: u64 = 2870177450012600261;
    fn mix(x: u64, w: u64) -> u64 {
        x.wrapping_add(w.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1)
    }
    let mut blocks = bytes.chunks_exact(32);
    let mut hash = P5;
    if bytes.len() >= 32 {
        let mut state = [P1.wrapping_add(P2), P2, 0, P1.wrapping_neg()];
        for block in &mut blocks {
            for (x, w) in state.iter_mut().zip(block.chunks_exact(8)) {
                *x = mix(*x, u64::from_le_bytes(w.try_into().unwrap()));
            }
        }
        hash = state
            .into_iter()
            .zip([1, 7, 12, 18])
            .fold(0u64, |a, (x, k)| a.wrapping_add(x.rotate_left(k)));
        for x in state {
            hash = (hash ^ mix(0, x)).wrapping_mul(P1).wrapping_add(P4);
        }
    }
    hash = hash.wrapping_add(bytes.len() as u64);
    let words = blocks.remainder().chunks_exact(8);
    for w in words.clone() {
        hash ^= mix(0, u64::from_le_bytes(w.try_into().unwrap()));
        hash = hash.rotate_left(27).wrapping_mul(P1).wrapping_add(P4);
    }
    let mut tail = words.remainder();
    if let Some((w, rest)) = tail.split_at_checked(4) {
        hash ^= u64::from(u32::from_le_bytes(w.try_into().unwrap())).wrapping_mul(P1);
        hash = hash.rotate_left(23).wrapping_mul(P2).wrapping_add(P3);
        tail = rest;
    }
    for &v in tail {
        hash ^= u64::from(v).wrapping_mul(P5);
        hash = hash.rotate_left(11).wrapping_mul(P1);
    }
    hash = (hash ^ (hash >> 33)).wrapping_mul(P2);
    hash = (hash ^ (hash >> 29)).wrapping_mul(P3);
    hash ^ (hash >> 32)
}

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    b.get(at..)
        .and_then(|x| x.get(..8))
        .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
        .ok_or_else(|| "truncated record".to_string())
}

fn table(bytes: &[u8], start: u64, count: u64, width: u64) -> Result<&[u8], String> {
    let end = count
        .checked_mul(width)
        .and_then(|n| start.checked_add(n))
        .ok_or("table length")?;
    if end > bytes.len() as u64 || (width != 1 && start % 8 != 0) {
        return Err("table range".into());
    }
    Ok(&bytes[start as usize..end as usize])
}

impl InvocationWitness {
    /// Invoke the locally selected, trusted solana-trjitt-batch compiler.
    /// No shell interpolation or temporary files. The verifier pins the
    /// registration obtained separately for the expected path.
    pub fn from_svmrun(compiler: &Path, record: &[u8]) -> Result<Self, String> {
        if record.get(..8) != Some(b"SVMRUN02".as_slice())
            || word(record, 88)? != 1
            || word(record, 48)? > 3
        {
            return Err("expected a mapped SVMRUN02 v0..v3 execution".into());
        }
        let mut child = Command::new(compiler)
            .arg("--stdio")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        let write = child.stdin.take().unwrap().write_all(record);
        let output = child.wait_with_output().map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned());
        }
        write.map_err(|e| e.to_string())?;
        let key = Registration::from_compiler(&output.stdout)?;
        key.witness(&output.stdout)
    }
}

/// Borrowed transaction in the tap's frozen EXECWIT1 format. Replay needs
/// the entire capture to resolve aliased account states and dependencies.
pub struct ExecwitTx<'a> {
    pub capture: &'a [u8],
    pub slot: u64,
    pub index: u64,
    pub features: u32,
    pub status: i32,
    pub wire: &'a [u8],
    pub accounts: &'a [u8],
    pub cpis: &'a [u8],
    pub resolved: usize,
}

impl<'a> ExecwitTx<'a> {
    pub fn read(b: &'a [u8], index: u64) -> Result<Self, String> {
        if b.len() < 104
            || &b[..8] != b"EXECWIT1"
            || word(b, 72)? != b.len() as u64
            || word(b, 80)? != 0
            || word(b, 88)? > 1
            || index >= word(b, 24)?
        {
            return Err("incomplete EXECWIT1 capture or missing transaction".into());
        }
        let capture = b;
        let b = &capture[..capture.len() - 8];
        if word(capture, b.len())? != capture_checksum(b) {
            return Err("EXECWIT1 checksum mismatch".into());
        }
        let transactions = table(b, word(b, 32)?, word(b, 24)?, 64)?;
        let tx = &transactions[index as usize * 64..][..64];
        let counts = word(tx, 56)?;
        let features = (word(tx, 8)? >> 32) as u32;
        let resolved = (counts >> 48) as usize;
        if word(tx, 0)? != index
            || features & 3 != 3
            || features & !7 != 0
            || resolved > ((counts >> 16) & 65535) as usize
        {
            return Err("transaction order, features or account count".into());
        }
        let accounts = table(b, word(tx, 40)?, (counts >> 16) & 65535, 72)?;
        for rows in [
            accounts,
            table(b, word(b, 48)?, word(b, 40)?, 72)?,
            table(b, word(b, 64)?, word(b, 56)?, 72)?,
        ] {
            for row in rows.chunks_exact(72) {
                for off in [56, 64] {
                    let at = word(row, off)?;
                    let state = table(b, at, 1, 48)?;
                    let len = word(state, 40)? as u32;
                    if word(state, 40)? >> 32 > 1
                        || (word(state, 0)? == 0 && state[8..].iter().any(|&x| x != 0))
                    {
                        return Err("invalid account state".into());
                    }
                    table(b, at + 48, u64::from(len), 1)?;
                }
            }
        }
        let cpis = table(b, word(tx, 48)?, (counts >> 32) & 65535, 64)?;
        if !cpis.is_empty() && word(b, 88)? == 0 {
            return Err("missing CPI capture flag".into());
        }
        Ok(Self {
            capture,
            slot: word(b, 8)?,
            index,
            features,
            status: word(tx, 8)? as i32,
            wire: table(b, word(tx, 32)?, counts & 65535, 1)?,
            accounts,
            cpis,
            resolved,
        })
    }

    /// The runtime replay is supplied by the owner of the transaction
    /// context. A capture alone makes no claim of successful execution.
    /// The signed transaction/account join is a separate obligation.
    pub fn compile(
        &self,
        compiler: &Path,
        replay: impl FnOnce(&Self) -> Result<Vec<Vec<u8>>, String>,
    ) -> Result<Vec<InvocationWitness>, String> {
        let mut runs = Vec::new();
        for record in replay(self)? {
            if word(&record, 40)? != self.index {
                return Err("wrong transaction ordinal".into());
            }
            let w = InvocationWitness::from_svmrun(compiler, &record)?;
            let io = w.statement();
            let expected = if self.features & 4 == 0 {
                0
            } else {
                let tail = io.accounts.last().ok_or("missing instruction mapping")?;
                let offset = tail
                    .before
                    .len()
                    .checked_sub(32 + io.ix_data.len())
                    .ok_or("short instruction mapping")?;
                if offset < 8
                    || word(&tail.before, offset - 8)? != io.ix_data.len() as u64
                    || tail.before[offset..offset + io.ix_data.len()] != io.ix_data
                {
                    return Err("instruction suffix mismatch".into());
                }
                tail.va
                    .checked_add(offset as u64)
                    .ok_or("invalid instruction address")?
            };
            if io.initial_r2 != expected {
                return Err("wrong entry r2".into());
            }
            runs.push(w);
        }
        Ok(runs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sbpf_cfg_memory_calls_capture_table_overflow_and_drop_refused() {
        assert_eq!(capture_checksum(b""), 0xef46db3751d8e999);
        assert_eq!(capture_checksum(b"abc"), 0x44bc2cf5ad770999);
        fn seal(b: &mut [u8]) {
            let (data, end) = b.split_at_mut(160);
            end.copy_from_slice(&capture_checksum(data).to_le_bytes());
        }
        let mut b = [0u8; 168];
        b[..8].copy_from_slice(b"EXECWIT1");
        for (i, v) in [(24, 1u64), (32, 96), (72, 168), (104, 7 << 32)] {
            b[i..i + 8].copy_from_slice(&v.to_le_bytes());
        }
        assert!(ExecwitTx::read(&b, 0).is_err());
        seal(&mut b);
        let tx = ExecwitTx::read(&b, 0).unwrap();
        assert_eq!(tx.features, 7);
        assert!(ExecwitTx::read(&b, 1).is_err());
        for i in [24, 32, 72, 80, 96, 108, 136, 144, 158] {
            let mut bad = b;
            bad[i] ^= 255;
            seal(&mut bad);
            assert!(ExecwitTx::read(&bad, 0).is_err(), "{i}");
        }
        b[24..32].copy_from_slice(&u64::MAX.to_le_bytes());
        seal(&mut b);
        assert!(ExecwitTx::read(&b, 0).is_err());
    }
}
