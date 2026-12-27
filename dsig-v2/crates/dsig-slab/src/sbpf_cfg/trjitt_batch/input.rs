// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transaction capture and the replayed VM record have different
//! granularity. EXECWIT1 carries loader accounts. Replay supplies the per-instruction
//! memory mapping and syscall tapes.
use super::{InvocationWitness, Registration};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

pub use super::super::execwit::ExecwitTx;
use super::super::execwit::word;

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

impl<'a> ExecwitTx<'a> {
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
