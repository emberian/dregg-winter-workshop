// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transaction capture and the replayed VM record have different
//! granularity. EXECWIT1 carries loader accounts, not per-instruction
//! memory mappings or VM syscall byte tapes.
use super::{InvocationWitness, Registration};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use super::super::execwit::ExecwitTx;
use super::super::execwit::word;

fn compile(compiler: &Path, flags: &[&str], bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut cmd = Command::new(compiler);
    cmd.args(flags);
    let mut child = cmd
        .arg("--stdio")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let sent = child.stdin.take().unwrap().write_all(bytes);
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    sent.map_err(|e| e.to_string())?;
    Ok(output.stdout)
}

impl Registration {
    /// Run a locally selected Lean compiler on independently retrieved
    /// program bytes. No circuit key can be imported from the prover.
    pub fn deploy(compiler: &Path, elf: &[u8]) -> Result<Self, String> {
        let key = compile(compiler, &["--key"], elf)?;
        let vk = super::SbpfCfgVerifyingKey::register(&key).map_err(super::diagnostic)?;
        if vk.elf != super::digest(elf) {
            return Err("compiler returned a different deployment".into());
        }
        Ok(Self(std::sync::Arc::new(vk)))
    }

    pub fn from_svmrun(&self, compiler: &Path, record: &[u8]) -> Result<InvocationWitness, String> {
        if record.get(..8) != Some(b"SVMRUN02".as_slice())
            || word(record, 88)? != 1
            || word(record, 48)? > 3
        {
            return Err("expected a mapped SVMRUN02 execution".into());
        }
        self.witness(&compile(compiler, &[], record)?)
    }
}

impl<'a> ExecwitTx<'a> {
    /// Reconstruct one direct-mapped, fixed-size post with no host calls.
    /// Supply the independently authenticated transaction and deployment.
    /// The payer has already been debited on entry. No other lamport or
    /// metadata changes are accepted in this subset.
    pub fn compile_posted(
        &self,
        compiler: &Path,
        key: &Registration,
        program: &[u8; 32],
        signed_wire: &[u8],
    ) -> Result<InvocationWitness, String> {
        if self.wire != signed_wire || self.units > 200_000 {
            return Err("other transaction or CU limit".into());
        }
        let vk = &key.0;
        let elf = super::Cursor(&vk.bytes[8..])
            .blob()
            .ok_or("invalid deployment")?;
        let post = self.posted_instruction(program, elf)?;
        if post.indices.len() != post.rows.len()
            || post
                .indices
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
                != post.rows.len()
        {
            return Err("expected one reference per ledger account".into());
        }
        fn put(buf: &mut Vec<u8>, v: u64) {
            buf.extend(v.to_le_bytes());
        }
        fn blob(buf: &mut Vec<u8>, data: &[u8]) {
            put(buf, data.len() as u64);
            buf.extend(data);
        }
        let mut record = b"SVMRUN02".to_vec();
        for v in [
            0,
            1,
            u64::MAX,
            u64::MAX,
            self.index,
            vk.version as u64,
            vk.entry,
            0,
            0,
            vk.code.len() as u64,
            1,
        ] {
            put(&mut record, v);
        }
        blob(&mut record, elf);
        let mut mapping = Vec::new();
        let mut changed = Vec::new();
        let mut pos = 0u64;
        let mut header = (post.rows.len() as u64).to_le_bytes().to_vec();
        for (i, &j) in post.indices.iter().enumerate() {
            let r = post.rows[j as usize];
            let (a, b) = (r.before, r.after);
            let debit = if j == 0 { self.fee } else { 0 };
            if a.lamports.checked_sub(debit) != Some(b.lamports)
                || b.lamports == 0
                || a.owner != b.owner
                || a.executable
                || b.executable
                || a.data.len() != b.data.len()
            {
                return Err("unsupported account change".into());
            }
            let writable = r.flags & 2 != 0;
            header.extend([255, (r.flags & 1) as u8, writable as u8, 0, 0, 0, 0, 0]);
            header.extend(r.key);
            header.extend(a.owner);
            put(&mut header, b.lamports);
            put(&mut header, a.data.len() as u64);
            for (src, wr, reserve) in [(&header[..], true, 0), (a.data, writable, 10_240u64)] {
                for v in [pos, src.len() as u64 + reserve, wr as u64, pos] {
                    put(&mut mapping, v);
                }
                blob(&mut mapping, src);
                pos += src.len() as u64 + reserve;
            }
            if a.data != b.data {
                if !writable || a.owner != *program {
                    return Err("unowned write".into());
                }
                changed.push(((2 * i + 1) as u64, b.data));
            }
            header = vec![0; a.data.len().next_multiple_of(8) - a.data.len()];
            put(&mut header, u64::MAX);
        }
        let r2 = super::INPUT + pos + header.len() as u64 + 8;
        blob(&mut header, post.data);
        header.extend(program);
        let fp = super::STACK
            + if matches!(vk.version, 1 | 2) {
                super::STACK_SIZE
            } else {
                4096
            };
        for v in [
            11,
            0,
            super::INPUT,
            r2,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            fp,
            200_000,
            32768,
            super::STACK_SIZE,
            2 * post.rows.len() as u64 + 1,
        ] {
            put(&mut record, v);
        }
        record.extend(mapping);
        for v in [pos, header.len() as u64, 1, pos] {
            put(&mut record, v);
        }
        blob(&mut record, &header);
        for v in [
            0,
            0,
            self.units,
            0,
            200_000 - self.units,
            changed.len() as u64,
        ] {
            put(&mut record, v);
        }
        for (i, data) in changed {
            put(&mut record, i);
            blob(&mut record, data);
        }
        key.witness(&compile(compiler, &["--posted"], &record)?)
    }

    /// The runtime replay is supplied by the owner of the transaction
    /// context. A capture alone makes no claim of successful execution.
    /// The signed transaction/account join is a separate obligation.
    pub fn compile(
        &self,
        compiler: &Path,
        deployments: &[Registration],
        replay: impl FnOnce(&Self) -> Result<Vec<Vec<u8>>, String>,
    ) -> Result<Vec<InvocationWitness>, String> {
        if self.features != 7 || self.status != 0 {
            return Err("unsupported entry layout or failed transaction".into());
        }
        let mut runs = Vec::new();
        let records = replay(self)?;
        if records.len() != deployments.len() || records.is_empty() {
            return Err("wrong deployment count".into());
        }
        for (record, key) in records.into_iter().zip(deployments) {
            if word(&record, 40)? != self.index {
                return Err("wrong transaction ordinal".into());
            }
            let w = key.from_svmrun(compiler, &record)?;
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

/// One independently authorized message and its deployed executable.
pub struct Post<'a> {
    pub key: &'a Registration,
    pub program: [u8; 32],
    pub signed_wire: &'a [u8],
}

impl super::ExecwitBlock<'_> {
    /// Replay all posts in ledger order. A repeated key must name the
    /// preceding post-image, including the account version. No prefix
    /// escapes if the remainder of the block fails.
    pub fn compile_posts(
        &self,
        compiler: &Path,
        posts: &[Post<'_>],
    ) -> Result<Vec<InvocationWitness>, String> {
        if posts.len() != self.len() || self.is_empty() {
            return Err("expected an authorized post per transaction".into());
        }
        self.check_post_chain()?;
        let mut runs = Vec::with_capacity(posts.len());
        for (i, p) in posts.iter().enumerate() {
            let t = self.transaction(i as u64)?;
            runs.push(t.compile_posted(compiler, p.key, &p.program, p.signed_wire)?);
        }
        Ok(runs)
    }
}
