// SPDX-License-Identifier: AGPL-3.0-or-later
//! EXECWIT1 uses file-relative offsets. Keep account images borrowed until
//! the signed message and the ledger determine which ones need to be proved.
//! Transaction capture is distinct from block pre/post system transitions.

use super::checksum::checksum;
use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3},
    claim_run::dg,
    keccak::HostKeccak256,
};
use ed25519_dalek::{Signature, VerifyingKey};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_squared::{evidence::Proof, step::claims::check_posted};
use panzk_zkvm::solana_squared::{
    evidence::{Aside, Chain, StepChain, World, ledger_accounts, message_accounts},
    step::{
        Batch,
        claims::{ClaimBundle, discharge, solana_transaction},
    },
};

type Error = &'static str;
type Key = [u8; 32];

fn field<const N: usize>(row: &[u8], at: usize) -> [u8; N] {
    // All row lengths and offsets are constants of the format.
    row[at..at + N].try_into().expect("fixed width field")
}
fn word(row: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(field(row, at))
}
fn count(row: &[u8], at: usize) -> u64 {
    u16::from_le_bytes(field(row, at)).into()
}
fn table(file: &[u8], at: u64, rows: u64, width: u64) -> Result<&[u8], Error> {
    if rows == 0 {
        return Ok(&[]);
    }
    if at < 96 || (width != 1 && at % 8 != 0) {
        return Err("invalid EXECWIT1 offset");
    }
    let end = at.checked_add(rows.checked_mul(width).ok_or("table size")?).ok_or("table end")?;
    file.get(usize::try_from(at).map_err(|_| "offset")?..usize::try_from(end).map_err(|_| "end")?)
        .ok_or("truncated EXECWIT1")
}

#[derive(Clone, Copy, Debug)]
struct State<'a> {
    lamports: u64,
    executable: bool,
    owner: Key,
    data: &'a [u8],
}

impl<'a> State<'a> {
    fn read(file: &'a [u8], at: u64) -> Result<Self, Error> {
        let h = table(file, at, 1, 48)?;
        let n = u32::from_le_bytes(field(h, 40));
        let executable = u32::from_le_bytes(field(h, 44));
        if executable > 1 || n > 10 << 20 {
            return Err("invalid account header");
        }
        let s = Self {
            lamports: word(h, 0),
            executable: executable == 1,
            owner: field(h, 8),
            data: table(file, at + 48, n.into(), 1)?,
        };
        if s.lamports == 0 && (s.executable || n != 0 || s.owner != [0; 32]) {
            return Err("nonempty absent account");
        }
        Ok(s)
    }

    fn snapshot(&self, pubkey: Key) -> AccountInfoSnapshot {
        AccountInfoSnapshot {
            pubkey,
            lamports: self.lamports,
            owner: self.owner,
            executable: self.executable,
            data: self.data.to_vec(),
        }
    }
}

#[derive(Debug)]
pub struct Block<'a> {
    pub slot: u64,
    pub parent_slot: u64,
    file: &'a [u8],
    txs: &'a [u8],
}

impl<'a> Block<'a> {
    /// Select transactions for a ledger. System transitions belong to the
    /// surrounding bank, never to the ledger's claims.
    pub fn read(file: &'a [u8]) -> Result<Self, Error> {
        if file.len() < 104
            || &file[..8] != b"EXECWIT1"
            || word(file, 72) != file.len() as u64
            || word(file, 80) != 0
            || word(file, 88) & !1 != 0
        {
            return Err("incomplete EXECWIT1 capture");
        }
        let (file, trailer) = file.split_at(file.len() - 8);
        if word(trailer, 0) != checksum(file) {
            return Err("EXECWIT1 checksum mismatch");
        }
        let txs = table(file, word(file, 32), word(file, 24), 64)?;
        for i in [40, 56] {
            let _ = table(file, word(file, i + 8), word(file, i), 72)?;
        }
        Ok(Self {
            slot: word(file, 8),
            parent_slot: word(file, 16),
            file,
            txs,
        })
    }

    pub fn transaction(&self, index: usize) -> Result<ExecutedTx<'a>, Error> {
        let t = self.txs.as_chunks::<64>().0.get(index).ok_or("no such transaction")?;
        if word(t, 0) != index as u64 || u32::from_le_bytes(field(t, 8)) != 0 {
            return Err("wrong transaction index or failed transaction");
        }
        let wire = table(self.file, word(t, 32), count(t, 56), 1)?;
        let rows = table(self.file, word(t, 40), count(t, 58), 72)?;
        let cpis = table(self.file, word(t, 48), count(t, 60), 64)?;
        for c in cpis.chunks_exact(64) {
            if word(c, 56) > word(c, 48) {
                return Err("invalid CPI compute balance");
            }
        }
        let keys = count(t, 62) as usize;
        if keys == 0 || keys > 256 || keys > rows.len() / 72 {
            return Err("invalid resolved key count");
        }
        let features = u32::from_le_bytes(field(t, 12));
        if features & !0x3f != 0 {
            return Err("unknown EXECWIT1 features");
        }
        Ok(ExecutedTx {
            file: self.file,
            rows: &rows[..keys * 72],
            dependencies: &rows[keys * 72..],
            slot: self.slot,
            index: index as u64,
            wire,
            fee: word(t, 16),
            features,
            units: word(t, 24),
            cpis,
        })
    }
}

#[derive(Debug)]
pub struct ExecutedTx<'a> {
    file: &'a [u8],
    rows: &'a [u8],
    wire: &'a [u8],
    dependencies: &'a [u8],
    slot: u64,
    index: u64,
    pub fee: u64,
    pub units: u64,
    pub features: u32,
    /// Captured CPI records are diagnostic. The prover derives its call tree
    /// from the signed transaction and the configured programs.
    pub cpis: &'a [u8],
}

/// The step ledger currently parses legacy messages. Their signatures and
/// static keys have one-byte short-vector counts.
fn signed(wire: &[u8]) -> Result<(&[u8], &[[u8; 64]]), Error> {
    let (&n, rest) = wire.split_first().ok_or("empty transaction")?;
    if n == 0 || n >= 128 {
        return Err("invalid signature count");
    }
    let (sig, msg) = rest.split_at_checked(n as usize * 64).ok_or("short signature vector")?;
    let sig = sig.as_chunks::<64>().0;
    let keys = dsig_solana_wire::bridge_vault::message_signers(msg).ok_or("invalid message header")?;
    if sig.len() != keys.len() {
        return Err("wrong number of signatures");
    }
    verify_signatures(msg, keys, sig)?;
    Ok((msg, sig))
}

fn verify_signatures(msg: &[u8], keys: &[Key], sig: &[[u8; 64]]) -> Result<(), Error> {
    for (key, signature) in keys.iter().zip(sig) {
        let vk = VerifyingKey::from_bytes(key).map_err(|_| "invalid signer")?;
        vk.verify_strict(msg, &Signature::from_bytes(signature))
            .map_err(|_| "wrong signer")?;
    }
    Ok(())
}

/// An execution proof for a V3 inbox message. Verify with check_posted,
/// which binds its salt to the inbox record.
pub struct PostedExecution(pub Box<panzk_zkvm::solana_squared::evidence::SolanaProof>);

impl ExecutedTx<'_> {
    /// Prove the signed instruction sequence against the programs named in
    /// the step instance. Compare every resulting image before committing
    /// any change to the caller's batch. A capture cannot order unsigned writes.
    pub fn prove_into(
        &self,
        world: &World,
        of: &StepChain,
        batch: &mut Batch,
        aside: &Aside,
        seed: [u8; 32],
    ) -> Result<ClaimBundle, String> {
        self.prove(world, of, batch, aside, seed, None)
    }

    /// The captured transaction is signed. The vault's payload is exactly
    /// its message bytes. The step records Posted and uses the V3 salt.
    pub fn prove_posted_into(
        &self,
        world: &World,
        of: &StepChain,
        batch: &mut Batch,
        aside: &Aside,
        seed: [u8; 32],
        record: &InboxRecordV3,
    ) -> Result<PostedExecution, String> {
        let mut checked = self.prove(world, of, batch, aside, seed, Some(record))?;
        let Some(Proof::Solana(proof)) = checked.proofs.pop() else {
            unreachable!("checked a single program proof")
        };
        Ok(PostedExecution(proof))
    }

    /// Compare optional per-invocation dumps with this transaction. The
    /// totals count root invocations once, since callers include child CU.
    pub fn compare_runs(&self, runs: &[super::Run<'_>]) -> Result<(), String> {
        let mut total = 0u64;
        for (i, run) in runs.iter().enumerate() {
            if run.tx != self.index || run.mapped != (self.features & 1 != 0) || runs[..i].iter().any(|r| r.index == run.index) {
                return Err("different transaction, layout or repeated run".into());
            }
            if let Some((p, j)) = run.parent {
                if !runs[..i].iter().any(|r| r.index == p && r.callees.contains(&(j, run.index))) {
                    return Err("unmatched caller".into());
                }
            } else {
                total = total.checked_add(run.units).ok_or("run CU overflow")?;
            }
            for &(j, child) in &run.callees {
                if !runs[i + 1..].iter().any(|r| r.index == child && r.parent == Some((run.index, j))) {
                    return Err("missing callee".into());
                }
            }
        }
        if runs.is_empty() || total != self.units {
            return Err("run CU differ from capture".into());
        }
        Ok(())
    }

    fn prove(
        &self,
        world: &World,
        of: &StepChain,
        batch: &mut Batch,
        aside: &Aside,
        seed: [u8; 32],
        post: Option<&InboxRecordV3>,
    ) -> Result<ClaimBundle, String> {
        if self.features != 0 {
            return Err("legacy execution requires an unmapped capture without extra entry registers".into());
        }
        let id = of.solana.as_ref().ok_or("no program chain")?;
        let chain: &Chain = world.chains.get(id).ok_or("unknown program chain")?;
        let (message, signatures) = match post {
            // The queue authenticates the bare message. A replay can use an
            // empty signature slot. If a signature was captured, check it.
            Some(_) if self.wire.first() == Some(&1) && self.wire.get(1..65) == Some(&[0; 64][..]) => {
                let message = &self.wire[65..];
                if vault::message_signers(message).is_none_or(|s| s.len() != 1) {
                    return Err("posted message needs exactly one signer".into());
                }
                (message, &[][..])
            }
            _ => signed(self.wire)?,
        };
        if chain.id != of.id || chain.digest() != *id || of.instance() != *batch.instance() || !chain.names(message) {
            return Err("program or ledger instance mismatch".into());
        }
        let names = message_accounts(message)?;
        let rows = self.rows.as_chunks::<72>().0;
        if !names.iter().copied().eq(rows.iter().map(|r| field::<32>(r, 0))) {
            return Err("captured keys differ from signed message".into());
        }
        // The executable is either the program account itself or the
        // ProgramData account it identifies. Reconstruct the registered
        // image with the runtime loader, including every relocation.
        let mut captured = chain.clone();
        for (key, program) in &mut captured.programs.deployed {
            let Some(row) = rows.iter().find(|row| field::<32>(*row, 0) == *key) else {
                continue;
            };
            let state = State::read(self.file, word(row, 56))?;
            if !state.executable {
                return Err("non-executable program image".into());
            }
            let elf = if state.data.starts_with(b"\x7fELF") {
                state.data
            } else {
                if state.data.len() != 36 || field::<4>(state.data, 0) != 2u32.to_le_bytes() {
                    return Err("invalid upgradeable program".into());
                }
                let pd = field::<32>(state.data, 4);
                let dep = self
                    .dependencies
                    .as_chunks::<72>()
                    .0
                    .iter()
                    .find(|r| field::<32>(*r, 0) == pd && r[32] & 8 != 0)
                    .ok_or("missing ProgramData dependency")?;
                let data = State::read(self.file, word(dep, 56))?;
                if data.owner != state.owner
                    || data.data.len() < 45
                    || field::<4>(data.data, 0) != 3u32.to_le_bytes()
                    || word(data.data, 4) > self.slot
                {
                    return Err("invalid ProgramData deployment".into());
                }
                &data.data[45..]
            };
            *program = super::load(elf)?;
        }
        if captured.digest() != *id {
            return Err("different captured ELF".into());
        }
        if let Some(record) = post {
            if record.seq != batch.ledger().inbox
                || record.mint != [0; 32]
                || record.kind != vault::INBOX_KIND_FORCED_PUBLIC_TX
                || vault::message_signers(message).is_none_or(|s| s.len() != 1)
                || names.first() != Some(&record.l2_recipient)
                || record.payload_hash != vault::inbox_payload_hash_v3(&HostKeccak256, message)
            {
                return Err("ordered message or inbox position differs".into());
            }
        }
        let mut before = vec![];
        let mut after = vec![];
        for key in ledger_accounts(chain, message, &[])? {
            let row = rows.iter().find(|r| field::<32>(*r, 0) == key).ok_or("missing ledger account")?;
            let old = State::read(self.file, word(row, 56))?;
            if old.lamports != 0 {
                before.push(old.snapshot(key));
            }
            after.push(State::read(self.file, word(row, 64))?.snapshot(key));
        }
        let auth = if post.is_some() { vec![] } else { signatures.to_vec() };
        let (mut tx, proof, actual) = solana_transaction(chain, message.into(), auth, before, aside, vec![], seed)?;
        let Proof::Solana(p) = &proof else {
            return Err("missing execution proof".into());
        };
        let used = p.runs.values().try_fold(0u64, |n, run| n.checked_add(run.proof.public_io.cu_used));
        if p.runs.is_empty() || used != Some(self.units) {
            return Err("execution CU differ from capture".into());
        }
        if actual != after || tx.fee != self.fee {
            return Err("execution differs from captured post accounts or fee".into());
        }
        let mut next = batch.clone();
        let start = next.claims().len();
        if let Some(record) = post {
            tx.salt = dg(&record.payload_hash);
            next.call(dg(&record.l2_recipient), record.amount, dg(&record.refund_to), &tx)
                .map_err(|e| format!("posted call: {e:?}"))?;
            let [claim] = &next.claims()[start..] else {
                return Err("unexpected claims for a post".into());
            };
            check_posted(chain, record, claim, p)?;
        } else {
            next.transaction(&tx).map_err(|e| format!("step: {e:?}"))?;
        }
        let bundle = ClaimBundle {
            proofs: vec![proof],
            pq: None,
        };
        if post.is_none() {
            discharge(world, of, &next.claims()[start..], &bundle)?;
        }
        *batch = next;
        Ok(bundle)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey};

    #[test]
    fn refuses_truncation_drops_and_offset_overflow() {
        let mut b = [0u8; 168];
        b[..8].copy_from_slice(b"EXECWIT1");
        for (i, n) in [(24, 1u64), (32, 96), (72, 168)] {
            b[i..i + 8].copy_from_slice(&n.to_le_bytes());
        }
        let seal = |buf: &mut [u8]| {
            let n = buf.len() - 8;
            let hash = checksum(&buf[..n]);
            buf[n..].copy_from_slice(&hash.to_le_bytes());
        };
        seal(&mut b);
        assert!(Block::read(&b).unwrap().transaction(0).is_err());
        b[8] ^= 1;
        assert!(Block::read(&b).is_err());
        b[8] ^= 1;
        assert!(Block::read(&b[..159]).is_err());
        b[80] = 1;
        seal(&mut b);
        assert!(Block::read(&b).is_err());
        b[80] = 0;
        b[24..32].fill(255);
        seal(&mut b);
        assert!(Block::read(&b).is_err());
    }

    #[test]
    fn signed_payload_is_exact() {
        let key = SigningKey::from_bytes(&[77; 32]);
        let mut msg = vec![1, 0, 0, 1];
        msg.extend(key.verifying_key().to_bytes());
        msg.extend([0u8; 33]);
        let mut wire = vec![1];
        wire.extend(key.sign(&msg).to_bytes());
        wire.extend(&msg);
        assert_eq!(signed(&wire).unwrap().0, msg);
        wire[1] ^= 1;
        assert!(signed(&wire).is_err());
        wire[1] ^= 1;
        *wire.last_mut().unwrap() ^= 1;
        assert!(signed(&wire).is_err());
    }
}
