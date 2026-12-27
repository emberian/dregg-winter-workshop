// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transaction capture and the replayed VM record have different
//! granularity. EXECWIT1 carries loader accounts, not per-instruction
//! memory mappings or VM syscall byte tapes.
// fd_hash(0, bytes, len), as specified by fd_zk_execwit.h (XXH64).
pub fn capture_checksum(bytes: &[u8]) -> u64 {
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

pub(super) fn word(b: &[u8], at: usize) -> Result<u64, String> {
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
    if end > bytes.len() as u64 || (count > 0 && start < 96) || (width != 1 && start % 8 != 0) {
        return Err("table range".into());
    }
    Ok(&bytes[start as usize..end as usize])
}

/// Borrowed transaction in the tap's frozen EXECWIT1 format. Replay needs
/// the entire capture to resolve aliased account states and dependencies.
pub struct ExecwitTx<'a> {
    pub capture: &'a [u8],
    pub slot: u64,
    pub index: u64,
    pub features: u32,
    pub fee: u64,
    pub units: u64,
    pub status: i32,
    pub wire: &'a [u8],
    pub accounts: &'a [u8],
    pub cpis: &'a [u8],
    pub resolved: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AccountState<'a> {
    pub lamports: u64,
    pub owner: [u8; 32],
    pub executable: bool,
    pub data: &'a [u8],
}

impl<'a> AccountState<'a> {
    fn read(b: &'a [u8], at: u64) -> Result<Self, String> {
        let h = table(b, at, 1, 48)?;
        let meta = word(h, 40)?;
        let len = meta as u32;
        if meta >> 32 > 1 || len > 10 << 20 || (word(h, 0)? == 0 && h[8..].iter().any(|&x| x != 0))
        {
            return Err("invalid account state".into());
        }
        Ok(Self {
            lamports: word(h, 0)?,
            owner: h[8..40].try_into().unwrap(),
            executable: meta >> 32 == 1,
            data: table(b, at + 48, u64::from(len), 1)?,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct AccountChange<'a> {
    pub key: [u8; 32],
    pub flags: u32,
    pub record: u32,
    pub offsets: [u64; 2],
    pub versions: [u64; 2],
    pub before: AccountState<'a>,
    pub after: AccountState<'a>,
}

impl<'a> AccountChange<'a> {
    fn read(b: &'a [u8], row: &[u8]) -> Result<Self, String> {
        let flags = word(row, 32)? as u32;
        let versions = [word(row, 40)?, word(row, 48)?];
        let pre = word(row, 56)?;
        let post = word(row, 64)?;
        if flags & !63 != 0
            || (versions[0] | versions[1]) & 3 != 0
            || (flags & 2 == 0 && (versions[0] != versions[1] || pre != post))
        {
            return Err("invalid account flags or version".into());
        }
        Ok(Self {
            key: row[..32].try_into().unwrap(),
            flags,
            record: (word(row, 32)? >> 32) as u32,
            offsets: [pre, post],
            versions,
            before: AccountState::read(b, pre)?,
            after: AccountState::read(b, post)?,
        })
    }
}

/// The signed bytes and account transitions, excluding loader accounts.
/// This is parsed input. Verify the signature and replay before use.
pub struct PostedInstruction<'a> {
    pub signature: &'a [u8; 64],
    pub message: &'a [u8],
    pub rows: Vec<AccountChange<'a>>,
    pub indices: &'a [u8],
    pub data: &'a [u8],
}

/// Checks framing, checksum and system rows once for the entire capture.
/// System transitions are bank effects and do not become ledger claims.
pub struct ExecwitBlock<'a> {
    file: &'a [u8],
    transactions: &'a [u8],
}

impl<'a> ExecwitBlock<'a> {
    pub fn read(b: &'a [u8]) -> Result<Self, String> {
        if b.len() < 104
            || &b[..8] != b"EXECWIT1"
            || word(b, 72)? != b.len() as u64
            || word(b, 80)? != 0
            || word(b, 88)? > 1
        {
            return Err("incomplete EXECWIT1 capture or missing transaction".into());
        }
        let capture = b;
        let b = &capture[..capture.len() - 8];
        if word(capture, b.len())? != capture_checksum(b) {
            return Err("EXECWIT1 checksum mismatch".into());
        }
        let transactions = table(b, word(b, 32)?, word(b, 24)?, 64)?;
        for off in [40, 56] {
            for row in table(b, word(b, off + 8)?, word(b, off)?, 72)?.chunks_exact(72) {
                AccountChange::read(b, row)?;
            }
        }
        Ok(Self {
            file: capture,
            transactions,
        })
    }

    pub fn len(&self) -> usize {
        self.transactions.len() / 64
    }
    pub fn is_empty(&self) -> bool {
        self.transactions.is_empty()
    }

    /// Posted batches require continuity for every repeated account.
    /// An unversioned state is identified by its file offset. A version
    /// otherwise belongs to a WaveState record, not a global sequence.
    pub fn check_post_chain(&self) -> Result<(), String> {
        let mut images = std::collections::BTreeMap::<_, AccountChange<'_>>::new();
        for i in 0..self.len() {
            let tx = self.transaction(i as u64)?;
            for c in tx.changes()? {
                if let Some(prev) = images.insert(c.key, c) {
                    let same = if prev.versions[1] == 0 || c.versions[0] == 0 {
                        prev.versions[1] == c.versions[0] && prev.offsets[1] == c.offsets[0]
                    } else {
                        prev.record == c.record && prev.versions[1] == c.versions[0]
                    };
                    if !same || prev.after != c.before {
                        return Err("account continuity mismatch".into());
                    }
                }
            }
        }
        Ok(())
    }

    pub fn transaction(&self, index: u64) -> Result<ExecwitTx<'a>, String> {
        let capture = self.file;
        let b = &capture[..capture.len() - 8];
        let tx = self
            .transactions
            .as_chunks::<64>()
            .0
            .get(usize::try_from(index).map_err(|_| "transaction index")?)
            .ok_or("transaction index")?;
        let counts = word(tx, 56)?;
        let features = (word(tx, 8)? >> 32) as u32;
        let resolved = (counts >> 48) as usize;
        if word(tx, 0)? != index
            || features & 7 != 7
            || features & !63 != 0
            || resolved > ((counts >> 16) & 65535) as usize
        {
            return Err("transaction order, features or account count".into());
        }
        let accounts = table(b, word(tx, 40)?, (counts >> 16) & 65535, 72)?;
        for row in accounts.chunks_exact(72) {
            AccountChange::read(b, row)?;
        }
        let cpis = table(b, word(tx, 48)?, (counts >> 32) & 65535, 64)?;
        if !cpis.is_empty() && word(b, 88)? == 0 {
            return Err("missing CPI capture flag".into());
        }
        Ok(ExecwitTx {
            capture,
            fee: word(tx, 16)?,
            units: word(tx, 24)?,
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
}

impl<'a> ExecwitTx<'a> {
    pub fn read(b: &'a [u8], index: u64) -> Result<Self, String> {
        ExecwitBlock::read(b)?.transaction(index)
    }

    /// Includes loader dependencies after the resolved message keys.
    pub fn changes(&self) -> Result<Vec<AccountChange<'a>>, String> {
        let b = self
            .capture
            .get(..self.capture.len().saturating_sub(8))
            .ok_or("missing capture")?;
        self.accounts
            .chunks_exact(72)
            .map(|r| AccountChange::read(b, r))
            .collect()
    }

    /// Validate the single-signer, single-instruction form used by the
    /// posted counter and TransferChecked book. The caller authenticates
    /// the returned signature over the exact message and checks the chain
    /// lifetime. The program key and ELF come from the deployment.
    pub fn posted_instruction(
        &self,
        program: &[u8; 32],
        elf: &[u8],
    ) -> Result<PostedInstruction<'a>, String> {
        // BPFLoader2111111111111111111111111111111111
        const BPF: [u8; 32] = [
            2, 168, 246, 145, 78, 136, 161, 110, 57, 90, 225, 40, 148, 143, 250, 105, 86, 147, 55,
            104, 24, 221, 71, 67, 82, 33, 243, 198, 0, 0, 0, 0,
        ];
        // BPFLoaderUpgradeab1e11111111111111111111111
        const UPGRADABLE: [u8; 32] = [
            2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185,
            61, 22, 193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0,
        ];
        if self.status != 0
            || self.features != 7
            || !self.cpis.is_empty()
            || self.wire.first() != Some(&1)
            || !(2..=127).contains(&self.resolved)
            || self.fee != 5000
            || self.units == 0
        {
            return Err("expected a successful mapped single-signer invocation".into());
        }
        let (head, msg) = self.wire.split_at_checked(65).ok_or("short signature")?;
        let n = self.resolved;
        let (header, tail) = msg
            .split_at_checked(4 + 32 * n + 32)
            .ok_or("short message")?;
        let ro = header[2] as usize;
        if header[..2] != [1, 0]
            || header[3] as usize != n
            || ro == 0
            || ro >= n
            || tail.len() < 4
            || tail[0] != 1
            || tail[1] as usize != n - 1
            || tail[2] >= 128
        {
            return Err("expected one legacy instruction".into());
        }
        let (refs, rest) = tail[3..]
            .split_at_checked(tail[2] as usize)
            .ok_or("short account indices")?;
        if refs.iter().any(|&r| r as usize >= n - 1)
            || rest.is_empty()
            || rest[0] >= 128
            || rest[0] as usize != rest.len() - 1
        {
            return Err("invalid instruction".into());
        }
        let mut rows = self.changes()?;
        if rows.len() < n {
            return Err("missing program account".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        for (i, row) in rows[..n].iter().enumerate() {
            let expect = u32::from(i == 0) + 2 * u32::from(i < n - ro);
            if row.flags != expect
                || row.key != header[4 + 32 * i..36 + 32 * i]
                || !seen.insert(row.key)
            {
                return Err("resolved accounts differ from signed message".into());
            }
        }
        let image = rows[n - 1];
        if &image.key != program
            || !image.before.executable
            || image.before.lamports == 0
            || !elf.starts_with(b"\x7fELF")
        {
            return Err("wrong deployed program".into());
        }
        let code = match (&rows[n..], image.before.owner) {
            ([], BPF) => image.before.data,
            ([pd], UPGRADABLE)
                if pd.flags == 8
                    && pd.before.owner == UPGRADABLE
                    && !pd.before.executable
                    && pd.before.lamports > 0
                    && !seen.contains(&pd.key)
                    && image.before.data.len() == 36
                    && image.before.data[..4] == 2u32.to_le_bytes()
                    && image.before.data[4..] == pd.key
                    && pd.before.data.len() >= 45
                    && pd.before.data[..4] == 3u32.to_le_bytes()
                    && word(pd.before.data, 4)? < self.slot =>
            {
                &pd.before.data[45..]
            }
            _ => return Err("missing or unexpected loader dependency".into()),
        };
        if code != elf {
            return Err("captured ELF differs from deployment".into());
        }
        rows.truncate(n - 1);
        Ok(PostedInstruction {
            signature: head[1..].try_into().unwrap(),
            message: msg,
            rows,
            indices: refs,
            data: &rest[1..],
        })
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

// Native mini-bank capture at slot 101, including an upgradeable v3
// crossing counter and legacy v0 SPL Token. The companion wire stream
// was captured independently by Emberdancer's transaction sidecar.
#[test]
fn sbpf_cfg_memory_calls_execwit_counter_and_transfer_checked() {
    use sha2::{Digest, Sha256};
    fn decode(hex: &str) -> Vec<u8> {
        hex.lines()
            .flat_map(|s| {
                s.as_bytes()
                    .chunks_exact(2)
                    .map(|x| u8::from_str_radix(std::str::from_utf8(x).unwrap(), 16).unwrap())
            })
            .collect()
    }
    let capture = decode(include_str!("../../tests/data/block-101.execwit.hex.txt"));
    let file = capture.as_slice();
    let companion = decode(include_str!("../../tests/data/block-101.wire.hex.txt"));
    let mut wire = companion.strip_prefix(b"SVMWIRE1").unwrap();
    let block = ExecwitBlock::read(file).unwrap();
    assert_eq!(block.len(), 2);
    block.check_post_chain().unwrap();
    let table = word(file, 32).unwrap() as usize;
    let first = word(file, table + 40).unwrap() as usize;
    let second = word(file, table + 104).unwrap() as usize;
    let mut unversioned = file.to_vec();
    let check = |f: &mut [u8]| {
        let (body, end) = f.split_at_mut(f.len() - 8);
        end.copy_from_slice(&capture_checksum(body).to_le_bytes());
        ExecwitBlock::read(f).unwrap().check_post_chain()
    };
    unversioned[first + 48..first + 56].fill(0);
    unversioned[second + 40..second + 48].fill(0);
    check(&mut unversioned).unwrap();
    let at = word(file, first + 64).unwrap() as usize;
    let dst = unversioned.len() - 8;
    unversioned.truncate(dst);
    unversioned.extend_from_slice(&file[at..at + 48]);
    unversioned.extend([0; 8]);
    let len = unversioned.len() as u64;
    unversioned[72..80].copy_from_slice(&len.to_le_bytes());
    unversioned[second + 56..second + 64].copy_from_slice(&(dst as u64).to_le_bytes());
    assert!(check(&mut unversioned).is_err());
    let mut last = None;
    for (i, units, tag, program_row, skip, sha) in [
        (
            0,
            110,
            7,
            3,
            45,
            "ecdc1086bf04b8f6c77d67a9151f48fa18259dd440e31bf686c34775c50a390b",
        ),
        (
            1,
            105,
            12,
            4,
            0,
            "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697",
        ),
    ] {
        let tx = block.transaction(i).unwrap();
        assert_eq!((tx.units, tx.fee, tx.slot), (units, 5000, 101));
        let count = u16::from_le_bytes(wire[..2].try_into().unwrap()) as usize;
        let (expected, next) = wire[2..].split_at(count);
        wire = next;
        assert_eq!(tx.wire, expected);
        let rows = tx.changes().unwrap();
        let elf = &rows[program_row].before.data[skip..];
        assert_eq!(format!("{:x}", Sha256::digest(elf)), sha);
        let program = rows[tx.resolved - 1].key;
        let post = tx.posted_instruction(&program, elf).unwrap();
        assert_eq!(post.data[0], tag);
        if let Some(x) = last {
            assert_eq!(x, (rows[0].key, rows[0].before, rows[0].versions[0]));
        }
        last = Some((rows[0].key, rows[0].after, rows[0].versions[1]));
        if i == 0 {
            assert_eq!(word(post.rows[1].after.data, 32).unwrap(), 7);
        } else {
            assert_eq!(word(post.rows[1].after.data, 64).unwrap(), 993);
            assert_eq!(word(post.rows[2].after.data, 64).unwrap(), 1007);
        }
        let mut other = elf.to_vec();
        other[120] ^= 1;
        assert!(tx.posted_instruction(&program, &other).is_err());
        let mut bad = file.to_vec();
        let row = word(file, 32).unwrap() as usize + i as usize * 64;
        let off = word(file, row + 40).unwrap() as usize;
        bad[off + 32] ^= 1;
        let (body, end) = bad.split_at_mut(file.len() - 8);
        end.copy_from_slice(&capture_checksum(body).to_le_bytes());
        let altered = ExecwitBlock::read(&bad).unwrap().transaction(i).unwrap();
        assert!(altered.posted_instruction(&program, elf).is_err());
    }
    assert!(wire.is_empty());
}

#[test]
fn sbpf_cfg_memory_calls_execwit_compliant_vault_capture() {
    use sha2::{Digest, Sha256};
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let read = |name: &str| {
        let hit = std::fs::read_to_string(root.join(format!("tests/data/{name}.hex.txt"))).unwrap();
        hit.lines()
            .flat_map(|s| {
                s.as_bytes()
                    .chunks_exact(2)
                    .map(|x| u8::from_str_radix(std::str::from_utf8(x).unwrap(), 16).unwrap())
            })
            .collect::<Vec<u8>>()
    };
    let file = read("block-101-vault.execwit");
    let wire_all = read("block-101-vault.wire");
    let mut wire = wire_all.strip_prefix(b"SVMWIRE1").unwrap();
    let block = ExecwitBlock::read(&file).unwrap();
    assert_eq!(block.len(), 2);
    block.check_post_chain().unwrap();
    let expected_lifetime: [u8; 32] = [
        70, 78, 78, 110, 226, 215, 119, 206, 210, 14, 212, 16, 198, 113, 150, 117, 136, 251, 238,
        172, 69, 53, 223, 85, 101, 0, 0, 0, 0, 0, 0, 0,
    ];
    for (i, units, tag, program_row, skip, sha) in [
        (
            0,
            110,
            7,
            3,
            45,
            "ecdc1086bf04b8f6c77d67a9151f48fa18259dd440e31bf686c34775c50a390b",
        ),
        (
            1,
            105,
            12,
            4,
            0,
            "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697",
        ),
    ] {
        let tx = block.transaction(i).unwrap();
        assert_eq!((tx.units, tx.fee, tx.slot, tx.features), (units, 5000, 101, 7));
        let count = u16::from_le_bytes(wire[..2].try_into().unwrap()) as usize;
        let (expected, next) = wire[2..].split_at(count);
        wire = next;
        assert_eq!(tx.wire, expected);
        let rows = tx.changes().unwrap();
        let elf = &rows[program_row].before.data[skip..];
        assert_eq!(format!("{:x}", Sha256::digest(elf)), sha);
        let program = rows[tx.resolved - 1].key;
        let post = tx.posted_instruction(&program, elf).unwrap();
        assert_eq!(post.data[0], tag);
        let kcnt = post.message[3] as usize;
        assert_eq!(&post.message[4 + 32 * kcnt..4 + 32 * kcnt + 32], &expected_lifetime);
        if i == 0 {
            assert_eq!(word(post.rows[1].after.data, 32).unwrap(), 7);
        } else {
            assert_eq!(word(post.rows[1].after.data, 64).unwrap(), 993);
            assert_eq!(word(post.rows[2].after.data, 64).unwrap(), 1007);
        }
    }
    assert!(wire.is_empty());
}
