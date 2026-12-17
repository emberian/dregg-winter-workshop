//! Reading an Agave snapshot archive as a stream, keeping only the accounts asked for.
//!
//! The archive (`snapshot-<slot>-<hash>.tar.zst`, `incremental-snapshot-<base>-<slot>-<hash>.tar.zst`)
//! is a zstd-compressed GNU tar: `version`, `snapshots/status_cache`, the manifest
//! `snapshots/<slot>/<slot>`, then one account storage file `accounts/<slot>.<id>` per stored
//! slot. The manifest precedes the storages, so a selection can depend on it.
//!
//! A storage file is an append vec (Agave `accounts-db/src/append_vec.rs`): records of a
//! 136-byte header, `{write_version: u64, data_len: u64, pubkey}` `{lamports: u64,
//! rent_epoch: u64, owner, executable: u8, 7 bytes padding}` and an obsolete 32-byte hash, then
//! `data_len` bytes, each record padded to 8 bytes. An archive holds a storage file cut to its
//! used length. The state of an account is its record in the highest slot (the last record of
//! that slot's file); zero lamports means the account does not exist. An incremental archive
//! holds every account changed since its base, deletions included, so an account it holds is
//! final and the full archive is read only for the others.
//!
//! The manifest is the wincode (bincode-compatible: `u64` lengths, `u8` option tags, `u32` enum
//! tags) encoding of Agave's `DeserializableBankSnapshot` (`runtime/src/serde_snapshot.rs`):
//! the bank fields, the unused accounts-db fields, then the extra fields (lamports per
//! signature, versioned epoch stakes, the accounts lattice hash, the block id).

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, Read};
use std::path::Path;

pub type Key = [u8; 32];

#[derive(Clone, Debug)]
pub struct Account {
    pub lamports: u64,
    pub owner: Key,
    pub executable: bool,
    pub data: Vec<u8>,
}

/// An account as the archive holds it, with the slot of the storage it came from.
#[derive(Clone, Debug)]
pub struct Stored {
    pub slot: u64,
    pub account: Account,
}

#[derive(Clone, Debug)]
pub struct FeeRateGovernor {
    pub target_lamports_per_signature: u64,
    pub target_signatures_per_slot: u64,
    pub min_lamports_per_signature: u64,
    pub max_lamports_per_signature: u64,
    pub burn_percent: u8,
}

#[derive(Clone, Debug)]
pub struct EpochSchedule {
    pub slots_per_epoch: u64,
    pub leader_schedule_slot_offset: u64,
    pub warmup: bool,
    pub first_normal_epoch: u64,
    pub first_normal_slot: u64,
}

impl EpochSchedule {
    pub fn epoch_of(&self, slot: u64) -> u64 {
        if slot < self.first_normal_slot {
            // Warmup epochs double from 32 slots; mainnet has none.
            let mut e = 0;
            let mut len = 32u64;
            let mut start = 0u64;
            while start + len <= slot {
                start += len;
                len *= 2;
                e += 1;
            }
            e
        } else {
            self.first_normal_epoch + (slot - self.first_normal_slot) / self.slots_per_epoch
        }
    }
}

/// One epoch's stakes: every vote account with its delegated stake and its account image at
/// the epoch boundary that computed them.
#[derive(Clone, Debug)]
pub struct EpochStakes {
    pub epoch_of_stakes: u64,
    pub vote_accounts: Vec<(Key, u64, Account)>,
    pub total_stake: u64,
}

#[derive(Clone, Debug)]
pub struct Manifest {
    pub slot: u64,
    pub parent_slot: u64,
    pub bank_hash: [u8; 32],
    pub parent_bank_hash: [u8; 32],
    pub hard_forks: Vec<(u64, u64)>,
    pub transaction_count: u64,
    pub tick_height: u64,
    pub signature_count: u64,
    pub capitalization: u64,
    pub max_tick_height: u64,
    pub hashes_per_tick: Option<u64>,
    pub ticks_per_slot: u64,
    pub ns_per_slot: u128,
    pub genesis_creation_time: i64,
    pub slots_per_year: f64,
    pub block_height: u64,
    pub leader_id: Key,
    pub fee_rate_governor: FeeRateGovernor,
    pub epoch_schedule: EpochSchedule,
    /// initial, terminal, taper, foundation, foundation term.
    pub inflation: [f64; 5],
    /// `(hash, lamports_per_signature, hash_index)`, and the queue's last index.
    pub blockhash_queue: Vec<([u8; 32], u64, u64)>,
    pub last_hash_index: u64,
    pub lamports_per_signature: u64,
    /// Keyed by the epoch whose leader schedule the stakes decide.
    pub epoch_stakes: Vec<(u64, EpochStakes)>,
    pub lt_hash: Vec<u8>,
    pub block_id: Option<[u8; 32]>,
}

struct Rd<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).ok_or("length overflow")?;
        let s = self.b.get(self.at..end).ok_or_else(|| format!("manifest truncated at {} (+{n})", self.at))?;
        self.at = end;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn f64(&mut self) -> Result<f64, String> {
        Ok(f64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn key(&mut self) -> Result<Key, String> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn bool(&mut self) -> Result<bool, String> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            x => Err(format!("bool byte {x} at {}", self.at - 1)),
        }
    }
    fn len(&mut self) -> Result<usize, String> {
        let n = self.u64()?;
        if n > (self.b.len() - self.at) as u64 {
            return Err(format!("sequence length {n} exceeds what is left at {}", self.at - 8));
        }
        Ok(n as usize)
    }
    fn option<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<Option<T>, String> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(f(self)?)),
            t => Err(format!("option tag {t} at {}", self.at - 1)),
        }
    }
    fn skip_seq(&mut self, item: usize) -> Result<(), String> {
        let n = self.len()?;
        self.take(n.checked_mul(item).ok_or("overflow")?)?;
        Ok(())
    }
    fn at_end(&self) -> bool {
        self.at == self.b.len()
    }
    fn account(&mut self) -> Result<Account, String> {
        let lamports = self.u64()?;
        let n = self.len()?;
        let data = self.take(n)?.to_vec();
        let owner = self.key()?;
        let executable = self.bool()?;
        self.u64()?; // rent epoch
        Ok(Account { lamports, owner, executable, data })
    }
    fn epoch_schedule(&mut self) -> Result<EpochSchedule, String> {
        Ok(EpochSchedule {
            slots_per_epoch: self.u64()?,
            leader_schedule_slot_offset: self.u64()?,
            warmup: self.bool()?,
            first_normal_epoch: self.u64()?,
            first_normal_slot: self.u64()?,
        })
    }
    /// `Stakes`: vote accounts, then the stake entries (`item` bytes each), unused, epoch,
    /// stake history.
    fn stakes(&mut self, stake_item: usize) -> Result<(Vec<(Key, u64, Account)>, u64), String> {
        let n = self.len()?;
        let mut votes = Vec::with_capacity(n);
        for _ in 0..n {
            let k = self.key()?;
            let stake = self.u64()?;
            votes.push((k, stake, self.account()?));
        }
        self.skip_seq(32 + stake_item)?;
        self.u64()?;
        let epoch = self.u64()?;
        self.skip_seq(8 + 24)?;
        Ok((votes, epoch))
    }
}

/// `Delegation`: voter, stake, activation epoch, deactivation epoch, warmup rate.
const DELEGATION: usize = 32 + 8 + 8 + 8 + 8;

pub fn parse_manifest(b: &[u8]) -> Result<Manifest, String> {
    let mut r = Rd { b, at: 0 };
    // BlockhashQueue
    let last_hash_index = r.u64()?;
    r.option(|r| r.key())?;
    let n = r.len()?;
    let mut blockhash_queue = Vec::with_capacity(n);
    for _ in 0..n {
        let h = r.key()?;
        let lps = r.u64()?;
        let index = r.u64()?;
        r.u64()?; // timestamp
        blockhash_queue.push((h, lps, index));
    }
    r.u64()?; // max_age
    blockhash_queue.sort_by_key(|e| e.2);
    r.skip_seq(16)?; // ancestors
    let bank_hash = r.key()?;
    let parent_bank_hash = r.key()?;
    let parent_slot = r.u64()?;
    let n = r.len()?;
    let mut hard_forks = Vec::with_capacity(n);
    for _ in 0..n {
        hard_forks.push((r.u64()?, r.u64()?));
    }
    let transaction_count = r.u64()?;
    let tick_height = r.u64()?;
    let signature_count = r.u64()?;
    let capitalization = r.u64()?;
    let max_tick_height = r.u64()?;
    let hashes_per_tick = r.option(|r| r.u64())?;
    let ticks_per_slot = r.u64()?;
    let ns_per_slot = u128::from_le_bytes(r.take(16)?.try_into().unwrap());
    let genesis_creation_time = r.u64()? as i64;
    let slots_per_year = r.f64()?;
    r.u64()?; // accounts_data_len
    let slot = r.u64()?;
    r.u64()?; // epoch
    let block_height = r.u64()?;
    let leader_id = r.key()?;
    r.u64()?; // collector fees
    r.u64()?; // fee calculator
    let fee_rate_governor = FeeRateGovernor {
        target_lamports_per_signature: r.u64()?,
        target_signatures_per_slot: r.u64()?,
        min_lamports_per_signature: r.u64()?,
        max_lamports_per_signature: r.u64()?,
        burn_percent: r.u8()?,
    };
    r.u64()?; // collected rent
    // Unused rent collector: epoch, schedule, slots per year, rent.
    r.u64()?;
    r.epoch_schedule()?;
    r.f64()?;
    r.take(8 + 8 + 1)?;
    let epoch_schedule = r.epoch_schedule()?;
    let inflation = [r.f64()?, r.f64()?, r.f64()?, r.f64()?, r.f64()?];
    r.f64()?; // unused
    r.stakes(DELEGATION)?; // unused stakes
    r.skip_seq(32)?;
    r.skip_seq(32)?;
    r.skip_seq(40)?; // unused accounts
    let n = r.len()?;
    if n != 0 {
        return Err(format!("{n} entries in the unused epoch stakes map"));
    }
    r.bool()?; // is_delta
    // AccountsDbFields
    let n = r.len()?;
    for _ in 0..n {
        r.u64()?;
        r.skip_seq(16)?;
    }
    r.u64()?;
    r.u64()?;
    r.take(32 + 32 + 40)?; // bank hash info
    if !r.at_end() {
        r.skip_seq(8)?;
    }
    if !r.at_end() {
        r.skip_seq(40)?;
    }
    // Extra fields; each may be absent at the end of an older manifest.
    let lamports_per_signature = if r.at_end() { 0 } else { r.u64()? };
    if !r.at_end() {
        r.option(|r| r.take(8 + 32 + 8 + 32 + 8).map(|_| ()))?;
    }
    if !r.at_end() {
        r.option(|r| r.key())?;
    }
    let mut epoch_stakes = Vec::new();
    if !r.at_end() {
        let n = r.len()?;
        for _ in 0..n {
            let epoch = r.u64()?;
            let tag = r.u32()?;
            if tag != 0 {
                return Err(format!("versioned epoch stakes variant {tag}"));
            }
            // `Stake`: delegation and credits observed.
            let (vote_accounts, epoch_of_stakes) = r.stakes(DELEGATION + 8)?;
            let total_stake = r.u64()?;
            let m = r.len()?;
            for _ in 0..m {
                r.key()?;
                r.skip_seq(32)?;
                r.u64()?;
            }
            r.skip_seq(64)?; // authorized voters
            epoch_stakes.push((epoch, EpochStakes { epoch_of_stakes, vote_accounts, total_stake }));
        }
    }
    epoch_stakes.sort_by_key(|e| e.0);
    let lt_hash = if r.at_end() { None } else { r.option(|r| r.take(2048).map(|b| b.to_vec()))? };
    let block_id = if r.at_end() { None } else { r.option(|r| r.key())? };
    if !r.at_end() {
        return Err(format!("{} bytes after the manifest's known fields", b.len() - r.at));
    }
    Ok(Manifest {
        slot,
        parent_slot,
        bank_hash,
        parent_bank_hash,
        hard_forks,
        transaction_count,
        tick_height,
        signature_count,
        capitalization,
        max_tick_height,
        hashes_per_tick,
        ticks_per_slot,
        ns_per_slot,
        genesis_creation_time,
        slots_per_year,
        block_height,
        leader_id,
        fee_rate_governor,
        epoch_schedule,
        inflation,
        blockhash_queue,
        last_hash_index,
        lamports_per_signature,
        epoch_stakes,
        lt_hash: lt_hash.ok_or("the manifest has no accounts lattice hash")?,
        block_id,
    })
}

/// What a pass over one archive found.
pub struct Found {
    pub manifest: Option<Manifest>,
    pub accounts: HashMap<Key, Stored>,
    pub storages: usize,
    pub records: u64,
    pub version: String,
}

fn octal(field: &[u8]) -> Result<u64, String> {
    if field[0] & 0x80 != 0 {
        // GNU base-256 size.
        let mut v = 0u64;
        for &b in &field[1..] {
            v = (v << 8) | b as u64;
        }
        return Ok(v);
    }
    let s: String = field.iter().take_while(|&&c| c != 0 && c != b' ').map(|&c| c as char).collect();
    let s = s.trim();
    if s.is_empty() {
        return Ok(0);
    }
    u64::from_str_radix(s, 8).map_err(|e| format!("tar size field {s:?}: {e}"))
}

fn read_exact(r: &mut impl Read, buf: &mut [u8]) -> Result<(), String> {
    r.read_exact(buf).map_err(|e| format!("reading the archive: {e}"))
}

fn skip(r: &mut impl Read, mut n: u64, scratch: &mut [u8]) -> Result<(), String> {
    while n > 0 {
        let k = n.min(scratch.len() as u64) as usize;
        read_exact(r, &mut scratch[..k])?;
        n -= k as u64;
    }
    Ok(())
}

/// Stream `archive`, parse its manifest, and keep each account that `want` selects, newest slot
/// first. `want` sees the manifest (once read), the key and the owner. Accounts already in
/// `done` are skipped (an incremental archive's accounts are final for the full one).
pub fn scan(
    archive: &Path,
    want: &mut dyn FnMut(Option<&Manifest>, &Key, &Key) -> bool,
    done: &HashMap<Key, Stored>,
    manifest_only: bool,
    progress: &mut dyn FnMut(&str),
) -> Result<Found, String> {
    let f = File::open(archive).map_err(|e| format!("opening {}: {e}", archive.display()))?;
    let dec = zstd::stream::read::Decoder::with_buffer(BufReader::with_capacity(1 << 20, f))
        .map_err(|e| format!("zstd: {e}"))?;
    let mut r = BufReader::with_capacity(8 << 20, dec);
    let mut found = Found { manifest: None, accounts: HashMap::new(), storages: 0, records: 0, version: String::new() };
    let mut header = [0u8; 512];
    let mut scratch = vec![0u8; 1 << 20];
    let mut long_name: Option<String> = None;
    let mut bytes_out: u64 = 0;
    let mut next_report: u64 = 10 << 30;
    loop {
        read_exact(&mut r, &mut header)?;
        if header.iter().all(|&b| b == 0) {
            break;
        }
        let size = octal(&header[124..136])?;
        let kind = header[156];
        let name = match long_name.take() {
            Some(n) => n,
            None => {
                let raw: Vec<u8> = header[..100].iter().take_while(|&&c| c != 0).copied().collect();
                let prefix: Vec<u8> = header[345..500].iter().take_while(|&&c| c != 0).copied().collect();
                let mut s = String::from_utf8_lossy(&raw).into_owned();
                if &header[257..262] == b"ustar" && !prefix.is_empty() {
                    s = format!("{}/{}", String::from_utf8_lossy(&prefix), s);
                }
                s
            }
        };
        let padded = size.div_ceil(512) * 512;
        bytes_out += 512 + padded;
        if bytes_out >= next_report {
            progress(&format!("{} GiB read, {} storages, {} records, {} kept", bytes_out >> 30, found.storages, found.records, found.accounts.len()));
            next_report += 10 << 30;
        }
        match kind {
            b'L' => {
                let mut buf = vec![0u8; padded as usize];
                read_exact(&mut r, &mut buf)?;
                buf.truncate(size as usize);
                while buf.last() == Some(&0) {
                    buf.pop();
                }
                long_name = Some(String::from_utf8_lossy(&buf).into_owned());
                continue;
            }
            b'0' | 0 => {}
            _ => {
                skip(&mut r, padded, &mut scratch)?;
                continue;
            }
        }
        if name == "version" {
            let mut buf = vec![0u8; padded as usize];
            read_exact(&mut r, &mut buf)?;
            found.version = String::from_utf8_lossy(&buf[..size as usize]).trim().to_string();
        } else if let Some(rest) = name.strip_prefix("snapshots/").filter(|s| s.contains('/')) {
            let (a, b) = rest.split_once('/').unwrap();
            if a == b && a.parse::<u64>().is_ok() {
                let mut buf = vec![0u8; padded as usize];
                read_exact(&mut r, &mut buf)?;
                buf.truncate(size as usize);
                let m = parse_manifest(&buf)?;
                if m.slot.to_string() != a {
                    return Err(format!("manifest {name} is for slot {}", m.slot));
                }
                found.manifest = Some(m);
                if manifest_only {
                    return Ok(found);
                }
            } else {
                skip(&mut r, padded, &mut scratch)?;
            }
        } else if let Some(file) = name.strip_prefix("accounts/") {
            let slot: u64 = file
                .split('.')
                .next()
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| format!("storage file name {name}"))?;
            found.storages += 1;
            let mut left = size;
            let mut head = [0u8; 136];
            while left >= 136 {
                read_exact(&mut r, &mut head)?;
                left -= 136;
                let data_len = u64::from_le_bytes(head[8..16].try_into().unwrap());
                let aligned = data_len.div_ceil(8) * 8;
                if aligned > left + 7 {
                    return Err(format!("{name}: record of {data_len} bytes overruns the file"));
                }
                let key: Key = head[16..48].try_into().unwrap();
                let owner: Key = head[64..96].try_into().unwrap();
                found.records += 1;
                let take = !done.contains_key(&key) && want(found.manifest.as_ref(), &key, &owner);
                let newer = take && found.accounts.get(&key).map(|s| s.slot <= slot).unwrap_or(true);
                let data_read = aligned.min(left);
                if newer {
                    let mut data = vec![0u8; data_read as usize];
                    read_exact(&mut r, &mut data)?;
                    data.truncate(data_len as usize);
                    let account = Account {
                        lamports: u64::from_le_bytes(head[48..56].try_into().unwrap()),
                        owner,
                        executable: head[96] != 0,
                        data,
                    };
                    found.accounts.insert(key, Stored { slot, account });
                } else {
                    skip(&mut r, data_read, &mut scratch)?;
                }
                left -= data_read;
            }
            skip(&mut r, left + (padded - size), &mut scratch)?;
            continue;
        } else {
            skip(&mut r, padded, &mut scratch)?;
        }
    }
    Ok(found)
}
