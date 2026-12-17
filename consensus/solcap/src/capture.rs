//! A block's capture: its transactions and footer from its shreds, the state before it of every
//! account it can read from the snapshot of its parent slot, and the parent's bank fields from
//! that snapshot's manifest.
//!
//! The accounts taken (Firedancer `create_block_context_protobuf_from_block`, with the svm-replay
//! patch's additions): every account a transaction names, the lookup tables it uses with every
//! address they hold, the program-data account of each of these, the sysvars and builtins, the
//! Alpenglow accounts, every vote account of the epoch stakes with its identity and collectors,
//! and every feature account. The incremental archive is read whole first; the full archive is
//! then read for the accounts the incremental one does not hold, a second time if the lookup
//! tables found in the first name accounts not yet looked for.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;

use crate::block::Block;
use crate::blockctx;
use crate::ids::{self, b58, show, Key};
use crate::snapshot::{self, Account, Manifest, Stored};

fn log(s: &str) {
    eprintln!("{s}");
    let _ = std::io::stderr().flush();
}

pub fn cmd_manifest(archive: &Path) -> Result<(), String> {
    let f = snapshot::scan(archive, &mut |_, _, _| false, &HashMap::new(), true, &mut |s| log(s))?;
    let m = f.manifest.ok_or("no manifest in the archive")?;
    print_manifest(&m, &f.version);
    Ok(())
}

fn print_manifest(m: &Manifest, version: &str) {
    println!("snapshot version {version}");
    println!("slot {} parent {} block height {}", m.slot, m.parent_slot, m.block_height);
    println!("bank hash {} parent bank hash {}", show(&m.bank_hash), show(&m.parent_bank_hash));
    println!("block id {}", m.block_id.as_ref().map(show).unwrap_or_else(|| "none".into()));
    println!(
        "signature count {} capitalization {} lamports per signature {} transactions {}",
        m.signature_count, m.capitalization, m.lamports_per_signature, m.transaction_count
    );
    println!(
        "ns per slot {} ticks per slot {} hashes per tick {:?} slots per year {}",
        m.ns_per_slot, m.ticks_per_slot, m.hashes_per_tick, m.slots_per_year
    );
    let e = &m.epoch_schedule;
    println!(
        "epoch schedule: {} slots per epoch, leader schedule offset {}, warmup {}, first normal epoch {} at slot {}",
        e.slots_per_epoch, e.leader_schedule_slot_offset, e.warmup, e.first_normal_epoch, e.first_normal_slot
    );
    println!(
        "tick height {} of {}, genesis created at {}, leader {}",
        m.tick_height,
        m.max_tick_height,
        m.genesis_creation_time,
        show(&m.leader_id)
    );
    println!("fee rate governor {:?}", m.fee_rate_governor);
    println!("inflation {:?}", m.inflation);
    println!("hard forks {:?}", m.hard_forks);
    println!("blockhash queue {} entries, last index {}", m.blockhash_queue.len(), m.last_hash_index);
    let lt = blake3_32(&m.lt_hash);
    println!("lattice hash blake3 {} (the archive name's hash)", show(&lt));
    for (e, s) in &m.epoch_stakes {
        println!(
            "epoch stakes for leader schedule epoch {e}: computed in epoch {}, {} vote accounts, total stake {}",
            s.epoch_of_stakes,
            s.vote_accounts.len(),
            s.total_stake
        );
    }
}

fn blake3_32(b: &[u8]) -> Key {
    *blake3::hash(b).as_bytes()
}

/// Id prefixes of the features Svm models, read from its generated table
/// (`Svm/Spec/Features.lean`, `def idPrefix`: lines `| .name => 0x…`).
fn svm_feature_prefixes(svm: &Path) -> Result<HashSet<u64>, String> {
    let p = svm.join("Svm/Spec/Features.lean");
    let s = fs::read_to_string(&p).map_err(|e| format!("reading {}: {e}", p.display()))?;
    let start = s.find("def idPrefix").ok_or("no idPrefix table in Features.lean")?;
    let mut out = HashSet::new();
    for line in s[start..].lines().skip(1) {
        let line = line.trim();
        if !line.starts_with('|') {
            break;
        }
        let hex = line.rsplit("0x").next().ok_or_else(|| format!("feature line {line}"))?;
        out.insert(u64::from_str_radix(hex.trim(), 16).map_err(|e| format!("feature line {line}: {e}"))?);
    }
    if out.is_empty() {
        return Err("empty idPrefix table".into());
    }
    Ok(out)
}

/// The vote rows of the stakes that decide `epoch`'s leader schedule.
fn stakes_for<'a>(m: &'a Manifest, epoch: u64) -> Result<&'a snapshot::EpochStakes, String> {
    m.epoch_stakes
        .iter()
        .find(|(e, _)| *e == epoch)
        .map(|(_, s)| s)
        .ok_or_else(|| format!("the manifest has no stakes for epoch {epoch} (has {:?})", m.epoch_stakes.iter().map(|e| e.0).collect::<Vec<_>>()))
}

/// The chain of blocks from `first` to `last`: each the child of the one before, `first` the
/// child of the snapshot slot. A slot without shreds is skipped, if no later block names it.
fn load_chain(shreds: &Path, parent: u64, first: u64, last: u64) -> Result<Vec<Block>, String> {
    let mut chain: Vec<Block> = Vec::new();
    let mut tip = parent;
    for slot in first..=last {
        let f = shreds.join(format!("shreds-{slot}.bin"));
        let Ok(raw) = crate::read_shreds(&f) else { continue };
        let Ok(b) = Block::decode(&raw, None) else { continue };
        if b.parent_slot != tip {
            return Err(format!("block {slot} builds on {}, the chain is at {tip}", b.parent_slot));
        }
        if b.footer().is_none() {
            return Err(format!("block {slot} has no footer"));
        }
        for (i, t) in b.transactions().enumerate() {
            for (k, sig) in t.keys.iter().zip(&t.signatures) {
                use ed25519_dalek::{Signature, Verifier, VerifyingKey};
                let ok = VerifyingKey::from_bytes(k).is_ok_and(|vk| vk.verify(t.message(), &Signature::from_bytes(sig)).is_ok());
                if !ok {
                    return Err(format!("block {slot} transaction {i}: a signature does not verify"));
                }
            }
        }
        tip = slot;
        chain.push(b);
    }
    if chain.first().map(|b| b.slot) != Some(first) {
        return Err(format!("no block {first} in {}", shreds.display()));
    }
    Ok(chain)
}

/// The accounts every block's context includes: sysvars, builtins and the Alpenglow accounts.
fn fixed_keys() -> Result<HashSet<Key>, String> {
    let mut keys: HashSet<Key> = ids::SYSVARS.iter().chain(ids::BUILTINS.iter()).map(|s| b58(s)).collect();
    for seed in ids::ALPENGLOW_SEEDS {
        keys.insert(ids::find_pda(&[seed.as_bytes()], &ids::ALPENGLOW_FEATURE).ok_or("no Alpenglow PDA")?);
    }
    Ok(keys)
}

/// Each vote account of the epoch stakes with its identity and collectors; a chain's first
/// context holds them.
fn vote_keys(m: &Manifest) -> HashSet<Key> {
    let mut keys = HashSet::new();
    for (_, s) in &m.epoch_stakes {
        for (k, stake, a) in &s.vote_accounts {
            keys.insert(*k);
            if let Some(r) = blockctx::vote_row(*k, *stake, a) {
                keys.extend([r.node, r.block_collector, r.inflation_collector]);
            }
        }
    }
    keys
}

/// The keys a block names: its transactions' keys and lookup tables.
fn block_keys(b: &Block) -> (HashSet<Key>, HashSet<Key>) {
    let mut keys = HashSet::new();
    let mut tables = HashSet::new();
    for t in b.transactions() {
        keys.extend(t.keys.iter().copied());
        tables.extend(t.lookups.iter().map(|l| l.table));
    }
    keys.extend(tables.iter().copied());
    (keys, tables)
}

fn with_programdata(keys: &HashSet<Key>) -> HashSet<Key> {
    let mut all = keys.clone();
    all.extend(keys.iter().filter_map(ids::programdata));
    all
}

/// Every address a lookup table holds (after its 56-byte meta).
fn table_addresses(a: &Account) -> Vec<Key> {
    a.data.get(56..).map(|d| d.chunks_exact(32).map(|c| c.try_into().unwrap()).collect()).unwrap_or_default()
}

pub struct CaptureArgs<'a> {
    pub full: &'a Path,
    pub incremental: &'a Path,
    pub shreds: &'a Path,
    pub first: u64,
    pub last: u64,
    /// A snapshot of `last`, whose manifest gives the lattice hash and capitalization after it.
    pub end: Option<&'a Path>,
    pub svm: &'a Path,
    pub out: &'a Path,
}

pub fn cmd_capture(a: &CaptureArgs) -> Result<(), String> {
    let out = a.out;
    fs::create_dir_all(out).map_err(|e| e.to_string())?;

    // The incremental archive, whole.
    let t = std::time::Instant::now();
    let inc = snapshot::scan(a.incremental, &mut |_, _, _| true, &HashMap::new(), false, &mut |s| log(s))?;
    let m = inc.manifest.clone().ok_or("no manifest in the incremental archive")?;
    log(&format!(
        "incremental {}: slot {}, {} storages, {} records, {} accounts, {:.0} s",
        a.incremental.display(),
        m.slot,
        inc.storages,
        inc.records,
        inc.accounts.len(),
        t.elapsed().as_secs_f64()
    ));
    let chain = load_chain(a.shreds, m.slot, a.first, a.last)?;
    let tip = chain.last().unwrap().slot;
    log(&format!(
        "{} blocks from {} to {tip}, {} transactions",
        chain.len(),
        a.first,
        chain.iter().map(|b| b.transactions().count()).sum::<usize>()
    ));
    let end = match a.end {
        None => None,
        Some(p) => {
            let f = snapshot::scan(p, &mut |_, _, _| false, &HashMap::new(), true, &mut |s| log(s))?;
            let e = f.manifest.ok_or("no manifest in the end snapshot")?;
            if e.slot != tip {
                return Err(format!("the end snapshot is of slot {}, the chain ends at {tip}", e.slot));
            }
            let fb = chain.last().unwrap().footer().unwrap().bank_hash;
            log(&format!(
                "end snapshot {}: bank hash {} ({} the footer's)",
                e.slot,
                show(&e.bank_hash),
                if e.bank_hash == fb { "equal to" } else { "DIFFERENT from" }
            ));
            Some(e)
        }
    };
    let epoch = m.epoch_schedule.epoch_of(a.first);
    if m.epoch_schedule.epoch_of(tip) != epoch {
        return Err(format!("the chain crosses into epoch {}", m.epoch_schedule.epoch_of(tip)));
    }
    let t2 = blockctx::vote_rows(stakes_for(&m, epoch)?);
    let t1 = blockctx::vote_rows(stakes_for(&m, epoch + 1)?);
    log(&format!("epoch {epoch}: {} vote accounts in T-2 (leader schedule), {} in T-1", t2.len(), t1.len()));

    // The accounts to look up.
    let fixed = fixed_keys()?;
    let votes = vote_keys(&m);
    let mut tables: HashSet<Key> = HashSet::new();
    let mut named: HashSet<Key> = fixed.union(&votes).copied().collect();
    for b in &chain {
        let (k, t) = block_keys(b);
        named.extend(k);
        tables.extend(t);
    }
    let keys = with_programdata(&named);
    let feature_owner = b58(ids::FEATURE_PROGRAM);
    let looked: &HashSet<Key> = &keys;

    // The full archive for what the incremental one does not hold.
    let t = std::time::Instant::now();
    let mut want = |_: Option<&Manifest>, k: &Key, owner: &Key| keys.contains(k) || *owner == feature_owner;
    let found = snapshot::scan(a.full, &mut want, &inc.accounts, false, &mut |s| log(s))?;
    let fm = found.manifest.as_ref().ok_or("no manifest in the full archive")?;
    log(&format!(
        "full {}: slot {}, {} storages, {} records, {} accounts kept, {:.0} s",
        a.full.display(),
        fm.slot,
        found.storages,
        found.records,
        found.accounts.len(),
        t.elapsed().as_secs_f64()
    ));
    let mut state: HashMap<Key, Stored> = found.accounts;
    let lookup = |state: &HashMap<Key, Stored>, k: &Key| -> Option<Account> {
        inc.accounts.get(k).or_else(|| state.get(k)).map(|s| s.account.clone()).filter(|a| a.lamports > 0)
    };

    // The addresses the lookup tables hold; a second pass for those not yet looked for.
    let mut held: HashSet<Key> = HashSet::new();
    for tk in &tables {
        if let Some(acc) = lookup(&state, tk) {
            held.extend(table_addresses(&acc));
        }
    }
    let more: HashSet<Key> = with_programdata(&held).into_iter().filter(|k| !looked.contains(k)).collect();
    if !more.is_empty() {
        let missing: HashSet<Key> = more.iter().filter(|k| !inc.accounts.contains_key(*k)).copied().collect();
        log(&format!("lookup tables hold {} more accounts, {} not in the incremental archive", more.len(), missing.len()));
        if !missing.is_empty() {
            let t = std::time::Instant::now();
            let mut want = |_: Option<&Manifest>, k: &Key, _: &Key| missing.contains(k);
            let second = snapshot::scan(a.full, &mut want, &inc.accounts, false, &mut |s| log(s))?;
            log(&format!("second pass: {} accounts, {:.0} s", second.accounts.len(), t.elapsed().as_secs_f64()));
            state.extend(second.accounts);
        }
    }

    // The active features the model knows.
    let known = svm_feature_prefixes(a.svm)?;
    let mut feature_accounts: BTreeMap<Key, Account> = BTreeMap::new();
    for (k, s) in inc.accounts.iter().chain(state.iter()) {
        if s.account.owner == feature_owner {
            if let Some(acc) = lookup(&state, k) {
                feature_accounts.insert(*k, acc);
            }
        }
    }
    let mut features = Vec::new();
    let mut unknown = Vec::new();
    for (k, acc) in &feature_accounts {
        if acc.data.first() == Some(&1) {
            let id = u64::from_le_bytes(k[..8].try_into().unwrap());
            if known.contains(&id) {
                features.push(id);
            } else {
                unknown.push(show(k));
            }
        }
    }
    log(&format!("{} active features the model knows; {} it does not: {:?}", features.len(), unknown.len(), unknown));

    // One context per block with the accounts its own transactions can read, as of the
    // snapshot, that no earlier context holds; the first also with the builtins, the Alpenglow,
    // vote and feature accounts.
    let write = |name: String, bytes: &[u8]| -> Result<(), String> {
        let p = out.join(name);
        fs::write(&p, bytes).map_err(|e| format!("writing {}: {e}", p.display()))
    };
    let mut parent = m.clone();
    let sysvar_owner = b58("Sysvar1111111111111111111111111111111111111");
    let loaders: HashSet<Key> = ids::LOADERS.iter().map(|s| b58(s)).collect();
    let mut held: HashSet<Key> = HashSet::new();
    for (i, b) in chain.iter().enumerate() {
        let (mut k, t) = block_keys(b);
        for tk in &t {
            if let Some(acc) = lookup(&state, tk) {
                k.extend(table_addresses(&acc));
            }
        }
        k.extend(fixed.iter().copied());
        if i == 0 {
            k.extend(votes.iter().copied());
        }
        let k = with_programdata(&k);
        let mut accounts: BTreeMap<Key, Account> = k.iter().filter_map(|key| lookup(&state, key).map(|acc| (*key, acc))).collect();
        if i == 0 {
            accounts.extend(feature_accounts.iter().map(|(k, v)| (*k, v.clone())));
        }
        // An account an earlier context holds is left out: a chained replay takes an account
        // from the dump only if no earlier block had it in view (Svm `Chain.replayChild`). The
        // sysvars stay in every context (Svm reads rent and the epoch schedule from each context
        // before it chains it), and so do the loaders' accounts (programs, program data): Svm
        // builds a block's program cache from its context's accounts and carries prepared images
        // only for programs present in the latest slot. The cache does not change the replay
        // (`Exec.executeBlock_eq` holds for any cache), but without it every invocation loads,
        // verifies and decodes its program again: 40 to 100 s a block instead of seconds.
        accounts.retain(|k, a| a.owner == sysvar_owner || loaders.contains(&a.owner) || held.insert(*k));
        let ctx = blockctx::Context { block: b, parent: &parent, accounts: &accounts, features: features.clone(), t1: &t1, t2: &t2 };
        let pb = blockctx::blockctx(&ctx);
        let footer = b.footer().unwrap();
        let after = if b.slot == tip { end.as_ref().map(|e| (e.lt_hash.as_slice(), e.capitalization)) } else { None };
        let side = blockctx::sidecar(b, &footer.bank_hash, i == 0, after, &t2)?;
        write(format!("block-{}.blockctx", b.slot), &pb.0)?;
        write(format!("block-{}.wire", b.slot), &blockctx::wire(b)?)?;
        write(format!("block-{}.footer", b.slot), &side)?;
        write(format!("block-{}.entries", b.slot), &blockctx::entries(b))?;
        let fj = serde_json::to_string_pretty(&blockctx::footer_json(b)?).map_err(|e| e.to_string())?;
        write(format!("block-{}.footer.json", b.slot), fj.as_bytes())?;
        log(&format!("block {}: {} accounts, {} bytes of context", b.slot, accounts.len(), pb.0.len()));
        // A later context carries the snapshot's bank fields with this block's place in the
        // chain; the replay takes the rest from its own bank.
        parent.block_height += 1;
        parent.slot = b.slot;
    }
    write(format!("parent-{}.manifest.txt", m.slot), manifest_text(&m, &inc.version).as_bytes())?;
    let first = &chain[0];
    for (i, leaf) in transfer_checked_leaves(first, &|k: &Key| lookup(&state, k)) {
        let j = serde_json::to_string_pretty(&leaf).map_err(|e| e.to_string())?;
        write(format!("transfer-checked-{}-{i}.json", first.slot), j.as_bytes())?;
        log(&format!("block {} transaction {i}: a TransferChecked whose accounts no other transaction of the block writes", first.slot));
    }
    if let Some(e) = &end {
        write(format!("end-{}.manifest.txt", e.slot), manifest_text(e, "").as_bytes())?;
    }
    log(&format!("wrote {} blocks to {}", chain.len(), out.display()));
    Ok(())
}

fn manifest_text(m: &Manifest, version: &str) -> String {
    format!(
        "snapshot version {version}\nslot {}\nbank hash {}\nblock id {}\nsignature count {}\ncapitalization {}\nlamports per signature {}\nblock height {}\nlattice hash blake3 {}\n",
        m.slot,
        show(&m.bank_hash),
        m.block_id.as_ref().map(show).unwrap_or_default(),
        m.signature_count,
        m.capitalization,
        m.lamports_per_signature,
        m.block_height,
        show(&blake3_32(&m.lt_hash))
    )
}

/// The accounts a transaction may write, by the message header (static keys) and its lookups
/// (writable indices). A key a program-id or reserved-account rule demotes is still counted.
fn writable_keys(t: &crate::tx::Tx, table: &dyn Fn(&Key) -> Option<Account>) -> Vec<Key> {
    let [nrs, nros, nrou] = t.header.map(|x| x as usize);
    let n = t.keys.len();
    let mut out: Vec<Key> = t
        .keys
        .iter()
        .enumerate()
        .filter(|(i, _)| *i < nrs.saturating_sub(nros) || (*i >= nrs && *i < n.saturating_sub(nrou)))
        .map(|(_, k)| *k)
        .collect();
    for l in &t.lookups {
        if let Some(a) = table(&l.table) {
            let addrs = table_addresses(&a);
            out.extend(l.writable.iter().filter_map(|&i| addrs.get(i as usize).copied()));
        }
    }
    out
}

/// Transactions of `b` holding an SPL Token or Token-2022 `TransferChecked` (instruction 12)
/// whose accounts no other transaction of the block writes, so the state before the block is
/// the state before the transaction: the transaction's message and signatures, and each
/// account it names with its full image before.
fn transfer_checked_leaves(b: &Block, state: &dyn Fn(&Key) -> Option<Account>) -> Vec<(usize, serde_json::Value)> {
    use serde_json::json;
    let token = [b58("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), b58("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")];
    let txs: Vec<&crate::tx::Tx> = b.transactions().collect();
    let writes: Vec<Vec<Key>> = txs.iter().map(|t| writable_keys(t, state)).collect();
    let hex = |d: &[u8]| -> String { d.iter().map(|x| format!("{x:02x}")).collect() };
    let mut out = Vec::new();
    for (i, t) in txs.iter().enumerate() {
        let checked: Vec<usize> = t
            .instrs
            .iter()
            .enumerate()
            .filter(|(_, ix)| t.keys.get(ix.program as usize).is_some_and(|p| token.contains(p)) && ix.data.first() == Some(&12))
            .map(|(j, _)| j)
            .collect();
        if checked.is_empty() || !t.lookups.is_empty() {
            continue;
        }
        let mine: HashSet<Key> = t.keys.iter().copied().collect();
        let shared = writes.iter().enumerate().any(|(j, w)| j != i && w.iter().any(|k| mine.contains(k)));
        if shared {
            continue;
        }
        let accounts: Vec<serde_json::Value> = t
            .keys
            .iter()
            .enumerate()
            .map(|(idx, k)| {
                let image = state(k).map(|a| {
                    json!({ "lamports": a.lamports, "owner": show(&a.owner), "executable": a.executable,
                            "data_len": a.data.len(),
                            "data_hex": if a.executable || a.data.len() > 4096 { serde_json::Value::Null } else { json!(hex(&a.data)) } })
                });
                json!({ "index": idx, "address": show(k), "writable": writes[i].contains(k), "before": image })
            })
            .collect();
        let instrs: Vec<serde_json::Value> = t
            .instrs
            .iter()
            .map(|ix| json!({ "program": show(&t.keys[ix.program as usize]), "accounts": ix.accounts, "data_hex": hex(&ix.data) }))
            .collect();
        out.push((
            i,
            json!({
                "slot": b.slot,
                "transaction_index": i,
                "signature": bs58::encode(t.signatures[0]).into_string(),
                "version": format!("{:?}", t.version),
                "wire_hex": hex(&t.wire),
                "transfer_checked_instructions": checked,
                "instructions": instrs,
                "accounts": accounts,
                "before": "each account as the snapshot of the parent slot holds it; no other transaction of the block writes any of them, so this is also the state before the transaction",
            }),
        ));
    }
    out
}

/// An account side of an `SBNK` record (Svm `BlockTest.encodeBankChange`): `0`, or `1`,
/// lamports, owner, executable, length and data.
fn sbnk_account(b: &[u8], at: &mut usize) -> Result<Option<Account>, String> {
    let take = |at: &mut usize, n: usize| -> Result<&[u8], String> {
        let s = b.get(*at..*at + n).ok_or("truncated bank change")?;
        *at += n;
        Ok(s)
    };
    match take(at, 1)?[0] {
        0 => Ok(None),
        1 => {
            let lamports = u64::from_le_bytes(take(at, 8)?.try_into().unwrap());
            let owner: Key = take(at, 32)?.try_into().unwrap();
            let executable = take(at, 1)?[0] != 0;
            let n = u64::from_le_bytes(take(at, 8)?.try_into().unwrap()) as usize;
            Ok(Some(Account { lamports, owner, executable, data: take(at, n)?.to_vec() }))
        }
        t => Err(format!("account tag {t}")),
    }
}

/// The accounts an `SBNK` record (version 2) says the block changed: address, before and after.
/// The header: magic, version, slot, parent slot, hard forks crossed, parent bank hash, parent
/// inner hash, blockhash, bank hash, signature count, parent and child lattice hashes.
pub fn read_bank_change(b: &[u8]) -> Result<(u64, [u8; 32], Vec<(Key, Option<Account>, Option<Account>)>), String> {
    const HEADER: usize = 4 + 4 + 8 + 8 + 8 + 32 + 32 + 32 + 32 + 8 + 2048 + 2048;
    if b.get(..4) != Some(b"SBNK") {
        return Err("not an SBNK record".into());
    }
    if b.len() < HEADER + 8 {
        return Err("truncated bank change".into());
    }
    let version = u32::from_le_bytes(b[4..8].try_into().unwrap());
    if version != 2 {
        return Err(format!("SBNK version {version}, expected 2"));
    }
    let slot = u64::from_le_bytes(b[8..16].try_into().unwrap());
    let bank_hash: [u8; 32] = b[128..160].try_into().unwrap();
    let mut at = HEADER;
    let n = u64::from_le_bytes(b.get(at..at + 8).ok_or("truncated bank change")?.try_into().unwrap());
    at += 8;
    let mut out = Vec::new();
    for _ in 0..n {
        let k: Key = b.get(at..at + 32).ok_or("truncated bank change")?.try_into().unwrap();
        at += 32;
        let before = sbnk_account(b, &mut at)?;
        let after = sbnk_account(b, &mut at)?;
        out.push((k, before, after));
    }
    Ok((slot, bank_hash, out))
}

/// Add to a TransferChecked leaf each account's image after the block, from the replay's
/// bank change: an account the bank change does not list is unchanged. The leaf's accounts
/// are written by no other transaction of the block, so after the block is after it.
pub fn cmd_leaf_after(leaf: &Path, bank: &Path) -> Result<(), String> {
    let mut j: serde_json::Value =
        serde_json::from_slice(&fs::read(leaf).map_err(|e| format!("reading {}: {e}", leaf.display()))?).map_err(|e| e.to_string())?;
    let (slot, bank_hash, changes) = read_bank_change(&fs::read(bank).map_err(|e| format!("reading {}: {e}", bank.display()))?)?;
    if j["slot"].as_u64() != Some(slot) {
        return Err(format!("the bank change is for slot {slot}, the leaf for {}", j["slot"]));
    }
    let hex = |d: &[u8]| -> String { d.iter().map(|x| format!("{x:02x}")).collect() };
    let changed: HashMap<String, Option<Account>> = changes.into_iter().map(|(k, _, a)| (show(&k), a)).collect();
    for acc in j["accounts"].as_array_mut().ok_or("leaf without accounts")? {
        let addr = acc["address"].as_str().unwrap_or_default().to_string();
        let after = match changed.get(&addr) {
            None => acc["before"].clone(),
            Some(None) => serde_json::Value::Null,
            Some(Some(a)) => serde_json::json!({
                "lamports": a.lamports, "owner": show(&a.owner), "executable": a.executable, "data_len": a.data.len(),
                "data_hex": if a.executable || a.data.len() > 4096 { serde_json::Value::Null } else { serde_json::json!(hex(&a.data)) } }),
        };
        acc["after"] = after;
        acc["changed"] = serde_json::json!(changed.contains_key(&addr));
    }
    j["after"] = serde_json::json!(format!(
        "each account after the block, from Svm's replay, whose bank hash {} is the block footer's",
        show(&bank_hash)
    ));
    fs::write(leaf, serde_json::to_string_pretty(&j).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    Ok(())
}
