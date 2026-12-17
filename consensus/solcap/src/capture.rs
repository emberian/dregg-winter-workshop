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
        tip = slot;
        chain.push(b);
    }
    if chain.first().map(|b| b.slot) != Some(first) {
        return Err(format!("no block {first} in {}", shreds.display()));
    }
    Ok(chain)
}

/// The accounts every capture includes: sysvars, builtins, the Alpenglow accounts, and each
/// vote account of the epoch stakes with its identity and collectors.
fn common_keys(m: &Manifest) -> Result<HashSet<Key>, String> {
    let mut keys: HashSet<Key> = ids::SYSVARS.iter().chain(ids::BUILTINS.iter()).map(|s| b58(s)).collect();
    for seed in ids::ALPENGLOW_SEEDS {
        keys.insert(ids::find_pda(&[seed.as_bytes()], &ids::ALPENGLOW_FEATURE).ok_or("no Alpenglow PDA")?);
    }
    for (_, s) in &m.epoch_stakes {
        for (k, stake, a) in &s.vote_accounts {
            keys.insert(*k);
            if let Some(r) = blockctx::vote_row(*k, *stake, a) {
                keys.extend([r.node, r.block_collector, r.inflation_collector]);
            }
        }
    }
    Ok(keys)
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
    let common = common_keys(&m)?;
    let mut tables: HashSet<Key> = HashSet::new();
    let mut named: HashSet<Key> = common.clone();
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

    // One context per block: the first holds the common accounts and the feature accounts;
    // each holds the accounts its own transactions can read, as of the snapshot.
    let write = |name: String, bytes: &[u8]| -> Result<(), String> {
        let p = out.join(name);
        fs::write(&p, bytes).map_err(|e| format!("writing {}: {e}", p.display()))
    };
    let mut parent = m.clone();
    for (i, b) in chain.iter().enumerate() {
        let (mut k, t) = block_keys(b);
        for tk in &t {
            if let Some(acc) = lookup(&state, tk) {
                k.extend(table_addresses(&acc));
            }
        }
        if i == 0 {
            k.extend(common.iter().copied());
        }
        let k = with_programdata(&k);
        let mut accounts: BTreeMap<Key, Account> = k.iter().filter_map(|key| lookup(&state, key).map(|acc| (*key, acc))).collect();
        if i == 0 {
            accounts.extend(feature_accounts.iter().map(|(k, v)| (*k, v.clone())));
        }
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
