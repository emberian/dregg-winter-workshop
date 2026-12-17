//! Local Agave 4.5 settlement reads. The receiver supplies a trusted
//! frozen-cert executable, one enrolled epoch-zero voter (including proof
//! of possession), cluster parameters, program policy and funded orders.
//! No result here grants a right to publish, pay or spend.
//!
//! The signed-difference interpretation inherits the assumptions of
//! [crate::delta]. The genesis-only loader profile uses Some(zero key).
//! A reported ELF digest is never a substitute for opening both accounts.

mod browser;
pub use browser::browser;
#[cfg(not(target_arch = "wasm32"))]
pub mod local;
#[cfg(not(target_arch = "wasm32"))]
pub use local::local_anchor;

use crate::delta::{self, fixed, sysvar as address, Image, Opened};
use crate::footer;
use serde_json::Value;
use sha2::{Digest, Sha256};
#[cfg(not(target_arch = "wasm32"))]
use std::{
    path::Path,
    process::{Command, Stdio},
};

type Key = [u8; 32];
type Check<T> = Result<T, String>;
pub type Record = [u8; 197];
/// Older banks no longer carry their own finality path or bank label.
pub(crate) const HISTORICAL: [&str; 6] = [
    "slot",
    "parent_inner",
    "parent_raw",
    "signatures",
    "changes",
    "last",
];

fn check(ok: bool, reason: &'static str) -> Check<()> {
    if ok {
        Ok(())
    } else {
        Err(reason.into())
    }
}

pub fn program() -> Key {
    Sha256::digest(b"dww/private/settlement/E").into()
}

pub fn loader() -> Key {
    address("BPFLoaderUpgradeab1e11111111111111111111111")
}

pub fn program_data() -> Check<Key> {
    delta::pda(loader(), &[&program()])
}

pub fn clock() -> Key {
    address("SysvarC1ock11111111111111111111111111111111")
}

pub fn slot_hashes() -> Key {
    address("SysvarS1otHashes111111111111111111111111111")
}

fn slot(w: &Value) -> Check<u64> {
    w["slot"]
        .as_u64()
        .filter(|s| (1..128).contains(s))
        .ok_or_else(|| "short local run".into())
}

/// Check the fast certificate and open its own target block's footer.
/// Returns the authenticated bank hash, last tick and producer nanoseconds.
/// The block-local, optional bank/last labels on proof manifests are
/// cross-checks. Neither selects the endpoint.
#[cfg(not(target_arch = "wasm32"))]
pub fn certified_headers(cert: &Path, anchor: &Value, w: &Value) -> Check<(Key, Key, u64)> {
    checked_headers(anchor, w, |vote| {
        let status = Command::new(cert)
            .arg(hex::encode(vote.key))
            .arg(vote.stake.to_string())
            .arg(vote.version.to_string())
            .arg(vote.target.to_string())
            .arg(hex::encode(vote.block))
            .arg(hex::encode(vote.signature))
            .arg(SOLE_RANK)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .status()
            .map_err(|error| format!("launch frozen-cert: {error}"))?;
        check(status.success(), "fast certificate")
    })
}

const SOLE_RANK: &str = "00010001";

struct FastVote {
    key: [u8; 48],
    stake: u64,
    version: u16,
    target: u64,
    block: Key,
    signature: [u8; 96],
}

fn checked_headers(
    anchor: &Value,
    w: &Value,
    verify: impl FnOnce(&FastVote) -> Check<()>,
) -> Check<(Key, Key, u64)> {
    for field in ["genesis", "program", "elf", "version"] {
        check(anchor[field] == w[field], "deployment")?;
    }
    fixed::<32>(&anchor["genesis"])?;
    fixed::<32>(&anchor["elf"])?;
    check(fixed::<32>(&anchor["program"])? == program(), "program")?;
    let target = slot(w)?;
    let version = u16::try_from(anchor["version"].as_u64().ok_or("shred version")?)
        .map_err(|_| "shred version")?;
    let stake = anchor["stake"].as_u64().filter(|s| *s > 0).ok_or("stake")?;
    let key = fixed::<48>(&anchor["key"])?;
    let block = fixed::<32>(&w["block"])?;
    let sig = fixed::<96>(&w["signature"])?;
    // Only one enrolled rank. Do not let the sender supply a stake table.
    check(w["bitmap"] == SOLE_RANK, "fast certificate")?;
    verify(&FastVote {
        key,
        stake,
        version,
        target,
        block,
        signature: sig,
    })?;
    let header = footer::open(target, version, block, &w["footer"])?;
    check(header.parent_slot == target - 1, "nonconsecutive parent")?;
    for (field, expected) in [("bank", header.bank), ("last", header.last)] {
        if let Some(label) = w.get(field) {
            check(fixed::<32>(label)? == expected, "footer output")?;
        }
    }
    Ok((header.bank, header.last, header.producer_ns))
}

/// Authenticate the complete delta and execution clock. Deployment, order
/// and party checks are separate. See [observe_credits] for the full path.
#[cfg(not(target_arch = "wasm32"))]
pub fn authenticate(cert: &Path, anchor: &Value, w: &Value) -> Check<Opened> {
    let (bank, last, nanos) = certified_headers(cert, anchor, w)?;
    check(
        w.get("bank").is_some() && w.get("last").is_some(),
        "footer output",
    )?;
    delta::open_bank(w, bank, last, Some(nanos))
}

/// Check the loader pointer and full approved code from two authenticated
/// live postimages of this bank. This profile only accepts deployment at 0.
pub fn deployment(anchor: &Value, opened: &Opened) -> Check<()> {
    check(fixed::<32>(&anchor["program"])? == program(), "program")?;
    let pd = program_data()?;
    let executable = opened.live(&program()).ok_or("missing code opening")?;
    let code = opened.live(&pd).ok_or("missing code opening")?;
    check(
        executable.owner == loader()
            && executable.executable
            && executable.data.len() == 36
            && executable.data[..4] == 2u32.to_le_bytes()
            && executable.data[4..] == pd,
        "program",
    )?;
    let mut header = [0; 45];
    header[0] = 3;
    header[12] = 1;
    check(
        code.owner == loader()
            && !code.executable
            && code.data.starts_with(&header)
            && code.data.len() > header.len(),
        "genesis deployment",
    )?;
    let actual: Key = Sha256::digest(&code.data[header.len()..]).into();
    check(actual == fixed::<32>(&anchor["elf"])?, "ELF")
}

fn project(
    anchor: &Value,
    request: &Value,
    target: u64,
    opened: &Opened,
    later: bool,
) -> Check<Record> {
    check(
        slot(request)? == target && request["genesis"] == anchor["genesis"],
        "requested network or slot",
    )?;
    check(fixed::<32>(&anchor["program"])? == program(), "program")?;
    let tier = u8::try_from(request["tier"].as_u64().ok_or("tier")?).map_err(|_| "tier")?;
    let record = opened.record(
        fixed(&anchor["genesis"])?,
        program(),
        tier,
        &fixed::<376>(&request["terms"])?,
        fixed(&request["pin"])?,
    )?;
    check(
        record[145..177] == fixed::<32>(&request["payer"])?
            && record[177..] == fixed::<20>(&request["payee"])?,
        "record",
    )?;
    let stamp = u64::from_be_bytes(record[137..145].try_into().unwrap());
    let marker = opened
        .change(record[64..96].try_into().unwrap())
        .ok_or("marker")?;
    if later {
        let old = marker.old.as_ref().ok_or("later credit")?;
        let new = marker.new.as_ref().ok_or("later credit")?;
        // Opened::record already checks new.owner and !new.executable.
        check(
            old.owner == program()
                && !old.executable
                && old.data == new.data
                && old.lamports.checked_add(1) == Some(new.lamports)
                && stamp <= opened.now,
            "later credit",
        )?;
    } else {
        check(
            stamp == opened.now
                && marker.old.as_ref().is_none_or(|old| {
                    old.owner == [0; 32] && old.data.is_empty() && !old.executable
                }),
            "creation",
        )?;
    }
    if let Some(expected) = request.get("outcome") {
        check(
            matches!(
                (record[136], expected.as_str()),
                (1, Some("fill")) | (2, Some("expiry"))
            ),
            "requested outcome",
        )?;
    }
    Ok(record)
}

/// Run7 comparison control, with externally replayed deployment history.
/// The caller selects the type of transition, even when the marker bytes
/// happen to be identical. The reported record must match the computed one.
#[cfg(not(target_arch = "wasm32"))]
pub fn accept(
    cert: &Path,
    anchor: &Value,
    request: &Value,
    w: &Value,
    later: bool,
) -> Check<Record> {
    let opened = authenticate(cert, anchor, w)?;
    let record = project(anchor, request, slot(w)?, &opened, later)?;
    check(record == fixed::<197>(&w["record"])?, "record")?;
    Ok(record)
}

/// Project from an already checked bank. For proof-backed partial rows
/// the caller must establish the bank, clock and deployment independently.
pub fn credit(anchor: &Value, request: &Value, target: u64, opened: &Opened) -> Check<Record> {
    check(request.get("outcome").is_some(), "requested outcome")?;
    project(anchor, request, target, opened, true)
}

fn credits(
    anchor: &Value,
    requests: &[&Value],
    target: u64,
    opened: &Opened,
) -> Check<Vec<Record>> {
    deployment(anchor, opened)?;
    requests
        .iter()
        .map(|r| credit(anchor, r, target, opened))
        .collect()
}

/// One certificate, complete opening and deployment for an ordered batch.
/// Refuse the entire batch on a mismatch. No sender-selected expected result.
#[cfg(not(target_arch = "wasm32"))]
pub fn observe_credits(
    cert: &Path,
    anchor: &Value,
    requests: &[&Value],
    w: &Value,
) -> Check<Vec<Record>> {
    check((1..=64).contains(&requests.len()), "read budget")?;
    let opened = authenticate(cert, anchor, w)?;
    credits(anchor, requests, slot(w)?, &opened)
}

/// Retrieve a prior *bank hash* from a checked SlotHashes postimage. Absence
/// requires more evidence. The sysvar does not prove account nonmembership.
pub fn lookup(image: &Image, current: u64, wanted: u64) -> Check<Key> {
    check(
        image.owner == address("Sysvar1111111111111111111111111111111111111")
            && !image.executable
            && image.data.len() == 8 + 512 * 40,
        "SlotHashes image",
    )?;
    let count = u64::from_le_bytes(image.data[..8].try_into().unwrap());
    check((1..=512).contains(&count), "SlotHashes size")?;
    let mut prior = current;
    let mut found = None;
    for row in image.data[8..]
        .as_chunks::<40>()
        .0
        .iter()
        .take(count as usize)
    {
        let position = u64::from_le_bytes(row[..8].try_into().unwrap());
        check(position < prior, "SlotHashes order")?;
        prior = position;
        if position == wanted {
            found = Some(row[8..].try_into().unwrap());
        }
    }
    found.ok_or_else(|| "missing historical bank".into())
}

/// Recover Run10's ordered credit and two expiries from the slot-12
/// certificate alone. The older packet still needs every account change
/// and the last tick, whose value is bound by its reconstructed bank hash.
#[cfg(not(target_arch = "wasm32"))]
pub fn recover(cert: &Path, pins: &Value, packet: &Value) -> Check<Vec<Record>> {
    let anchor = &pins["anchor"];
    let p = &pins["policy"];
    let new = &packet["expire"];
    let old = &packet["credit"];
    check(
        old.as_object().is_some_and(|o| {
            o.len() == HISTORICAL.len() && HISTORICAL.iter().all(|k| o.contains_key(*k))
        }),
        "historical shape",
    )?;
    let latest = authenticate(cert, anchor, new)?;
    let current = slot(new)?;
    let expiries = credits(anchor, &[&p["expire"], &p["second"]], current, &latest)?;
    let prior = slot(old)?;
    check(
        prior == slot(&p["credit"])? && prior < current,
        "historical slot",
    )?;
    let bank = lookup(
        latest.live(&slot_hashes()).ok_or("missing SlotHashes")?,
        current,
        prior,
    )?;
    let earlier = delta::open_bank(old, bank, fixed(&old["last"])?, None)?;
    // No earlier footer. Require the nanosecond clock as an additional
    // checked system account and cross-check its seconds with frozen Clock.
    let feature = address("A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS");
    let nano = earlier
        .live(&delta::pda(feature, &[b"alpenclock"])?)
        .ok_or("historical clock")?;
    let frozen = earlier.live(&clock()).ok_or("missing Clock")?;
    check(
        nano.owner == [0; 32]
            && !nano.executable
            && nano.data.len() == 8
            && u64::from_le_bytes(nano.data[..].try_into().unwrap()) / 1_000_000_000
                == u64::from_le_bytes(frozen.data[32..40].try_into().unwrap()),
        "historical clock",
    )?;
    let mut records = credits(anchor, &[&p["credit"]], prior, &earlier)?;
    records.extend(expiries);
    Ok(records)
}

#[cfg(test)]
mod tests;
