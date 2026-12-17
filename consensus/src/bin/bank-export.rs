//! Regenerate local Agave 4.5 observations from a stopped ledger.
//! Enrollment and publication are separate from producer-side replay.
use checkpoint_relay::{
    bank,
    delta::{self, Change, Image, Opened},
    footer,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
};

#[path = "bank_export/ledger.rs"]
mod ledger;
#[path = "lean_replay/log.rs"]
mod log;
#[path = "run10_headers/packet.rs"]
mod packet;
#[path = "../../research/votor/src/bin/replay_vectors/shreds.rs"]
mod shreds;
type Hash = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn check(ok: bool, message: &str) -> Result<()> {
    if !ok {
        return Err(message.to_owned().into());
    }
    Ok(())
}
fn string(v: &Value) -> Result<&str> {
    v.as_str().ok_or("text field".into())
}
fn slot(v: &Value) -> Result<u64> {
    v.as_u64()
        .filter(|n| (2..127).contains(n))
        .ok_or("local slot".into())
}
fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}
fn write(dir: &Path, name: &str, v: &Value) -> Result<()> {
    serde_json::to_writer(fs::File::create_new(dir.join(format!("{name}.json")))?, v)?;
    Ok(())
}

struct Snapshot {
    state: BTreeMap<Hash, Image>,
    raw: delta::Vector,
    inner: Hash,
    bank: Hash,
    last: Hash,
    signatures: u64,
}
impl Snapshot {
    fn get(&self, k: Hash) -> Result<&Image> {
        self.state.get(&k).ok_or("missing account".into())
    }
    fn deployment(&self, anchor: &Value) -> Result<()> {
        let rows = [bank::program(), bank::program_data()?]
            .into_iter()
            .map(|key| Change {
                key,
                old: None,
                new: self.state.get(&key).cloned(),
            })
            .collect();
        bank::deployment(anchor, &Opened { rows, now: 0 })?;
        Ok(())
    }
    fn changes(&self, old: &Self) -> Result<Vec<Change>> {
        let keys = self
            .state
            .keys()
            .chain(old.state.keys())
            .copied()
            .collect::<BTreeSet<_>>();
        let rows = keys
            .into_iter()
            .filter(|k| self.state.get(k) != old.state.get(k))
            .map(|key| Change {
                key,
                old: old.state.get(&key).cloned(),
                new: self.state.get(&key).cloned(),
            })
            .collect::<Vec<_>>();
        check(
            delta::update(old.raw, &rows)? == self.raw,
            "delta differs from complete state",
        )?;
        Ok(rows)
    }
}
fn image(i: &Option<Image>) -> Value {
    match i {
        Some(a) => {
            json!({"lamports":a.lamports,"owner":hex::encode(a.owner),"executable":a.executable,"data":hex::encode(&a.data)})
        }
        None => Value::Null,
    }
}
fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
    let (input, program, out, replacement) = match args.as_slice() {
        [d, p, o] => (d, p, o, None),
        [d, p, o, flag, repl] if flag == Path::new("--upgrade") => (d, p, o, Some(fs::read(repl)?)),
        _ => {
            return Err(
                "bank-export CAPTURE_DIR PROGRAM_SO NEW_OUTPUT_DIR [--upgrade REPLACEMENT_SO]"
                    .into(),
            )
        }
    };
    check(!out.exists(), "output already exists")?;
    let cert = env::var_os("FROZEN_CERT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("agave/target/debug/frozen-cert")
        });
    let policy = read(&input.join("policy.json"))?;
    let rank = read(&input.join("ranks.json"))?;
    let [v] = rank["validators"]
        .as_array()
        .ok_or("validators")?
        .as_slice()
    else {
        return Err("one validator only".into());
    };
    check(
        rank["epoch"] == 0 && v["rank"] == 0 && rank["totalStake"] == v["stake"],
        "validator rank",
    )?;
    let key = bs58::decode(string(&v["blsPubkeyCompressed"])?).into_vec()?;
    check(key.len() == 48, "BLS key")?;
    let vote = log::b58(string(&v["votePubkey"])?)?;
    let ledger = ledger::Ledger::copy(&input.join("ledger"))?;
    let original = fs::read(program)?;
    let anchor = json!({
        "genesis":hex::encode(ledger.genesis),
        "version":ledger.version,
        "key":hex::encode(&key),
        "stake":v["stake"],
        "program":hex::encode(bank::program()),
        "elf":hex::encode(Sha256::digest(&original))
    });
    let upgrade = replacement.is_some();
    let (start, end, names) = if upgrade {
        (
            slot(&policy["upgrade"])? - 1,
            slot(&policy["after"]["slot"])?,
            &["after"][..],
        )
    } else {
        (
            slot(&policy["rollback"])? - 1,
            slot(&policy["expire"]["slot"])?,
            &["rollback", "fill", "credit", "expire", "second"][..],
        )
    };
    check(start > 1 && start < end, "slot interval")?;
    let mut previous: Option<Snapshot> = None;
    let mut count = 0;
    let mut completed = Vec::new();
    let before_upgrade = if upgrade {
        let record = hex::decode(string(&policy["fill"]["record"])?)?;
        check(record.len() == 197, "initial record")?;
        Some((Hash::try_from(&record[64..96])?, record[96..].to_vec()))
    } else {
        None
    };
    let mut original_balance = 0;
    let mut proof = ledger.footer(start)?;
    for current in start..=end {
        let state = ledger.replay(current)?;
        let carrier = ledger.footer(current + 1)?;
        check(
            state.get(vote)?.data.windows(48).any(|bytes| bytes == key),
            "registered key",
        )?;
        if let (Some(repl), Some((marker, data))) = (&replacement, &before_upgrade) {
            let outcome = state.get(*marker)?;
            check(
                outcome.owner == bank::program() && !outcome.executable && outcome.data == *data,
                "upgrade marker",
            )?;
            if current == start {
                original_balance = outcome.lamports;
            }
            check(
                outcome.lamports
                    == original_balance
                        .checked_add(u64::from(current == end))
                        .ok_or("credit overflow")?,
                "upgrade credit",
            )?;
            let code = state
                .get(bank::program_data()?)?
                .data
                .get(45..)
                .ok_or("loader header")?;
            if current == start {
                check(code == original, "initial program")?;
            } else {
                check(
                    !repl.is_empty()
                        && repl != &original
                        && code.starts_with(repl)
                        && state.deployment(&anchor).is_err(),
                    "unobserved upgrade",
                )?;
            }
        } else {
            state.deployment(&anchor)?;
        }
        println!(
            "slot {current} accounts {} bank {}",
            state.state.len(),
            hex::encode(state.bank)
        );
        if let Some(old) = previous.as_ref() {
            let rows = state.changes(old)?;
            for &name in names {
                let rollback = name == "rollback";
                let case = if rollback {
                    &policy["fill"]
                } else {
                    &policy[name]
                };
                if slot(if rollback {
                    &policy["rollback"]
                } else {
                    &case["slot"]
                })? != current
                {
                    continue;
                }
                let id = ledger.id(current)?;
                let (sig, bitmap) = packet::fast(current, id, &carrier)?;
                let changes = rows
                    .iter()
                    .map(|r| {
                        json!({
                            "key":hex::encode(r.key),
                            "old":image(&r.old),
                            "new":image(&r.new)
                        })
                    })
                    .collect::<Vec<_>>();
                let mut edge = json!({
                    "slot":current,
                    "program":anchor["program"],
                    "elf":anchor["elf"],
                    "bank":hex::encode(state.bank),
                    "last":hex::encode(state.last),
                    "parent_inner":hex::encode(old.inner),
                    "parent_raw":hex::encode(old.raw),
                    "signatures":state.signatures,
                    "changes":changes,
                    "footer":proof,
                    "version":ledger.version,
                    "block":hex::encode(id),
                    "signature":sig,
                    "bitmap":bitmap
                });
                for field in [
                    "genesis",
                    "tier",
                    "pin",
                    "terms",
                    "payer",
                    "payee",
                    "record",
                    "reobserved",
                ] {
                    if let Some(value) = case.get(field) {
                        edge[field] = value.clone();
                    }
                }
                if rollback {
                    edge.as_object_mut().unwrap().remove("record");
                    let marker: Hash = hex::decode(string(&case["record"])?)?
                        .get(64..96)
                        .ok_or("record size")?
                        .try_into()?;
                    let opened = bank::authenticate(&cert, &anchor, &edge)?;
                    let live = state.get(marker)?;
                    check(
                        opened.change(&marker).is_none()
                            && live.owner == [0; 32]
                            && live.data.is_empty()
                            && !live.executable,
                        "rollback marker",
                    )?;
                } else {
                    // Even a post-upgrade marker opens if only the old ELF label is supplied.
                    // The diagnostic branch must never mint deployment authority.
                    let record = bank::accept(
                        &cert,
                        &anchor,
                        case,
                        &edge,
                        upgrade || name == "credit" || case["reobserved"] == true,
                    )?;
                    if upgrade {
                        check(
                            policy["fill"]["record"] == hex::encode(record),
                            "upgraded marker changed",
                        )?;
                        println!("Diagnostic only: identical credited marker after replacement; deployment rejected");
                    }
                }
                if !upgrade {
                    completed.push((name, edge));
                }
                println!("{name} {} changes", rows.len());
                count += 1;
            }
        }
        proof = carrier;
        previous = Some(state);
    }
    check(count == names.len(), "incomplete export")?;
    if !upgrade {
        fs::create_dir(out)?;
        for (name, edge) in completed {
            write(out, name, &edge)?;
        }
        write(out, "policy", &policy)?;
        write(out, "anchor", &anchor)?;
    }
    Ok(())
}
