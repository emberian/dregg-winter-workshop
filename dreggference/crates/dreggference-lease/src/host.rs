// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Native effect boundary for the proof-checked conditional lease policy.
//! One non-forking operator root per deployment. Capture is untrusted.
//! Account, mandate, verifier pins and the durable decision survive restart.
use crate::{
    authority::{self, Mandate, Observation},
    capture::{Reply, Request},
    decision::{evaluate, Checked, Choice, Next},
    eth::{self, Bank, Lease, Settlement, Word},
};
use anyhow::{bail, ensure, Context, Result};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    io::{Read, Write},
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

fn now() -> Result<u64> {
    Ok(SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs())
}

fn read(file: &Path, max: usize) -> Result<Vec<u8>> {
    let f = File::open(file)?;
    ensure!(f.metadata()?.is_file(), "expected file");
    let mut bytes = Vec::new();
    f.take((max + 1) as u64).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= max, "record too long");
    Ok(bytes)
}

fn load<T: DeserializeOwned>(file: &Path, max: usize) -> Result<T> {
    Ok(serde_json::from_slice(&read(file, max)?)?)
}

fn digest(bytes: &[u8]) -> Word {
    Sha256::digest(bytes).into()
}

fn once<T: Serialize>(dir: &Path, name: &str, item: &T) -> Result<()> {
    let bytes = serde_json::to_vec(item)?;
    let file = dir.join(name);
    if file.try_exists()? {
        ensure!(read(&file, bytes.len())? == bytes, "conflicting record");
    } else {
        let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
        tmp.write_all(&bytes)?;
        tmp.as_file().sync_all()?;
        tmp.persist_noclobber(file)?;
    }
    File::open(dir)?.sync_all()?;
    Ok(())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Pins {
    ed448: String,
    ml: Word,
    verifier: Word,
}
fn approved(path: &Path) -> Result<Word> {
    let mut f = File::open(path)?;
    let st = f.metadata()?;
    ensure!(
        st.is_file() && st.mode() & 0o022 == 0 && st.mode() & 0o100 != 0,
        "verifier must be a protected executable"
    );
    let mut hash = Sha256::new();
    std::io::copy(&mut f, &mut hash)?;
    Ok(hash.finalize().into())
}

pub fn setup(root: &Path, verifier: &Path, ed448: &[u8; 57], ml: &Word) -> Result<()> {
    let pins = Pins {
        ed448: hex::encode(ed448),
        ml: *ml,
        verifier: approved(verifier)?,
    };
    once(root, "checker.json", &pins)
}

fn channel(dir: &Path) -> Result<Word> {
    let name = dir
        .file_name()
        .and_then(|p| p.to_str())
        .context("missing channel")?;
    let mut id = [0; 32];
    hex::decode_to_slice(name, &mut id)?;
    ensure!(hex::encode(id) == name, "noncanonical channel");
    Ok(id)
}

fn worker(root: &Path, ch: &Word) -> PathBuf {
    root.join("leases").join(hex::encode(ch))
}

fn credit(dir: &Path, ch: &Word) -> Result<u64> {
    let b = read(&dir.join("credit"), 33)?;
    ensure!(b.len() == 33 && &b[..32] == ch, "bad credit");
    Ok(u64::from(b[32]))
}

#[derive(Serialize, Deserialize, PartialEq, Eq, Clone, Copy)]
#[serde(deny_unknown_fields)]
struct Winner {
    mandate: Word,
    choice: Choice,
}

impl Winner {
    fn read(dir: &Path) -> Result<Option<Self>> {
        let file = dir.join("decision.json");
        if file.try_exists()? {
            Ok(Some(load(&file, 1024)?))
        } else {
            Ok(None)
        }
    }
}

/// Private, ephemeral authorization to exercise one voucher only. Recheck
/// the worker's durable selection under the lock used by admission.
pub struct Permit {
    dir: PathBuf,
    channel: Word,
    tick: u64,
    voucher: Word,
    decision: Option<Winner>,
}

impl Permit {
    pub(crate) fn check(&self, ch: &Word, tick: u64, voucher: &[u8]) -> Result<()> {
        ensure!(
            *ch == self.channel && tick == self.tick && digest(voucher) == self.voucher,
            "not the approved voucher"
        );
        ensure!(
            Winner::read(&self.dir)? == self.decision,
            "decision changed"
        );
        let fence = self.dir.join("conditional.json");
        match self.decision {
            None => ensure!(!fence.try_exists()?, "conditional mandate pending"),
            Some(w) => {
                let f: Value = load(&fence, 8192)?;
                ensure!(
                    serde_json::from_value::<Mandate>(f)?.id() == w.mandate,
                    "mandate changed"
                );
            }
        }
        Ok(())
    }
}

fn earned(dir: &Path, ch: &Word, decision: Option<Winner>) -> Result<Permit> {
    let tick = credit(dir, ch)?;
    let voucher = read(&dir.join("earned"), 108)?;
    ensure!(
        voucher.len() == 108 && u64::from(u32::from_le_bytes(voucher[72..76].try_into()?)) == tick,
        "credit has no matching durable voucher"
    );
    let p = Permit {
        dir: dir.into(),
        channel: *ch,
        tick,
        voucher: digest(&voucher),
        decision,
    };
    p.check(ch, tick, &voucher)?;
    Ok(p)
}

pub fn unconditional(root: &Path, ch: &Word) -> Result<Permit> {
    earned(&worker(root, ch), ch, None)
}

struct Evidence {
    query: Request,
    reply: Reply,
    observation: Observation,
    proof: Checked,
}

impl Evidence {
    fn verify(
        root: &Path,
        source: &Path,
        model: &Path,
        verifier: &Path,
        m: &Mandate,
        lease: &Lease,
    ) -> Result<Self> {
        let pins: Pins = load(&root.join("checker.json"), 2048)?;
        ensure!(
            pins.ed448 == hex::encode(m.context.worker_ed448) && pins.ml == m.context.mldsa44_pin,
            "operator identity differs from payer mandate"
        );
        ensure!(
            approved(verifier)? == pins.verifier,
            "different node verifier"
        );
        let query: Request = load(&source.join("request.json"), 8 << 20)?;
        let reply: Reply = load(&source.join("receipt.json"), 8 << 20)?;
        let observation = Observation::read(source)?;
        authority::check(m, &query, &reply, &observation, now()?)?;
        let qa = query.qauth()?;
        let observed = observation.observed;
        let expected = json!({
            "request_sha256":hex::encode(m.request),
            "channel":hex::encode(m.context.channel),
            "client_ed448":hex::encode(&qa[120..177]),
            "worker_ed448":pins.ed448,"mldsa44_pin":hex::encode(pins.ml),
            "seq":query.seq, "matrix_idx":query.seq.checked_sub(1).context("missing sequence")?,
            "model_id":1,"min_slot":u64::from_le_bytes(qa[104..112].try_into()?),
            "observed_slot":observed,"expiry_slot":lease.expiry,
            "max_slot_skew":64,"security":80,
            "crs_seed":hex::encode(b"dreggference/stream-reinspire/v1")
        });
        // Freeze exactly the decoded records that were authenticated above.
        let snapshot = tempfile::tempdir_in(root)?;
        let dir = snapshot.path();
        once(dir, "request.json", &query)?;
        once(dir, "receipt.json", &reply)?;
        once(dir, "expected.json", &expected)?;
        let verified = Command::new(verifier)
            .env_clear()
            .env("RAYON_NUM_THREADS", "2")
            .env("DSIG_THREADS", "2")
            .arg("verify")
            .arg(dir.join("request.json"))
            .arg(dir.join("receipt.json"))
            .arg(dir.join("expected.json"))
            .arg(model)
            .output()?;
        ensure!(
            verified.status.success() && verified.stdout.len() <= 4096,
            "native R1 verifier refused: {}",
            String::from_utf8_lossy(&verified.stderr)
                .chars()
                .take(200)
                .collect::<String>()
        );
        let report: Value = serde_json::from_slice(&verified.stdout)?;
        let response = digest(&reply.response()?);
        let receipt = hex::decode(&reply.receipt_wire_hex)?;
        ensure!(receipt.len() == 4135, "wrong receipt size");
        let id = digest(&[b"DRGCHN/SRCPT/v2".as_slice(), &receipt[..289]].concat());
        ensure!(
            report["valid"] == true
                && report["response_sha256"] == hex::encode(response)
                && report["receipt_digest"] == hex::encode(id)
                && report["matrix"] == query.seq - 1
                && report["seq"] == query.seq,
            "verifier reported different bytes"
        );
        let mut request = [0; 32];
        hex::decode_to_slice(
            report["request_sha256"]
                .as_str()
                .context("missing digest")?,
            &mut request,
        )?;
        let proof = Checked {
            grant: m.id(),
            request,
            seq: query.seq,
            observed,
            result: digest(&[id.as_slice(), &response, &observed.to_le_bytes()].concat()),
        };
        Ok(Self {
            query,
            reply,
            observation,
            proof,
        })
    }
}

fn resume(
    root: &Path,
    custody: &Path,
    source: Option<(&Path, &Path, &Path)>,
    stop_after_commit: bool,
) -> Result<Option<Settlement>> {
    let ch = channel(custody)?;
    let dir = worker(root, &ch);
    let bank = Bank::open(root)?;
    let initial = bank.lease(&ch)?;
    // A disappeared deputy cannot indefinitely withhold a *prior* voucher.
    // The worker's authenticated fence and irrevocable choice are enough for
    // that decision. Exercising the new right always requires full custody.
    let pinned = |lease: &Lease| -> Result<Mandate> {
        if source.is_some() {
            authority::load(custody, &dir, &bank, lease, &ch)
        } else {
            authority::fence(&dir, &bank, lease, &ch)?.context("missing worker fence")
        }
    };
    let m = pinned(&initial)?;
    let evidence = source
        .map(|(capture, model, checker)| {
            Evidence::verify(root, capture, model, checker, &m, &initial)
        })
        .transpose()?;

    // Each loop makes one durable step, or returns. Re-read the exact
    // grant, lease and decision on every transition, including after a
    // slow arithmetic check. No saved PC or old clock reading can authorize
    // a new release. Cooperative processes hold the operator root lock.
    for _ in 0..4 {
        let (timestamp, _) = bank.pin()?;
        let lease = bank.lease(&ch)?;
        let again = pinned(&lease)?;
        ensure!(again == m, "different order at readback");
        let winner = Winner::read(&dir)?;
        if let Some(w) = winner {
            ensure!(w.mandate == m.id(), "different mandate at restart");
        }
        let observed = credit(&dir, &ch)?;
        let action = evaluate(
            &m,
            &lease,
            (timestamp, now()?),
            observed,
            winner.map(|w| w.choice),
            evidence.as_ref().map(|ev| &ev.proof),
        )?;
        if stop_after_commit && winner.is_some() {
            ensure!(
                matches!(
                    action,
                    Next::Deliver
                        | Next::Collect
                        | Next::Receipt
                        | Next::Prior
                        | Next::PriorReceipt
                ),
                "cannot confirm the earlier decision"
            );
            return Ok(None);
        }
        match action {
            Next::Refuse => bail!("ineligible lease or evidence"),
            Next::Wait => bail!("outstanding decision"),
            Next::Commit(c) => {
                ensure!(
                    winner.is_none() && !dir.join("claim.json").try_exists()?,
                    "claim already selected"
                );
                if let Choice::Fulfilled(_) = c {
                    let e = evidence.as_ref().context("missing proof")?;
                    authority::retain(custody, &e.query, &e.reply, &e.observation)?;
                }
                let lock = File::open(&dir)?;
                lock.lock()?;
                ensure!(
                    !dir.join("claim.json").try_exists()? && credit(&dir, &ch)? == observed,
                    "credit or claim changed"
                );
                let (stamp, _) = bank.pin()?;
                ensure!(
                    bank.lease(&ch)? == lease,
                    "replacement lease during publication"
                );
                ensure!(
                    evaluate(
                        &m,
                        &lease,
                        (stamp, now()?),
                        observed,
                        None,
                        evidence.as_ref().map(|ev| &ev.proof)
                    )? == action,
                    "deadline crossed"
                );
                once(
                    &dir,
                    "decision.json",
                    &Winner {
                        mandate: m.id(),
                        choice: c,
                    },
                )?;
                if stop_after_commit {
                    return Ok(None);
                }
            }
            Next::Prior | Next::PriorReceipt => {
                let permit = earned(&dir, &ch, winner)?;
                ensure!(permit.tick == observed, "prior changed");
                if action == Next::PriorReceipt {
                    return eth::settled(&bank, root, &ch, &permit).map(Some);
                }
                return eth::collect(&bank, root, &ch, &permit)?
                    .context("unpaid prior")
                    .map(Some);
            }
            Next::Deliver | Next::Collect | Next::Receipt => {
                let e = evidence.as_ref().context("missing checked answer")?;
                let permit = Permit {
                    dir: dir.clone(),
                    channel: ch,
                    tick: m.tick,
                    voucher: m.voucher_digest,
                    decision: winner,
                };
                if action == Next::Receipt {
                    let wire = authority::released(custody, &m, &e.reply)?;
                    permit.check(&ch, m.tick, &wire)?;
                    return eth::settled(&bank, root, &ch, &permit).map(Some);
                }
                let wire = authority::record_release(custody, &m, &e.reply)?;
                permit.check(&ch, m.tick, &wire)?;
                if action == Next::Deliver {
                    eth::deliver_verified(&bank, &dir, &ch, &wire, &permit)?;
                } else {
                    return eth::collect(&bank, root, &ch, &permit)?
                        .context("no payment")
                        .map(Some);
                }
            }
        }
    }
    bail!("non-progressing release")
}

pub enum Operation<'a> {
    Check {
        custody: &'a Path,
        capture: &'a Path,
        model: &'a Path,
        verifier: &'a Path,
        decide_only: bool,
    },
    Select {
        channel: &'a str,
    },
    Relay {
        package: &'a Path,
        hash: Word,
    },
}

/// Serialize competing settlement and lapse attempts. A decision-only
/// success returns None. Every other success requires an actual receipt.
pub fn execute(root: &Path, action: Operation<'_>) -> Result<Option<Settlement>> {
    ensure!(
        root.is_dir() && root.metadata()?.mode() & 0o077 == 0,
        "private root required"
    );
    let lock = File::open(root)?;
    lock.lock()?;
    match action {
        Operation::Check {
            custody,
            capture,
            model,
            verifier,
            decide_only,
        } => resume(root, custody, Some((capture, model, verifier)), decide_only),
        Operation::Select { channel } => resume(root, Path::new(channel), None, false),
        Operation::Relay { package, hash } => {
            eth::relay(&Bank::open(root)?, package, &hash).map(Some)
        }
    }
}
