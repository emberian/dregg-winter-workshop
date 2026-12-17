// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Native effect boundary for the proof-checked conditional lease policy.
//! One non-forking operator root per deployment. Capture is untrusted.
//! Account, mandate, verifier pins and the durable decision survive restart.
mod personal;
use crate::{
    authority::{self, Mandate, Observation},
    capture::{Reply, Request},
    decision::{evaluate, Checked, Choice, Next},
    eth::{self, Bank, Lease, Settlement, Word},
};
use anyhow::{bail, ensure, Context, Result};
pub use personal::{inspect, reconcile, suspend};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    io::{Read, Seek, Write},
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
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

#[derive(PartialEq, Eq, Serialize, Deserialize)]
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
    pins: Pins,
    receipt_id: Word,
    query: Request,
    reply: Reply,
    observation: Observation,
    proof: Checked,
}

/// Only the initial certification needs arithmetic replay. After a commit,
/// recovery can read the exact archive from custody with no model installed.
struct Source<'a> {
    capture: &'a Path,
    replay: Option<(&'a Path, &'a Path)>,
}

// A failed or stalled checker supplies no authority. File-backed output
// avoids blocking on a full pipe while waiting for the pinned process.
fn check_output(command: &mut Command, dir: &Path, limit: Duration) -> Result<Value> {
    let mut out = tempfile::tempfile_in(dir)?;
    let mut err = tempfile::tempfile_in(dir)?;
    let mut child = command
        .stdin(Stdio::null())
        .stdout(out.try_clone()?)
        .stderr(err.try_clone()?)
        .spawn()?;
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() >= limit || out.metadata()?.len() > 4096 || err.metadata()?.len() > 65536
        {
            let _ = child.kill();
            child.wait()?;
            bail!("R1 checker exceeded time or output budget");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    if !status.success() {
        err.rewind()?;
        let mut error = Vec::new();
        err.take(256).read_to_end(&mut error)?;
        bail!(
            "native R1 verifier refused: {}",
            String::from_utf8_lossy(&error)
        );
    }
    ensure!(
        out.metadata()?.len() <= 4096,
        "oversized R1 checker verdict"
    );
    out.rewind()?;
    Ok(serde_json::from_reader(out.take(4096))?)
}

impl Evidence {
    fn verify(
        root: &Path,
        source: Source<'_>,
        saved: Option<Winner>,
        m: &Mandate,
        lease: &Lease,
    ) -> Result<Self> {
        let pins: Pins = load(&root.join("checker.json"), 2048)?;
        ensure!(
            pins.ed448 == hex::encode(m.context.worker_ed448) && pins.ml == m.context.mldsa44_pin,
            "operator identity differs from payer mandate"
        );
        let query: Request = load(&source.capture.join("request.json"), 8 << 20)?;
        let reply: Reply = load(&source.capture.join("receipt.json"), 8 << 20)?;
        let observation = Observation::read(source.capture)?;
        // Only a new observation needs a live time check. An archived one
        // must match the prior verification exactly, including its time.
        let at = if saved.is_some() {
            observation.observed
        } else {
            now()?
        };
        authority::check(m, &query, &reply, &observation, at)?;
        let qa = query.qauth()?;
        let observed = observation.observed;
        let receipt = hex::decode(&reply.receipt_wire_hex)?;
        ensure!(receipt.len() == 4135, "wrong receipt size");
        let id = digest(&[b"DRGCHN/SRCPT/v2".as_slice(), &receipt[..289]].concat());
        // Conditional.archive_replay. Hash the entire typed input, including
        // signatures and current checker policy. The mandate covers the
        // registered model, original lease, request, prefix and deadline.
        let result = digest(&serde_json::to_vec(&(
            "DWW/R1/checked-archive/v1",
            m.id(),
            &pins,
            &query,
            &reply,
            &observation,
        ))?);
        let proof = Checked {
            grant: m.id(),
            request: query.digest()?,
            seq: query.seq,
            observed,
            result,
        };
        if let Some(w) = saved {
            ensure!(
                w.mandate == proof.grant && w.choice == Choice::Fulfilled(result),
                "archive or checker differs from committed decision"
            );
            return Ok(Self {
                receipt_id: id,
                pins,
                query,
                reply,
                observation,
                proof,
            });
        }
        let (model, verifier) = source.replay.context("no checked decision to recover")?;
        ensure!(
            approved(verifier)? == pins.verifier,
            "different node verifier"
        );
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
        let snapshot = eth::private_stage(root)?;
        let dir = snapshot.path();
        once(dir, "request.json", &query)?;
        once(dir, "receipt.json", &reply)?;
        once(dir, "expected.json", &expected)?;
        let report = check_output(
            Command::new(verifier)
                .env_clear()
                .env("RAYON_NUM_THREADS", "2")
                .env("DSIG_THREADS", "2")
                .arg("verify")
                .arg(dir.join("request.json"))
                .arg(dir.join("receipt.json"))
                .arg(dir.join("expected.json"))
                .arg(model),
            dir,
            Duration::from_secs(30),
        )?;
        let response = digest(&reply.response()?);
        ensure!(
            report["valid"] == true
                && report["response_sha256"] == hex::encode(response)
                && report["receipt_digest"] == hex::encode(id)
                && report["matrix"] == query.seq - 1
                && report["seq"] == query.seq,
            "verifier reported different bytes"
        );
        ensure!(
            report["request_sha256"] == hex::encode(proof.request),
            "verifier checked a different request"
        );
        Ok(Self {
            receipt_id: id,
            pins,
            query,
            reply,
            observation,
            proof,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Until {
    Decision,
    OneEffect,
    Receipt,
}
fn resume(
    root: &Path,
    custody: &Path,
    source: Option<Source<'_>>,
    until: Until,
) -> Result<Option<Settlement>> {
    let ch = channel(custody)?;
    let dir = worker(root, &ch);
    let bank = Bank::open(root)?;
    let initial = bank.lease(&ch)?;
    let initial_winner = Winner::read(&dir)?;
    // A saved lapse can be recovered with just the worker's record, even
    // if the caller no longer has the deputy directory. Recover never
    // creates a decision on the strength of the archive alone.
    let source = match (source, initial_winner.map(|w| w.choice)) {
        (Some(Source { replay: None, .. }), Some(Choice::Lapsed)) => None,
        (input, _) => input,
    };
    // A disappeared deputy cannot indefinitely withhold a *prior* voucher.
    // The worker's authenticated fence and irrevocable choice are enough for
    // that decision. Exercising the new right always requires full custody.
    let has_custody = source.is_some();
    let pinned = |lease: &Lease| -> Result<Mandate> {
        if has_custody {
            authority::load(custody, &dir, &bank, lease, &ch)
        } else {
            authority::fence(&dir, &bank, lease, &ch)?.context("missing worker fence")
        }
    };
    let m = pinned(&initial)?;
    let evidence = source
        .map(|src| Evidence::verify(root, src, initial_winner, &m, &initial))
        .transpose()?;

    // Only the short publication path needs serialization. A slow replay
    // cannot block the cutoff on this or any other channel. The existing
    // immutable fence is the per-channel lock. The bank locks the signer.
    let guard = File::open(dir.join("conditional.json"))?;
    guard.lock()?;
    if let Some(e) = &evidence {
        ensure!(
            load::<Pins>(&root.join("checker.json"), 2048)? == e.pins,
            "checker changed during verification"
        );
    }
    // Each loop makes one durable step, or returns. Re-read the exact
    // grant, lease and decision on every transition, including after a
    // slow arithmetic check. No saved PC or old clock reading can authorize
    // a new release.
    // Choose, park, meter, deliver, collect. Restart from persistent facts.
    for _ in 0..5 {
        let (timestamp, _) = bank.pin()?;
        let lease = bank.lease(&ch)?;
        let again = pinned(&lease)?;
        ensure!(again == m, "different order at readback");
        let winner = Winner::read(&dir)?;
        if initial_winner.is_some() {
            ensure!(winner == initial_winner, "committed decision changed");
        }
        if let Some(w) = winner {
            ensure!(w.mandate == m.id(), "different mandate at restart");
        }
        let observed = credit(&dir, &ch)?;
        let account = evidence
            .as_ref()
            .map(|e| -> Result<_> {
                let account = personal::Account::open(&bank, &dir, custody, &m)?;
                account.verify_receipt(&e.receipt_id)?;
                Ok(account)
            })
            .transpose()?;
        let binding = account
            .as_ref()
            .map_or_else(personal::absent, |a| a.bind(false));
        let action = evaluate(
            &m,
            &lease,
            (timestamp, now()?),
            observed,
            winner.map(|w| w.choice),
            evidence.as_ref().map(|ev| &ev.proof),
            &binding,
        )?;
        if until == Until::Decision && winner.is_some() {
            ensure!(
                matches!(
                    action,
                    Next::Park
                        | Next::Charge
                        | Next::Deliver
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
            Next::Ack => bail!("unexpected dispatch permission during recovery"),
            Next::Park | Next::Charge => {
                let a = account.context("missing Bushel checkpoint")?;
                let e = evidence.as_ref().context("missing verified reply")?;
                if action == Next::Park {
                    a.park(custody, e.proof.result)?;
                } else {
                    a.charge()?;
                }
                if until == Until::OneEffect {
                    return Ok(None);
                }
            }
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
                        evidence.as_ref().map(|ev| &ev.proof),
                        &binding,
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
                if until != Until::Receipt {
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
                    if until == Until::OneEffect {
                        return Ok(None);
                    }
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
    Advance {
        custody: &'a Path,
    },
    Recover {
        custody: &'a Path,
    },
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

/// Serialize settlement and lapse per channel. Decision-only and bounded
/// advances can return None. Final collection requires an actual receipt.
pub fn execute(root: &Path, action: Operation<'_>) -> Result<Option<Settlement>> {
    ensure!(
        root.is_dir() && root.metadata()?.mode() & 0o077 == 0,
        "private root required"
    );
    match action {
        Operation::Check {
            custody,
            capture,
            model,
            verifier,
            decide_only,
        } => resume(
            root,
            custody,
            Some(Source {
                capture,
                replay: Some((model, verifier)),
            }),
            if decide_only {
                Until::Decision
            } else {
                Until::Receipt
            },
        ),
        Operation::Recover { custody } | Operation::Advance { custody } => resume(
            root,
            custody,
            Some(Source {
                capture: custody,
                replay: None,
            }),
            if matches!(action, Operation::Advance { .. }) {
                Until::OneEffect
            } else {
                Until::Receipt
            },
        ),
        Operation::Select { channel } => resume(root, Path::new(channel), None, Until::Receipt),
        Operation::Relay { package, hash } => {
            eth::relay(&Bank::open(root)?, package, &hash).map(Some)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn silent_checker_cannot_issue_a_decision() -> Result<()> {
        let snapshot = tempfile::tempdir()?;
        let error = check_output(
            Command::new("sleep").arg("5"),
            snapshot.path(),
            Duration::from_millis(40),
        )
        .unwrap_err();
        ensure!(error.to_string().contains("time or output budget"));
        ensure!(snapshot.path().read_dir()?.next().is_none());
        Ok(())
    }
}
