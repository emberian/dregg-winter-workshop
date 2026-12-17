//! The worker journal pins the owner's suspended Bushel form. The independent
//! current head authenticates the evolving checkpoint. The operator never
//! constructs a successful reply to a Bushel operation.
use super::{approved, channel, check_output, credit, load, now, once, worker, Winner};
use crate::{
    authority::{self, Mandate},
    capture::Request,
    decision::{self, Choice, Next},
    eth::{self, Bank, Word},
};
use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    fs::{self, File},
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
struct Order {
    mandate: String,
    request_sha256: String,
    channel: String,
    mldsa44_pin: String,
    seq: u64,
    tick: u64,
    price_wei: u64,
}
impl Order {
    fn new(bank: &Bank, m: &Mandate) -> Self {
        Self {
            mandate: hex::encode(m.id()),
            request_sha256: hex::encode(m.request),
            channel: hex::encode(m.context.channel),
            mldsa44_pin: hex::encode(m.context.mldsa44_pin),
            seq: m.tick * 24,
            tick: m.tick,
            price_wei: bank.price,
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Link {
    program: PathBuf,
    sha256: Word,
    order: Order,
    original: String,
    form: String,
}

#[derive(Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct View {
    #[serde(flatten)]
    order: Order,
    phase: String,
    form: String,
    spent: u64,
    checkpoint: String,
    receipt_digest: Option<String>,
    result: Option<String>,
}

fn valid_hex(value: &str, bytes: usize) -> bool {
    value.len() == bytes * 2
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub(super) struct Account {
    link: Link,
    state: PathBuf,
    trust: PathBuf,
    pub(super) view: View,
}

fn component(parent: &Path, name: &str) -> Result<PathBuf> {
    let dir = parent.join(name);
    match fs::DirBuilder::new().mode(0o700).create(&dir) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let m = dir.symlink_metadata()?;
            ensure!(
                m.is_dir() && m.mode() & 0o077 == 0,
                "expected private Bushel directory"
            );
        }
        Err(e) => return Err(e.into()),
    }
    File::open(parent)?.sync_all()?;
    Ok(dir)
}

fn run(
    link: &Link,
    state: &Path,
    trust: &Path,
    op: &str,
    verified: Option<(&Path, Word)>,
) -> Result<View> {
    ensure!(
        link.sha256 == approved(&link.program)?,
        "different Bushel host"
    );
    let mut cmd = companion(&link.program);
    cmd.arg(op).arg(state).arg(trust);
    if let Some((custody, result)) = verified {
        cmd.arg(custody).arg(hex::encode(result));
    }
    let view: View = serde_json::from_value(check_output(
        &mut cmd,
        &std::env::temp_dir(),
        Duration::from_secs(30),
    )?)?;
    ensure!(
        view.order == link.order && valid_hex(&view.form, 50) && valid_hex(&view.checkpoint, 50),
        "different Bushel order or malformed head"
    );
    ensure!(
        view.form == link.form || op == "suspend",
        "different pending form"
    );
    match view.phase.as_str() {
        "suspended" => ensure!(
            view.spent == 0
                && view.result.is_none()
                && view.receipt_digest.is_none()
                && (op == "suspend" || view.checkpoint == link.original),
            "wrong suspension"
        ),
        "parked" | "charged" => {
            ensure!(
                view.spent
                    == if view.phase == "charged" {
                        view.order.tick
                    } else {
                        0
                    },
                "wrong debit"
            );
            ensure!(
                view.result.as_deref().is_some_and(|s| valid_hex(s, 32))
                    && view
                        .receipt_digest
                        .as_deref()
                        .is_some_and(|s| valid_hex(s, 32)),
                "missing checked receipt"
            );
        }
        _ => anyhow::bail!("unknown Bushel state"),
    }
    Ok(view)
}

fn companion(program: &Path) -> Command {
    let mut cmd = Command::new(program);
    cmd.env_clear()
        .env("RUST_MIN_STACK", "33554432")
        .env("RAYON_NUM_THREADS", "2")
        .env("DSIG_THREADS", "2");
    cmd
}

/// A fresh reader brings its own Bushel implementation, a trusted head,
/// the selected transaction hash and public contract pins. The archive
/// cannot select its own code, trust root or payment.
pub fn reconcile(
    public: &Path,
    archive: &Path,
    head: &Path,
    program: &Path,
    tx: &Word,
) -> Result<Value> {
    approved(program)?;
    let mut cmd = companion(program);
    cmd.arg("inspect").arg(archive).arg(head);
    let view: View = serde_json::from_value(check_output(
        &mut cmd,
        &std::env::temp_dir(),
        Duration::from_secs(30),
    )?)?;
    ensure!(
        view.phase == "charged"
            && view.spent == view.order.tick
            && view.result.is_some()
            && view.receipt_digest.is_some(),
        "Bushel charge still pending"
    );
    let bank = Bank::open(public)?;
    let mut channel = [0; 32];
    hex::decode_to_slice(&view.order.channel, &mut channel)?;
    let transfer = eth::statement(&bank, &channel, tx, view.spent, view.order.price_wei)?;
    ensure!(
        transfer.wei == u128::from(view.spent) * u128::from(view.order.price_wei),
        "transfer and meter differ"
    );
    Ok(json!({"bushel":view,"payment":transfer}))
}

impl Account {
    pub(super) fn open(bank: &Bank, dir: &Path, custody: &Path, m: &Mandate) -> Result<Self> {
        let link: Link = load(&dir.join("bushel.json"), 8192)?;
        ensure!(
            link.order == Order::new(bank, m),
            "different original purchase"
        );
        let state = custody.join("bushel");
        let trust = dir.join("bushel-head");
        let view = run(&link, &state, &trust, "inspect", None)?;
        Ok(Self {
            link,
            state,
            trust,
            view,
        })
    }

    pub(super) fn bind(&self, ack: bool) -> [String; 9] {
        let v = &self.view;
        let debit = if v.phase == "charged" {
            v.spent
        } else {
            v.order.tick
        };
        [
            if ack { "ack".into() } else { v.phase.clone() },
            self.link.form.clone(),
            self.link.order.tick.to_string(),
            v.order.mandate.clone(),
            v.order.request_sha256.clone(),
            v.form.clone(),
            debit.to_string(),
            v.result.clone().unwrap_or_else(|| "-".into()),
            v.checkpoint.clone(),
        ]
    }

    pub(super) fn verify_receipt(&self, digest: &Word) -> Result<()> {
        if let Some(actual) = &self.view.receipt_digest {
            ensure!(
                actual == &hex::encode(digest),
                "Bushel and arithmetic checker disagree on receipt"
            );
        }
        Ok(())
    }

    pub(super) fn park(&self, custody: &Path, result: Word) -> Result<()> {
        let parked = run(
            &self.link,
            &self.state,
            &self.trust,
            "certify",
            Some((custody, result)),
        )?;
        ensure!(
            parked.phase == "parked" && parked.result == Some(hex::encode(result)),
            "receipt not parked"
        );
        Ok(())
    }
    pub(super) fn charge(&self) -> Result<()> {
        let charged = run(&self.link, &self.state, &self.trust, "charge", None)?;
        ensure!(
            charged.phase == "charged"
                && charged.result == self.view.result
                && charged.receipt_digest == self.view.receipt_digest,
            "different charged result"
        );
        Ok(())
    }
}

pub(super) fn absent() -> [String; 9] {
    ["suspended", "-", "0", "-", "-", "-", "0", "-", "-"].map(str::to_owned)
}

/// The trusted controller runs this after arming the lease and before
/// acknowledging the exact request to the decoder. The worker fence already
/// exists so any interruption can lapse safely on its funding clock.
pub fn suspend(root: &Path, custody: &Path, request: &Request, program: &Path) -> Result<()> {
    let ch = channel(custody)?;
    let dir = worker(root, &ch);
    let guard = File::open(dir.join("conditional.json"))?;
    guard.lock()?;
    let bank = Bank::open(root)?;
    let m = authority::load(custody, &dir, &bank, &bank.lease(&ch)?, &ch)?;
    ensure!(m.request == request.digest()?, "different pending request");
    let state = component(custody, "bushel")?;
    let trust = component(&dir, "bushel-head")?;
    let mut link = Link {
        program: program.canonicalize()?,
        sha256: approved(program)?,
        order: Order::new(&bank, &m),
        form: String::new(),
        original: String::new(),
    };
    once(&state, "order.json", &link.order)?;
    once(&state, "request.json", request)?;
    let suspended = run(&link, &state, &trust, "suspend", None)?;
    ensure!(suspended.phase == "suspended", "no pending purchase");
    link.form = suspended.form.clone();
    link.original = suspended.checkpoint.clone();
    once(&dir, "bushel.json", &link)?;
    let account = Account::open(&bank, &dir, custody, &m)?;
    ensure!(account.view == suspended, "suspension readback changed");
    let (stamp, _) = bank.pin()?;
    let lease = bank.lease(&ch)?;
    ensure!(
        m == authority::load(custody, &dir, &bank, &lease, &ch)?,
        "changed custody"
    );
    let step = decision::evaluate(
        &m,
        &lease,
        (stamp, now()?),
        credit(&dir, &ch)?,
        Winner::read(&dir)?.map(|w| w.choice),
        None,
        &account.bind(true),
    )?;
    ensure!(step == Next::Ack, "purchase not ready for dispatch");
    Ok(())
}

/// Read the current owner checkpoint without exercising any pending right.
/// A local meter entry says nothing about the payment until the pinned
/// transaction is confirmed against the public bank.
pub fn inspect(root: &Path, custody: &Path) -> Result<Value> {
    let ch = channel(custody)?;
    let dir = worker(root, &ch);
    let guard = File::open(dir.join("conditional.json"))?;
    guard.lock_shared()?;
    let bank = Bank::open(root)?;
    let lease = bank.lease(&ch)?;
    let m = authority::fence(&dir, &bank, &lease, &ch)?.context("missing worker fence")?;
    let account = Account::open(&bank, &dir, custody, &m)?;
    let winner = Winner::read(&dir)?;
    let decision = match winner {
        Some(w) => {
            ensure!(w.mandate == m.id(), "different offer at restart");
            match w.choice {
                Choice::Lapsed => {
                    ensure!(account.view.result.is_none());
                    "lapsed"
                }
                Choice::Fulfilled(result) => {
                    if let Some(bound) = &account.view.result {
                        ensure!(
                            bound == &hex::encode(result),
                            "result differs from durable selection"
                        );
                    }
                    "fulfilled"
                }
            }
        }
        None => {
            ensure!(account.view.result.is_none());
            "pending"
        }
    };
    Ok(
        json!({"bushel":account.view,"choice":decision,"worker_credit":credit(&dir,&ch)?,
        "paid_ticks":lease.paid,"lease_closed":lease.closed,"refunded":lease.refunded,
        "decision_deadline":m.context.deadline,"lease_expiry":lease.expiry}),
    )
}
