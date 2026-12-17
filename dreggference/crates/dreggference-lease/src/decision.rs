// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The only evaluator of the conditional policy is the compiled Lean function.
//! Pass public observations and digests, never voucher or signing material.
use crate::{
    authority::Mandate,
    eth::{Lease, Word},
};
use anyhow::{bail, ensure, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf, process::Command};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Choice {
    Fulfilled(Word),
    Lapsed,
}

pub struct Checked {
    pub grant: Word,
    pub request: Word,
    pub seq: u64,
    pub observed: u64,
    pub result: Word,
}

#[derive(Debug, PartialEq)]
pub enum Next {
    Ack,
    Park,
    Charge,
    Wait,
    Refuse,
    Commit(Choice),
    Deliver,
    Collect,
    Receipt,
    Prior,
    PriorReceipt,
}

pub(crate) fn invoke(args: &[String]) -> Result<String> {
    let path = env::var_os("DWW_LEASE_DECISION")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(concat!(env!("OUT_DIR"), "/decision")));
    // Compiled and installed by the local administrator. Fail closed if
    // the companion was changed since this version of the host was built.
    ensure!(
        hex::encode(Sha256::digest(fs::read(&path)?)) == env!("DECISION_DIGEST"),
        "different Lean decision executable"
    );
    let reply = Command::new(&path).env_clear().args(args).output()?;
    ensure!(reply.status.success(), "Lean rejected decision input");
    let output = String::from_utf8(reply.stdout)?;
    let line = output
        .strip_suffix('\n')
        .ok_or_else(|| anyhow::anyhow!("incomplete Lean verdict"))?;
    ensure!(!line.contains(['\r', '\n']), "unexpected Lean output");
    Ok(line.to_owned())
}

pub fn evaluate(
    m: &Mandate,
    lease: &Lease,
    clock: (u64, u64),
    credit: u64,
    saved: Option<Choice>,
    cert: Option<&Checked>,
    binding: &[String; 9],
) -> Result<Next> {
    let mut args = vec!["charged".to_owned()];
    args.extend_from_slice(binding);
    args.extend([
        hex::encode(m.id()),
        hex::encode(m.request),
        m.tick.to_string(),
        lease.ticks.to_string(),
        m.context.deadline.to_string(),
        lease.expiry.to_string(),
        clock.0.to_string(),
        clock.1.to_string(),
        credit.to_string(),
        if lease.closed {
            lease.paid.to_string()
        } else {
            "-".to_owned()
        },
        match saved {
            None => "-".to_owned(),
            Some(Choice::Lapsed) => "lapsed".to_owned(),
            Some(Choice::Fulfilled(result)) => hex::encode(result),
        },
    ]);
    if let Some(c) = cert {
        args.extend([
            hex::encode(c.grant),
            hex::encode(c.request),
            c.seq.to_string(),
            c.observed.to_string(),
            hex::encode(c.result),
        ]);
    }
    Ok(match invoke(&args)?.as_str() {
        "ack" => Next::Ack,
        "park" => Next::Park,
        "charge" => Next::Charge,
        "refuse" => Next::Refuse,
        "wait" => Next::Wait,
        "release" => Next::Commit(Choice::Fulfilled(
            cert.ok_or_else(|| anyhow::anyhow!("no answer"))?.result,
        )),
        "lapse" => Next::Commit(Choice::Lapsed),
        "deliver" => Next::Deliver,
        "collect" => Next::Collect,
        "receipt" => Next::Receipt,
        "prior" => Next::Prior,
        "prior-receipt" => Next::PriorReceipt,
        _ => bail!("unexpected decision"),
    })
}
