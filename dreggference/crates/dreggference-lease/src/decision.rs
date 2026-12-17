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
    Wait,
    Refuse,
    Commit(Choice),
    Deliver,
    Collect,
    Receipt,
    Prior,
    PriorReceipt,
}

pub fn evaluate(
    m: &Mandate,
    lease: &Lease,
    clock: (u64, u64),
    credit: u64,
    saved: Option<Choice>,
    cert: Option<&Checked>,
) -> Result<Next> {
    let path = env::var_os("DWW_LEASE_DECISION")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(concat!(env!("OUT_DIR"), "/decision")));
    // Compiled and installed by the local administrator. Fail closed if
    // the companion was changed since this version of the host was built.
    ensure!(
        hex::encode(Sha256::digest(fs::read(&path)?)) == env!("DECISION_DIGEST"),
        "different Lean decision executable"
    );
    let mut cmd = Command::new(path);
    cmd.env_clear().args([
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
        cmd.args([
            hex::encode(c.grant),
            hex::encode(c.request),
            c.seq.to_string(),
            c.observed.to_string(),
            hex::encode(c.result),
        ]);
    }
    let reply = cmd.output()?;
    ensure!(reply.status.success(), "Lean rejected decision input");
    Ok(match reply.stdout.as_slice() {
        b"refuse\n" => Next::Refuse,
        b"wait\n" => Next::Wait,
        b"release\n" => Next::Commit(Choice::Fulfilled(
            cert.ok_or_else(|| anyhow::anyhow!("no answer"))?.result,
        )),
        b"lapse\n" => Next::Commit(Choice::Lapsed),
        b"deliver\n" => Next::Deliver,
        b"collect\n" => Next::Collect,
        b"receipt\n" => Next::Receipt,
        b"prior\n" => Next::Prior,
        b"prior-receipt\n" => Next::PriorReceipt,
        _ => bail!("unexpected decision"),
    })
}
