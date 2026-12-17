// SPDX-License-Identifier: AGPL-3.0-or-later
mod driver;
use anyhow::bail;
use dreggference_lease::{authority, capture, eth, execute, setup, unconditional, Operation};
use serde_json::json;
use std::path::Path;

fn word(arg: &str) -> anyhow::Result<eth::Word> {
    let mut bytes = [0; 32];
    hex::decode_to_slice(
        arg.strip_prefix("0x")
            .ok_or_else(|| anyhow::anyhow!("expected 0x digest"))?,
        &mut bytes,
    )?;
    Ok(bytes)
}

fn main() -> anyhow::Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if let Some((op, rest)) = args.split_first() {
        if op == "exercise" {
            return driver::run(rest);
        }
        if op == "deployment" {
            return driver::deployment(rest);
        }
    }
    let [op, base, folder, rest @ ..] = args.as_slice() else {
        bail!("resume|decide ROOT CUSTODY CAPTURE GGUF VERIFIER | recover|advance|inspect ROOT CUSTODY | select ROOT CHANNEL | relay PUBLIC_ROOT PACKAGE HASH | statement PUBLIC_ROOT CHANNEL HASH TICK PRICE_WEI | reconcile PUBLIC_ROOT ARCHIVE TRUST BUSHEL HASH | exercise BUYER WORKER GGUF VERIFIER | deployment plan|verify ...");
    };
    let dir = Path::new(folder);
    let action = match (op.as_str(), rest) {
        ("reconcile", [trust, program, tx]) => {
            println!(
                "{}",
                dreggference_lease::reconcile(
                    Path::new(base),
                    dir,
                    Path::new(trust),
                    Path::new(program),
                    &word(tx)?
                )?
            );
            return Ok(());
        }
        ("statement", [tx, tick, price]) => {
            let bank = eth::Bank::open(Path::new(base))?;
            let report = eth::statement(
                &bank,
                &word(folder)?,
                &word(tx)?,
                tick.parse()?,
                price.parse()?,
            )?;
            println!("{}", serde_json::to_string(&report)?);
            return Ok(());
        }
        ("inspect", []) => {
            println!("{}", dreggference_lease::inspect(Path::new(base), dir)?);
            return Ok(());
        }
        ("advance", []) => Operation::Advance { custody: dir },
        ("resume" | "decide", [src, model, verifier]) => Operation::Check {
            custody: dir,
            capture: Path::new(src),
            model: Path::new(model),
            verifier: Path::new(verifier),
            decide_only: op == "decide",
        },
        ("recover", []) => Operation::Recover { custody: dir },
        ("select", []) => Operation::Select { channel: folder },
        ("relay", [pin]) => Operation::Relay {
            package: dir,
            hash: word(pin)?,
        },
        _ => bail!("invalid command"),
    };
    let report = match execute(Path::new(base), action)? {
        None => json!({"recorded":true}),
        Some(s) => json!({"paid":s.tick,"receipt":eth::encode(&s.hash)}),
    };
    println!("{report}");
    Ok(())
}
