// SPDX-License-Identifier: Apache-2.0 OR MIT
mod driver;
use anyhow::bail;
use dreggference_lease::{authority, capture, eth, execute, setup, unconditional, Operation};
use serde_json::json;
use std::path::Path;

fn main() -> anyhow::Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if let Some((op, rest)) = args.split_first() {
        if op == "exercise" {
            return driver::run(rest);
        }
    }
    let [op, base, folder, rest @ ..] = args.as_slice() else {
        bail!("resume|decide ROOT CUSTODY CAPTURE GGUF VERIFIER | recover ROOT CUSTODY GGUF VERIFIER | select ROOT CHANNEL | relay PUBLIC_ROOT PACKAGE HASH | exercise BUYER WORKER GGUF VERIFIER");
    };
    let dir = Path::new(folder);
    let action = match (op.as_str(), rest) {
        ("resume" | "decide", [src, model, verifier]) => Operation::Check {
            custody: dir,
            capture: Path::new(src),
            model: Path::new(model),
            verifier: Path::new(verifier),
            decide_only: op == "decide",
        },
        ("recover", [model, verifier]) => Operation::Check {
            custody: dir,
            capture: dir,
            model: Path::new(model),
            verifier: Path::new(verifier),
            decide_only: false,
        },
        ("select", []) => Operation::Select { channel: folder },
        ("relay", [pin]) => {
            let mut hash = [0; 32];
            hex::decode_to_slice(
                pin.strip_prefix("0x")
                    .ok_or_else(|| anyhow::anyhow!("invalid pin"))?,
                &mut hash,
            )?;
            Operation::Relay { package: dir, hash }
        }
        _ => bail!("invalid command"),
    };
    let report = match execute(Path::new(base), action)? {
        None => json!({"recorded":true}),
        Some(s) => json!({"paid":s.tick,"receipt":eth::encode(&s.hash)}),
    };
    println!("{report}");
    Ok(())
}
