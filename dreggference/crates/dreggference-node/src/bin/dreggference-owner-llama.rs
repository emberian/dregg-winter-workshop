// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-side `llama-dark-pouw` frontend (`Everyday80` default, `--security 128` opt-in via env).

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();

use dreggference_node::inference::{LlamaDarkPouwBridge, SecurityTier};
use std::io::{Read, Write};
use std::path::PathBuf;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [llama, model, hook, tokens] = args.as_slice() else {
        return Err(
            "usage: dreggference-owner-llama LLAMA_BIN MODEL.gguf HOOK_LIBRARY TOKEN_COUNT < prompt"
                .into(),
        );
    };
    let max_tokens = tokens
        .to_str()
        .ok_or("invalid token count")?
        .parse::<u32>()?;
    if max_tokens == 0 {
        return Err("token count must be positive".into());
    }
    let mut bridge = LlamaDarkPouwBridge::new(llama, model, hook, max_tokens);
    if let Ok(sec) = std::env::var("DREGG_SECURITY") {
        bridge.security = SecurityTier::parse_bits(sec.parse()?)?;
    }
    if let Ok(scheme) = std::env::var("DREGG_OWNER_SCHEME") {
        bridge.dpw_scheme = scheme;
    }
    let mut prompt = Vec::new();
    std::io::stdin().read_to_end(&mut prompt)?;
    let completion = bridge.generate(&prompt)?;
    std::io::stdout().write_all(&completion)?;
    Ok(())
}
