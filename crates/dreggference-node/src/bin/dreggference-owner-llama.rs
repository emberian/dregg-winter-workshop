// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Owner-side tokenization and generation. Workers never start this frontend.
use dreggference_node::inference::{
    InferenceBackend, InferenceRequest, SubprocessBridgeBackend, SubprocessMode,
};
use dreggference_wire::protocol::JobMode;
use std::{
    io::{Read, Write},
    path::PathBuf,
};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [llama, model, hook, tokens] = args.as_slice() else {
        return Err("usage: dreggference-owner-llama LLAMA_BIN MODEL.gguf HOOK_LIBRARY TOKEN_COUNT < prompt".into());
    };
    let max_tokens = tokens
        .to_str()
        .ok_or("invalid token count")?
        .parse::<u32>()?;
    if max_tokens == 0 {
        return Err("token count must be positive".into());
    }
    let mut backend = SubprocessBridgeBackend::llama_dark_pouw(
        PathBuf::from(llama),
        PathBuf::from(model),
        max_tokens,
    );
    backend.mode = SubprocessMode::LlamaDarkPouw {
        max_tokens,
        hook_lib: Some(PathBuf::from(hook)),
        dpw_scheme: Some(std::env::var("DREGG_OWNER_SCHEME").unwrap_or_else(|_| "lpn".into())),
        dpw_layers: None,
    };
    let mut prompt = Vec::new();
    std::io::stdin().read_to_end(&mut prompt)?;
    let out = backend.infer(&InferenceRequest {
        job_id: 0,
        model_id: 0,
        mode: JobMode::Optimistic,
        prompt,
        model_ptq1_root: [0; 32],
    })?;
    std::io::stdout().write_all(&out.completion)?;
    Ok(())
}
