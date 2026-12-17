//! Recompute a usable token after a buyer dies with an encrypted R1 answer
//! unread. This does not certify that the remote worker delivered the answer.
//! The independently retained prompt digest and pinned GGUF govern the result.
#[path = "../src/market/private_prompt.rs"]
#[allow(dead_code)]
mod private_prompt;

use dreggference_node::{
    bonsai_engine::{
        BonsaiProjStats, BonsaiProjectionBackend, BonsaiPtq1Weight,
        VerifiableTokenMode, generate_greedy_verifiable,
    },
    gguf_import::ScaleQuantMode,
    inference::InferenceError,
    paid_service::{PaidModel, config},
    verifiable_math::stapled_prompt_digest_for_tokens,
};
use std::{env, path::PathBuf};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const MODE: ScaleQuantMode = ScaleQuantMode::ColMaxNorm7;

#[derive(Default)]
struct LocalQuant {
    stats: BonsaiProjStats,
}

impl BonsaiProjectionBackend for LocalQuant {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> std::result::Result<(), InferenceError> {
        Ok(())
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> std::result::Result<Vec<f32>, InferenceError> {
        let out = weight.apply_col_quant_rows(x_rot, rows, MODE, 10)?;
        self.stats.projections += 1;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

fn pin(s: &str) -> Result<[u8; 32]> {
    if s.len() != 64 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("expected independently retained 32-byte prompt digest".into());
    }
    let mut out = [0; 32];
    for (i, dst) in out.iter_mut().enumerate() {
        *dst = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16)?;
    }
    if out == [0; 32] {
        return Err("zero prompt digest".into());
    }
    Ok(out)
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let prompt_path = PathBuf::from(
        args.next()
            .ok_or("usage: recover_local_buyer PROMPT PIN [--ids]")?,
    );
    let expected = pin(args
        .next()
        .ok_or("missing original prompt pin")?
        .to_str()
        .ok_or("non-UTF8 pin")?)?;
    let ids = match args.next() {
        None => false,
        Some(s) if s == "--ids" => true,
        _ => return Err("usage: recover_local_buyer PROMPT PIN [--ids]".into()),
    };
    if args.next().is_some() {
        return Err("trailing argument".into());
    }
    let model_path = PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").ok_or("missing GGUF path")?);
    let model = PaidModel::load(&model_path)?.into_weights();
    let prompt = private_prompt::prompt(&model, &prompt_path, ids)?;
    if stapled_prompt_digest_for_tokens(&prompt) != expected {
        return Err("prompt differs from independently retained original".into());
    }
    let result = generate_greedy_verifiable(
        &model,
        &mut LocalQuant::default(),
        &prompt,
        2,
        &config(),
        Some((MODE, 10)),
        VerifiableTokenMode::ChunkBuf,
    )?;
    result.transcript.verify()?;
    let tokens = result.generation.generated_tokens;
    let text = private_prompt::decode(&model, &tokens)?;
    println!(
        "{}",
        serde_json::json!({
            "provenance": "local_recomputed",
            "remote_verified": false,
            "paid": false,
            "tokens": tokens,
            "text": std::str::from_utf8(&text)?,
            "projections": result.generation.stats.projections
        })
    );
    Ok(())
}
