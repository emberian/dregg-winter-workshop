//! Buyer-only replay record for this example's fixed two-token greedy request.
//! Retain the pin separately. Replay establishes the answer but cannot attest
//! who computed it, establish confidentiality or authorize payment.
use dreggference_node::{
    bonsai_engine::VerifiableGenerationResult, verifiable_math::stapled_prompt_digest_for_tokens,
};
use dreggference_wire::receipt::sha256;
use std::{
    fs,
    io::{Read, Write},
    path::Path,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const LEN: usize = 8 + 4 * 32 + 2 * 4;

fn encode(leaf: [u8; 32], result: &VerifiableGenerationResult) -> Result<[u8; LEN]> {
    let t = &result.transcript;
    let g = &result.generation;
    if leaf == [0; 32]
        || t.temperature_q16 != 0
        || t.sampling_seed.is_some()
        || t.passes.len() != 2
        || g.generated_tokens.len() != 2
        || !t
            .passes
            .iter()
            .map(|p| p.token_id)
            .eq(g.generated_tokens.iter().copied())
    {
        return Err("invalid greedy continuation".into());
    }
    let mut record = [0; LEN];
    let mut dst = &mut record[..];
    dst.write_all(b"DRGBUY01")?;
    dst.write_all(&leaf)?;
    dst.write_all(&stapled_prompt_digest_for_tokens(&g.prompt_tokens))?;
    dst.write_all(&t.model_plan_digest)?;
    dst.write_all(&t.verify()?)?;
    for id in &g.generated_tokens {
        dst.write_all(&id.to_le_bytes())?;
    }
    Ok(record)
}

pub(super) fn publish(dir: &Path, leaf: [u8; 32], got: &VerifiableGenerationResult) -> Result<()> {
    let record = encode(leaf, got)?;
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(&record)?;
    tmp.as_file().sync_all()?;
    let mut pin = tempfile::NamedTempFile::new_in(dir)?;
    pin.write_all(&sha256(&[&record]))?;
    pin.as_file().sync_all()?;
    pin.persist_noclobber(dir.join("result.pin"))?;
    tmp.persist_noclobber(dir.join("result.bin"))?;
    fs::File::open(dir)?.sync_all()?;
    Ok(())
}

pub(super) fn verify(
    path: &Path,
    pin: &Path,
    reference: &VerifiableGenerationResult,
) -> Result<()> {
    let mut authority = fs::File::open(pin)?;
    let mut expected_pin = [0; 32];
    authority.read_exact(&mut expected_pin)?;
    if authority.read(&mut [0])? != 0 {
        return Err("invalid result pin length".into());
    }
    let mut f = fs::File::open(path)?;
    let mut record = [0; LEN];
    f.read_exact(&mut record)?;
    if f.read(&mut [0])? != 0 || sha256(&[&record]) != expected_pin {
        return Err("wrong private result length or pin".into());
    }
    let leaf = record[8..40].try_into()?;
    if record != encode(leaf, reference)? {
        return Err("private result disagrees with pinned model replay".into());
    }
    Ok(())
}
