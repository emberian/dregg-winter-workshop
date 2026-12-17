//! One byte alphabet and input policy for both native buyers.
use dreggference_node::bonsai_engine::BonsaiGgufModel;
use std::{fs, io::Read, os::unix::fs::OpenOptionsExt, path::Path};
use zeroize::Zeroizing;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// The GGUF uses the GPT-2 byte alphabet. Map bytes before calling its
// longest-vocabulary matcher so UTF-8 survives byte fallback. Exact
// tokenizations from another tokenizer can use --ids instead.
pub(super) fn alphabet() -> [char; 256] {
    let mut next = 256;
    std::array::from_fn(|b| match b {
        33..=126 | 161..=172 | 174..=255 => b as u8 as char,
        _ => {
            next += 1;
            char::from_u32(next - 1).unwrap()
        }
    })
}

pub(super) fn decode(model: &BonsaiGgufModel, tokens: &[u32]) -> Result<Vec<u8>> {
    let table = alphabet();
    let vocab = model.tokenizer_tokens.as_ref().ok_or("missing tokenizer")?;
    let mut out = Vec::new();
    for &id in tokens {
        for c in vocab.get(id as usize).ok_or("unknown token")?.chars() {
            out.push(
                table
                    .iter()
                    .position(|&x| x == c)
                    .ok_or("unknown byte token")? as u8,
            );
        }
    }
    Ok(out)
}

pub(super) fn prompt(model: &BonsaiGgufModel, path: &Path, ids: bool) -> Result<Vec<u32>> {
    let f = fs::File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    if !f.metadata()?.is_file() {
        return Err("expected a local prompt file".into());
    }
    read_prompt(model, f, ids)
}

pub(super) fn read_prompt(model: &BonsaiGgufModel, f: impl Read, ids: bool) -> Result<Vec<u32>> {
    let mut bytes = Zeroizing::new(Vec::new());
    f.take(16_385).read_to_end(&mut bytes)?;
    if bytes.is_empty() || bytes.len() > 16_384 {
        return Err("expected a nonempty prompt file up to 16 KiB".into());
    }
    let tokens = if ids {
        serde_json::from_slice::<Vec<u32>>(&bytes)
            .map_err(|_| "expected a JSON array of token IDs")?
    } else {
        std::str::from_utf8(&bytes).map_err(|_| "expected UTF-8 prompt text")?;
        let table = alphabet();
        let text: String = bytes.iter().map(|&b| table[b as usize]).collect();
        let tokens = model.tokenize_text(&text);
        if decode(model, &tokens)? != *bytes {
            return Err("prompt failed tokenizer round trip, supply exact IDs with --ids".into());
        }
        tokens
    };
    validate(model, &tokens)?;
    Ok(tokens)
}

fn validate(model: &BonsaiGgufModel, tokens: &[u32]) -> Result<()> {
    if !(1..=256).contains(&tokens.len())
        || tokens
            .iter()
            .any(|&id| id as usize >= model.config.vocab_size)
    {
        return Err("expected 1 to 256 tokens in the pinned vocabulary".into());
    }
    Ok(())
}

// Private order state. A fresh salt prevents cross-order comparisons of
// public commitments for the same short prompt. Keep this whole file private.
const MAGIC: &[u8; 8] = b"DRGREQ01";

pub(super) fn encode(tokens: &[u32], salt: [u8; 32]) -> Zeroizing<Vec<u8>> {
    let mut wire = Zeroizing::new(Vec::with_capacity(40 + 4 * tokens.len()));
    wire.extend_from_slice(MAGIC);
    wire.extend_from_slice(&salt);
    for token in tokens {
        wire.extend_from_slice(&token.to_le_bytes());
    }
    wire
}

pub(super) fn tag(bytes: &[u8]) -> String {
    let digest = dreggference_wire::receipt::sha256(&[b"bonsai/greedy-private-request/v1", bytes]);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

pub(super) fn reopen(model: &BonsaiGgufModel, path: &Path) -> Result<(Vec<u32>, String)> {
    let f = fs::File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    if !f.metadata()?.is_file() {
        return Err("invalid request file".into());
    }
    let mut bytes = Zeroizing::new(Vec::new());
    f.take(40 + 256 * 4 + 1).read_to_end(&mut bytes)?;
    if !bytes.starts_with(MAGIC) || bytes.len() < 44 || bytes.len() % 4 != 0 {
        return Err("invalid private token record".into());
    }
    let tokens: Vec<_> = bytes[40..]
        .chunks_exact(4)
        .map(|x| u32::from_le_bytes(x.try_into().unwrap()))
        .collect();
    validate(model, &tokens)?;
    Ok((tokens, tag(&bytes)))
}
