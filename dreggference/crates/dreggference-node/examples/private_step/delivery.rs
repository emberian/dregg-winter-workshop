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

// No untrusted writer in either private directory. Never overwrite existing
// bytes, even on a retry after the other file was durably installed.
fn matches_existing(path: &Path, expected: &[u8]) -> Result<bool> {
    let md = match fs::symlink_metadata(path) {
        Ok(md) => md,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
    };
    if !md.is_file() || md.len() != expected.len() as u64 {
        return Err("conflicting delivery artifact".into());
    }
    let mut data = vec![0; expected.len()];
    let mut f = fs::File::open(path)?;
    f.read_exact(&mut data)?;
    if data != expected || f.read(&mut [0])? != 0 {
        return Err("conflicting delivery bytes".into());
    }
    f.sync_all()?;
    Ok(true)
}

fn install(dir: &Path, path: &Path, data: &[u8]) -> Result<()> {
    if matches_existing(path, data)? {
        fs::File::open(dir)?.sync_all()?;
        return Ok(());
    }
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(data)?;
    tmp.as_file().sync_all()?;
    if let Err(e) = tmp.persist_noclobber(path) {
        if e.error.kind() != std::io::ErrorKind::AlreadyExists || !matches_existing(path, data)? {
            return Err(e.into());
        }
    }
    fs::File::open(dir)?.sync_all()?;
    Ok(())
}

fn publish_record(dir: &Path, pin: &Path, record: &[u8; LEN]) -> Result<()> {
    let pin_dir = pin
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let path = dir.join("result.bin");
    if pin.file_name() == path.file_name() && pin_dir.canonicalize()? == dir.canonicalize()? {
        return Err("result and pin need distinct paths".into());
    }
    let digest = sha256(&[record]);
    // Check for a conflicting pin before writing a record. A matching
    // pin-only state is recoverable from older, pin-first writers.
    matches_existing(pin, &digest)?;
    install(dir, &path, record)?;
    install(pin_dir, pin, &digest)
}

pub(super) fn publish(
    dir: &Path,
    pin: &Path,
    leaf: [u8; 32],
    got: &VerifiableGenerationResult,
) -> Result<()> {
    publish_record(dir, pin, &encode(leaf, got)?)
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
    verify_pinned(path, expected_pin, reference)
}

/// Verify an isolated record against a digest the buyer kept separately.
pub(super) fn verify_pinned(
    path: &Path,
    expected_pin: [u8; 32],
    reference: &VerifiableGenerationResult,
) -> Result<()> {
    use std::os::unix::fs::OpenOptionsExt;
    let mut f = fs::File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    if !f.metadata()?.is_file() {
        return Err("expected a regular result file".into());
    }
    let mut record = [0; LEN];
    let short = match f.read_exact(&mut record) {
        Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => true,
        read => {
            read?;
            false
        }
    };
    if short || f.read(&mut [0])? != 0 || sha256(&[&record]) != expected_pin {
        return Err("wrong private result length or pin".into());
    }
    let leaf = record[8..40].try_into()?;
    if record != encode(leaf, reference)? {
        return Err("private result disagrees with pinned model replay".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recover_each_cut_and_refuse_replacement() -> Result<()> {
        let bytes = [17; LEN];
        let digest = sha256(&[&bytes]);
        for old_record in [false, true] {
            for old_pin in [false, true] {
                let dir = tempfile::tempdir()?;
                let answer = dir.path().join("result.bin");
                let pin = dir.path().join("result.pin");
                if old_record {
                    fs::write(&answer, bytes)?;
                }
                if old_pin {
                    fs::write(&pin, digest)?;
                }
                if old_record || old_pin {
                    assert!(publish_record(dir.path(), &pin, &[42; LEN]).is_err());
                    assert_eq!(answer.exists(), old_record);
                    assert_eq!(pin.exists(), old_pin);
                }
                publish_record(dir.path(), &pin, &bytes)?;
                publish_record(dir.path(), &pin, &bytes)?;
                assert_eq!(fs::read(&answer)?, bytes);
                assert_eq!(fs::read(&pin)?, digest);
            }
        }
        Ok(())
    }
    #[test]
    fn distinct_pin_destination_can_be_restored_after_failure() -> Result<()> {
        let bytes = [7; LEN];
        let dir = tempfile::tempdir()?;
        let answer = dir.path().join("result.bin");
        let authority = dir.path().join("offline");
        let pin = authority.join("answer.pin");
        assert!(publish_record(dir.path(), &answer, &bytes).is_err());
        assert!(!answer.exists());
        assert!(publish_record(dir.path(), &pin, &bytes).is_err());
        assert_eq!(fs::read(&answer)?, bytes);
        assert!(!pin.exists());
        fs::create_dir(&authority)?;
        publish_record(dir.path(), &pin, &bytes)?;
        assert_eq!(fs::read(&pin)?, sha256(&[&bytes]));
        fs::write(&answer, &bytes[..LEN - 1])?;
        assert!(publish_record(dir.path(), &pin, &bytes).is_err());
        assert_eq!(fs::read(&answer)?, bytes[..LEN - 1]);
        Ok(())
    }

    fn greedy_reference(tokens: [u32; 2]) -> VerifiableGenerationResult {
        use dreggference_node::bonsai_engine::{
            BonsaiGenerationResult, BonsaiProjStats, VerifiablePassTranscript,
        };
        let prompt = vec![760, 6511, 314];
        let mut transcript = VerifiablePassTranscript::new([5; 32], None, 0);
        let mut input = *prompt.last().unwrap();
        for (i, token) in tokens.into_iter().enumerate() {
            transcript.push_pass(prompt.len() as u64 + i as u64, input, [6; 32], [7; 32], token);
            input = token;
        }
        VerifiableGenerationResult {
            generation: BonsaiGenerationResult {
                prompt_tokens: prompt,
                generated_tokens: tokens.to_vec(),
                final_logits: Vec::new(),
                text: None,
                stats: BonsaiProjStats::default(),
                steps: Vec::new(),
            },
            token_proofs: Vec::new(),
            transcript,
        }
    }

    /// A receiver given only the record and a separately kept pin accepts
    /// the replayed answer and nothing else: wrong length, a changed lease
    /// under the original pin, and a changed prompt digest, model plan,
    /// chain tip or token under a recomputed pin all fail.
    #[test]
    fn cold_replay_accepts_only_the_pinned_record() -> Result<()> {
        let reference = greedy_reference([11751, 13]);
        let dir = tempfile::tempdir()?;
        let pin = dir.path().join("result.pin");
        publish(dir.path(), &pin, [9; 32], &reference)?;
        let answer = dir.path().join("result.bin");
        verify(&answer, &pin, &reference)?;
        let record = fs::read(&answer)?;
        let digest: [u8; 32] = fs::read(&pin)?.try_into().unwrap();
        let check = |bytes: &[u8], expected: [u8; 32]| {
            let fresh = tempfile::tempdir().unwrap();
            let path = fresh.path().join("answer");
            fs::write(&path, bytes).unwrap();
            verify_pinned(&path, expected, &reference).map_err(|e| e.to_string())
        };
        assert!(check(&record, digest).is_ok());
        for (bytes, label) in [
            (record[..LEN - 1].to_vec(), "truncated"),
            ([&record[..], b"x"].concat(), "trailing"),
        ] {
            assert_eq!(check(&bytes, digest).unwrap_err(), "wrong private result length or pin", "{label}");
        }
        let mut lease = record.clone();
        lease[8] ^= 1;
        assert_eq!(check(&lease, digest).unwrap_err(), "wrong private result length or pin");
        for offset in [40, 72, 104, 136, 140] {
            let mut changed = record.clone();
            changed[offset] ^= 1;
            assert_eq!(
                check(&changed, sha256(&[&changed])).unwrap_err(),
                "private result disagrees with pinned model replay",
                "offset {offset}"
            );
        }
        let other = greedy_reference([11751, 14]);
        let path = dir.path().join("result.bin");
        assert!(verify(&path, &pin, &other).is_err());
        Ok(())
    }

    #[test]
    fn two_writers_cannot_mix_answer_and_pin() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let pin = dir.path().join("result.pin");
        let outcomes = std::thread::scope(|scope| {
            let first = scope.spawn(|| publish_record(dir.path(), &pin, &[10; LEN]).is_ok());
            let second = scope.spawn(|| publish_record(dir.path(), &pin, &[11; LEN]).is_ok());
            (first.join().unwrap(), second.join().unwrap())
        });
        assert_ne!(outcomes.0, outcomes.1);
        let expected = if outcomes.0 { [10; LEN] } else { [11; LEN] };
        assert_eq!(fs::read(dir.path().join("result.bin"))?, expected);
        assert_eq!(fs::read(pin)?, sha256(&[&expected]));
        Ok(())
    }
}
