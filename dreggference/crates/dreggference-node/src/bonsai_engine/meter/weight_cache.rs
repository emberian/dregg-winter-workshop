//! Optional, disposable public preprocessing. Only canonical tier-one rows
//! survive. All masks and scales come from the locally authenticated model.
use super::super::{
    build_weight_cache, engine_err, BonsaiPtq1Weight, InferenceError, SharedStapledWeightCache,
};
use std::{
    fs::File,
    io::{self, Read, Write},
    path::Path,
};

const MAGIC: &[u8; 8] = b"DRGAKR01";
// The pinned 97 projections need about 23.5 MB. Bound disk reads even
// before parsing. An uncacheable model can still use the cold path.
const MAX_BYTES: u64 = 64 << 20;

fn restore(
    weights: &[&BonsaiPtq1Weight],
    bytes: &[u8],
    expected: [u8; 32],
) -> Result<SharedStapledWeightCache, InferenceError> {
    let input = bytes
        .strip_prefix(MAGIC)
        .ok_or_else(|| engine_err("wrong cache format"))?;
    let (map, root, n) = build_weight_cache(weights, Some(input))?;
    if root != expected || map.len() != n {
        return Err(engine_err("cached weights do not match registration"));
    }
    Ok(map)
}

fn save(
    weights: &[&BonsaiPtq1Weight],
    map: &SharedStapledWeightCache,
    path: &Path,
) -> std::io::Result<()> {
    let mut temp = tempfile::NamedTempFile::new_in(path.parent().unwrap_or(Path::new(".")))?;
    temp.write_all(MAGIC)?;
    let mut bytes = Vec::new();
    let mut total = MAGIC.len() as u64;
    for w in weights {
        bytes.clear();
        map[&w.name]
            .0
            .append_outerlab_rows(&mut bytes)
            .map_err(|e| std::io::Error::other(e.to_string()))?;
        total += bytes.len() as u64;
        if total > MAX_BYTES {
            return Err(std::io::Error::other("model exceeds row cache bound"));
        }
        temp.write_all(&bytes)?;
    }
    temp.as_file().sync_all()?;
    temp.persist(path)?;
    Ok(())
}

/// Distinguish a complete but invalid snapshot from failed storage.
/// A transient read error must never trigger a cold rebuild or replace
/// a possibly valid file. Read::read_to_end retries Interrupted internally.
pub(super) fn load_or_build(
    weights: &[&BonsaiPtq1Weight],
    expected: [u8; 32],
    opened: io::Result<impl Read>,
) -> Result<(SharedStapledWeightCache, bool), InferenceError> {
    let failed = |e: io::Error| {
        let message = format!(
            "worker row cache read failed ({:?}), retry without replacing cache",
            e.kind()
        );
        eprintln!("{message}");
        engine_err(message)
    };
    match opened {
        Ok(reader) => {
            let mut bytes = Vec::new();
            reader
                .take(MAX_BYTES + 1)
                .read_to_end(&mut bytes)
                .map_err(failed)?;
            if bytes.len() as u64 <= MAX_BYTES {
                if let Ok(candidate) = restore(weights, &bytes, expected) {
                    eprintln!(
                        "Restored and checked {} B of worker preprocessing",
                        bytes.len()
                    );
                    return Ok((candidate, false));
                }
            }
            eprintln!("Worker row cache mismatched. Rebuilding from local weights.");
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(failed(e)),
    }
    let (cache, root, n) = build_weight_cache(weights, None)?;
    if root != expected || n != cache.len() {
        return Err(engine_err("worker weights do not match registration"));
    }
    Ok((cache, true))
}

pub(super) fn checkpoint(
    weights: &[&BonsaiPtq1Weight],
    cache: &SharedStapledWeightCache,
    path: &Path,
) {
    if let Err(e) = save(weights, cache, path) {
        eprintln!("Worker checkpoint skipped: {e}");
    }
}

pub(super) fn prepare(
    weights: &[&BonsaiPtq1Weight],
    expected: [u8; 32],
    path: &Path,
) -> Result<SharedStapledWeightCache, InferenceError> {
    let (cache, rebuilt) = load_or_build(weights, expected, File::open(path))?;
    if rebuilt {
        checkpoint(weights, &cache, path);
    }
    Ok(cache)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::fixtures::synth_bonsai_model;

    #[test]
    fn row_cache_io_failure_never_rebuilds_or_replaces() {
        struct Fault {
            file: File,
            step: usize,
            fail: bool,
        }
        impl Read for Fault {
            fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
                self.step += 1;
                match self.step {
                    1 => Err(io::ErrorKind::Interrupted.into()),
                    2 => {
                        let n = 8.min(out.len());
                        self.file.read(&mut out[..n])
                    }
                    3 if self.fail => Err(io::ErrorKind::TimedOut.into()),
                    _ => self.file.read(out),
                }
            }
        }
        let model = synth_bonsai_model(false, &mut 0x5789);
        let weights = model.worker_weights(false, true);
        let (cache, root, _) = build_weight_cache(&weights, None).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("weights");
        save(&weights, &cache, &path).unwrap();
        let bytes = std::fs::read(&path).unwrap();
        let read = |fail| {
            load_or_build(
                &weights,
                root,
                Ok(Fault {
                    file: File::open(&path).unwrap(),
                    step: 0,
                    fail,
                }),
            )
        };
        assert!(read(true).is_err());
        assert!(!read(false).unwrap().1);
        assert!(load_or_build(
            &weights,
            root,
            Err::<File, _>(io::ErrorKind::PermissionDenied.into())
        )
        .is_err());
        assert_eq!(std::fs::read(path).unwrap(), bytes);
    }

    #[test]
    fn only_registered_rows_are_reusable() {
        let model = synth_bonsai_model(false, &mut 0x5789);
        let weights = model.worker_weights(false, true);
        let (cache, root, _) = build_weight_cache(&weights, None).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("weights");
        save(&weights, &cache, &path).unwrap();
        let bytes = std::fs::read(&path).unwrap();
        assert!(restore(&weights, &bytes, [0; 32]).is_err());
        assert!(restore(&weights, &bytes[..bytes.len() - 1], root).is_err());
        let mut bad = bytes.clone();
        bad.push(0);
        assert!(restore(&weights, &bad, root).is_err());
        bad.pop();
        bad[8] ^= 1;
        assert!(restore(&weights, &bad, root).is_err());
        let warm = restore(&weights, &bytes, root).unwrap();
        for weight in &weights {
            assert_eq!(cache[&weight.name].1, warm[&weight.name].1);
        }
        eprintln!("{} projections, {} B cached", warm.len(), bytes.len());
        std::fs::write(&path, bad).unwrap();
        prepare(&weights, root, &path).unwrap();
        assert_eq!(std::fs::read(path).unwrap(), bytes);
    }
}
