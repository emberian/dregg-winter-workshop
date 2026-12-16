//! Local dispersal of public .zolean bytes. A sample checks the local encoding.
//! It says nothing about whether independent peers are serving these shards.
use dsig_binfield::{
    BinTranscript, GF2_64,
    zoda::{
        TensorZodaPlan, ZODA_COMMITMENT_BYTES, ZodaProverState, ZodaSecurityTarget, commit_zoda,
        reconstruct_from_rows, sample_zoda_das, verify_zoda_sample,
    },
};
use dsig_realcrypto::sha256::sha256;
use std::{fs, io::Read, path::Path};

const VERSION: &[u8] = b"panzk/zolean-da/v1";
const MAX_BYTES: usize = 8 << 20;
const SHARDS: usize = 4;
const DIGESTS: usize = VERSION.len() + 8 + ZODA_COMMITMENT_BYTES;
const MANIFEST_BYTES: usize = DIGESTS + SHARDS * 32;

fn plan(len: usize) -> Result<TensorZodaPlan, String> {
    if len > MAX_BYTES {
        return Err("DA payload exceeds 8 MiB".into());
    }
    // Fixed 16-row interpolation, even for large files. The general-code
    // sampling radius requires at least four columns.
    let cols = len.div_ceil(16 * 8).max(4).next_power_of_two();
    TensorZodaPlan::new(4, cols.ilog2() as usize, 1, 1, ZodaSecurityTarget::Das80)
        .map_err(|e| format!("DA plan failed: {e:?}"))
}

fn words(bytes: &[u8]) -> impl Iterator<Item = GF2_64> + '_ {
    bytes
        .chunks_exact(8)
        .map(|w| GF2_64(u64::from_le_bytes(w.try_into().unwrap())))
}

struct Encoding {
    state: ZodaProverState,
    manifest: Vec<u8>,
    shards: [Vec<u8>; SHARDS],
}

fn encode(bytes: &[u8]) -> Result<Encoding, String> {
    let plan = plan(bytes.len())?;
    let mut padded = bytes.to_vec();
    padded.resize(plan.total_data_words() * 8, 0);
    let data: Vec<_> = words(&padded).collect();
    let (commitment, state) =
        commit_zoda(&plan, &data).map_err(|e| format!("DA commitment failed: {e:?}"))?;
    let mut manifest = Vec::with_capacity(MANIFEST_BYTES);
    manifest.extend(VERSION);
    manifest.extend((bytes.len() as u64).to_le_bytes());
    manifest.extend(commitment.to_bytes());
    let per_shard = plan.encoded_rows() / SHARDS;
    let shards = std::array::from_fn(|i| {
        let shard: Vec<_> = (i * per_shard..(i + 1) * per_shard)
            .flat_map(|row| state.x_row(row))
            .flat_map(|word| word.0.to_le_bytes())
            .collect();
        manifest.extend(sha256(&shard));
        shard
    });
    Ok(Encoding {
        state,
        manifest,
        shards,
    })
}

fn hex(id: [u8; 32]) -> String {
    id.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn store(repo: &Path, bytes: &[u8]) -> Result<[u8; 32], String> {
    let encoded = encode(bytes)?;
    let id = sha256(&encoded.manifest);
    let name = hex(id);
    for (i, shard) in encoded.shards.iter().enumerate() {
        super::put(&repo.join(format!("shard-{i}")).join(&name), shard)?;
    }
    super::put(&repo.join("da").join(&name), &encoded.manifest)?;
    Ok(id)
}

fn read_exact_file(path: &Path, len: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::with_capacity(len);
    fs::File::open(path)
        .and_then(|file| file.take(len as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("reading {}: {e}", path.display()))?;
    if bytes.len() != len {
        return Err(format!("wrong DA file size at {}", path.display()));
    }
    Ok(bytes)
}

pub fn recover(repo: &Path, id: [u8; 32]) -> Result<Vec<u8>, String> {
    recover_from(&[repo], id)
}

pub fn recover_with_cache(repo: &Path, cache: &Path, id: [u8; 32]) -> Result<Vec<u8>, String> {
    recover_from(&[repo, cache], id)
}

fn recover_from(stores: &[&Path], id: [u8; 32]) -> Result<Vec<u8>, String> {
    let repo = stores[0];
    let name = hex(id);
    let manifest = read_exact_file(&repo.join("da").join(&name), MANIFEST_BYTES)?;
    if sha256(&manifest) != id {
        return Err("invalid DA manifest ID".into());
    }
    reconstruct(&manifest, |i, len| {
        let path = Path::new(&format!("shard-{i}")).join(&name);
        stores
            .iter()
            .filter_map(move |store| read_exact_file(&store.join(&path), len).ok())
    })
}

fn reconstruct<I: IntoIterator<Item = Vec<u8>>>(
    manifest: &[u8],
    mut fetch: impl FnMut(usize, usize) -> I,
) -> Result<Vec<u8>, String> {
    if manifest.len() != MANIFEST_BYTES || !manifest.starts_with(VERSION) {
        return Err("invalid DA manifest".into());
    }
    let raw = &manifest[VERSION.len()..VERSION.len() + 8];
    let len = usize::try_from(u64::from_le_bytes(raw.try_into().unwrap()))
        .map_err(|_| "invalid DA length")?;
    let plan = plan(len)?;
    let per_shard = plan.encoded_rows() / SHARDS;
    let width = plan.cols() * 8;
    let mut rows = Vec::with_capacity(plan.rows());
    for (i, digest) in manifest[DIGESTS..].chunks_exact(32).enumerate() {
        let len = per_shard * width;
        let Some(shard) = fetch(i, len)
            .into_iter()
            .find(|s| s.len() == len && sha256(s) == digest)
        else {
            continue;
        };
        for (j, row) in shard.chunks_exact(width).enumerate() {
            rows.push((i * per_shard + j, words(row).collect()));
        }
        if rows.len() == plan.rows() {
            break;
        }
    }
    if rows.len() < plan.rows() {
        return Err("DA recovery needs two valid shards".into());
    }
    let data = reconstruct_from_rows(&plan, &rows)
        .map_err(|e| format!("DA reconstruction failed: {e:?}"))?;
    let mut bytes: Vec<_> = data.iter().flat_map(|word| word.0.to_le_bytes()).collect();
    if bytes.len() != plan.total_data_words() * 8 || bytes[len..].iter().any(|&b| b != 0) {
        return Err("invalid DA data size or padding".into());
    }
    bytes.truncate(len);
    // Check all three roots and even the missing shards' digests.
    if encode(&bytes)?.manifest != manifest {
        return Err("DA reconstruction does not match manifest".into());
    }
    Ok(bytes)
}

/// The low nibble selects groups sent here, the high nibble groups retained
/// by the receiver. The plan always uses two distinct authenticated groups.
pub fn delta(cache: &Path, bytes: &[u8]) -> Result<Vec<u8>, String> {
    let Encoding {
        mut manifest,
        shards,
        ..
    } = encode(bytes)?;
    let name = hex(sha256(&manifest));
    let mut retained = 0u8;
    let mut sent = 0u8;
    for (i, group) in shards.iter().enumerate() {
        let path = cache.join(format!("shard-{i}")).join(&name);
        if read_exact_file(&path, group.len()).is_ok_and(|data| data == *group) {
            retained |= 1 << i;
            if retained.count_ones() == 2 {
                break;
            }
        }
    }
    for i in 0..SHARDS {
        if (retained | sent).count_ones() == 2 {
            break;
        }
        sent |= (1 << i) & !retained;
    }
    manifest.push((retained << 4) | sent);
    for (i, group) in shards.iter().enumerate() {
        if sent & (1 << i) != 0 {
            manifest.extend(group);
        }
    }
    Ok(manifest)
}

pub fn apply_delta(cache: &Path, data: &[u8]) -> Result<Vec<u8>, String> {
    let (manifest, rest) = data
        .split_at_checked(MANIFEST_BYTES)
        .ok_or("short manifest")?;
    let (&mask, mut payload) = rest.split_first().ok_or("missing group mask")?;
    let sent = mask & 15;
    let retained = mask >> 4;
    if mask.count_ones() != 2 || sent & retained != 0 {
        return Err("expected two distinct groups".into());
    }
    let name = hex(sha256(manifest));
    let bytes = reconstruct(manifest, |i, len| {
        if retained & (1 << i) != 0 {
            read_exact_file(&cache.join(format!("shard-{i}")).join(&name), len).ok()
        } else if sent & (1 << i) != 0 {
            let (group, rest) = payload.split_at_checked(len)?;
            payload = rest;
            Some(group.to_vec())
        } else {
            None
        }
    })?;
    if !payload.is_empty() {
        return Err("trailing group data".into());
    }
    Ok(bytes)
}

pub fn audit(bytes: &[u8], id: [u8; 32]) -> Result<usize, String> {
    let Encoding {
        state, manifest, ..
    } = encode(bytes)?;
    if sha256(&manifest) != id {
        return Err("DA payload does not match ID".into());
    }
    let transcript = || {
        let mut t = BinTranscript::new(VERSION);
        t.absorb_header(b"da-id", &id);
        t
    };
    let (proof, eval) = sample_zoda_das(&state, &mut transcript())
        .map_err(|e| format!("DA sampling failed: {e:?}"))?;
    let verified = verify_zoda_sample(state.plan(), state.commitment(), &proof, &mut transcript())
        .map_err(|e| format!("DA sample verification failed: {e:?}"))?;
    if verified != eval {
        return Err("DA sample evaluation mismatch".into());
    }
    Ok(proof.byte_len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn every_subset_with_missing_or_corrupt_shards() {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let repo = std::env::temp_dir().join(format!("zolean-da-{}-{nonce}", std::process::id()));
        fs::create_dir(&repo).unwrap();
        let bytes: Vec<_> = (0..1027).map(|i| (i * 31 + i / 13) as u8).collect();
        let id = store(&repo, &bytes).unwrap();
        let name = hex(id);
        let path = |i| repo.join(format!("shard-{i}")).join(&name);
        let shards: Vec<_> = (0..SHARDS).map(|i| fs::read(path(i)).unwrap()).collect();
        for corrupt in [false, true] {
            for mask in 0usize..1 << SHARDS {
                for (i, shard) in shards.iter().enumerate() {
                    if mask & (1 << i) != 0 {
                        fs::write(path(i), shard).unwrap();
                    } else if corrupt {
                        let mut damaged = shard.clone();
                        damaged[0] ^= 1;
                        fs::write(path(i), damaged).unwrap();
                    } else if path(i).exists() {
                        fs::remove_file(path(i)).unwrap();
                    }
                }
                let patch = delta(&repo, &bytes).unwrap();
                let missing = 2usize.saturating_sub(mask.count_ones() as usize);
                assert_eq!(patch.len(), MANIFEST_BYTES + 1 + missing * shards[0].len());
                assert_eq!(apply_delta(&repo, &patch).unwrap(), bytes);
                let result = recover(&repo, id);
                if mask.count_ones() >= 2 {
                    assert_eq!(result.unwrap(), bytes, "mask={mask:04b}, corrupt={corrupt}");
                } else {
                    assert!(result.is_err(), "mask={mask:04b}, corrupt={corrupt}");
                }
            }
        }
        let mut patch = delta(&repo, &bytes).unwrap();
        patch.push(0);
        assert!(apply_delta(&repo, &patch).is_err());
        patch.pop();
        patch[MANIFEST_BYTES] = 0x11; // One group counted twice.
        assert!(apply_delta(&repo, &patch).is_err());
        // All shards are intact again. A damaged manifest must still fail.
        let manifest = repo.join("da").join(name);
        let mut damaged = fs::read(&manifest).unwrap();
        damaged[DIGESTS - 1] ^= 1;
        fs::write(manifest, damaged).unwrap();
        assert!(recover(&repo, id).is_err());
        fs::remove_dir_all(repo).unwrap();
    }
}
