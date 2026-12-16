//! Remember the result of full quantization + sketch validation, not a session
//! or a decryption. The MAC binds the raw projection and the authenticated
//! DRGSKT04 entry digest. Retirement still invalidates the actual record.
use super::*;

struct PreparedGroup {
    name: String,
    group: RegisteredLocalPackedGroup,
    summary: RegisteredPackedGpuSummary,
    memo_hit: bool,
}

impl DpwPackedGpuClient {
    /// Opt-in local memoization for a private, exclusively held sketch directory.
    /// A missing or invalid memo costs a full registration. Never recover an
    /// invalid sketch from this file. The worker still checks both digests.
    pub fn register_cached_ptq1(
        &mut self,
        w: &BonsaiPtq1Weight,
        layer: u32,
        dir: &Path,
    ) -> Result<(RegisteredPackedGpuSummary, bool), InferenceError> {
        let mut out = self.register_cached_ptq1_batch(&[w], layer, dir, 1)?;
        Ok(out.remove(0))
    }

    /// Register consecutive PTQ1 matrices, keeping at most `window` (1..=16)
    /// ordinary registration frames outstanding. `first` is the canonical
    /// zero-based layer even for a session that starts partway through a token.
    /// The returned flag for each group indicates an authenticated memo hit.
    /// A failed batch closes the connection. Do not retry a consumed admission.
    pub fn register_cached_ptq1_batch(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        first: u32,
        dir: &Path,
        window: usize,
    ) -> Result<Vec<(RegisteredPackedGpuSummary, bool)>, InferenceError> {
        self.ensure_connected()?;
        let hits = self.stats.dsketch_hits;
        let result = self.register_batch(weights, first, dir, window);
        if result.is_err() {
            // Replies have no request ID. A later operation must never
            // consume the remainder of this window, even on a local error.
            self.stats.dsketch_hits = hits;
            self.mark_broken();
        }
        result
    }

    fn register_batch(
        &mut self,
        weights: &[&BonsaiPtq1Weight],
        first: u32,
        dir: &Path,
        window: usize,
    ) -> Result<Vec<(RegisteredPackedGpuSummary, bool)>, InferenceError> {
        if !(1..=16).contains(&window) || weights.is_empty() {
            return Err(client_err(
                "expected nonempty registration and window 1..=16",
            ));
        }
        let mut prepared = Vec::with_capacity(weights.len());
        let mut checked = 0;
        let mut names = std::collections::HashSet::with_capacity(weights.len());
        for (i, &w) in weights.iter().enumerate() {
            let layer = u32::try_from(i)
                .ok()
                .and_then(|i| first.checked_add(i))
                .ok_or_else(|| client_err("registration layer overflow"))?;
            if self.groups.contains_key(&w.name) || !names.insert(w.name.as_str()) {
                return Err(client_err("duplicate cached registration"));
            }
            let next = self.prepare_cached(w, layer, dir, &mut prepared[checked..])?;
            let miss = !next.memo_hit;
            prepared.push(next);
            if miss {
                // The slow path first drained all hits, then verified its own reply.
                checked = prepared.len();
            } else if prepared.len() - checked == window {
                self.drain_registrations(&mut prepared[checked..])?;
                checked = prepared.len();
            }
        }
        self.drain_registrations(&mut prepared[checked..])?;
        // No partial group table becomes visible, including preceding windows.
        Ok(prepared
            .into_iter()
            .map(|p| {
                self.groups.insert(p.name, p.group);
                (p.summary, p.memo_hit)
            })
            .collect())
    }

    fn drain_registrations(&mut self, pending: &mut [PreparedGroup]) -> Result<(), InferenceError> {
        for p in pending {
            self.receive_group(&p.name, &mut p.summary)?;
        }
        Ok(())
    }

    fn prepare_cached(
        &mut self,
        w: &BonsaiPtq1Weight,
        layer: u32,
        dir: &Path,
        pending: &mut [PreparedGroup],
    ) -> Result<PreparedGroup, InferenceError> {
        if !matches!(w.quant, BonsaiWeightQuant::Ptq1_0)
            || self.cfg.scale_mode != ScaleQuantMode::ColMaxNorm7
        {
            return Err(client_err("registration cache requires PTQ1 ColMaxNorm7"));
        }
        let name = &w.name;
        let (_, reader, key) = self
            .dsketch
            .as_mut()
            .ok_or_else(|| client_err("registration cache requires DRGSKT04"))?;
        let entry = reader
            .entry(name)
            .ok_or_else(|| client_err("missing registration entry"))?;
        let tag = registration_tag(key, &entry.digest, layer, w.k, w.n, name, &w.raw_blocks);
        let path = dir.join(format!("registration-{layer}"));
        let size =
            w.n.checked_mul(4)
                .and_then(|n| n.checked_add(32))
                .ok_or_else(|| client_err("registration length"))?;
        if let Some(scales) = read_scales(&path, size, tag.clone()) {
            let r = reader
                .load_packed(name)
                .map_err(|e| client_err(e.to_string()))?;
            let base = &r.layer.base;
            if r.is_degenerate()
                || base.params != self.cfg.params
                || base.seed != self.cfg.crs_seed
                || base.layer != u64::from(layer)
                || base.k != w.k
                || base.n_cols != w.n
                || r.layer.packed_rows != self.cfg.packed_rows
            {
                return Err(client_err("registration cache profile mismatch"));
            }
            let col_scale: Vec<_> = scales
                .chunks_exact(4)
                .map(|b| f32::from_le_bytes(b.try_into().unwrap()))
                .collect();
            let summary = self.send_group(
                name,
                w.k,
                w.n,
                base.layer,
                self.cfg.scale_mode,
                base.w_digest,
                col_scales_sha256(&col_scale),
            )?;
            self.stats.dsketch_hits += 1;
            return Ok(PreparedGroup {
                name: name.clone(),
                group: RegisteredLocalPackedGroup {
                    gid: summary.gid,
                    canonical_manifest_idx: layer,
                    scale_mode: self.cfg.scale_mode,
                    col_scale,
                    group_manifest_root: summary.group_manifest_root,
                    plp: r.layer,
                    mask_public: r.mask,
                    sketch: r.sketch,
                },
                summary,
                memo_hit: true,
            });
        }
        self.drain_registrations(pending)?;
        let summary = self.register_packed_weight(w, u64::from(layer), self.cfg.scale_mode)?;
        let group = self
            .groups
            .remove(name)
            .ok_or_else(|| client_err("missing PTQ1 group"))?;
        remember(dir, layer, tag, &group.col_scale);
        Ok(PreparedGroup {
            name: name.clone(),
            group,
            summary,
            memo_hit: false,
        })
    }
}

pub(crate) fn registration_tag(
    key: &SketchMacKey,
    digest: &[u8; 32],
    layer: u32,
    k: usize,
    n: usize,
    name: &str,
    raw: &[u8],
) -> blake3::Hasher {
    let mut tag = key.registration_hasher();
    tag.update(digest).update(&layer.to_le_bytes());
    for v in [k, n, name.len()] {
        tag.update(&(v as u64).to_le_bytes());
    }
    tag.update(name.as_bytes()).update(raw);
    tag
}

// Call only after constructing or independently validating the packed record
// against these exact raw PTQ1 bytes. A memo never replaces the record itself.
pub(crate) fn remember(dir: &Path, layer: u32, mut tag: blake3::Hasher, scales: &[f32]) {
    let mut data = Vec::with_capacity(4 * scales.len() + 32);
    for v in scales {
        data.extend_from_slice(&v.to_le_bytes());
    }
    let mac = tag.update(&data).finalize();
    data.extend_from_slice(mac.as_bytes());
    if let Ok(mut f) = tempfile::NamedTempFile::new_in(dir) {
        if f.write_all(&data).is_ok() {
            let _ = f.persist(dir.join(format!("registration-{layer}")));
        }
    }
}

fn read_scales(path: &Path, size: usize, mut tag: blake3::Hasher) -> Option<Vec<u8>> {
    use std::os::unix::fs::OpenOptionsExt;
    let mut f = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .ok()?;
    let md = f.metadata().ok()?;
    if !md.is_file() || md.len() != size as u64 {
        return None;
    }
    let mut scales = vec![0u8; size.checked_sub(32)?];
    let mut mac = [0u8; 32];
    f.read_exact(&mut scales).ok()?;
    f.read_exact(&mut mac).ok()?;
    (tag.update(&scales).finalize() == blake3::Hash::from_bytes(mac)).then_some(scales)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn memo_requires_matching_context_and_exact_authenticated_scales() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("registration-0");
        let mut key = SketchMacKey::from_secret(&[9; 32]).registration_hasher();
        key.update(b"weight1");
        let mut data = vec![3u8; 16];
        data.extend_from_slice(key.clone().update(&data).finalize().as_bytes());
        std::fs::write(&p, &data).unwrap();
        assert_eq!(read_scales(&p, 48, key.clone()).unwrap(), data[..16]);
        assert!(read_scales(&p, 47, key.clone()).is_none());
        assert!(read_scales(&p, 48, key.clone().update(b"other").clone()).is_none());
        for i in [0, 15, 16, 47] {
            data[i] ^= 1;
            std::fs::write(&p, &data).unwrap();
            assert!(read_scales(&p, 48, key.clone()).is_none());
            data[i] ^= 1;
        }
        std::fs::write(&p, &data[..40]).unwrap();
        assert!(read_scales(&p, 48, key).is_none());
    }
}

#[cfg(test)]
#[path = "registration_test.rs"]
mod pipeline_tests;
