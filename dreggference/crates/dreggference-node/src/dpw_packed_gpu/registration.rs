//! Remember the result of full quantization + sketch validation, not a session
//! or a decryption. The MAC binds the raw projection and the authenticated
//! DRGSKT04 entry digest. Retirement still invalidates the actual record.
use super::*;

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
        self.ensure_connected()?;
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
        let mut tag = key.registration_hasher();
        tag.update(&entry.digest).update(&layer.to_le_bytes());
        for n in [w.k, w.n, name.len()] {
            tag.update(&(n as u64).to_le_bytes());
        }
        tag.update(name.as_bytes()).update(&w.raw_blocks);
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
            let summary = self.exchange_group(
                name,
                w.k,
                w.n,
                base.layer,
                self.cfg.scale_mode,
                base.w_digest,
                col_scales_sha256(&col_scale),
            )?;
            self.groups.insert(
                name.clone(),
                RegisteredLocalPackedGroup {
                    gid: summary.gid,
                    canonical_manifest_idx: layer,
                    scale_mode: self.cfg.scale_mode,
                    col_scale,
                    group_manifest_root: summary.group_manifest_root,
                    plp: r.layer,
                    mask_public: r.mask,
                    sketch: r.sketch,
                },
            );
            self.stats.dsketch_hits += 1;
            return Ok((summary, true));
        }
        let summary = self.register_packed_weight(w, u64::from(layer), self.cfg.scale_mode)?;
        let mut data = Vec::with_capacity(size);
        for v in &self.groups[name].col_scale {
            data.extend_from_slice(&v.to_le_bytes());
        }
        let mac = tag.update(&data).finalize();
        data.extend_from_slice(mac.as_bytes());
        // A local memo is disposable. An I/O failure here must not turn a
        // successful remote registration into an ambiguous retry.
        if let Ok(mut f) = tempfile::NamedTempFile::new_in(dir) {
            if f.write_all(&data).is_ok() {
                let _ = f.persist(path);
            }
        }
        Ok((summary, false))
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
