// SPDX-License-Identifier: Apache-2.0 OR MIT
use super::*;

/// Buyer helper accepts at most 16 ring blocks and 64 MiB of dense i8 weights.
/// Partition only the output axis, at whole block boundaries. Each block has
/// the same public A, row geometry and layer id. Probe coordinates remain
/// those of the original matrix, and both signs are concatenated separately.
pub(super) fn contract(
    device: &mut dyn LocalR1Adjoint,
    params: &StreamParams,
    seed: &Digest,
    layer: u64,
    w: &IntWeight,
    probes: &[u64],
    output: &mut [u64],
) -> Result<(), StreamError> {
    let n = params.n;
    let blocks = w.n.div_ceil(n);
    let limit = (16usize).min((64 << 20) / w.k / n);
    if blocks <= limit {
        return device.contract(params, seed, layer, w, probes, output);
    }
    if limit == 0 {
        return Err(StreamError::Shape);
    }
    let stride = 4 * params.ell * n;
    let (masks, adj) = output.split_at_mut(2 * blocks * n);
    let (a1, a2) = masks.split_at_mut(blocks * n);
    for start in (0..blocks).step_by(limit) {
        let count = (blocks - start).min(limit);
        let lo = start * n;
        let hi = (lo + count * n).min(w.n);
        let mut weights = Vec::with_capacity(w.k * (hi - lo));
        for row in w.w.chunks_exact(w.n) {
            weights.extend_from_slice(&row[lo..hi]);
        }
        let tile = IntWeight::from_integers(w.k, hi - lo, weights).ok_or(StreamError::Shape)?;
        let len = count * n;
        let mut local = Zeroizing::new(vec![0u64; 2 * len + count * stride]);
        device.contract(
            params,
            seed,
            layer,
            &tile,
            &probes[2 * lo..2 * (lo + len)],
            &mut local,
        )?;
        a1[lo..lo + len].copy_from_slice(&local[..len]);
        a2[lo..lo + len].copy_from_slice(&local[len..2 * len]);
        adj[start * stride..(start + count) * stride].copy_from_slice(&local[2 * len..]);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // Write globally tagged coefficients into every local output stream.
    // A partial last block exercises both column and ring padding.
    struct Tags {
        offset: usize,
        fail_after: Option<usize>,
    }
    impl LocalR1Adjoint for Tags {
        fn contract(
            &mut self,
            p: &StreamParams,
            seed: &Digest,
            layer: u64,
            w: &IntWeight,
            probes: &[u64],
            out: &mut [u64],
        ) -> Result<(), StreamError> {
            assert_eq!((seed, layer), (&[7; 32], 12));
            if self.fail_after == Some(self.offset) {
                return Err(StreamError::Weight);
            }
            let size = w.n.div_ceil(p.n) * p.n;
            assert!(size <= 16 * p.n);
            assert_eq!(out.len(), (2 + 4 * p.ell) * size);
            for (i, &v) in w.w.iter().enumerate() {
                assert_eq!(v, ((self.offset + i % w.n + i / w.n) % 127) as i8);
            }
            for (i, &probe) in probes.iter().enumerate() {
                assert_eq!(probe, (2 * self.offset + i) as u64);
            }
            for (i, x) in out[..size].iter_mut().enumerate() {
                *x = (self.offset + i) as u64;
            }
            for (i, x) in out[size..2 * size].iter_mut().enumerate() {
                *x = (self.offset + i) as u64 + 1_000_000;
            }
            for (i, x) in out[2 * size..].iter_mut().enumerate() {
                *x = (4 * p.ell * self.offset + i) as u64;
            }
            self.offset += size;
            Ok(())
        }
    }
    #[test]
    fn adjoint_tiles_preserve_both_signs_and_stop_at_failed_chunk() {
        let p = StreamReinsPireProfile::Everyday80.params();
        let cols = 16 * p.n + 17;
        let n = 17 * p.n;
        let w = IntWeight::from_integers(
            2,
            cols,
            (0..2 * cols)
                .map(|i| ((i % cols + i / cols) % 127) as i8)
                .collect(),
        )
        .unwrap();
        let probes: Vec<_> = (0..2 * n as u64).collect();
        let mut out = vec![0; n * (2 + 4 * p.ell)];
        let mut device = Tags {
            offset: 0,
            fail_after: Some(16 * p.n),
        };
        assert_eq!(
            contract(&mut device, &p, &[7; 32], 12, &w, &probes, &mut out),
            Err(StreamError::Weight)
        );
        let mut device = Tags {
            offset: 0,
            fail_after: None,
        };
        contract(&mut device, &p, &[7; 32], 12, &w, &probes, &mut out).unwrap();
        assert_eq!(device.offset, n);
        assert!(out[..n].iter().copied().eq(0..n as u64));
        assert!(out[n..2 * n]
            .iter()
            .copied()
            .eq(1_000_000..1_000_000 + n as u64));
        assert!(out[2 * n..].iter().copied().eq(0..(4 * n * p.ell) as u64));
    }
}
