// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Stream the per-prime hybrid switch for single-server R-vector ciphertexts.
//! A digit is used by both key components and every requested automorphism
//! before moving on. No all-digits × all-target-primes table is required.

use super::*;

impl C127Ring {
    /// Same result as mod_up + ks_acc_rkey + two mod_down calls per key.
    /// All channels share a key, with no W rotation. A separate call is
    /// required when the source changes (including a change of level).
    pub(crate) fn switch_rvec(
        &self,
        src: &[Vec<u64>],
        channels: usize,
        layout: &KsLayout,
        requests: &[(usize, &KsKey)],
    ) -> Vec<QpPair> {
        if requests.is_empty() {
            return Vec::new();
        }
        let level = src.len();
        let shape = Shape::RVec(channels);
        let rl = self.rlen();
        assert!(level > 0 && level <= layout.top() && channels > 0);
        assert!(src.iter().all(|v| v.len() == rl * channels));
        assert!(requests
            .iter()
            .all(|&(_, key)| key.shape == KeyShape::R && key.layout == *layout));
        let qp = layout.qp(level);
        if layout
            .at(level)
            .iter()
            .enumerate()
            .any(|(i, &range)| range != (i, i + 1))
            || !self.is_rns30()
        {
            let digits = self.mod_up(src, shape, layout);
            return requests
                .iter()
                .map(|&(h, key)| {
                    let mut acc = self.zero_qp(shape, level, layout.specials.len());
                    self.ks_acc_rkey(&digits, shape, (h, 0), |_| Some(key), &mut acc);
                    acc.map(|part| self.mod_down(part, shape, 1, &layout.specials))
                })
                .collect();
        }

        // Only canonical residues may enter the lazy 16-product sum.
        // Validate each source/key polynomial once, outside the channel loop.
        for (i, part) in src.iter().enumerate() {
            assert!(part.iter().all(|&v| v < self.pr[i].p));
            for (pos, &j) in qp.iter().enumerate() {
                let kp = layout.key_pos(level, pos);
                for &(_, key) in requests {
                    for poly in [&key.a_r[i][kp], &key.b[i][kp]] {
                        assert_eq!(poly.len(), rl);
                        assert!(poly.iter().all(|&v| v < self.pr[j].p));
                    }
                }
            }
        }
        // Convert each input polynomial to centered coefficients exactly
        // once. Its own prime reuses the original evaluation-domain limb.
        let lifted = par_map(level * channels, |idx| {
            let (i, ch) = (idx / channels, idx % channels);
            let mut a = src[i][ch * rl..(ch + 1) * rl].to_vec();
            self.inv_r(i, &mut a);
            let prime = &self.pr[i];
            a.into_iter().map(|v| prime.centered(v)).collect::<Vec<_>>()
        });
        let per_prime = par_map(qp.len(), |pos| {
            let j = qp[pos];
            let pr = &self.pr[j];
            let key_pos = layout.key_pos(level, pos);
            let mut scratch = vec![0; rl];
            let mut outputs: Vec<_> = requests
                .iter()
                .map(|&(h, _)| {
                    let perm: Vec<_> = if h == 1 {
                        vec![]
                    } else {
                        (0..self.n).map(|x| self.galois_index(j, h, x)).collect()
                    };
                    (perm, [vec![0u64; channels * rl], vec![0u64; channels * rl]])
                })
                .collect();

            for ch in 0..channels {
                let range = ch * rl..(ch + 1) * rl;
                for i in 0..level {
                    let digit = if i == j {
                        &src[i][range.clone()]
                    } else {
                        for (out, &v) in scratch.iter_mut().zip(&lifted[i * channels + ch]) {
                            *out = pr.from_i64(v);
                        }
                        self.fwd_r(j, &mut scratch);
                        &scratch[..]
                    };
                    for ((perm, [b, a]), &(_, key)) in outputs.iter_mut().zip(requests) {
                        let (b, a) = (&mut b[range.clone()], &mut a[range.clone()]);
                        let (kb, ka) = (&key.b[i][key_pos], &key.a_r[i][key_pos]);
                        // Reduce the first min(level,16) products together
                        // (each below 2^60), then add any tail one at a time.
                        if i < 16 {
                            for (l, plane) in digit.chunks_exact(self.n).enumerate() {
                                let offset = l * self.n;
                                for x in 0..self.n {
                                    let r = offset + x;
                                    let d = if perm.is_empty() {
                                        plane[x]
                                    } else {
                                        plane[perm[x]]
                                    };
                                    b[r] += d * kb[r];
                                    a[r] += d * ka[r];
                                }
                            }
                            if i + 1 == level.min(16) {
                                for v in b.iter_mut().chain(a.iter_mut()) {
                                    *v = pr.ctx().redc(*v as u128);
                                }
                            }
                        } else {
                            for (l, plane) in digit.chunks_exact(self.n).enumerate() {
                                let offset = l * self.n;
                                for x in 0..self.n {
                                    let r = offset + x;
                                    let d = if perm.is_empty() {
                                        plane[x]
                                    } else {
                                        plane[perm[x]]
                                    };
                                    b[r] = pr.add(b[r], pr.mul(d, kb[r]));
                                    a[r] = pr.add(a[r], pr.mul(d, ka[r]));
                                }
                            }
                        }
                    }
                }
            }
            outputs
        });
        drop(lifted);
        let mut results: Vec<QpPair> = (0..requests.len()).map(|_| [vec![], vec![]]).collect();
        for set in per_prime {
            for (dest, (_, [b, a])) in results.iter_mut().zip(set) {
                dest[0].push(b);
                dest[1].push(a);
            }
        }
        results
            .into_iter()
            .map(|acc| acc.map(|part| self.mod_down(part, shape, 1, &layout.specials)))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c127_coeff_gemm::CkksServerKeys;

    #[test]
    fn streamed_switch_matches_materialized_digits_at_and_across_16_limbs() {
        let ring = C127Ring::with_chain(64, &Chain::rns30(64, 18, 3));
        let seeds = SeedSource::FixedForBenchmark(b"switch-rvec-differential");
        let sk = SecretKey::keygen_ephemeral_for_test(&ring, 31, &seeds);
        let keys = CkksServerKeys::gen(&ring, &sk, 4, &seeds);
        let requests: Vec<_> = std::iter::once((1, &keys.relin))
            .chain(keys.shift_keys.iter().map(|(&h, key)| (h, key)))
            .collect();
        let k = 3;
        let sh = Shape::RVec(k);
        let mut state = 1u64;
        let src: Vec<Vec<u64>> = ring.pr[..18]
            .iter()
            .map(|pr| {
                (0..k * ring.rlen())
                    .map(|i| {
                        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                        match i % 5 {
                            0 => 0,
                            1 => pr.p - 1,
                            2 => pr.p / 2,
                            _ => state % pr.p,
                        }
                    })
                    .collect()
            })
            .collect();
        for level in [1, 5, 15, 16, 17, 18] {
            let got = ring.switch_rvec(&src[..level], k, &keys.layout, &requests);
            let digits = ring.mod_up(&src[..level], sh, &keys.layout);
            assert_eq!(got.len(), requests.len());
            for (&(h, key), actual) in requests.iter().zip(got) {
                let mut acc = ring.zero_qp(sh, level, keys.layout.specials.len());
                ring.ks_acc_rkey(&digits, sh, (h, 0), |_| Some(key), &mut acc);
                let expected = acc.map(|part| ring.mod_down(part, sh, 1, &keys.layout.specials));
                assert!(
                    expected == actual,
                    "switch mismatch at level {level}, h={h}"
                );
            }
        }
    }

    #[test]
    fn rns30_transforms_match_scalar_matrix_and_reference_ntt() {
        for (n, l, s) in [(16, 4, 2), (64, 8, 2), (1024, 10, 1), (2048, 18, 3)] {
            let ring = C127Ring::with_chain(n, &Chain::rns30(n, l, s));
            for pr in &ring.pr {
                let mut st = 0x1ad4u64;
                let src: Vec<_> = (0..ring.rlen())
                    .map(|i| {
                        st = st.wrapping_mul(6364136223846793005).wrapping_add(1);
                        match i % 7 {
                            0 => 0,
                            1 => pr.p - 1,
                            2 => pr.p / 2,
                            3 => 1,
                            _ => st % pr.p,
                        }
                    })
                    .collect();
                for inverse in [false, true] {
                    let mut a = src[..n].to_vec();
                    let mut b = a.clone();
                    if inverse {
                        pr.ntt.inverse(&mut a);
                        pr.fntt.inverse(&mut b);
                    } else {
                        pr.ntt.forward(&mut a);
                        pr.fntt.forward(&mut b);
                    }
                    assert_eq!(a, b, "NTT n={n} p={} inverse={inverse}", pr.p);
                    let mut actual = src.clone();
                    pr.slot_apply_block(inverse, &mut actual, n);
                    let matrix = if inverse { &pr.inv } else { &pr.fwd };
                    for t in 0..n {
                        for (i, row) in matrix.iter().enumerate() {
                            let expected = (0..DEG_W)
                                .fold(0u64, |v, j| pr.add(v, pr.mul(src[j * n + t], row[j])));
                            assert_eq!(
                                actual[i * n + t],
                                expected,
                                "slot n={n} p={} inverse={inverse}",
                                pr.p
                            );
                        }
                    }
                }
            }
        }
    }
}
