//! `B61Ext5` SPDZ layer context: trusted-dealer MAC preprocessing and the batched Fiat–Shamir MAC check.
//!
//! The global MAC key `alpha = alpha_0 + alpha_1 + alpha_2` is held, whole, only by the dealer half of this
//! type (the private `mac_key` field, readable only in this module). The dealer authenticates only values it
//! sampled itself ([`SpdzLayerContext::dealer_auth`], [`SpdzLayerContext::dealer_auth_random`]). A value an
//! evaluator derives from its input share is authenticated by linearity: the owner broadcasts `v - rho` for a
//! dealer-authenticated uniform `[rho]` and everyone adds it publicly with their own key share `alpha_p`.
//! Code outside this module, including every function that touches an input share, never sees `alpha`.
//!
//! [`SpdzLayerContext::verify_layer_batch`] runs commit-then-challenge:
//! 1. each party `p` publishes a hash commitment `C_p` to its MAC shares on every recorded opening;
//! 2. `chi_i in GF(p61^5)` is squeezed from `TurboSHAKE256` over the domain label, every opened share and
//!    `C_0, C_1, C_2`, so no coefficient exists before every opening and MAC share is fixed;
//! 3. each party commits to its residual `sigma_p = sum_i chi_i m_{p,i} - alpha_p sum_i chi_i y_i`;
//!    the commitments are opened and checked, and the check passes iff `sum_i chi_i y_i = 0` and
//!    `sum_p sigma_p = 0`.

use crate::field61::{AuthShare3, B61Ext5};
use crate::prg::{DealerPrg, DrawRange};
use crate::spline3pc::SplineError;
use crate::turboshake::{ts256_fp61_vec, turboshake256};

/// Openings per hash chunk (fixed, so the transcript hash does not depend on the thread count).
const FS_CHUNK: usize = 3 * 2048;

#[derive(Debug)]
pub struct SpdzLayerContext {
    alpha_shares: [B61Ext5; 3],
    mac_key: B61Ext5,
    commit_salts: [[u8; 32]; 3],
    prg: DealerPrg,
    zero_checks: Vec<AuthShare3>,
}

impl SpdzLayerContext {
    pub fn new(master_seed: [u8; 16]) -> Self {
        Self::from_prg(DealerPrg::new(master_seed))
    }

    /// Context whose dealer PRG records every `(label, counter)` it serves.
    pub fn with_draw_log(master_seed: [u8; 16]) -> Self {
        Self::from_prg(DealerPrg::with_draw_log(master_seed))
    }

    fn from_prg(prg: DealerPrg) -> Self {
        let r = prg.reserve(1);
        let alpha_shares = [
            B61Ext5(r.fp61::<5>(b"dark-nonlin/spdz-alpha-0", 0)),
            B61Ext5(r.fp61::<5>(b"dark-nonlin/spdz-alpha-1", 0)),
            B61Ext5(r.fp61::<5>(b"dark-nonlin/spdz-alpha-2", 0)),
        ];
        let mac_key = alpha_shares[0].add(alpha_shares[1]).add(alpha_shares[2]);
        let commit_salts = [
            r.bytes::<32>(b"dark-nonlin/spdz/mac-salt-0", 0),
            r.bytes::<32>(b"dark-nonlin/spdz/mac-salt-1", 0),
            r.bytes::<32>(b"dark-nonlin/spdz/mac-salt-2", 0),
        ];
        Self { alpha_shares, mac_key, commit_salts, prg, zero_checks: Vec::new() }
    }

    /// The dealer's correlated-randomness source. Every draw reserves fresh counters.
    #[inline]
    pub fn prg(&self) -> &DealerPrg { &self.prg }

    /// Per-party MAC key shares `alpha_p` (party `p` uses only `alpha_shares()[p]`).
    #[inline]
    pub fn alpha_shares(&self) -> &[B61Ext5; 3] { &self.alpha_shares }

    /// Dealer authenticates a value it sampled itself.
    #[inline]
    pub(crate) fn dealer_auth(&self, rng: &DrawRange, label: &'static [u8], k: u64, dealer_value: u64) -> AuthShare3 {
        let v = crate::field61::fp61_reduce_u64(dealer_value);
        let st = rng.fp61::<12>(label, k);
        let (r0, r1) = (st[0], st[1]);
        let r2 = crate::field61::fp61_sub(v, crate::field61::fp61_add(r0, r1));
        let m0 = B61Ext5([st[2], st[3], st[4], st[5], st[6]]);
        let m1 = B61Ext5([st[7], st[8], st[9], st[10], st[11]]);
        let m2 = self.mac_key.scale_base(v).sub(m0).sub(m1);
        AuthShare3 { val: [r0, r1, r2], mac: [m0, m1, m2] }
    }

    /// Dealer samples a uniform `rho in Fp61`, authenticates it, and reveals `rho` to the input owner only.
    #[inline]
    pub(crate) fn dealer_auth_random(&self, rng: &DrawRange, label: &'static [u8], k: u64) -> (AuthShare3, u64) {
        let st = rng.fp61::<13>(label, k);
        let rho = st[12];
        let (r0, r1) = (st[0], st[1]);
        let r2 = crate::field61::fp61_sub(rho, crate::field61::fp61_add(r0, r1));
        let m0 = B61Ext5([st[2], st[3], st[4], st[5], st[6]]);
        let m1 = B61Ext5([st[7], st[8], st[9], st[10], st[11]]);
        let m2 = self.mac_key.scale_base(rho).sub(m0).sub(m1);
        (AuthShare3 { val: [r0, r1, r2], mac: [m0, m1, m2] }, rho)
    }

    /// [`Self::dealer_auth`] on sub-draw `j` of index `k` (see [`DrawRange::fp61_at`]).
    #[inline]
    pub(crate) fn dealer_auth_at(&self, rng: &DrawRange, label: &'static [u8], k: u64, j: u32, dealer_value: u64) -> AuthShare3 {
        let v = crate::field61::fp61_reduce_u64(dealer_value);
        let st = rng.fp61_at::<12>(label, k, j);
        let r2 = crate::field61::fp61_sub(v, crate::field61::fp61_add(st[0], st[1]));
        let m0 = B61Ext5([st[2], st[3], st[4], st[5], st[6]]);
        let m1 = B61Ext5([st[7], st[8], st[9], st[10], st[11]]);
        let m2 = self.mac_key.scale_base(v).sub(m0).sub(m1);
        AuthShare3 { val: [st[0], st[1], r2], mac: [m0, m1, m2] }
    }

    /// [`Self::dealer_auth_random`] on sub-draw `j` of index `k`.
    #[inline]
    pub(crate) fn dealer_auth_random_at(&self, rng: &DrawRange, label: &'static [u8], k: u64, j: u32) -> (AuthShare3, u64) {
        let st = rng.fp61_at::<13>(label, k, j);
        let rho = st[12];
        let r2 = crate::field61::fp61_sub(rho, crate::field61::fp61_add(st[0], st[1]));
        let m0 = B61Ext5([st[2], st[3], st[4], st[5], st[6]]);
        let m1 = B61Ext5([st[7], st[8], st[9], st[10], st[11]]);
        let m2 = self.mac_key.scale_base(rho).sub(m0).sub(m1);
        (AuthShare3 { val: [st[0], st[1], r2], mac: [m0, m1, m2] }, rho)
    }

    pub(crate) fn record_zero_checks(&mut self, zs: &[AuthShare3]) {
        self.zero_checks.extend_from_slice(zs);
    }

    /// Recorded authenticated openings (each must open to zero).
    #[inline]
    pub fn zero_checks(&self) -> &[AuthShare3] { &self.zero_checks }

    /// Adversary hook: a corrupt party controls its own value and MAC shares before the check runs.
    #[inline]
    pub fn zero_checks_mut(&mut self) -> &mut [AuthShare3] { &mut self.zero_checks }

    fn mac_commitment(party: usize, salt: &[u8; 32], zs: &[AuthShare3]) -> [u8; 32] {
        let leaves = par_chunks(zs, |chunk| {
            let mut buf = Vec::with_capacity(8 * 5 * chunk.len() + 16);
            buf.extend_from_slice(b"dark-nonlin/spdz/mac-commit-leaf");
            for z in chunk {
                for &w in &z.mac[party].0 {
                    buf.extend_from_slice(&w.to_le_bytes());
                }
            }
            digest(&buf)
        });
        let mut root = Vec::with_capacity(64 + 32 * leaves.len());
        root.extend_from_slice(b"dark-nonlin/spdz/mac-commit");
        root.push(party as u8);
        root.extend_from_slice(salt);
        root.extend_from_slice(&(zs.len() as u64).to_le_bytes());
        for l in &leaves {
            root.extend_from_slice(l);
        }
        digest(&root)
    }

    fn residual_commitment(party: usize, salt: &[u8; 32], sigma: &B61Ext5) -> [u8; 32] {
        let mut buf = Vec::with_capacity(96);
        buf.extend_from_slice(b"dark-nonlin/spdz/residual-commit");
        buf.push(party as u8);
        buf.extend_from_slice(salt);
        for &w in &sigma.0 {
            buf.extend_from_slice(&w.to_le_bytes());
        }
        digest(&buf)
    }

    /// Fiat–Shamir root over the domain label, every opened value share, and the MAC-share commitments.
    fn challenge_root(&self, domain: &[u8], mac_commits: &[[u8; 32]; 3]) -> [u8; 32] {
        let leaves = par_chunks(&self.zero_checks, |chunk| {
            let mut buf = Vec::with_capacity(24 * chunk.len() + 16);
            buf.extend_from_slice(b"dark-nonlin/spdz/open-leaf");
            for z in chunk {
                for &v in &z.val {
                    buf.extend_from_slice(&v.to_le_bytes());
                }
            }
            digest(&buf)
        });
        let mut t = Vec::with_capacity(160 + domain.len() + 32 * leaves.len());
        t.extend_from_slice(b"dark-nonlin/spdz/fs-challenge");
        t.extend_from_slice(&(domain.len() as u64).to_le_bytes());
        t.extend_from_slice(domain);
        t.extend_from_slice(&(self.zero_checks.len() as u64).to_le_bytes());
        for l in &leaves {
            t.extend_from_slice(l);
        }
        for c in mac_commits {
            t.extend_from_slice(c);
        }
        digest(&t)
    }

    fn chi_from_root(root: &[u8; 32], n: usize) -> Vec<B61Ext5> {
        let mut chi = Vec::with_capacity(n);
        for b3 in 0..n.div_ceil(3) {
            let raw15 = ts256_fp61_vec::<15>(root, b"dark-nonlin/spdz/chi3", b3 as u64);
            for sub in 0..3 {
                if chi.len() < n {
                    chi.push(B61Ext5(raw15[5 * sub..5 * (sub + 1)].try_into().unwrap()));
                }
            }
        }
        chi
    }

    /// The coefficients the check derives from the current transcript.
    pub fn batch_challenge(&self, domain: &[u8]) -> Vec<B61Ext5> {
        let commits: [[u8; 32]; 3] = std::array::from_fn(|p| Self::mac_commitment(p, &self.commit_salts[p], &self.zero_checks));
        Self::chi_from_root(&self.challenge_root(domain, &commits), self.zero_checks.len())
    }

    /// One batched `B61Ext5` SPDZ MAC check over every recorded opening. `domain` is absorbed into the
    /// Fiat–Shamir transcript as a label only; there is no caller-supplied challenge.
    pub fn verify_layer_batch(&self, domain: &[u8]) -> Result<(), SplineError> {
        let zs = &self.zero_checks;
        let chi = self.batch_challenge(domain);

        let partial = par_chunks_indexed(zs, |base, chunk| {
            let mut os = B61Ext5::ZERO;
            let mut ma = [B61Ext5::ZERO; 3];
            for (off, z) in chunk.iter().enumerate() {
                let c = chi[base + off];
                let y = crate::field61::fp61_add(crate::field61::fp61_add(z.val[0], z.val[1]), z.val[2]);
                os = os.add(c.scale_base(y));
                for (acc, &zm) in ma.iter_mut().zip(z.mac.iter()) {
                    *acc = acc.add(c.mul(zm));
                }
            }
            (os, ma)
        });
        let (mut opened_sum, mut mac_acc) = (B61Ext5::ZERO, [B61Ext5::ZERO; 3]);
        for (o, m) in partial {
            opened_sum = opened_sum.add(o);
            for k in 0..3 {
                mac_acc[k] = mac_acc[k].add(m[k]);
            }
        }

        let sigma: [B61Ext5; 3] = std::array::from_fn(|p| mac_acc[p].sub(self.alpha_shares[p].mul(opened_sum)));
        let r = self.prg.reserve(1);
        let res_salts = [
            r.bytes::<32>(b"dark-nonlin/spdz/residual-salt-0", 0),
            r.bytes::<32>(b"dark-nonlin/spdz/residual-salt-1", 0),
            r.bytes::<32>(b"dark-nonlin/spdz/residual-salt-2", 0),
        ];
        let res_commits: [[u8; 32]; 3] = std::array::from_fn(|p| Self::residual_commitment(p, &res_salts[p], &sigma[p]));
        for p in 0..3 {
            if Self::residual_commitment(p, &res_salts[p], &sigma[p]) != res_commits[p] {
                return Err(SplineError::ResidualCommitmentMismatch { party: p });
            }
        }
        let residual = sigma[0].add(sigma[1]).add(sigma[2]);
        if opened_sum != B61Ext5::ZERO || residual != B61Ext5::ZERO {
            return Err(SplineError::SpdzMacCheckFailed { residual, opened_sum });
        }
        Ok(())
    }
}

fn digest(input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(input, 0x1F, &mut out);
    out
}

fn par_chunks<T: Send>(zs: &[AuthShare3], f: impl Fn(&[AuthShare3]) -> T + Sync) -> Vec<T> {
    par_chunks_indexed(zs, |_, c| f(c))
}

fn par_chunks_indexed<T: Send>(zs: &[AuthShare3], f: impl Fn(usize, &[AuthShare3]) -> T + Sync) -> Vec<T> {
    let chunks: Vec<(usize, &[AuthShare3])> = zs.chunks(FS_CHUNK).enumerate().map(|(i, c)| (i * FS_CHUNK, c)).collect();
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
    if chunks.len() < 2 || workers < 2 {
        return chunks.into_iter().map(|(b, c)| f(b, c)).collect();
    }
    let per = chunks.len().div_ceil(workers);
    let f = &f;
    std::thread::scope(|s| {
        let hs: Vec<_> = chunks.chunks(per).map(|grp| s.spawn(move || grp.iter().map(|&(b, c)| f(b, c)).collect::<Vec<T>>())).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    })
}
