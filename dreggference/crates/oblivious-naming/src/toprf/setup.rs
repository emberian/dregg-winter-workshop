// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two 3 by 3 CRS matrices are stored in row order as a 6 by 3
//! matrix A. Blind with A r. Publish A^T k + e, so the reader can cancel
//! the product of r with the master public key using a single inner product.
use super::*;
use crate::wire::Reader;

pub type Matrix = Box<[RingPoly256; 18]>;
pub type PublicKey = Box<[RingPoly256; 3]>;

pub(crate) fn derive_crs(epoch: u64) -> Matrix {
    Box::new(std::array::from_fn(|i| {
        expand_uniform_poly(
            b"DRGTOPRF/CRS/v3",
            &[
                &epoch.to_le_bytes(),
                &[(i / 9) as u8, ((i / 3) % 3) as u8, (i % 3) as u8],
            ],
        )
    }))
}

pub(super) fn dot(a: &[RingPoly256], b: &[RingPoly256]) -> RingPoly256 {
    debug_assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(RingPoly256::zero(), |v, (x, y)| v.add(&x.mul(y)))
}

pub(super) fn owner(subset: u16, quorum: u16) -> u16 {
    (subset & quorum).trailing_zeros() as u16
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToprfPublicParams {
    pub epoch: u64,
    pub threshold: u16,
    pub total_seats: u16,
    pub crs: Matrix,
    pub master_pk: PublicKey,
    pub subshare_vks: Vec<(u16, PublicKey)>,
    pub toprf_key_commit: Digest50,
}

fn subsets(t: u16, n: u16) -> Result<Vec<u16>, ToprfError> {
    if t == 0 || t > n || usize::from(n) > TOPRF_MAX_SEATS {
        return Err(ToprfError::InvalidCommitteeParams("require 1 <= t <= N <= 10"));
    }
    Ok((1u16..1 << n)
        .filter(|m| m.count_ones() == u32::from(n - t + 1))
        .collect())
}

fn zero_key() -> PublicKey {
    Box::new(std::array::from_fn(|_| RingPoly256::zero()))
}

fn accumulate(sum: &mut PublicKey, rhs: &PublicKey) {
    for i in 0..3 {
        sum[i] = sum[i].add(&rhs[i]);
    }
}

impl ToprfPublicParams {
    pub fn validate(&self) -> Result<(), ToprfError> {
        let bad = ToprfError::InvalidCommitteeParams("committee does not match the committed setup");
        let expected = subsets(self.threshold, self.total_seats)?;
        if self.subshare_vks.len() != expected.len() || self.crs != derive_crs(self.epoch) {
            return Err(bad);
        }
        let mut sum = zero_key();
        for (m, (id, vk)) in expected.into_iter().zip(&self.subshare_vks) {
            if m != *id || !vk.iter().all(RingPoly256::is_canonical) {
                return Err(bad);
            }
            accumulate(&mut sum, vk);
        }
        if self.master_pk != sum || self.toprf_key_commit != tshake50(&[VK_COMMIT_TAG, &self.to_bytes()]) {
            return Err(bad);
        }
        Ok(())
    }

    pub const fn max_lambda_weight(&self) -> i64 {
        1
    }

    pub fn canonical_quorum_weights(&self, seats: &[u16]) -> Result<(u16, BTreeMap<u16, i64>), ToprfError> {
        self.validate()?;
        if seats.len() < usize::from(self.threshold) || seats.len() > usize::from(self.total_seats) {
            return Err(ToprfError::InvalidQuorum("invalid quorum size"));
        }
        let mut mask = 0;
        let mut weights = BTreeMap::new();
        for &id in seats {
            if id >= self.total_seats || weights.insert(id, 1).is_some() {
                return Err(ToprfError::InvalidQuorum("invalid or duplicate seat"));
            }
            mask |= 1 << id;
        }
        Ok((mask, weights))
    }

    pub(super) fn blind_product(&self, r: &[RingPoly256]) -> Blocks {
        Box::new(std::array::from_fn(|i| dot(&self.crs[i * 3..i * 3 + 3], r)))
    }

    pub(super) fn public_product(&self, k: &[RingPoly256], e: &[RingPoly256]) -> PublicKey {
        Box::new(std::array::from_fn(|j| {
            (0..6).fold(e[j].clone(), |acc, i| acc.add(&self.crs[3 * i + j].mul(&k[i])))
        }))
    }

    pub fn effective_seat_vk(&self, quorum: u16, seat: u16) -> PublicKey {
        let mut sum = zero_key();
        for (m, vk) in &self.subshare_vks {
            if owner(*m, quorum) == seat {
                accumulate(&mut sum, vk);
            }
        }
        sum
    }
}

#[derive(Clone)]
pub(super) struct Secret {
    pub(super) subset: u16,
    pub(super) w: Zeroizing<Vec<Signed>>,
}

impl Secret {
    fn vk(&self, p: &ToprfPublicParams) -> PublicKey {
        let v: Vec<_> = self.w.iter().map(RingPoly256::from_signed).collect();
        p.public_product(&v[..6], &v[6..])
    }
}

#[derive(Clone)]
pub struct ToprfSeat {
    pub(super) id: u16,
    pub(super) pin: Digest50,
    pub(super) subshares: Vec<Secret>,
}

pub struct ToprfCommitteeSetup {
    pub public: ToprfPublicParams,
    pub seats: Vec<ToprfSeat>,
}

impl ToprfCommitteeSetup {
    pub fn deal_deterministic(
        epoch: u64,
        threshold: u16,
        total_seats: u16,
        master_seed: &[u8; 32],
    ) -> Result<Self, ToprfError> {
        let masks = subsets(threshold, total_seats)?;
        let mut p = ToprfPublicParams {
            epoch,
            threshold,
            total_seats,
            crs: derive_crs(epoch),
            master_pk: zero_key(),
            subshare_vks: Vec::with_capacity(masks.len()),
            toprf_key_commit: [0; 50],
        };
        let root = Zeroizing::new(tshake32(&[
            b"DRGTOPRF/DEAL/v3",
            master_seed,
            &epoch.to_le_bytes(),
            &threshold.to_le_bytes(),
            &total_seats.to_le_bytes(),
        ]));
        let mut all = Vec::with_capacity(masks.len());
        for subset in masks {
            let mut w = Zeroizing::new(Vec::with_capacity(9));
            for i in 0..9 {
                let seed = Zeroizing::new(tshake32(&[b"DRGTOPRF/SUB/v3", &root[..], &subset.to_le_bytes(), &[i]]));
                let mut a = ternary(&seed);
                if i < 6 {
                    // A uniform random permutation of 128 signs and 128 zeros
                    // gives a deterministic L1 envelope for rounding.
                    let mut random = Zeroizing::new([0u8; 2 * 256]);
                    tshake_into(&[b"DRGTOPRF/SIGNS/v3", &seed[..]], &mut random[..]);
                    a.fill(0);
                    for j in 0..128 {
                        a[j] = 1 - 2 * i64::from(random[j] & 1);
                    }
                    for j in (1..256).rev() {
                        let mut count = 0u32;
                        loop {
                            let block =
                                tshake32(&[b"DRGTOPRF/SHUFFLE/v3", &seed[..], &[j as u8], &count.to_le_bytes()]);
                            let at = u16::from_le_bytes([block[0], block[1]]) as usize;
                            if at < 65536 - 65536 % (j + 1) {
                                a.swap(j, at % (j + 1));
                                break;
                            }
                            count += 1;
                        }
                    }
                }
                w.push(a);
            }
            let secret = Secret { subset, w };
            let vk = secret.vk(&p);
            accumulate(&mut p.master_pk, &vk);
            p.subshare_vks.push((subset, vk));
            all.push(secret);
        }
        p.toprf_key_commit = tshake50(&[VK_COMMIT_TAG, &p.to_bytes()]);
        let seats = (0..total_seats)
            .map(|id| ToprfSeat {
                id,
                pin: p.toprf_key_commit,
                subshares: all.iter().filter(|s| s.subset & (1 << id) != 0).cloned().collect(),
            })
            .collect();
        Ok(Self { public: p, seats })
    }
}

impl ToprfSeat {
    pub const fn seat_id(&self) -> u16 {
        self.id
    }

    /// Provision only this seat. The export contains secrets.
    pub fn export_private(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(b"DRGSEC03".to_vec());
        out.extend(self.pin);
        out.extend(self.id.to_le_bytes());
        for s in &self.subshares {
            out.extend(s.subset.to_le_bytes());
            for &v in s.w.iter().flatten() {
                out.push((v + 1) as u8);
            }
        }
        out
    }

    pub fn from_private(p: &ToprfPublicParams, b: &[u8]) -> Option<Self> {
        p.validate().ok()?;
        let mut r = Reader(b);
        if r.take(8)? != b"DRGSEC03" || r.take(50)? != p.toprf_key_commit {
            return None;
        }
        let id = u16::from_le_bytes(r.fixed()?);
        if id >= p.total_seats {
            return None;
        }
        let mut subshares = Vec::new();
        for &(subset, ref vk) in &p.subshare_vks {
            if subset & (1 << id) == 0 {
                continue;
            }
            if u16::from_le_bytes(r.fixed()?) != subset {
                return None;
            }
            let mut w = Zeroizing::new(vec![[0; 256]; 9]);
            for (i, a) in w.iter_mut().enumerate() {
                for (v, &u) in a.iter_mut().zip(r.take(256)?) {
                    if u > 2 {
                        return None;
                    }
                    *v = i64::from(u) - 1;
                }
                if i < 6 && a.iter().filter(|&&v| v != 0).count() != 128 {
                    return None;
                }
            }
            let s = Secret { subset, w };
            if &s.vk(p) != vk {
                return None;
            }
            subshares.push(s);
        }
        r.0.is_empty().then_some(Self {
            id,
            pin: p.toprf_key_commit,
            subshares,
        })
    }
}
