//! Tensor ZODA for an Fp hypercube, with Ext5 projection challenges.
//!
//! Each axis uses a rate-1/4 Reed-Solomon code on 3 times the radix-2 subgroup.
//! The message entries are coefficients. X encodes every column, Y every row,
//! and Z encodes both axes. X and Z have addressed row leaves, Y column leaves.
//! Only X and Y strips need to be served. Re-encoding X gives the Z rows.
//!
//! [`Commitment`] is 150 bytes regardless of the sampling target. An opening
//! additionally sends two partial evaluations, sampled strips and multipaths.
//! [`FpTensorZoda::verify`] returns the column-low, row-high MLE. As with WHIR,
//! the verifier needs an independently pinned commitment. A prescribed point
//! need not be random, so do not count it as a fresh DAS challenge. Use
//! [`FpTensorZoda::sample_point`] with fresh verifier context for that purpose.
//! See `Dsig.Infer.FpTensorZoda` for the identity and uniform-sampling bounds.

use crate::domain::{NttValue, ntt_dif};
use crate::merkle::{DIGEST_BYTES, Digest, MerkleTree, root_from_opening};
use crate::proof::{Reader, WhirError, Writer};
use dsig_field::ext5::{dot, dot_base};
use dsig_field::fp::{bit_reverse_permute, intt, ntt};
use dsig_field::keccak::{DOMAIN_LEAF, Sponge};
use dsig_field::poly::eq_table;
use dsig_field::{Ext5, Fp, Transcript, par};

const DOMAIN: &[u8] = b"dsig/fp-tensor-zoda/v1";
pub const COMMITMENT_BYTES: usize = 3 * DIGEST_BYTES;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Das80,
    Das128,
    /// 265-bit per-instance error budget before the Fiat-Shamir transform.
    Qrom128,
}

impl Target {
    pub fn samples(self) -> usize {
        match self {
            Self::Das80 => 196,
            Self::Das128 => 312,
            Self::Qrom128 => 644,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    pub rt_x: Digest,
    pub rt_y: Digest,
    pub rt_z: Digest,
}

impl Commitment {
    pub fn to_bytes(self) -> [u8; COMMITMENT_BYTES] {
        let mut out = [0; COMMITMENT_BYTES];
        for (slot, hash) in out
            .chunks_exact_mut(DIGEST_BYTES)
            .zip([self.rt_x, self.rt_y, self.rt_z])
        {
            slot.copy_from_slice(&hash);
        }
        out
    }

    pub fn from_bytes(b: &[u8; COMMITMENT_BYTES]) -> Self {
        let mut r = b.chunks_exact(DIGEST_BYTES).map(|x| x.try_into().unwrap());
        Self {
            rt_x: r.next().unwrap(),
            rt_y: r.next().unwrap(),
            rt_z: r.next().unwrap(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Strips {
    pub data: Vec<Vec<Fp>>,
    pub siblings: Vec<Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub y: Vec<Ext5>,
    pub w: Vec<Ext5>,
    pub rows: Strips,
    pub cols: Strips,
    pub z_siblings: Vec<Digest>,
}

impl Opening {
    /// Encoded size without materializing a second copy of the sampled strips.
    pub fn byte_len(&self) -> usize {
        7 * 4
            + 40 * (self.y.len() + self.w.len())
            + self
                .rows
                .data
                .iter()
                .chain(&self.cols.data)
                .map(|v| 4 + 8 * v.len())
                .sum::<usize>()
            + DIGEST_BYTES
                * (self.rows.siblings.len() + self.cols.siblings.len() + self.z_siblings.len())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(Vec::with_capacity(self.byte_len()));
        w.exts(&self.y);
        w.exts(&self.w);
        for strips in [&self.rows, &self.cols] {
            w.len(strips.data.len());
            for v in &strips.data {
                w.len(v.len());
                for a in v {
                    w.0.extend_from_slice(&a.to_bytes());
                }
            }
        }
        for path in [&self.rows.siblings, &self.cols.siblings, &self.z_siblings] {
            w.len(path.len());
            for h in path {
                w.0.extend_from_slice(h);
            }
        }
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let y = r.exts()?;
        let w = r.exts()?;
        let mut strips = || -> Result<Vec<Vec<Fp>>, WhirError> {
            (0..r.len(4)?)
                .map(|_| {
                    (0..r.len(8)?)
                        .map(|_| Fp::from_bytes(&r.array()?).ok_or(WhirError::Encoding))
                        .collect()
                })
                .collect()
        };
        let rows = strips()?;
        let cols = strips()?;
        let mut path = || -> Result<Vec<Digest>, WhirError> {
            (0..r.len(DIGEST_BYTES)?).map(|_| r.array()).collect()
        };
        let proof = Self {
            y,
            w,
            rows: Strips {
                data: rows,
                siblings: path()?,
            },
            cols: Strips {
                data: cols,
                siblings: path()?,
            },
            z_siblings: path()?,
        };
        r.finish()?;
        Ok(proof)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Shape,
    Merkle,
    Intersection,
    Partial,
    Bilinear,
}

#[derive(Debug, Clone, Copy)]
pub struct FpTensorZoda {
    r: usize,
    c: usize,
}

pub struct State {
    plan: FpTensorZoda,
    data: Vec<Fp>,
    x: Vec<Vec<Fp>>,
    y: Vec<Vec<Fp>>,
    trees: [MerkleTree; 3],
}

#[derive(Clone, Copy, Debug)]
pub enum Axis {
    Rows,
    Columns,
}

// The same linear code applies to the lifted partial evaluations.
fn encode<T: NttValue>(input: &[T]) -> Vec<T> {
    let mut v = vec![T::default(); 4 * input.len()];
    let mut power = Fp::ONE;
    for (slot, x) in v.iter_mut().zip(input) {
        *slot = *x * power;
        power *= Fp::GENERATOR;
    }
    ntt_dif(&mut v);
    bit_reverse_permute(&mut v);
    v
}

fn transpose(rows: &[Vec<Fp>]) -> Vec<Vec<Fp>> {
    let mut out = vec![vec![Fp::ZERO; rows.len()]; rows[0].len()];
    par::for_each_chunk_mut(&mut out, 32, |off, cols| {
        // Bound the number of live destination cache lines even with one worker.
        for (tile, strip) in cols.chunks_mut(64).enumerate() {
            let start = off + tile * 64;
            for (i, row) in rows.iter().enumerate() {
                for (col, &x) in strip.iter_mut().zip(&row[start..]) {
                    col[i] = x;
                }
            }
        }
    });
    out
}

fn indices(t: &mut Transcript, bits: usize, count: usize) -> Vec<usize> {
    // Independent draws with replacement, deduplicated only for transmission.
    // Sending the whole axis when shorter rules out a miss on that axis.
    if count >= 1 << bits {
        return (0..1 << bits).collect();
    }
    let mut v: Vec<_> = (0..count).map(|_| t.challenge_index(bits)).collect();
    v.sort_unstable();
    v.dedup();
    v
}

impl FpTensorZoda {
    pub fn new(row_vars: usize, col_vars: usize) -> Result<Self, Error> {
        if row_vars > 24 || col_vars > 24 || row_vars + col_vars + 5 >= usize::BITS as usize {
            return Err(Error::Shape);
        }
        Ok(Self {
            r: row_vars,
            c: col_vars,
        })
    }

    fn leaf(self, id: u8, index: usize, data: &[Fp]) -> Digest {
        let mut h = Sponge::new(12);
        h.absorb(DOMAIN);
        h.absorb(&[self.r as u8, self.c as u8, id]);
        h.absorb(&(index as u64).to_le_bytes());
        for x in data {
            h.absorb(&x.to_bytes());
        }
        let mut out = [0; DIGEST_BYTES];
        h.finalize_into(DOMAIN_LEAF, &mut out);
        out
    }

    /// Row-major, with the exact Fp values that enter the projection.
    pub fn commit(self, data: Vec<Fp>) -> Result<State, Error> {
        let (nr, nc) = (1 << self.r, 1 << self.c);
        if data.len() != nr * nc {
            return Err(Error::Shape);
        }
        let x = transpose(&par::map_range(nc, 8, |j| {
            let col: Vec<_> = data.chunks_exact(nc).map(|row| row[j]).collect();
            encode(&col)
        }));
        let y = transpose(&par::map_range(nr, 8, |i| {
            encode(&data[i * nc..(i + 1) * nc])
        }));
        let trees = [
            MerkleTree::new(par::map_range(x.len(), 8, |i| self.leaf(b'X', i, &x[i]))),
            MerkleTree::new(par::map_range(y.len(), 8, |i| self.leaf(b'Y', i, &y[i]))),
            MerkleTree::new(par::map_range(x.len(), 8, |i| {
                self.leaf(b'Z', i, &encode(&x[i]))
            })),
        ];
        Ok(State {
            plan: self,
            data,
            x,
            y,
            trees,
        })
    }

    fn bind(self, t: &mut Transcript, root: &Commitment, target: Target) {
        t.absorb(b"protocol", DOMAIN);
        t.absorb(b"shape", &[self.r as u8, self.c as u8]);
        t.absorb(b"samples", &(target.samples() as u64).to_le_bytes());
        t.absorb(b"roots", &root.to_bytes());
    }

    /// Call before open/verify on both sides for a standalone audit.
    pub fn sample_point(
        self,
        t: &mut Transcript,
        root: &Commitment,
        target: Target,
    ) -> (Vec<Ext5>, Vec<Ext5>) {
        t.absorb(b"mode", b"das");
        self.bind(t, root, target);
        (t.challenge_exts(self.r), t.challenge_exts(self.c))
    }

    fn queries(
        self,
        t: &mut Transcript,
        root: &Commitment,
        target: Target,
        point: (&[Ext5], &[Ext5]),
        y: &[Ext5],
        w: &[Ext5],
    ) -> (Vec<usize>, Vec<usize>) {
        self.bind(t, root, target);
        t.absorb_ext(b"row", point.0);
        t.absorb_ext(b"column", point.1);
        t.absorb_ext(b"y", y);
        t.absorb_ext(b"w", w);
        (
            indices(t, self.r + 2, target.samples()),
            indices(t, self.c + 2, target.samples()),
        )
    }

    fn check_strips(
        self,
        root: &Commitment,
        axis: Axis,
        ids: &[usize],
        strips: &Strips,
    ) -> Result<(), Error> {
        let (height, width, tag, expected) = match axis {
            Axis::Rows => (self.r + 2, 1 << self.c, b'X', root.rt_x),
            Axis::Columns => (self.c + 2, 1 << self.r, b'Y', root.rt_y),
        };
        if strips.data.len() != ids.len() || strips.data.iter().any(|s| s.len() != width) {
            return Err(Error::Shape);
        }
        let leaves = par::map_range(ids.len(), 8, |k| {
            (ids[k], self.leaf(tag, ids[k], &strips.data[k]))
        });
        if root_from_opening(height, &leaves, &strips.siblings) != Some(expected) {
            return Err(Error::Merkle);
        }
        Ok(())
    }

    pub fn verify(
        self,
        t: &mut Transcript,
        root: &Commitment,
        target: Target,
        rn: &[Ext5],
        rk: &[Ext5],
        p: &Opening,
    ) -> Result<Ext5, Error> {
        if rn.len() != self.r
            || rk.len() != self.c
            || p.y.len() != 1 << self.r
            || p.w.len() != 1 << self.c
        {
            return Err(Error::Shape);
        }
        let (rows, cols) = self.queries(t, root, target, (rn, rk), &p.y, &p.w);
        self.check_strips(root, Axis::Rows, &rows, &p.rows)?;
        self.check_strips(root, Axis::Columns, &cols, &p.cols)?;
        let (gn, gk) = (eq_table(rn), eq_table(rk));
        let (gy, gw) = (encode(&p.y), encode(&p.w));
        // Retain only the sampled intersections of each re-encoded row.
        let checks = par::map_range(rows.len(), 8, |l| {
            let (i, row) = (rows[l], &p.rows.data[l]);
            if dot_base(&gk, row) != gy[i] {
                return Err(Error::Partial);
            }
            let v = encode(row);
            let cross: Vec<_> = cols.iter().map(|&j| v[j]).collect();
            Ok(((i, self.leaf(b'Z', i, &v)), cross))
        });
        let mut z = Vec::with_capacity(rows.len());
        let mut cross = Vec::with_capacity(rows.len());
        for check in checks {
            let (leaf, cells) = check?;
            z.push(leaf);
            cross.push(cells);
        }
        if root_from_opening(self.r + 2, &z, &p.z_siblings) != Some(root.rt_z) {
            return Err(Error::Merkle);
        }
        par::map_range(cols.len(), 8, |k| {
            let (j, col) = (cols[k], &p.cols.data[k]);
            if dot_base(&gn, col) != gw[j] {
                return Err(Error::Partial);
            }
            let v = encode(col);
            if rows.iter().enumerate().any(|(l, &i)| v[i] != cross[l][k]) {
                return Err(Error::Intersection);
            }
            Ok(())
        })
        .into_iter()
        .collect::<Result<(), _>>()?;
        let value = dot(&gn, &p.y);
        if value != dot(&p.w, &gk) {
            return Err(Error::Bilinear);
        }
        Ok(value)
    }
}

impl State {
    pub fn commitment(&self) -> Commitment {
        Commitment {
            rt_x: self.trees[0].root(),
            rt_y: self.trees[1].root(),
            rt_z: self.trees[2].root(),
        }
    }

    /// Serve an arbitrary strictly increasing list of strip addresses.
    pub fn strips(&self, axis: Axis, ids: &[usize]) -> Result<Strips, Error> {
        let (data, tree) = match axis {
            Axis::Rows => (&self.x, &self.trees[0]),
            Axis::Columns => (&self.y, &self.trees[1]),
        };
        if ids.last().is_none_or(|&i| i >= data.len()) || ids.windows(2).any(|w| w[0] >= w[1]) {
            return Err(Error::Shape);
        }
        Ok(Strips {
            data: ids.iter().map(|&i| data[i].clone()).collect(),
            siblings: tree.open(ids),
        })
    }

    pub fn open(
        &self,
        t: &mut Transcript,
        target: Target,
        rn: &[Ext5],
        rk: &[Ext5],
    ) -> Result<(Opening, Ext5), Error> {
        let p = self.plan;
        if rn.len() != p.r || rk.len() != p.c {
            return Err(Error::Shape);
        }
        let (nr, nc) = (1 << p.r, 1 << p.c);
        let (gn, gk) = (eq_table(rn), eq_table(rk));
        let y = par::map_range(nr, 16, |i| dot_base(&gk, &self.data[i * nc..(i + 1) * nc]));
        let mut w = vec![Ext5::ZERO; nc];
        par::for_each_chunk_mut(&mut w, 32, |off, cols| {
            for (tile, strip) in cols.chunks_mut(256).enumerate() {
                let start = off + tile * 256;
                for (row, &a) in self.data.chunks_exact(nc).zip(&gn) {
                    for (dst, &x) in strip.iter_mut().zip(&row[start..]) {
                        *dst += a * x;
                    }
                }
            }
        });
        let value = dot(&gn, &y);
        let (r, c) = p.queries(t, &self.commitment(), target, (rn, rk), &y, &w);
        Ok((
            Opening {
                y,
                w,
                rows: self.strips(Axis::Rows, &r)?,
                cols: self.strips(Axis::Columns, &c)?,
                z_siblings: self.trees[2].open(&r),
            },
            value,
        ))
    }
}

// Product of (X - root) for erased coordinates. The locator and its two
// evaluation tables are independent of the column being recovered.
fn locator(roots: &[Fp]) -> Vec<Fp> {
    if roots.len() <= 32 {
        let mut p = vec![Fp::ONE];
        for &x in roots {
            p.push(Fp::ZERO);
            for j in (1..p.len()).rev() {
                p[j] = p[j - 1] - x * p[j];
            }
            p[0] *= -x;
        }
        return p;
    }
    let (left, right) = roots.split_at(roots.len() / 2);
    let (mut a, mut b) = (locator(left), locator(right));
    let len = roots.len() + 1;
    a.resize(len.next_power_of_two(), Fp::ZERO);
    b.resize(a.len(), Fp::ZERO);
    ntt(&mut a);
    ntt(&mut b);
    for (x, y) in a.iter_mut().zip(b) {
        *x *= y;
    }
    intt(&mut a);
    a.truncate(len);
    a
}

// Evaluate f(u/3) for all u^n = 1, reducing modulo X^n - 1 first.
fn off_coset(f: &[Fp], n: usize) -> Vec<Fp> {
    let step = Fp::GENERATOR.inverse();
    let mut w = Fp::ONE;
    let mut out = vec![Fp::ZERO; n];
    for (i, &x) in f.iter().enumerate() {
        out[i % n] += x * w;
        w *= step;
    }
    ntt(&mut out);
    out
}

impl FpTensorZoda {
    /// Recover from at least a quarter of X rows or Y columns. Supply the
    /// strictly increasing addresses used by [`State::strips`]. Check the multipath,
    /// then re-commit the interpolation to check agreement with all three trees.
    pub fn recover(
        self,
        root: &Commitment,
        axis: Axis,
        ids: &[usize],
        strips: &Strips,
    ) -> Result<Vec<Fp>, Error> {
        let (log, width) = match axis {
            Axis::Rows => (self.r, 1 << self.c),
            Axis::Columns => (self.c, 1 << self.r),
        };
        let n = 1 << log;
        if ids.len() < n {
            return Err(Error::Shape);
        }
        self.check_strips(root, axis, ids, strips)?;
        let ids = &ids[..n];
        let step = Fp::two_adic_generator(log + 2);
        let mut missing = Vec::with_capacity(3 * n);
        let mut w = Fp::ONE;
        let mut have = ids.iter().copied().peekable();
        for i in 0..4 * n {
            if have.next_if_eq(&i).is_none() {
                missing.push(w);
            }
            w *= step;
        }
        let mut e = locator(&missing);
        let inv: Vec<_> = off_coset(&e, n).into_iter().map(Fp::inverse).collect();
        e.resize(4 * n, Fp::ZERO);
        ntt(&mut e);
        let lines = par::map_range(width, 8, |k| {
            // Q(X) = E(X) P(3X) has degree < 4n and is zero at erased positions.
            let mut q = vec![Fp::ZERO; 4 * n];
            for (&i, s) in ids.iter().zip(&strips.data) {
                q[i] = s[k] * e[i];
            }
            intt(&mut q);
            let mut p = off_coset(&q, n);
            for (v, &d) in p.iter_mut().zip(&inv) {
                *v *= d;
            }
            intt(&mut p);
            p
        });
        let data = match axis {
            Axis::Rows => transpose(&lines),
            Axis::Columns => lines,
        };
        let recovered = self.commit(data.into_iter().flatten().collect())?;
        if recovered.commitment() != *root {
            return Err(Error::Merkle);
        }
        Ok(recovered.data)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::{poly::mle_eval_base, rng::SplitMix64};

    #[test]
    fn coset_matches_horner_and_both_axes_recover() {
        let mut rng = SplitMix64::new(33);
        let data: Vec<_> = (0..512).map(|_| rng.fp()).collect();
        let st = FpTensorZoda::new(4, 5)
            .unwrap()
            .commit(data.clone())
            .unwrap();
        let root = st.commitment();
        let mut x = Fp::GENERATOR;
        for col in &st.y {
            let v = data[..32].iter().rev().fold(Fp::ZERO, |s, &c| s * x + c);
            assert_eq!(col[0], v);
            x *= Fp::two_adic_generator(7);
        }
        for (axis, n) in [(Axis::Rows, 16), (Axis::Columns, 32)] {
            let ids: Vec<_> = (0..n).map(|i| (4 * i) + (i * i + 1) % 4).collect();
            let mut strips = st.strips(axis, &ids).unwrap();
            assert_eq!(st.plan.recover(&root, axis, &ids, &strips).unwrap(), data);
            assert!(st.plan.recover(&root, axis, &ids[1..], &strips).is_err());
            // Valid multipath, but a different doubly encoded table.
            let mut other = root;
            other.rt_z[0] ^= 1;
            assert_eq!(
                st.plan.recover(&other, axis, &ids, &strips),
                Err(Error::Merkle)
            );
            strips.data[0][0] += Fp::ONE;
            assert_eq!(
                st.plan.recover(&root, axis, &ids, &strips),
                Err(Error::Merkle)
            );
            assert!(st.strips(axis, &[1, 1]).is_err());
        }
    }

    #[test]
    fn rectangular_mle_samples_and_authentication() {
        let mut rng = SplitMix64::new(45);
        let plan = FpTensorZoda::new(8, 7).unwrap();
        let st = plan
            .commit((0..1 << 15).map(|_| rng.fp()).collect())
            .unwrap();
        let root = st.commitment();
        assert_eq!(root.to_bytes().len(), 150);
        assert_eq!(Commitment::from_bytes(&root.to_bytes()), root);
        for target in [Target::Das80, Target::Das128, Target::Qrom128] {
            let draw = || {
                let mut t = Transcript::new(b"audit");
                let point = plan.sample_point(&mut t, &root, target);
                (t, point)
            };
            let (mut t, (rn, rk)) = draw();
            let (proof, v) = st.open(&mut t, target, &rn, &rk).unwrap();
            assert_eq!(
                v,
                mle_eval_base(&st.data, &[rk.as_slice(), rn.as_slice()].concat())
            );
            let wire = proof.to_bytes();
            assert_eq!(proof.byte_len(), wire.len());
            let got = Opening::from_bytes(&wire).unwrap();
            assert_eq!(got, proof);
            let mut tv = draw().0;
            assert_eq!(plan.verify(&mut tv, &root, target, &rn, &rk, &got), Ok(v));
            assert_eq!(t.challenge_bytes32(), tv.challenge_bytes32());
            assert!(Opening::from_bytes(&wire[1..]).is_err());
            let check =
                |c: &Commitment, p: &Opening| plan.verify(&mut draw().0, c, target, &rn, &rk, p);
            for i in [0, 50, 100] {
                let mut b = root.to_bytes();
                b[i] ^= 1;
                assert!(check(&Commitment::from_bytes(&b), &proof).is_err());
            }
            let mut p = got;
            p.y[0] += Ext5::ONE;
            assert!(check(&root, &p).is_err());
            p.y[0] -= Ext5::ONE;
            p.cols.data[0][0] += Fp::ONE;
            assert!(check(&root, &p).is_err());
            p.cols.data[0][0] -= Fp::ONE;
            p.z_siblings.push([0; 50]);
            assert!(check(&root, &p).is_err());
        }
    }
}
