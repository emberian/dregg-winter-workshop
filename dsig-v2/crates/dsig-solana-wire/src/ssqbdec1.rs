// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host side of SolanaLift.Decider.Spec. This is a transparent proof for four
//! inhomogeneous gates, with 32 witness words and 32 public frame words.
//! A registration is the 80-byte MOSDESC1 followed by the SHA-256 root of
//! the four encoded matrices. A key must come from the registered circuit.
//! The hash callback must implement SHA-256, including on Merkle leaves.

use crate::field::{Ext3 as E, GF2_64};
use alloc::{vec, vec::Vec};

pub type Digest = [u8; 32];
pub type Sha256 = fn(&[u8]) -> Digest;
pub type Frame = [u8; 256];
pub const CRANKS: usize = 4;
pub const BATCH: usize = 33;
const QUERIES: usize = CRANKS * BATCH;
const ALGEBRA: usize = 1304;
pub const HEADER: usize = ALGEBRA + CRANKS * 32;
const QUERY: usize = 2960;
pub const PAYLOAD: usize = HEADER + QUERIES * QUERY;
pub const PROOF_PREFIX: usize = 64;
/// 8-byte domain tag `"SSQBMOS2"` of the forgeable 4-row (`gateVars = 2`) `SSQBDEC1` key schedule.
pub const FOUR_ROW_DOMAIN_TAG: [u8; 8] = *b"SSQBMOS2";
/// 12-byte sBPF `lddw` encoding fragment of `0x32534F4D42515353` (`"SSQB"` ++ 4 zero bytes ++ `"MOS2"`).
pub const FOUR_ROW_LDDW_MARKER: [u8; 12] = [
    b'S', b'S', b'Q', b'B', 0, 0, 0, 0, b'M', b'O', b'S', b'2',
];
const Z: E = E::ZERO;
const U: E = E::ONE;

/// Returns `true` iff `bytes` has the exact wire length and 4x256 `MOSDESC1` dense header
/// of a 4-row (`gateVars = 2`) `SSQBDEC1` payload.
pub fn is_four_row_payload(bytes: &[u8]) -> bool {
    bytes.len() == PAYLOAD && bytes[256..336] == descriptor()
}

/// Returns `true` iff an sBPF executable contains the 4-row `SSQBMOS2` (`gateVars = 2`) domain
/// constant in either `.rodata` or an sBPF `lddw` instruction immediate.
pub fn elf_has_four_row_domain(so: &[u8]) -> bool {
    so.windows(FOUR_ROW_DOMAIN_TAG.len())
        .any(|w| w == FOUR_ROW_DOMAIN_TAG)
        || so
            .windows(FOUR_ROW_LDDW_MARKER.len())
            .any(|w| w == FOUR_ROW_LDDW_MARKER)
}

/// Derive the 32-byte `decider_key_id` of Lean's 4-row `frameFixtureCircuit`
/// (`SolanaLift/Decider/Sound.lean`), which admits a trivial witness for every 256-byte frame
/// and must never authorize a live custody vault.
pub fn frame_fixture_key_id(hash: Sha256) -> Digest {
    let mut m = [[Z; 256]; 4];
    for idx in 0..256usize {
        let g = idx % 4;
        let u = idx / 4;
        m[0][idx] = if g == 0 {
            if u == 0 {
                U
            } else if u % 2 == 1 {
                E([(u / 2 + 1) as u64, 1, 0])
            } else {
                Z
            }
        } else if u == 2 * (2 * g + 1) || u == 2 * (4 * g) + 1 {
            U
        } else {
            Z
        };
        m[1][idx] = if g == 0 {
            if u == 2 { U } else { Z }
        } else if u == 2 * (2 * g + 2) {
            U
        } else {
            Z
        };
        m[2][idx] = if g == 0 {
            if u == 4 { U } else { Z }
        } else if u == 2 * (2 * g + 3) {
            U
        } else {
            Z
        };
        m[3][idx] = if u == 0 { U } else { Z };
    }
    Circuit(m).key_id(hash)
}

/// A, B, C, D, with the gate in the low two bits of the column-major index.
/// A(z) B(z) + C(z) + sum(D) = 0 on every row.
pub struct Circuit(pub [[E; 256]; 4]);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Key,
    Gate(usize),
    Layout,
    Sumcheck,
    Batch,
    Opening,
}

fn descriptor() -> Vec<u8> {
    let mut d = b"MOSDESC1".to_vec();
    d.extend(10u32.to_le_bytes());
    d.extend(4u32.to_le_bytes());
    for i in 0..4u32 {
        d.extend(i.to_le_bytes());
        d.extend(8u32.to_le_bytes());
        d.extend((u64::from(i) * 256).to_le_bytes());
    }
    d
}

fn key(hash: Sha256, registration: &[u8]) -> Digest {
    let mut buf = b"SSQBMOS2".to_vec();
    for word in [2u64, 6, QUERIES as u64 + (4 << 32)] {
        buf.extend(word.to_le_bytes());
    }
    buf.extend(registration);
    hash(&buf)
}

fn elem(bytes: &[u8]) -> E {
    E::from_bytes(bytes[..24].try_into().unwrap())
}

fn public(frame: &Frame) -> Vec<E> {
    frame
        .chunks_exact(8)
        .map(|b| E([u64::from_le_bytes(b.try_into().unwrap()), 0, 0]))
        .collect()
}

fn absorb(hash: Sha256, digest: &mut Digest, msg: &[u8]) -> E {
    *digest = hash(&[digest.as_slice(), msg].concat());
    elem(digest)
}

fn fold(v: &mut Vec<E>, r: E) {
    for i in 0..v.len() / 2 {
        let a = v[2 * i];
        v[i] = a + r * (a + v[2 * i + 1]);
    }
    v.truncate(v.len() / 2);
}

fn mle(mut v: Vec<E>, point: &[E]) -> E {
    for &r in point {
        fold(&mut v, r);
    }
    v[0]
}

fn combine(v: [E; 4], g: E) -> E {
    v[0] + g * (v[1] + g * (v[2] + g * v[3]))
}

// Normalized subspace polynomials. The first row has coordinates
// 2,4,...,8192. Each quotient by {0,1} removes one variable.
struct Domain([[GF2_64; 13]; 10]);

impl Domain {
    fn new() -> Self {
        let mut rows = [[GF2_64::ZERO; 13]; 10];
        rows[0] = core::array::from_fn(|i| GF2_64(2 << i));
        let quotient = |x: GF2_64| x.square() + x;
        for s in 1..10 {
            let inv = quotient(rows[s - 1][0]).inverse();
            for j in 0..13 - s {
                rows[s][j] = quotient(rows[s - 1][j + 1]) * inv;
            }
        }
        Self(rows)
    }

    fn point(&self, s: usize, mut j: usize) -> E {
        let mut x = 0;
        while j != 0 {
            x ^= self.0[s][j.trailing_zeros() as usize].0;
            j &= j - 1;
        }
        E([x, 0, 0])
    }

    fn encode(&self, level: usize, v: &[E]) -> Vec<E> {
        if v.len() == 1 {
            return vec![v[0]; 16];
        }
        let half = |diff: bool| {
            v.chunks_exact(2)
                .map(|p| if diff { p[0] + p[1] } else { p[0] })
                .collect::<Vec<_>>()
        };
        let even = self.encode(level + 1, &half(false));
        let delta = self.encode(level + 1, &half(true));
        let mut out = Vec::with_capacity(2 * even.len());
        for (j, (a, d)) in even.into_iter().zip(delta).enumerate() {
            let lo = a + self.point(level, j) * d;
            out.extend([lo, lo + d]);
        }
        out
    }
}

struct Tree {
    bytes: Vec<u8>,
    width: usize,
    levels: Vec<Vec<Digest>>,
}

impl Tree {
    fn new(hash: Sha256, domain: &Domain, level: usize, width: usize, values: &[E]) -> Self {
        let bytes: Vec<_> = domain
            .encode(level, values)
            .into_iter()
            .flat_map(|x| x.to_bytes())
            .collect();
        let leaves: Vec<_> = bytes.chunks_exact(width).map(hash).collect();
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let next = levels
                .last()
                .unwrap()
                .chunks_exact(2)
                .map(|p| hash(p.as_flattened()))
                .collect();
            levels.push(next);
        }
        Self {
            bytes,
            width,
            levels,
        }
    }
    fn root(&self) -> Digest {
        self.levels.last().unwrap()[0]
    }
    fn open(&self, mut index: usize, out: &mut Vec<u8>) {
        out.extend(&self.bytes[index * self.width..(index + 1) * self.width]);
        for layer in &self.levels[..self.levels.len() - 1] {
            out.extend(layer[index ^ 1]);
            index >>= 1;
        }
    }
}

impl Circuit {
    /// The two fields to pin in the registration. The root is of the
    /// encoded matrix table, not a digest of source code.
    pub fn registration(&self, hash: Sha256) -> [u8; 112] {
        let mut reg = [0; 112];
        reg[..80].copy_from_slice(&descriptor());
        reg[80..]
            .copy_from_slice(&Tree::new(hash, &Domain::new(), 0, 96, self.0.as_flattened()).root());
        reg
    }
    pub fn key_id(&self, hash: Sha256) -> Digest {
        key(hash, &self.registration(hash))
    }

    /// Prove only a satisfying assignment of the registered circuit. Returns
    /// the proof account data following the 64-byte upload prefix.
    pub fn prove(
        &self,
        hash: Sha256,
        pinned: Digest,
        frame: &Frame,
        witness: &[E; 32],
    ) -> Result<Vec<u8>, Error> {
        self.prove_committing(hash, pinned, frame, witness, self, witness)
    }

    /// The prover a verifier has to be tested against: it argues about this
    /// circuit and `witness`, and builds the trees and the key from the
    /// matrices of `committed` and from `opened`. Every path and every link
    /// between two stages of such a proof holds. Only the last fold of a
    /// tree differs from the final value of the argument, unless the tables
    /// are the same, and then this is `prove`.
    #[doc(hidden)]
    pub fn prove_committing(
        &self,
        hash: Sha256,
        pinned: Digest,
        frame: &Frame,
        witness: &[E; 32],
        committed: &Circuit,
        opened: &[E; 32],
    ) -> Result<Vec<u8>, Error> {
        let mut z: Vec<E> = witness
            .iter()
            .copied()
            .zip(public(frame))
            .flat_map(|(w, x)| [w, x])
            .collect();
        let mut gates: [Vec<E>; 4] = core::array::from_fn(|m| {
            (0..4)
                .map(|g| {
                    z.iter().enumerate().fold(Z, |sum, (i, &x)| {
                        sum + self.0[m][4 * i + g] * if m == 3 { U } else { x }
                    })
                })
                .collect()
        });
        for g in 0..4 {
            if gates[0][g] * gates[1][g] + gates[2][g] + gates[3][g] != Z {
                return Err(Error::Gate(g));
            }
        }
        let domain = Domain::new();
        let mut matrices = self.0.each_ref().map(|m| m.to_vec());
        let mut wit = witness.to_vec();
        let mut tables = committed.0.each_ref().map(|m| m.to_vec());
        let mut opened = opened.to_vec();
        let mut wt = vec![Tree::new(hash, &domain, 0, 48, &opened)];
        let mut st = vec![Tree::new(hash, &domain, 0, 96, committed.0.as_flattened())];
        let mut out = frame.to_vec();
        out.extend(descriptor());
        out.extend(st[0].root());
        if key(hash, &out[256..]) != pinned {
            return Err(Error::Key);
        }
        out.extend(wt[0].root());
        let mut d = pinned;
        absorb(hash, &mut d, &out);
        let tau = [absorb(hash, &mut d, &[]), absorb(hash, &mut d, &[])];
        let mut eq: Vec<_> = (0..4)
            .map(|g| {
                (U + tau[0] + E::from_bit(g & 1 != 0)) * (U + tau[1] + E::from_bit(g & 2 != 0))
            })
            .collect();
        // For (a+Xb)(c+Xd), the three coefficients are ac, ad+bc, bd.
        // Multiplying the gate polynomial by the affine equality weight
        // raises its degree to three. The linear term is fixed by the claim.
        for _ in 0..2 {
            let mut coeff = [Z; 3];
            for i in (0..eq.len()).step_by(2) {
                let [a, b, c, k] = gates.each_ref().map(|v| v[i]);
                let [da, db, dc, dk] = gates.each_ref().map(|v| v[i] + v[i + 1]);
                let de = eq[i] + eq[i + 1];
                coeff[0] += eq[i] * (a * b + c + k);
                coeff[1] += eq[i] * da * db + de * (a * db + b * da + dc + dk);
                coeff[2] += de * da * db;
            }
            out.extend(coeff.into_iter().flat_map(|x| x.to_bytes()));
            let r = absorb(hash, &mut d, &out[out.len() - 72..]);
            for v in gates.iter_mut().chain(&mut matrices).chain(&mut tables) {
                fold(v, r);
            }
            fold(&mut eq, r);
        }
        st.push(Tree::new(hash, &domain, 2, 96, &tables.concat()));
        out.extend(st[1].root());
        absorb(hash, &mut d, &st[1].root());
        out.extend(gates.iter().flat_map(|v| v[0].to_bytes()));
        let gamma = absorb(hash, &mut d, &out[576..]);
        let at = |ms: &[Vec<E>; 4], i: usize| combine([ms[0][i], ms[1][i], ms[2][i], Z], gamma);
        for j in 0..6 {
            let mut coeff = [Z; 2];
            for i in (0..z.len()).step_by(2) {
                let a = at(&matrices, i);
                coeff[0] += a * z[i] + gamma * gamma * gamma * matrices[3][i];
                coeff[1] += (a + at(&matrices, i + 1)) * (z[i] + z[i + 1]);
            }
            out.extend(coeff.into_iter().flat_map(|x| x.to_bytes()));
            let r = absorb(hash, &mut d, &out[out.len() - 48..]);
            for v in matrices.iter_mut().chain(&mut tables) {
                fold(v, r);
            }
            fold(&mut z, r);
            if j > 0 {
                fold(&mut wit, r);
                fold(&mut opened, r);
            }
            let start = out.len();
            if (1..5).contains(&j) {
                wt.push(Tree::new(hash, &domain, j, 48, &opened));
                out.extend(wt.last().unwrap().root());
            }
            if j % 2 == 1 {
                st.push(Tree::new(hash, &domain, 3 + j, 96, &tables.concat()));
                out.extend(st.last().unwrap().root());
            }
            if out.len() != start {
                absorb(hash, &mut d, &out[start..]);
            }
        }
        out.extend(wit[0].to_bytes());
        out.extend(matrices.iter().flat_map(|m| m[0].to_bytes()));
        assert_eq!(out.len(), ALGEBRA);
        absorb(hash, &mut d, &out[1184..]);
        absorb(hash, &mut d, &[]);
        out.reserve(PAYLOAD - ALGEBRA);
        out.resize(HEADER, 0);
        for b in 0..CRANKS {
            let start = out.len();
            for _ in 0..BATCH {
                d = hash(&d);
                for (i, t) in wt.iter().enumerate() {
                    t.open((d[0] as usize) >> i, &mut out);
                }
                let q = (u16::from_le_bytes([d[4], d[5]]) & 4095) as usize;
                for (i, t) in st.iter().enumerate() {
                    t.open(q >> (2 * i), &mut out);
                }
            }
            let digest = hash(&out[start..]);
            out[ALGEBRA + b * 32..ALGEBRA + (b + 1) * 32].copy_from_slice(&digest);
        }
        assert_eq!(out.len(), PAYLOAD);
        Ok(out)
    }
}

/// The two terminal evaluations checked against the two initial commitments.
/// Coordinates are LSB-first. A consumer of a reduced claim must also check
/// its commitment identifiers and points before using these values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Openings {
    pub witness_root: Digest,
    pub structure_root: Digest,
    pub witness_point: [E; 5],
    pub structure_point: [E; 10],
    pub witness_value: E,
    pub structure_value: E,
}

struct Path<'a> {
    roots: [&'a [u8]; 5],
    point: &'a [E],
    value: E,
}

impl Path<'_> {
    fn check(
        &self,
        hash: Sha256,
        domain: &Domain,
        mut index: usize,
        bytes: &mut &[u8],
    ) -> Result<(), Error> {
        let step = self.point.len() / 5;
        let width = 1usize << step;
        let mut link = None;
        for (s, root) in self.roots.iter().enumerate() {
            let level = step * s;
            let (leaf, rest) = bytes.split_at(width * 24);
            *bytes = rest;
            let mut values: Vec<E> = leaf.chunks_exact(24).map(elem).collect();
            if let Some((slot, prev)) = link {
                if values[slot] != prev {
                    return Err(Error::Opening);
                }
            }
            let mut cur = hash(leaf);
            let mut j = index;
            for _ in 0..self.point.len() + 4 - level - step {
                let (sib, rest) = bytes.split_at(32);
                *bytes = rest;
                cur = if j & 1 == 0 {
                    hash(&[cur.as_slice(), sib].concat())
                } else {
                    hash(&[sib, cur.as_slice()].concat())
                };
                j >>= 1;
            }
            if cur.as_slice() != *root {
                return Err(Error::Opening);
            }
            for t in 0..step {
                let count = values.len() / 2;
                for i in 0..count {
                    let r = self.point[level + t] + domain.point(level + t, index * count + i);
                    values[i] = values[2 * i] + r * (values[2 * i] + values[2 * i + 1]);
                }
                values.truncate(count);
            }
            link = Some((index % width, values[0]));
            index >>= step;
        }
        if link.unwrap().1 != self.value {
            return Err(Error::Opening);
        }
        Ok(())
    }
}

/// Verify without the circuit matrices, a witness or any prover-side state.
pub fn verify(hash: Sha256, pinned: Digest, frame: &Frame, p: &[u8]) -> Result<Openings, Error> {
    if p.len() != PAYLOAD || p[..256] != *frame || p[256..336] != descriptor() {
        return Err(Error::Layout);
    }
    if key(hash, &p[256..368]) != pinned {
        return Err(Error::Key);
    }
    let at = |off: usize| elem(&p[off..]);
    let mut d = pinned;
    absorb(hash, &mut d, &p[..400]);
    let tau = [absorb(hash, &mut d, &[]), absorb(hash, &mut d, &[])];
    let mut point = [Z; 10];
    let mut claim = Z;
    let mut eq = U;
    for (i, o) in [400, 472].into_iter().enumerate() {
        let r = absorb(hash, &mut d, &p[o..o + 72]);
        point[i] = r;
        eq *= U + tau[i] + r;
        let (c0, c2, c3) = (at(o), at(o + 24), at(o + 48));
        claim = c0 + r * (claim + c2 + c3 + r * (c2 + r * c3));
    }
    let v = [576, 600, 624, 648].map(at);
    if claim != eq * (v[0] * v[1] + v[2] + v[3]) {
        return Err(Error::Sumcheck);
    }
    absorb(hash, &mut d, &p[544..576]);
    let gamma = absorb(hash, &mut d, &p[576..672]);
    claim = combine(v, gamma);
    for (j, (o, end)) in [
        (672, 720),
        (720, 832),
        (832, 912),
        (912, 1024),
        (1024, 1104),
        (1104, 1184),
    ]
    .into_iter()
    .enumerate()
    {
        let r = absorb(hash, &mut d, &p[o..o + 48]);
        point[j + 2] = r;
        claim = at(o) + r * (claim + at(o + 24) + r * at(o + 24));
        if end > o + 48 {
            absorb(hash, &mut d, &p[o + 48..end]);
        }
    }
    let wp: [E; 5] = point[3..8].try_into().unwrap();
    let w = at(1184);
    let z = w + point[2] * (w + mle(public(frame), &wp));
    let [a, b, c, k] = [1208, 1232, 1256, 1280].map(at);
    if claim != combine([a * z, b * z, c * z, k], gamma) {
        return Err(Error::Sumcheck);
    }
    point[8] = absorb(hash, &mut d, &p[1184..ALGEBRA]);
    point[9] = absorb(hash, &mut d, &[]);
    let m = mle(vec![a, b, c, k], &point[8..]);
    let root = |o: usize| &p[o..o + 32];
    let wit = Path {
        roots: [368, 768, 880, 960, 1072].map(root),
        point: &wp,
        value: w,
    };
    let st = Path {
        roots: [336, 544, 800, 992, 1152].map(root),
        point: &point,
        value: m,
    };
    let domain = Domain::new();
    for (i, batch) in p[HEADER..].chunks_exact(BATCH * QUERY).enumerate() {
        if hash(batch) != root(ALGEBRA + 32 * i) {
            return Err(Error::Batch);
        }
        for mut q in batch.chunks_exact(QUERY) {
            d = hash(&d);
            wit.check(hash, &domain, d[0] as usize, &mut q)?;
            st.check(
                hash,
                &domain,
                usize::from(u16::from_le_bytes([d[4], d[5]]) & 4095),
                &mut q,
            )?;
            debug_assert!(q.is_empty());
        }
    }
    Ok(Openings {
        witness_root: root(368).try_into().unwrap(),
        structure_root: root(336).try_into().unwrap(),
        witness_point: wp,
        structure_point: point,
        witness_value: w,
        structure_value: m,
    })
}

/// Recompute the initial witness commitment when the reduced evaluations
/// are independently known to the receiver.
pub fn witness_root(hash: Sha256, witness: &[E; 32]) -> Digest {
    Tree::new(hash, &Domain::new(), 0, 48, witness).root()
}
