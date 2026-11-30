//! The MAC link of the zero-knowledge passkey on the `F_p` side (`p256_link_r1`, `p256_link_r3`,
//! `Dsig.Emit.P256.Link.linkDescriptor`).
//!
//! The passkey proves its binary half by VOLE-in-the-head and P-256 over `F_p`; both read the key
//! `(qx, qy)` and the digest `e`, 768 bits least significant first per number, as six 128-bit
//! blocks `X_0 .. X_5`. Both proofs commit the bits and a mask `b_r` per repetition `r`, then the
//! verifier draws `a_{r,j} ∈ GF(2^128) = GF(2)[Z] / (Z^128 + Z^7 + Z^2 + Z + 1)` and the prover
//! reveals `m_r = sum_j a_{r,j} X_j + b_r`. Each proof checks `m_r` against its own bits.
//!
//! This descriptor checks it with one eval check per repetition, over the integers:
//!
//! ```text
//!     sum_j A_{r,j}(Z) X_j(Z) + B_r(Z) - M_r(Z) - g(Z) T_r(Z) - 2 Q_r(Z) = 0
//! ```
//!
//! where the bits of `a`, `x`, `b`, `m` are the `0/1` coefficients, `T_r` is the quotient of
//! `sum_j A X + B` by `g` over `GF(2)` (committed bits) and `Q_r` the halved even remainder
//! (committed integers in `[-3, 384]`, stored plus `3` and range-pulled from a 512-row table).
//! The product `A X` is never committed: the prover's eval check is a weighted sum the hiding
//! mode folds into its channel check. The 96 byte limbs of `qx ‖ qy ‖ e` (little-endian) are
//! tied to the bits by a second eval check (`pack`); they are the interface to P-256.
//!
//! The challenges are drawn as in `panzk-passkey`'s `mac::challenges`: `a_{r,j}` is the first 16
//! bytes of `SHA-256("panzk-passkey/mac" || r || j || link)`, with `link` the 40 bytes of the
//! second-phase challenge here.

use std::sync::OnceLock;

use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{Phase2Public, PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError, commit_zk, verify_zk2_closed};

use crate::pinned::Pinned;
use crate::sha256::sha256;

/// Transcript label of the link.
pub const PROTOCOL: &[u8] = b"dsig-realcrypto/p256-link";
/// Shared bits: `qx`, `qy`, `e`.
pub const SHARED_BITS: usize = 768;
/// Blocks of 128 bits.
pub const BLOCKS: usize = SHARED_BITS / 128;
/// Byte limbs of the shared numbers.
pub const LIMBS: usize = SHARED_BITS / 8;
/// `Q_r[n] + QOFF` is what `q` stores.
pub const QOFF: i64 = 3;
/// The exponents of `g`.
const G_EXPS: [usize; 5] = [0, 1, 2, 7, 128];

/// `a · Z` in `GF(2^128)`.
pub fn mul_x(a: u128) -> u128 {
    (a << 1) ^ ((a >> 127) * 0x87)
}

/// The product in `GF(2^128)`, as `panzk-passkey`'s `mac::mul`.
pub fn gf_mul(a: u128, b: u128) -> u128 {
    let (mut acc, mut p) = (0u128, a);
    for i in 0..128 {
        if (b >> i) & 1 == 1 {
            acc ^= p;
        }
        p = mul_x(p);
    }
    acc
}

/// The challenges of `reps` repetitions from the link bytes.
pub fn challenges(link: &[u8], reps: usize) -> Vec<[u128; BLOCKS]> {
    (0..reps)
        .map(|r| {
            core::array::from_fn(|j| {
                let mut buf = b"panzk-passkey/mac".to_vec();
                buf.push(r as u8);
                buf.push(j as u8);
                buf.extend_from_slice(link);
                u128::from_le_bytes(sha256(&buf)[..16].try_into().expect("16 bytes"))
            })
        })
        .collect()
}

/// The link bytes of a second-phase challenge.
pub fn link_bytes(c: Ext5) -> Vec<u8> {
    c.to_bytes().to_vec()
}

/// The MAC `sum_j a_j X_j + b` of the shared bits.
pub fn mac(a: &[u128; BLOCKS], x: &[bool], b: u128) -> u128 {
    assert_eq!(x.len(), SHARED_BITS);
    (0..BLOCKS).fold(b, |acc, j| acc ^ gf_mul(a[j], block(x, j)))
}

/// Block `j` of the shared bits.
pub fn block(x: &[bool], j: usize) -> u128 {
    (0..128).fold(0u128, |v, k| v | ((x[128 * j + k] as u128) << k))
}

/// The shared bits of `(qx, qy, e)`, each a big-endian 32-byte number.
pub fn shared_bits(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32]) -> Vec<bool> {
    [qx, qy, e].iter().flat_map(|n| (0..256).map(move |k| (n[31 - k / 8] >> (k % 8)) & 1 == 1)).collect()
}

/// The secret side of the link: the shared bits, their limbs and the masks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkSecret {
    pub x: Vec<bool>,
    pub limbs: Vec<u8>,
    pub masks: Vec<u128>,
}

impl LinkSecret {
    /// The secret for `(qx, qy, e)` (big-endian) and one mask per repetition.
    pub fn new(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32], masks: &[u128]) -> Self {
        Self::of_bits(shared_bits(qx, qy, e), masks)
    }

    /// The secret holding `x` and the limbs packed from it.
    pub fn of_bits(x: Vec<bool>, masks: &[u128]) -> Self {
        assert_eq!(x.len(), SHARED_BITS);
        let limbs = (0..LIMBS).map(|l| (0..8).fold(0u8, |v, i| v | ((x[8 * l + i] as u8) << i))).collect();
        Self { x, limbs, masks: masks.to_vec() }
    }

    /// The MACs of every repetition under `a`.
    pub fn macs(&self, a: &[[u128; BLOCKS]]) -> Vec<u128> {
        a.iter().zip(&self.masks).map(|(ar, &b)| mac(ar, &self.x, b)).collect()
    }
}

/// How a prover picks `Q_r` once `T_r` and the revealed `M_r` are fixed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Half {
    /// The integer half of the even difference, rounded down when it is odd: the eval check
    /// refuses an odd difference.
    Integer,
    /// The difference times `2^-1` in `F_p`: the eval check holds, and an odd difference gives a
    /// `q` far outside `[0, 512)`, which the range pull refuses.
    Field,
}

/// What the prover reveals and how it fills the second phase.
#[derive(Clone, Copy, Debug)]
pub struct Reveal<'a> {
    /// The MACs revealed; `None` reveals the MACs of the committed bits.
    pub macs: Option<&'a [u128]>,
    pub half: Half,
}

impl Reveal<'_> {
    pub const HONEST: Reveal<'static> = Reveal { macs: None, half: Half::Integer };
}

/// The pinned link descriptor of one or three repetitions.
pub struct LinkCircuit {
    desc: PiopDescriptor,
    reps: usize,
}

/// Bit `i` of `v` as `0` or `1`.
fn bit(v: u128, i: usize) -> u64 {
    ((v >> i) & 1) as u64
}

/// `v` modulo `p`.
fn fp_i64(v: i64) -> Fp {
    if v >= 0 { Fp::new(v as u64) } else { Fp::ZERO - Fp::new(v.unsigned_abs()) }
}

fn fps(v: &[u64]) -> Vec<Fp> {
    v.iter().map(|&x| Fp::new(x)).collect()
}

impl LinkCircuit {
    /// `p256_link_r1` (`reps = 1`) or `p256_link_r3` (`reps = 3`).
    pub fn get(reps: usize) -> &'static Self {
        static R1: OnceLock<LinkCircuit> = OnceLock::new();
        static R3: OnceLock<LinkCircuit> = OnceLock::new();
        match reps {
            1 => R1.get_or_init(|| Self::new(Pinned::P256Link1.load(), 1)),
            3 => R3.get_or_init(|| Self::new(Pinned::P256Link3.load(), 3)),
            _ => panic!("the link is emitted for one and three repetitions"),
        }
    }

    fn new(desc: PiopDescriptor, reps: usize) -> Self {
        let c = Self { desc, reps };
        c.check_layout();
        c
    }

    /// The preprocessed columns and the checks are the layout this module fills.
    fn check_layout(&self) {
        let names: Vec<&str> = self.desc.tables().iter().map(|t| t.name()).collect();
        assert_eq!(names, ["link", "rng"]);
        let checks: Vec<&str> = self.desc.eval_checks().iter().map(|c| c.name()).collect();
        let want: Vec<String> = core::iter::once("pack".to_string()).chain((0..self.reps).map(|r| format!("mac{r}"))).collect();
        assert_eq!(checks, want);
        let (_, t) = self.desc.table("link").expect("link");
        let pre = |name: &str| {
            let (ci, _) = t.column(name).expect("preprocessed column");
            t.preprocessed_values(ci).expect("preprocessed")
        };
        let (e128, e256, pw, e8, lw) = (pre("e128"), pre("e256"), pre("pw"), pre("e8"), pre("lw"));
        for i in 0..t.rows() {
            assert_eq!(e128[i].value(), (i % 128) as u64);
            assert_eq!(e256[i].value(), (i % 256) as u64);
            assert_eq!(pw[i].value(), if i < SHARED_BITS { 1 << (i % 8) } else { 0 });
            assert_eq!(e8[i].value(), (i / 8) as u64);
            assert_eq!(lw[i].value(), (i < LIMBS) as u64);
            for j in 0..BLOCKS {
                assert_eq!(pre(&format!("bk{j}"))[i].value(), (i / 128 == j) as u64);
            }
            for r in 0..self.reps {
                assert_eq!(pre(&format!("qb{r}"))[i].value(), (i / 256 == r) as u64);
            }
        }
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn reps(&self) -> usize {
        self.reps
    }

    /// Committed cells: committed columns times rows, summed over the tables.
    pub fn committed_cells(&self) -> usize {
        self.cells(|c| c.kind() == ColumnKind::Committed)
    }

    /// Committed cells of the second phase.
    pub fn second_phase_committed_cells(&self) -> usize {
        self.cells(|c| c.kind() == ColumnKind::Committed && c.second_phase())
    }

    /// Public cells of the second phase (the challenges' bits and the revealed MACs).
    pub fn second_phase_public_cells(&self) -> usize {
        self.cells(|c| c.kind() == ColumnKind::Public && c.second_phase())
    }

    fn cells(&self, pick: impl Fn(&dsig_piop::ir::Column) -> bool) -> usize {
        self.desc.tables().iter().map(|t| t.rows() * t.columns().iter().filter(|c| pick(c)).count()).sum()
    }

    /// The first-phase witness: bits, masks, limbs.
    fn first_phase(&self, s: &LinkSecret) -> Witness<'_> {
        assert_eq!(s.masks.len(), self.reps, "one mask per repetition");
        let rows = self.desc.table("link").expect("link").1.rows();
        let mut x = vec![0u64; rows];
        let mut b = vec![0u64; rows];
        let mut limb = vec![0u64; rows];
        for (k, &v) in s.x.iter().enumerate() {
            x[k] = v as u64;
        }
        for (r, &m) in s.masks.iter().enumerate() {
            for i in 0..128 {
                b[128 * r + i] = bit(m, i);
            }
        }
        for (l, &v) in s.limbs.iter().enumerate() {
            limb[l] = v as u64;
        }
        let mut w = Witness::new(&self.desc);
        for (col, v) in [("x", &x), ("b", &b), ("limb", &limb)] {
            w.set("link", col, fps(v)).expect("first-phase column");
        }
        w
    }

    /// The second-phase public columns at challenge `c` with revealed MACs `macs`.
    fn public_phase2(&self, c: Ext5, macs: &[u128]) -> Vec<(String, Vec<Fp>)> {
        let rows = self.desc.table("link").expect("link").1.rows();
        let a = challenges(&link_bytes(c), self.reps);
        let mut out = Vec::new();
        for (r, ar) in a.iter().enumerate() {
            let mut col = vec![0u64; rows];
            for (j, &aj) in ar.iter().enumerate() {
                for i in 0..128 {
                    col[128 * j + i] = bit(aj, i);
                }
            }
            out.push((format!("a{r}"), fps(&col)));
        }
        let mut m = vec![0u64; rows];
        for (r, &mr) in macs.iter().enumerate() {
            for i in 0..128 {
                m[128 * r + i] = bit(mr, i);
            }
        }
        out.push(("m".to_string(), fps(&m)));
        out
    }

    /// Prove the link of `s`, binding `external` (the other proof's commitment) before the
    /// challenge. Returns the proof, the revealed MACs and the challenge.
    pub fn prove(&self, s: &LinkSecret, external: &[u8], reveal: Reveal, rng: &mut XofRng) -> (ZkPiopProof, Vec<u128>, Ext5) {
        let mut t = Transcript::new(PROTOCOL);
        let mut w = self.first_phase(s);
        let p2 = commit_zk(&w, rng, &mut t).expect("complete first phase").draw_phase2(external, &mut t);
        let c = p2.challenge();
        let a = challenges(&link_bytes(c), self.reps);
        let macs = reveal.macs.map_or_else(|| s.macs(&a), <[u128]>::to_vec);
        assert_eq!(macs.len(), self.reps);
        for (name, v) in self.public_phase2(c, &macs) {
            w.set("link", &name, v).expect("second-phase public column");
        }
        let (tcol, qcol, mult) = self.second_phase_committed(s, &a, &macs, reveal.half);
        w.set("link", "t", tcol).expect("t");
        w.set("link", "q", qcol).expect("q");
        w.set("rng", "mult", mult).expect("mult");
        let (proof, keccak) = p2.finish(&w, rng, &mut t).expect("complete witness");
        assert!(keccak.is_empty());
        (proof, macs, c)
    }

    /// `t`, `q` and the range multiplicity for revealed MACs `macs`.
    fn second_phase_committed(&self, s: &LinkSecret, a: &[[u128; BLOCKS]], macs: &[u128], half: Half) -> (Vec<Fp>, Vec<Fp>, Vec<Fp>) {
        let rows = self.desc.table("link").expect("link").1.rows();
        let rng_rows = self.desc.table("rng").expect("rng").1.rows();
        let mut tcol = vec![Fp::ZERO; rows];
        let mut qcol = vec![Fp::new(QOFF as u64); rows];
        for (r, ar) in a.iter().enumerate() {
            let (tq, q) = quotient_and_half(ar, &s.x, s.masks[r], macs[r], half);
            for i in 0..128 {
                tcol[128 * r + i] = Fp::new(bit(tq, i));
            }
            for (n, &v) in q.iter().enumerate() {
                qcol[256 * r + n] = v;
            }
        }
        let mut mult = vec![0u64; rng_rows];
        for v in &qcol {
            if let Some(m) = mult.get_mut(v.value() as usize) {
                *m += 1;
            }
        }
        (tcol, qcol, fps(&mult))
    }

    /// Verify a link proof whose prover revealed `macs`, against the same `external` bytes.
    pub fn verify(&self, external: &[u8], macs: &[u128], proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        if macs.len() != self.reps {
            return Err(ZkVerifyError::Shape);
        }
        let public = PublicInputs::new(&self.desc);
        let values = |c: Ext5, p: &mut Phase2Public<'_>| -> Result<(), WitnessError> {
            for (name, v) in self.public_phase2(c, macs) {
                p.set("link", &name, v)?;
            }
            Ok(())
        };
        verify_zk2_closed(&public, proof, external, values, &mut Transcript::new(PROTOCOL))
    }
}

/// The `GF(2)` quotient `T` of `sum_j A_j X_j + B` by `g`, and the stored halves `Q + QOFF` of
/// `sum_j A_j X_j + B - M - g T` over the integers (256 coefficients), for revealed `m`.
pub fn quotient_and_half(a: &[u128; BLOCKS], x: &[bool], b: u128, m: u128, half: Half) -> (u128, Vec<Fp>) {
    // P = sum_j A_j X_j over Z, degree at most 254.
    let mut p = [0i64; 256];
    for (j, &aj) in a.iter().enumerate() {
        for e in 0..128 {
            if bit(aj, e) == 1 {
                for k in 0..128 {
                    p[e + k] += x[128 * j + k] as i64;
                }
            }
        }
    }
    // The quotient over GF(2): long division of (P mod 2) + B by g.
    let mut s = [false; 256];
    for n in 0..256 {
        s[n] = (p[n] & 1 == 1) ^ (n < 128 && bit(b, n) == 1);
    }
    let mut tq = 0u128;
    for deg in (128..256).rev() {
        if s[deg] {
            tq |= 1u128 << (deg - 128);
            for &g in &G_EXPS {
                s[deg - 128 + g] ^= true;
            }
        }
    }
    let half_of = |d: i64| match half {
        Half::Integer => fp_i64(d.div_euclid(2) + QOFF),
        Half::Field => fp_i64(d) * Fp::TWO.inverse() + Fp::new(QOFF as u64),
    };
    let q = (0..256)
        .map(|n| {
            let gt: i64 = G_EXPS.iter().filter(|&&g| n >= g && n - g < 128).map(|&g| bit(tq, n - g) as i64).sum();
            let bm = if n < 128 { bit(b, n) as i64 - bit(m, n) as i64 } else { 0 };
            half_of(p[n] + bm - gt)
        })
        .collect();
    (tq, q)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Z^128 = Z^7 + Z^2 + Z + 1`, and the product is a commutative ring product.
    #[test]
    fn the_field_is_gf2_128() {
        assert_eq!(gf_mul(1u128 << 127, 2), 0x87);
        let (a, b, c) = (0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128, 0xdead_beef_u128 << 70, 0x55u128);
        assert_eq!(gf_mul(a, b ^ c), gf_mul(a, b) ^ gf_mul(a, c));
        assert_eq!(gf_mul(a, b), gf_mul(b, a));
        assert_eq!(gf_mul(gf_mul(a, b), c), gf_mul(a, gf_mul(b, c)));
    }

    /// The honest remainder is the MAC: `T` and `Q` close the identity with `Q` in range.
    #[test]
    fn honest_halves_are_in_range() {
        let x: Vec<bool> = (0..SHARED_BITS).map(|i| (i * 7 + i / 5) % 3 == 0).collect();
        let a = challenges(b"some link", 3);
        for (r, ar) in a.iter().enumerate() {
            let b = 0x0f0f_1234_u128 << (40 + r);
            let (_, q) = quotient_and_half(ar, &x, b, mac(ar, &x, b), Half::Integer);
            assert!(q.iter().all(|v| v.value() < 512), "q in [0, 512)");
            let (_, qf) = quotient_and_half(ar, &x, b, mac(ar, &x, b), Half::Field);
            assert_eq!(q, qf, "the two halves agree on an even difference");
        }
    }
}
