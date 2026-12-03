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
//! The challenges are drawn as in `panzk-passkey`'s `mac::challenges` via 400-bit
//! `TurboSHAKE256` (`DOMAIN_IDEAL_ORACLE`): first a 400-bit digest of
//! `("panzk-passkey/mac/v2" || len(link) || link)`, then per `(r, j)` the first 16 bytes of
//! `TurboSHAKE256(seed400 || r || j)`.

use std::sync::OnceLock;

use dsig_binfield::clmul::clmul_u64;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{
    LinkedTailTarget, Phase2Public, PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError, commit_zk,
    commit_zk_with_target, verify_zk2_closed, verify_zk2_closed_with_target,
};

use crate::p256_ecdsa::{PublicKey, U256, verify_prehash};
use crate::p256_ecdsa_circuit::{Choices, EcdsaCircuit, Pt};
use crate::pinned::Pinned;

/// Transcript label of the standalone link (`p256_link_r1`, `p256_link_r3`).
pub const PROTOCOL: &[u8] = b"dsig-realcrypto/p256-link";
/// Transcript label of the composed P-256 ECDSA + 3-repetition MAC link (`p256_ecdsa_a_linked`).
pub const LINKED_PROTOCOL: &[u8] = b"dsig-realcrypto/p256-ecdsa-a-linked";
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

/// Constant-time product in `GF(2^128) = GF(2)[Z] / (Z^128 + Z^7 + Z^2 + Z + 1)` via carryless
/// 64×64 multiplication (`clmul_u64`, Karatsuba) and branch-free polynomial reduction.
#[inline]
pub fn gf_mul(a: u128, b: u128) -> u128 {
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    let p0 = clmul_u64(a0, b0);
    let p2 = clmul_u64(a1, b1);
    let pm = clmul_u64(a0 ^ a1, b0 ^ b1) ^ p0 ^ p2;
    let lo = p0 ^ (pm << 64);
    let hi = p2 ^ (pm >> 64);
    // Reduce `hi * Z^128` mod `Z^128 + Z^7 + Z^2 + Z + 1`:
    // overflow bits above degree 127 come from `hi << 7`, `hi << 2`, `hi << 1`.
    let top = (hi >> 121) ^ (hi >> 126) ^ (hi >> 127);
    let red_top = top ^ (top << 1) ^ (top << 2) ^ (top << 7);
    lo ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7) ^ red_top
}

/// The challenges of `reps` repetitions from the link bytes via 400-bit `TurboSHAKE256`
/// (`DOMAIN_IDEAL_ORACLE`) for full 128-bit QROM consistency.
pub fn challenges(link: &[u8], reps: usize) -> Vec<[u128; BLOCKS]> {
    let mut pre = Vec::with_capacity(20 + 8 + link.len());
    pre.extend_from_slice(b"panzk-passkey/mac/v2");
    pre.extend_from_slice(&(link.len() as u64).to_le_bytes());
    pre.extend_from_slice(link);
    let mut seed = [0u8; 50];
    turboshake256(&pre, DOMAIN_IDEAL_ORACLE, &mut seed);
    (0..reps)
        .map(|r| {
            core::array::from_fn(|j| {
                let mut buf = [0u8; 52];
                buf[..50].copy_from_slice(&seed);
                buf[50] = r as u8;
                buf[51] = j as u8;
                let mut out = [0u8; 16];
                turboshake256(&buf, DOMAIN_IDEAL_ORACLE, &mut out);
                u128::from_le_bytes(out)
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

/// Composed P-256 ECDSA (`p256_ecdsa_a_shared`, committed `(qx, qy, e)`) + 3-repetition
/// `GF(2^128)` MAC link (`p256_ecdsa_a_linked`), sharing one hiding WHIR commitment and opening.
///
/// The statement has **zero** public `(qx, qy, e)` columns: the verifier checks only the
/// 3-repetition MACs `m_0, m_1, m_2` at the joint Phase-2 challenge `c` drawn after binding
/// `external` (the binary VOLE-in-the-head commitment) to the hiding WHIR commitment.
pub struct EcdsaLinkedCircuit {
    desc: PiopDescriptor,
}

impl EcdsaLinkedCircuit {
    /// Fixed number of `GF(2^128)` MAC repetitions (`3` for 128-bit QROM soundness).
    pub const REPS: usize = 3;

    pub fn get() -> &'static Self {
        static CIRCUIT: OnceLock<EcdsaLinkedCircuit> = OnceLock::new();
        CIRCUIT.get_or_init(|| {
            let desc = Pinned::P256EcdsaALinked.load();
            let c = Self { desc };
            c.check_layout();
            c
        })
    }

    fn check_layout(&self) {
        let names: Vec<&str> = self.desc.tables().iter().map(|t| t.name()).collect();
        assert_eq!(names, ["ec", "fin", "key", "rng", "link", "link_rng"]);
        let checks: Vec<&str> = self.desc.eval_checks().iter().map(|c| c.name()).collect();
        assert_eq!(checks, ["pack", "iface", "mac0", "mac1", "mac2"]);
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn committed_cells(&self) -> usize {
        self.desc
            .tables()
            .iter()
            .map(|t| t.rows() * t.columns().iter().filter(|c| c.kind() == ColumnKind::Committed).count())
            .sum()
    }

    fn public_phase2(&self, c: Ext5, macs: &[u128; Self::REPS]) -> Vec<(String, Vec<Fp>)> {
        let rows = self.desc.table("link").expect("link").1.rows();
        let a = challenges(&link_bytes(c), Self::REPS);
        let mut out = Vec::with_capacity(Self::REPS + 1);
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

    fn second_phase_committed(
        &self,
        s: &LinkSecret,
        a: &[[u128; BLOCKS]],
        macs: &[u128; Self::REPS],
        half: Half,
    ) -> (Vec<Fp>, Vec<Fp>, Vec<Fp>) {
        let rows = self.desc.table("link").expect("link").1.rows();
        let rng_rows = self.desc.table("link_rng").expect("link_rng").1.rows();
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
}

/// First-phase state of [`EcdsaLinkedCircuit`] after witness assignment and `batch` commitment,
/// ready to absorb `external` (`vole_com`) and finish Phase 2 concurrently with the binary half.
pub struct EcdsaLinkedCommitted<'d> {
    circuit: &'d EcdsaLinkedCircuit,
    link_secret: LinkSecret,
    w: Witness<'d>,
    committed: dsig_piop::ZkCommitted<'d>,
    transcript: Transcript,
}

/// Second-phase state of [`EcdsaLinkedCircuit`] after absorbing `external` and squeezing the
/// joint Phase-2 challenge and revealed MACs.
pub struct EcdsaLinkedPhase2<'d> {
    circuit: &'d EcdsaLinkedCircuit,
    link_secret: LinkSecret,
    w: Witness<'d>,
    p2: dsig_piop::ZkPhase2<'d>,
    transcript: Transcript,
    macs: [u128; EcdsaLinkedCircuit::REPS],
    challenge: Ext5,
    half: Half,
}

impl<'d> EcdsaLinkedCommitted<'d> {
    /// Absorb `external` (the binary VOLE commitment) and squeeze the joint Phase-2 challenge
    /// together with the honest 3-repetition MACs.
    pub fn draw_phase2(self, external: &[u8]) -> EcdsaLinkedPhase2<'d> {
        self.draw_phase2_with_reveal(external, Reveal::HONEST)
    }

    /// Lower-level Phase-2 transition with explicit [`Reveal`] override.
    pub fn draw_phase2_with_reveal(mut self, external: &[u8], reveal: Reveal<'_>) -> EcdsaLinkedPhase2<'d> {
        let p2 = self.committed.draw_phase2(external, &mut self.transcript);
        let c = p2.challenge();
        let a = challenges(&link_bytes(c), EcdsaLinkedCircuit::REPS);
        let macs: [u128; EcdsaLinkedCircuit::REPS] = reveal
            .macs
            .map_or_else(|| self.link_secret.macs(&a), <[u128]>::to_vec)
            .try_into()
            .expect("3 MACs");
        EcdsaLinkedPhase2 {
            circuit: self.circuit,
            link_secret: self.link_secret,
            w: self.w,
            p2,
            transcript: self.transcript,
            macs,
            challenge: c,
            half: reveal.half,
        }
    }

    /// Absorb `external` and complete the hiding WHIR proof in one step.
    pub fn finish_linked(self, external: &[u8], rng: &mut XofRng) -> (ZkPiopProof, [u128; EcdsaLinkedCircuit::REPS], Ext5) {
        let p2 = self.draw_phase2(external);
        let macs = p2.macs;
        let c = p2.challenge;
        (p2.finish_linked(rng), macs, c)
    }
}

impl<'d> EcdsaLinkedPhase2<'d> {
    pub fn macs(&self) -> &[u128; EcdsaLinkedCircuit::REPS] {
        &self.macs
    }

    pub fn challenge(&self) -> Ext5 {
        self.challenge
    }

    /// Assign the second-phase `link` / `link_rng` columns and finish the hiding WHIR proof.
    pub fn finish_linked(mut self, rng: &mut XofRng) -> ZkPiopProof {
        let c = self.challenge;
        let a = challenges(&link_bytes(c), EcdsaLinkedCircuit::REPS);
        for (name, v) in self.circuit.public_phase2(c, &self.macs) {
            self.w.set("link", &name, v).expect("second-phase public column");
        }
        let (tcol, qcol, mult) = self.circuit.second_phase_committed(&self.link_secret, &a, &self.macs, self.half);
        self.w.set("link", "t", tcol).expect("t");
        self.w.set("link", "q", qcol).expect("q");
        self.w.set("link_rng", "mult", mult).expect("mult");
        let (proof, keccak) = self.p2.finish(&self.w, rng, &mut self.transcript).expect("complete witness");
        assert!(keccak.is_empty());
        proof
    }
}

impl EcdsaLinkedCircuit {
    /// Phase 1 of [`EcdsaLinkedCircuit::prove_linked`]: verify FIPS 186-5 ECDSA, assign the
    /// P-256 and first-phase `link` witness columns, and commit the first-phase `batch` oracle
    /// using default [`LinkedTailTarget::Qrom128`] (pure 400-bit QROM staggered WHIR `PairProof`).
    #[allow(clippy::too_many_arguments)]
    pub fn commit_linked<'d>(
        &'d self,
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        masks: &[u128; Self::REPS],
        rng: &mut XofRng,
    ) -> Option<EcdsaLinkedCommitted<'d>> {
        self.commit_linked_with_target(qx, qy, e, r, s, masks, LinkedTailTarget::Qrom128, rng)
    }

    /// [`Self::commit_linked`] with an explicit [`LinkedTailTarget`]. Callers requiring 128-bit
    /// QROM soundness MUST use [`LinkedTailTarget::Qrom128`].
    #[allow(clippy::too_many_arguments)]
    pub fn commit_linked_with_target<'d>(
        &'d self,
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        masks: &[u128; Self::REPS],
        target: LinkedTailTarget,
        rng: &mut XofRng,
    ) -> Option<EcdsaLinkedCommitted<'d>> {
        let secret = LinkSecret::new(qx, qy, e, masks);
        self.commit_linked_with_secret(qx, qy, e, r, s, secret, target, rng)
    }

    #[allow(clippy::too_many_arguments)]
    fn commit_linked_with_secret<'d>(
        &'d self,
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        link_secret: LinkSecret,
        target: LinkedTailTarget,
        rng: &mut XofRng,
    ) -> Option<EcdsaLinkedCommitted<'d>> {
        assert_eq!(link_secret.masks.len(), Self::REPS, "one mask per repetition");
        let (qxu, qyu, eu, ru, su) = (
            U256::from_be_bytes(qx),
            U256::from_be_bytes(qy),
            U256::from_be_bytes(e),
            U256::from_be_bytes(r),
            U256::from_be_bytes(s),
        );
        let pk = PublicKey::from_affine(qxu, qyu)?;
        if !verify_prehash(&pk, e, r, s) {
            return None;
        }
        let q = Pt::affine(qxu, qyu);
        let assign = EcdsaCircuit::get_a_shared().assign(&q, &eu, &Choices::honest(&q, &eu, &ru, &su));
        if !assign.closes {
            return None;
        }
        let mut w = Witness::new(&self.desc);
        assign.fill_into_by_name(&self.desc, &mut w);

        let link_rows = self.desc.table("link").expect("link").1.rows();
        let mut x = vec![0u64; link_rows];
        let mut b = vec![0u64; link_rows];
        let mut limb = vec![0u64; link_rows];
        for (k, &v) in link_secret.x.iter().enumerate() {
            x[k] = v as u64;
        }
        for (rep, &m) in link_secret.masks.iter().enumerate() {
            for i in 0..128 {
                b[128 * rep + i] = bit(m, i);
            }
        }
        for (l, &v) in link_secret.limbs.iter().enumerate() {
            limb[l] = v as u64;
        }
        for (col, v) in [("x", &x), ("b", &b), ("limb", &limb)] {
            w.set("link", col, fps(v)).expect("first-phase link column");
        }

        let mut transcript = Transcript::new(LINKED_PROTOCOL);
        let committed = commit_zk_with_target(&w, target, rng, &mut transcript).expect("complete first phase");
        Some(EcdsaLinkedCommitted { circuit: self, link_secret, w, committed, transcript })
    }

    /// Prove a FIPS 186-5 P-256 signature `(r, s)` on hidden `(qx, qy, e)` together with its
    /// 3-repetition `GF(2^128)` MAC link bound to `external` (the binary VOLE commitment) under
    /// default [`LinkedTailTarget::Qrom128`] (pure 400-bit QROM staggered WHIR `PairProof`).
    ///
    /// Returns `None` if `(qx, qy, e, r, s)` is not a valid FIPS 186-5 P-256 signature.
    /// Otherwise returns `(proof, macs, phase2_challenge)`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_linked(
        &self,
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        masks: &[u128; Self::REPS],
        external: &[u8],
        rng: &mut XofRng,
    ) -> Option<(ZkPiopProof, [u128; Self::REPS], Ext5)> {
        self.prove_linked_with_target(qx, qy, e, r, s, masks, LinkedTailTarget::Qrom128, external, rng)
    }

    /// [`Self::prove_linked`] with an explicit [`LinkedTailTarget`].
    #[allow(clippy::too_many_arguments)]
    pub fn prove_linked_with_target(
        &self,
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        masks: &[u128; Self::REPS],
        target: LinkedTailTarget,
        external: &[u8],
        rng: &mut XofRng,
    ) -> Option<(ZkPiopProof, [u128; Self::REPS], Ext5)> {
        let p2 = self
            .commit_linked_with_target(qx, qy, e, r, s, masks, target, rng)?
            .draw_phase2_with_reveal(external, Reveal::HONEST);
        let macs = p2.macs;
        let c = p2.challenge;
        Some((p2.finish_linked(rng), macs, c))
    }

    /// Lower-level prover allowing explicit `link_secret` and `reveal` overrides (used to test
    /// interface-mismatch and forged-MAC rejection).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_linked_with_secret(
        &self,
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        link_secret: &LinkSecret,
        external: &[u8],
        reveal: Reveal<'_>,
        rng: &mut XofRng,
    ) -> Option<(ZkPiopProof, [u128; Self::REPS], Ext5)> {
        let p2 = self
            .commit_linked_with_secret(qx, qy, e, r, s, link_secret.clone(), LinkedTailTarget::Qrom128, rng)?
            .draw_phase2_with_reveal(external, reveal);
        let macs = p2.macs;
        let c = p2.challenge;
        Some((p2.finish_linked(rng), macs, c))
    }

    /// Verify a composed linked P-256 proof against `external` and revealed `macs` under default
    /// [`LinkedTailTarget::Qrom128`], returning the joint Phase-2 challenge `c` so the binary VOLE
    /// verifier checks its half against the exact same challenge. Rejects classical `Ring71Tail`
    /// downgrade proofs.
    #[must_use = "the returned Phase-2 challenge must be verified against the binary VOLE MAC half"]
    pub fn verify_linked(
        &self,
        external: &[u8],
        macs: &[u128; Self::REPS],
        proof: &ZkPiopProof,
    ) -> Result<Ext5, ZkVerifyError> {
        self.verify_linked_with_target(external, macs, proof, LinkedTailTarget::Qrom128)
    }

    /// [`Self::verify_linked`] with an explicit [`LinkedTailTarget`].
    #[must_use = "the returned Phase-2 challenge must be verified against the binary VOLE MAC half"]
    pub fn verify_linked_with_target(
        &self,
        external: &[u8],
        macs: &[u128; Self::REPS],
        proof: &ZkPiopProof,
        target: LinkedTailTarget,
    ) -> Result<Ext5, ZkVerifyError> {
        let public = PublicInputs::new(&self.desc);
        let mut drawn = None;
        let values = |c: Ext5, p: &mut Phase2Public<'_>| -> Result<(), WitnessError> {
            drawn = Some(c);
            for (name, v) in self.public_phase2(c, macs) {
                p.set("link", &name, v)?;
            }
            Ok(())
        };
        verify_zk2_closed_with_target(&public, proof, target, external, values, &mut Transcript::new(LINKED_PROTOCOL))?;
        Ok(drawn.expect("phase-2 closure ran"))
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
