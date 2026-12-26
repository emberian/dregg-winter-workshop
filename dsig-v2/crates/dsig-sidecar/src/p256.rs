//! NIST P-256 ECDSA proved over P-256's base field on the circle domain: the circuit authored and
//! proved in Lean (`dsig-v2/lean/Dsig/Sidecar/P256.lean`, the short-Weierstrass circuit of
//! `Dsig.Sidecar.Weierstrass` at P-256's instance, emitted by `lake exe sidecar-emit` into
//! `circuits/p256_ecdsa.qcir`), standalone ([`batch`], `n` signatures with `Q` and `e` public) or
//! linked to the binary-field prover by the MAC ([`P256Linked`], one signature, the passkey's
//! P-256 half).
//!
//! What a proof establishes (`Dsig.Sidecar.P256.p256Sidecar_sound`, `p256Sidecar_batch_sound`):
//! for each copy, `Rel Q e r s` (`Dsig/Curves/P256.lean`) of the copy's committed integers: `Q`
//! and `R = (r, y_R)` on the curve with canonical coordinates, `r, s ∈ [1, n)`, `e < 2^256`, and
//! `e G + r Q - s R = O` by the Renes–Costello–Batina complete formulas. Under the group-law step
//! (`P256.GroupLaw`, proved as `DsigReal.P256Group.groupLaw`) that is FIPS 186-5
//! verification (`p256Sidecar_verify`, `DsigReal.EcdsaSidecar.p256_verify`). The public slots `1 .. 768` (`Q_x | Q_y | e`, least
//! significant bit first) are bits whenever the circuit holds (`pubBits_bits`); they are also its
//! `linkRange` (`pubBits_eq`, `linkRange_eq`), which linked mode ties to the binary prover
//! ([`crate::linked`]). `r`, `s` and `y_R` stay private in both modes.
//!
//! The witness ([`witness`]) is `Dsig.Sidecar.P256.Witness.witness` computed in Rust: the bits of
//! `Q`, `e`, `r`, `s`, the field elements `Q_x, Q_y, r, s, y_R` and the inverses, the table and the
//! ladder accumulators in the complete formulas (unnormalized, as Lean computes them); `y_R` is the
//! square root of `r³ - 3 r + b` whose ladder ends at `Z = 0`. The circuit is the compact mode of
//! the generic one: `y_R` has no bits, and `Q_x, Q_y < p`, `r, s < n` are computed in the
//! circuit's layers (`Dsig.Sidecar.LtTree`), so nothing past the accumulators is committed and a
//! copy fits a block of `2^11` slots. The tests compare the witness with the Lean vectors slot
//! for slot.
//!
//! One signature, standalone or linked, opens with the one-round schedules of the circle domain
//! ([`Opening::OneRound`]: `log_deg` 12, or 13 at rate `1/256` for `Standard128`), which
//! `Dsig.Crypto.CircleP256` checks. A batch of several signatures ([`batch`]) opens with the
//! sidecar's batch schedule of its destination at the smallest `log_deg` whose pads and masks fit
//! below the copies; every admitted size is checked in Lean by
//! `Dsig.Crypto.EcfftSchedules.destination_batch_checked_every_size`.

use std::sync::OnceLock;

use dsig_field::rng::XofRng;

use crate::basefold::{BatchRate, CircleP256Profile};
use crate::field::{PrimeField, Scalar};
use crate::fp256::{Fp256, Fp256Ext2, P256_ORDER_N, limbs_ge};
use crate::linked::{SidecarLinkedCommitted, SidecarLinkedPhase2, SidecarLinkedProof};
use crate::mac_link::REPS;
use crate::sidecar::{Opening, Sidecar, SidecarError, SidecarProof};

/// The circuit, `QCR1` bytes (FNV-1a-64 5998078771966852814, pinned by `#guard` in Lean).
pub const P256_QCIR: &[u8] = include_bytes!("../circuits/p256_ecdsa.qcir");

/// Input slots of one signature, the one included.
pub const IN_SIZE: usize = 1687;

/// Public bits per signature: `Q_x | Q_y | e`, also the linked bits.
pub const PUBLIC_BITS: usize = 768;

// Slots of `Dsig.Sidecar.Weierstrass` (one signature) at P-256's instance.
const R_BITS: usize = 769;
const S_BITS: usize = 1025;
/// `Q_x, Q_y, r, s, y_R, r⁻¹, s⁻¹` (`Inst.fb`).
const X_Q: usize = 1281;
const T_SLOTS: usize = 1288;
const ACC: usize = 1300;

/// A projective point `(X : Y : Z)` (Lean `Weierstrass.P3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct P3 {
    x: Fp256,
    y: Fp256,
    z: Fp256,
}

impl P3 {
    /// The identity `(0 : 1 : 0)`.
    const O: Self = Self { x: Fp256::ZERO, y: Fp256::ONE, z: Fp256::ZERO };

    fn aff(x: Fp256, y: Fp256) -> Self {
        Self { x, y, z: Fp256::ONE }
    }

    /// Lean `Dsig.Curves.P256.add`: Renes–Costello–Batina Algorithm 4 (`a = -3`).
    fn add(self, q: Self) -> Self {
        let b = Fp256::CURVE_B;
        let t0 = self.x * q.x;
        let t1 = self.y * q.y;
        let t2 = self.z * q.z;
        let t3 = (self.x + self.y) * (q.x + q.y) - (t0 + t1);
        let t4 = (self.y + self.z) * (q.y + q.z) - (t1 + t2);
        let t5 = (self.x + self.z) * (q.x + q.z) - (t0 + t2);
        let u = t5 - b * t2;
        let u3 = u + u + u;
        let xa = t1 + u3;
        let za = t1 - u3;
        let t23 = t2 + t2 + t2;
        let v = b * t5 - t23 - t0;
        let ya = v + v + v;
        let t0a = t0 + t0 + t0 - t23;
        Self { x: t3 * xa - t4 * ya, y: xa * za + t0a * ya, z: t4 * za + t3 * t0a }
    }

    /// Lean `Dsig.Curves.P256.dbl`: Renes–Costello–Batina Algorithm 6 (`a = -3`).
    fn dbl(self) -> Self {
        let b = Fp256::CURVE_B;
        let t0 = self.x * self.x;
        let t1 = self.y * self.y;
        let t2 = self.z * self.z;
        let xy = self.x * self.y;
        let t3 = xy + xy;
        let xz = self.x * self.z;
        let z0 = xz + xz;
        let yz = self.y * self.z;
        let t4 = yz + yz;
        let t23 = t2 + t2 + t2;
        let u = b * t2 - z0;
        let y0 = u + u + u;
        let xl = t1 - y0;
        let yl = t1 + y0;
        let v = b * z0 - t23 - t0;
        let zl = v + v + v;
        let t0l = t0 + t0 + t0 - t23;
        let m = t4 * t1;
        let m2 = m + m;
        Self { x: xl * t3 - t4 * zl, y: xl * yl + t0l * zl, z: m2 + m2 }
    }
}

/// A 256-bit integer, little-endian limbs.
type U256 = [u64; 4];

fn be_limbs(bytes: &[u8; 32]) -> U256 {
    core::array::from_fn(|i| u64::from_be_bytes(bytes[24 - 8 * i..32 - 8 * i].try_into().unwrap()))
}

fn bit(v: &U256, t: usize) -> bool {
    (v[t / 64] >> (t % 64)) & 1 == 1
}

fn fe(v: &U256) -> Option<Fp256> {
    Fp256::from_canonical_limbs(*v)
}

const fn bitf(b: bool) -> Fp256 {
    if b { Fp256::ONE } else { Fp256::ZERO }
}

/// `e G + r Q - s R` by the complete formulas over the bits of `e, r, s` from the top (Lean
/// `Weierstrass.msm3`): the accumulators `A_c` after `2 c` bit positions, `c = 0 .. 128`, the last
/// being the sum. `t` is Lean's `tableOf`, entry `eb + 2 rb + 4 sb`.
fn ladder(t: &[P3; 8], e: &U256, r: &U256, s: &U256) -> Vec<P3> {
    let mut accs = Vec::with_capacity(129);
    let mut a = P3::O;
    for k in 0..256 {
        if k % 2 == 0 {
            accs.push(a);
        }
        let i = 255 - k;
        let idx = bit(e, i) as usize | (bit(r, i) as usize) << 1 | (bit(s, i) as usize) << 2;
        a = a.dbl().add(t[idx]);
    }
    accs.push(a);
    accs
}

/// **The input vector** of one signature (slots `1 .. IN_SIZE`), Lean
/// `Dsig.Sidecar.P256.Witness.witness`: from the key `(Q_x, Q_y)`, digest `e` and signature
/// `(r, s)`, all 32-byte big-endian integers; `None` when a value is not below its bound or no
/// `R = (r, y)` closes the ladder (the signature does not verify).
pub fn witness(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32], r: &[u8; 32], s: &[u8; 32]) -> Option<Vec<Fp256>> {
    let (qx, qy, e, r, s) = (be_limbs(qx), be_limbs(qy), be_limbs(e), be_limbs(r), be_limbs(s));
    let zero = [0u64; 4];
    if limbs_ge(&r, &P256_ORDER_N) || limbs_ge(&s, &P256_ORDER_N) || r == zero || s == zero {
        return None;
    }
    let (qxf, qyf, rf, sf) = (fe(&qx)?, fe(&qy)?, fe(&r)?, fe(&s)?);
    let g = P3::aff(Fp256::CURVE_GX, Fp256::CURVE_GY);
    let q = P3::aff(qxf, qyf);
    let c = rf * rf * rf - Fp256::THREE * rf + Fp256::CURVE_B;
    let y0 = c.sqrt()?;
    let (yf, table, accs) = [y0, -y0].into_iter().find_map(|y| {
        let n = P3 { x: rf, y: -y, z: Fp256::ONE };
        let gq = g.add(q);
        let t = [P3::O, g, q, gq, n, g.add(n), q.add(n), gq.add(n)];
        let accs = ladder(&t, &e, &r, &s);
        accs[128].z.is_zero().then_some((y, t, accs))
    })?;
    let mut a = vec![Fp256::ZERO; IN_SIZE];
    a[0] = Fp256::ONE;
    for t in 0..256 {
        a[1 + t] = bitf(bit(&qx, t));
        a[257 + t] = bitf(bit(&qy, t));
        a[513 + t] = bitf(bit(&e, t));
        a[R_BITS + t] = bitf(bit(&r, t));
        a[S_BITS + t] = bitf(bit(&s, t));
    }
    a[X_Q..X_Q + 7].copy_from_slice(&[qxf, qyf, rf, sf, yf, rf.inverse(), sf.inverse()]);
    for (k, p) in [table[3], table[5], table[6], table[7]].iter().enumerate() {
        a[T_SLOTS + 3 * k..T_SLOTS + 3 * k + 3].copy_from_slice(&[p.x, p.y, p.z]);
    }
    for (c, p) in accs.iter().enumerate() {
        a[ACC + 3 * c..ACC + 3 * c + 3].copy_from_slice(&[p.x, p.y, p.z]);
    }
    Some(a[1..].to_vec())
}

/// Split a Lean witness file (`IN_SIZE` elements of 32 little-endian bytes per signature) into
/// per-signature slot vectors (slots `1 .. IN_SIZE`).
pub fn parse_witnesses(bytes: &[u8]) -> Result<Vec<Vec<Fp256>>, SidecarError> {
    let per = IN_SIZE * 32;
    if bytes.is_empty() || bytes.len() % per != 0 {
        return Err(SidecarError::Witness("witness file length"));
    }
    bytes
        .chunks_exact(per)
        .map(|w| {
            let slots: Vec<Fp256> = w
                .chunks_exact(32)
                .map(|c| <Fp256 as PrimeField>::read_le(c).ok_or(SidecarError::Witness("non-canonical element")))
                .collect::<Result<_, _>>()?;
            if slots[0] != Fp256::ONE {
                return Err(SidecarError::Witness("slot 0 is not the one"));
            }
            Ok(slots[1..].to_vec())
        })
        .collect()
}

/// The public bits of one signature: `Q_x | Q_y | e`, each 32-byte big-endian integer least
/// significant bit first (the MAC link's bit order, `mac_link::shared_bits`).
pub fn public_bits(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32]) -> Vec<bool> {
    crate::mac_link::shared_bits(qx, qy, e).to_vec()
}

/// A standalone prover for `n` P-256 signatures at `profile`, its opening at `rate`: the proof's
/// [`crate::Destination`] or, to measure, a [`BatchRate`].
pub fn batch<S: Scalar<Base = Fp256>>(
    n: usize,
    profile: CircleP256Profile,
    rate: impl Into<BatchRate>,
) -> Result<Sidecar<Fp256>, SidecarError> {
    Sidecar::new::<S>(P256_QCIR, n, profile, rate)
}

/// A standalone proof of one signature, at either profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum P256Proof {
    Everyday80(SidecarProof<Fp256>),
    Standard128(SidecarProof<Fp256Ext2>),
}

fn single(profile: CircleP256Profile) -> &'static Sidecar<Fp256> {
    static E80: OnceLock<Sidecar<Fp256>> = OnceLock::new();
    static S128: OnceLock<Sidecar<Fp256>> = OnceLock::new();
    match profile {
        CircleP256Profile::Everyday80 => {
            E80.get_or_init(|| Sidecar::one_round::<Fp256>(P256_QCIR, profile).expect("the P-256 circuit lays out"))
        }
        CircleP256Profile::Standard128 => {
            S128.get_or_init(|| Sidecar::one_round::<Fp256Ext2>(P256_QCIR, profile).expect("the P-256 circuit lays out"))
        }
    }
}

fn linked_sidecar(profile: CircleP256Profile) -> &'static Sidecar<Fp256> {
    static E80: OnceLock<Sidecar<Fp256>> = OnceLock::new();
    static S128: OnceLock<Sidecar<Fp256>> = OnceLock::new();
    match profile {
        CircleP256Profile::Everyday80 => {
            E80.get_or_init(|| Sidecar::new_linked::<Fp256>(P256_QCIR, 1, profile, Opening::OneRound).expect("the P-256 circuit lays out linked"))
        }
        CircleP256Profile::Standard128 => {
            S128.get_or_init(|| Sidecar::new_linked::<Fp256Ext2>(P256_QCIR, 1, profile, Opening::OneRound).expect("the P-256 circuit lays out linked"))
        }
    }
}

/// Prove one signature standalone: the verifier reads `Q` and `e`.
pub fn prove(
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    profile: CircleP256Profile,
    rng: &mut XofRng,
) -> Result<P256Proof, SidecarError> {
    let copy = witness(qx, qy, e, r, s).ok_or(SidecarError::Witness("the signature does not verify"))?;
    let sc = single(profile);
    Ok(match profile {
        CircleP256Profile::Everyday80 => P256Proof::Everyday80(sc.prove::<Fp256>(&[copy], rng)?.1),
        CircleP256Profile::Standard128 => P256Proof::Standard128(sc.prove::<Fp256Ext2>(&[copy], rng)?.1),
    })
}

/// Verify a standalone proof of a signature by `Q` on `e` at `profile`.
pub fn verify(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32], profile: CircleP256Profile, proof: &P256Proof) -> Result<(), SidecarError> {
    let sc = single(profile);
    let bits = public_bits(qx, qy, e);
    match (profile, proof) {
        (CircleP256Profile::Everyday80, P256Proof::Everyday80(p)) => sc.verify(&bits, p),
        (CircleP256Profile::Standard128, P256Proof::Standard128(p)) => sc.verify(&bits, p),
        _ => Err(SidecarError::PublicInput("profile")),
    }
}

impl P256Proof {
    pub fn profile(&self) -> CircleP256Profile {
        match self {
            Self::Everyday80(_) => CircleP256Profile::Everyday80,
            Self::Standard128(_) => CircleP256Profile::Standard128,
        }
    }

    /// The root, the GKR proof and the opening.
    pub fn to_bytes(&self) -> Vec<u8> {
        let sc = single(self.profile());
        let (mut out, gkr, bf) = match self {
            Self::Everyday80(p) => (p.commitment.root.clone(), p.gkr.to_bytes(), p.basefold.to_bytes(&sc.params)),
            Self::Standard128(p) => (p.commitment.root.clone(), p.gkr.to_bytes(), p.basefold.to_bytes(&sc.params)),
        };
        out.extend(gkr);
        out.extend(bf);
        out
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }
}

/// Wire header of a linked P-256 proof.
const LINKED_MAGIC: &[u8; 4] = b"PL02";

/// A linked proof of one signature, at either profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum P256LinkedProof {
    Everyday80(SidecarLinkedProof<Fp256>),
    Standard128(SidecarLinkedProof<Fp256Ext2>),
}

impl P256LinkedProof {
    pub fn profile(&self) -> CircleP256Profile {
        match self {
            Self::Everyday80(_) => CircleP256Profile::Everyday80,
            Self::Standard128(_) => CircleP256Profile::Standard128,
        }
    }

    pub fn commitment_root(&self) -> &[u8] {
        match self {
            Self::Everyday80(p) => &p.commitment.root,
            Self::Standard128(p) => &p.commitment.root,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let sc = linked_sidecar(self.profile());
        let mut out = LINKED_MAGIC.to_vec();
        out.push(self.profile().tag());
        out.extend(match self {
            Self::Everyday80(p) => sc.linked_proof_bytes(p),
            Self::Standard128(p) => sc.linked_proof_bytes(p),
        });
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 5 || &bytes[..4] != LINKED_MAGIC {
            return None;
        }
        let profile = CircleP256Profile::from_tag(bytes[4])?;
        let sc = linked_sidecar(profile);
        Some(match profile {
            CircleP256Profile::Everyday80 => Self::Everyday80(sc.linked_proof_from_bytes(&bytes[5..])?),
            CircleP256Profile::Standard128 => Self::Standard128(sc.linked_proof_from_bytes(&bytes[5..])?),
        })
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }
}

/// Phase 1 of a linked proof (`V_D` committed).
pub enum P256LinkedCommitted {
    Everyday80(Box<SidecarLinkedCommitted<'static, Fp256, Fp256>>),
    Standard128(Box<SidecarLinkedCommitted<'static, Fp256, Fp256Ext2>>),
}

/// Phase 2: the binary prover's root absorbed, the link challenge and the MACs fixed.
pub enum P256LinkedPhase2 {
    Everyday80(Box<SidecarLinkedPhase2<'static, Fp256, Fp256>>),
    Standard128(Box<SidecarLinkedPhase2<'static, Fp256, Fp256Ext2>>),
}

/// The passkey's P-256 half: one signature, `Q_x | Q_y | e` tied to the binary prover by the MAC
/// ([`crate::linked`]); nothing public.
pub struct P256Linked;

impl P256Linked {
    /// Pre-initialize the cached P-256 linked sidecar circuit and circle domain for `profile`.
    pub fn prewarm(profile: CircleP256Profile) {
        let _ = linked_sidecar(profile);
    }

    /// Phase 1: commit the signature's witness and the MAC mask bits `mac_masks`.
    #[allow(clippy::too_many_arguments)]
    pub fn commit(
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        mac_masks: &[u128; REPS],
        profile: CircleP256Profile,
        rng: &mut XofRng,
    ) -> Result<P256LinkedCommitted, SidecarError> {
        let copy = witness(qx, qy, e, r, s).ok_or(SidecarError::Witness("the signature does not verify"))?;
        let sc = linked_sidecar(profile);
        Ok(match profile {
            CircleP256Profile::Everyday80 => P256LinkedCommitted::Everyday80(Box::new(sc.commit_linked(core::slice::from_ref(&copy), mac_masks, rng)?)),
            CircleP256Profile::Standard128 => {
                P256LinkedCommitted::Standard128(Box::new(sc.commit_linked(core::slice::from_ref(&copy), mac_masks, rng)?))
            }
        })
    }

    /// The three phases at once.
    #[allow(clippy::too_many_arguments)]
    pub fn prove(
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        mac_masks: &[u128; REPS],
        external: &[u8],
        profile: CircleP256Profile,
        rng: &mut XofRng,
    ) -> Result<(P256LinkedProof, [u128; REPS], [u8; 40]), SidecarError> {
        let p2 = Self::commit(qx, qy, e, r, s, mac_masks, profile, rng)?.draw_phase2(external);
        let (macs, ch) = (*p2.macs(), p2.link_challenge());
        Ok((p2.finish()?, macs, ch))
    }

    /// Verify against the binary prover's root and the MACs; returns the link challenge.
    pub fn verify(
        external: &[u8],
        macs: &[u128; REPS],
        profile: CircleP256Profile,
        proof: &P256LinkedProof,
    ) -> Result<[u8; 40], SidecarError> {
        let sc = linked_sidecar(profile);
        match (profile, proof) {
            (CircleP256Profile::Everyday80, P256LinkedProof::Everyday80(p)) => sc.verify_linked(&[], external, macs, p),
            (CircleP256Profile::Standard128, P256LinkedProof::Standard128(p)) => sc.verify_linked(&[], external, macs, p),
            _ => Err(SidecarError::PublicInput("profile")),
        }
    }
}

/// The product link's phase 2 fails only on a mask count, which [`P256Linked::commit`] fixes.
const PRODUCT_PHASE2: &str = "the product link's phase 2 after a commit with three masks";

impl P256LinkedCommitted {
    pub fn draw_phase2(self, external: &[u8]) -> P256LinkedPhase2 {
        match self {
            Self::Everyday80(c) => P256LinkedPhase2::Everyday80(Box::new(c.draw_phase2(external).expect(PRODUCT_PHASE2))),
            Self::Standard128(c) => P256LinkedPhase2::Standard128(Box::new(c.draw_phase2(external).expect(PRODUCT_PHASE2))),
        }
    }
}

impl P256LinkedPhase2 {
    pub fn macs(&self) -> &[u128; REPS] {
        match self {
            Self::Everyday80(p) => p.macs().try_into().expect("three MACs"),
            Self::Standard128(p) => p.macs().try_into().expect("three MACs"),
        }
    }

    pub fn link_challenge(&self) -> [u8; 40] {
        match self {
            Self::Everyday80(p) => p.link_challenge(),
            Self::Standard128(p) => p.link_challenge(),
        }
    }

    pub fn finish(self) -> Result<P256LinkedProof, SidecarError> {
        Ok(match self {
            Self::Everyday80(p) => P256LinkedProof::Everyday80(p.finish()?),
            Self::Standard128(p) => P256LinkedProof::Standard128(p.finish()?),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mac_link::{compute_macs, mac_challenges, shared_bits};

    const RFC6979_WIT: &[u8] = include_bytes!("../circuits/p256_rfc6979.wit");
    const PASSKEY_WIT: &[u8] = include_bytes!("../circuits/p256_passkey.wit");

    fn hex32(h: &str) -> [u8; 32] {
        core::array::from_fn(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
    }

    type Sig = ([u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32]);

    /// RFC 6979 A.2.5: `SHA-256("sample")` under the P-256 key (Lean `rfc6979Q`, `rfcE`, ...).
    fn rfc6979() -> Sig {
        (
            hex32("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"),
            hex32("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"),
            hex32("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf"),
            hex32("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"),
            hex32("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"),
        )
    }

    /// The `valid` passkey assertion of `panzk-passkey/vectors/assertions.json` (Lean `passkeyQ`,
    /// `passkeyE`, `passkeyR`, `passkeyS`).
    fn passkey() -> Sig {
        (
            hex32("f8f13697e42392a80e21b1274431239a49cd28b64f4489337edd8523336043b9"),
            hex32("8e94927250ae2178cfe0a1bbe946c4ed8c5f7675233fd18a65efbe81558cea38"),
            hex32("06714cac271a6e2d9145f8eb4fcd0f79dabd5dc6907dcd2877f52038fc17867c"),
            hex32("5f9e851a09056469aa8f5f4cc59ca0aac2affa75caf0f422d1a1b41eba68b9a7"),
            hex32("60fdda753356b6f530fb434968a38c70d260bbe43d38d86d90ea18af595f07ec"),
        )
    }

    /// The Rust witness is Lean's, slot for slot, on both vectors; a changed digest bit leaves no
    /// `R = (r, y)` that closes the ladder.
    #[test]
    fn p256_witness_matches_the_lean_vectors_slot_for_slot() {
        for ((qx, qy, e, r, s), file) in [(rfc6979(), RFC6979_WIT), (passkey(), PASSKEY_WIT)] {
            let lean = parse_witnesses(file).unwrap();
            assert_eq!(lean.len(), 1);
            let ours = witness(&qx, &qy, &e, &r, &s).unwrap();
            assert_eq!(ours.len(), lean[0].len());
            for (i, (a, b)) in ours.iter().zip(&lean[0]).enumerate() {
                assert_eq!(a, b, "slot {}", i + 1);
            }
            let mut e2 = e;
            e2[31] ^= 1;
            assert!(witness(&qx, &qy, &e2, &r, &s).is_none());
        }
    }

    fn standalone<S: Scalar<Base = Fp256>>(profile: CircleP256Profile) {
        let (qx, qy, e, r, s) = rfc6979();
        let sc = batch::<S>(2, profile, crate::Destination::Offchain).unwrap();
        assert_eq!((sc.circuit.in_size, sc.circuit.pub_bits.len()), (IN_SIZE, PUBLIC_BITS));
        assert_eq!((sc.circuit.link_start, sc.circuit.link_count), (1, PUBLIC_BITS));
        let (pq, pk) = (witness(&qx, &qy, &e, &r, &s).unwrap(), parse_witnesses(PASSKEY_WIT).unwrap().remove(0));
        let mut rng = XofRng::from_seed([0x25; 32]);
        let (pubs, proof) = sc.prove::<S>(&[pq.clone(), pk.clone()], &mut rng).unwrap();
        let (kx, ky, ke, _, _) = passkey();
        assert_eq!(pubs, [public_bits(&qx, &qy, &e), public_bits(&kx, &ky, &ke)].concat());
        sc.verify(&pubs, &proof).unwrap();
        let mut other = pubs.clone();
        other[600] ^= true;
        assert!(sc.verify(&other, &proof).is_err());
        // A changed committed bit of `r`: the circuit no longer holds.
        let mut bad = pq;
        bad[R_BITS - 1] = Fp256::ONE - bad[R_BITS - 1];
        assert!(matches!(sc.prove::<S>(&[bad, pk], &mut rng), Err(SidecarError::Witness(_))));
    }

    #[test]
    fn p256_sidecar_standalone_batch_proves_rfc6979_and_the_passkey_vector() {
        standalone::<Fp256>(CircleP256Profile::Everyday80);
        standalone::<Fp256Ext2>(CircleP256Profile::Standard128);
        let (qx, qy, e, r, s) = rfc6979();
        let mut rng = XofRng::from_seed([0x26; 32]);
        let proof = prove(&qx, &qy, &e, &r, &s, CircleP256Profile::Everyday80, &mut rng).unwrap();
        verify(&qx, &qy, &e, CircleP256Profile::Everyday80, &proof).unwrap();
        let mut e2 = e;
        e2[0] ^= 0x80;
        assert!(verify(&qx, &qy, &e2, CircleP256Profile::Everyday80, &proof).is_err());
        assert!(prove(&qx, &qy, &e2, &r, &s, CircleP256Profile::Everyday80, &mut rng).is_err());
    }

    /// Linked mode on the passkey vector: the MACs are those of `Q_x | Q_y | e`; the proof
    /// round-trips through its bytes, verifies to the link challenge, and not against another
    /// root or MAC.
    #[test]
    fn p256_sidecar_linked_roundtrip_on_the_passkey_vector() {
        let (qx, qy, e, r, s) = passkey();
        let masks = [0x0f1e_2d3c_4b5a_6978_8796_a5b4_c3d2_e1f0u128, 0xdead_beef << 40, u128::MAX / 3];
        for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
            let mut rng = XofRng::from_seed([0x27; 32]);
            let (proof, macs, ch) = P256Linked::prove(&qx, &qy, &e, &r, &s, &masks, b"spine root", profile, &mut rng).unwrap();
            assert_eq!(compute_macs(&mac_challenges(&ch), &shared_bits(&qx, &qy, &e), &masks), macs);
            let back = P256LinkedProof::from_bytes(&proof.to_bytes()).unwrap();
            assert_eq!(back, proof);
            assert_eq!(P256Linked::verify(b"spine root", &macs, profile, &back).unwrap(), ch);
            assert!(P256Linked::verify(b"other root", &macs, profile, &back).is_err());
            let mut other = macs;
            other[0] ^= 1;
            assert!(P256Linked::verify(b"spine root", &other, profile, &back).is_err());
        }
    }
}
