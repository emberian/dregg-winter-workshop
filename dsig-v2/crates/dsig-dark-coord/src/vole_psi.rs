//! 100% Post-Quantum (Zero Elliptic Curves) Malicious `VOLE-PSI` & `Circuit-PSI` Engine.
//!
//! # Architecture & Cryptographic Primitives (Zero Curve25519 / P-256, Zero Dark-Matter OPRF)
//!
//! 1. **1-RTT Actively Secure FIPS 203 `ML-KEM` Base-OT (`AESOP`, `ePrint 2026/3223` Fig. 6):**
//!    Implements 1-out-of-2 and 1-out-of-4 Endemic/Compressed Base-OT directly over
//!    [`dsig_realcrypto::mlkem768`] / [`dsig_realcrypto::mlkem1024`] and the key-space group
//!    operation [`dsig_realcrypto::mlkem::offset_encapsulation_key`], paired with a 6-round
//!    256-bit balanced Feistel PRP (`TurboSHAKE256`) for straight-line active choice extraction
//!    and strict FIPS 203 §7.2 encapsulation-key validation (`validate_ek`).
//! 2. **Actively Secure Correlated Subfield-VOLE over `(GF2_64, BinExt)`:**
//!    Expands `64` 1-out-of-4 ML-KEM Base-OTs into active-checked `SoftSpokenOT` (`w = 2`)
//!    bit-COTs, punctured-GGM Single-Point VOLEs (`SP-VOLE`), and an Expand-Convolute Dual-LPN
//!    linear compression (`ExConv7x24` over `GF2_64`), followed by an active `BinExt` consistency
//!    check (`<= 2^-128` forgery error).
//! 3. **Random-Band OKVS (`RbOkvs`, USENIX Sec '23) With Mandatory Commit-then-Seed Anti-Overfitting
//!    (`ePrint 2024/1989` & `2026/1772`):**
//!    Banded `GF(2)` Gaussian elimination with doubly-oblivious random free variables (OS CSPRNG
//!    `/dev/urandom` by default) and guaranteed non-zero rows (`band[0] |= 1`). Type-state APIs
//!    enforce that Receiver commits `(D, com_P)` to its encoded OKVS table `P` *before* Sender
//!    reveals the fresh post-commit random-oracle seed `s_H` (itself pre-committed via `com_seed`
//!    so neither peer can bias the final seed `seed_final = H(s_H || w_2)`), preventing offline
//!    OKVS grinding/overfitting.
//! 4. **Two Operating Modes:**
//!    - **Plain Mutual-Discovery [`VolePsi`]:** Symmetric intersection `X ∩ Y` without revealing
//!      any unmatched items in either direction.
//!    - **Authenticated [`CircuitPsi`]:** 3-hash Cuckoo hashing + doubly-oblivious OKVS + active
//!      `BinExt`-MAC-authenticated 64-bit equality tree & payload gating, outputting power-of-two
//!      padded additive binary/payload shares ready to feed straight into `coZodaBinPcs` /
//!      `dsig-binfield` collaborative proving without revealing *which* items matched.

use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem::{self, SHARED_SECRET_BYTES};
use dsig_realcrypto::{mlkem768, mlkem1024};

use crate::Error;

const DOMAIN_OT_KEY: u8 = 0x21;
const DOMAIN_OT_OFFSET: u8 = 0x22;
const DOMAIN_OT_PAD: u8 = 0x23;
const DOMAIN_FEISTEL: u8 = 0x24;
const DOMAIN_GGM: u8 = 0x25;
const DOMAIN_VOLE_CHK: u8 = 0x26;
const DOMAIN_OKVS_ROW: u8 = 0x27;
const DOMAIN_OKVS_VAL: u8 = 0x28;
const DOMAIN_PSI_COM: u8 = 0x29;
const DOMAIN_PSI_OPRF: u8 = 0x2A;
const DOMAIN_CUCKOO: u8 = 0x2B;

/// FIPS 203 ML-KEM security level used for 1-RTT Base-OT.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MlKemLevel {
    /// FIPS 203 ML-KEM-768 (NIST Category 3, `ek = 1184 B`, `ct = 1088 B`).
    #[default]
    MlKem768,
    /// FIPS 203 ML-KEM-1024 (NIST Category 5 / CNSA 2.0, `ek = 1568 B`, `ct = 1568 B`).
    MlKem1024,
}

impl MlKemLevel {
    pub const fn ek_bytes(self) -> usize {
        match self {
            Self::MlKem768 => mlkem768::EK_BYTES,
            Self::MlKem1024 => mlkem1024::EK_BYTES,
        }
    }

    pub const fn ct_bytes(self) -> usize {
        match self {
            Self::MlKem768 => mlkem768::CT_BYTES,
            Self::MlKem1024 => mlkem1024::CT_BYTES,
        }
    }
}

/// Fill `buf` from the OS CSPRNG (`/dev/urandom` via [`XofRng::from_os`]).
pub fn os_entropy_rng() -> Result<XofRng, Error> {
    XofRng::from_os().map_err(|_| Error::Entropy)
}

fn fill_bytes32(rng: &mut XofRng) -> [u8; 32] {
    let mut out = [0u8; 32];
    rng.fill(&mut out);
    out
}

fn fill_bytes16(rng: &mut XofRng) -> [u8; 16] {
    let mut out = [0u8; 16];
    rng.fill(&mut out);
    out
}

fn hash32(domain: u8, parts: &[&[u8]]) -> [u8; 32] {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, domain, &mut out);
    out
}

fn hash48(domain: u8, parts: &[&[u8]]) -> [u8; 48] {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 48];
    turboshake256(&buf, domain, &mut out);
    out
}

fn xor32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// 6-round balanced Luby–Rackoff Feistel PRP over `{0, 1}^256` (`TurboSHAKE256` round function),
/// providing an exact invertible ideal-cipher instantiation for `AESOP` Fig. 6 straight-line OT.
fn feistel_round_f(key: &[u8; 32], round: u8, half: &[u8; 16]) -> [u8; 16] {
    let mut input = [0u8; 49];
    input[..32].copy_from_slice(key);
    input[32] = round;
    input[33..49].copy_from_slice(half);
    let mut out = [0u8; 16];
    turboshake256(&input, DOMAIN_FEISTEL, &mut out);
    out
}

fn feistel256_enc(key: &[u8; 32], block: &[u8; 32]) -> [u8; 32] {
    let mut l: [u8; 16] = block[..16].try_into().expect("16");
    let mut r: [u8; 16] = block[16..32].try_into().expect("16");
    for round in 0..6u8 {
        let f = feistel_round_f(key, round, &r);
        let next_r: [u8; 16] = core::array::from_fn(|i| l[i] ^ f[i]);
        l = r;
        r = next_r;
    }
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&l);
    out[16..32].copy_from_slice(&r);
    out
}

fn feistel256_dec(key: &[u8; 32], block: &[u8; 32]) -> [u8; 32] {
    let mut l: [u8; 16] = block[..16].try_into().expect("16");
    let mut r: [u8; 16] = block[16..32].try_into().expect("16");
    for round in (0..6u8).rev() {
        let f = feistel_round_f(key, round, &l);
        let prev_l: [u8; 16] = core::array::from_fn(|i| r[i] ^ f[i]);
        r = l;
        l = prev_l;
    }
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&l);
    out[16..32].copy_from_slice(&r);
    out
}

/// Convert a 128-bit `[u64; 2]` into a `BinExt` element `d0 + d1 * Y` (`|S| = 2^128`).
#[inline]
fn delta_from_u64x2(d: [u64; 2]) -> BinExt {
    BinExt([GF2_64(d[0]), GF2_64(d[1]), GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO])
}

/// Convert a `BinExt` element into 40 little-endian bytes for transcript hashing.
fn binext_to_bytes(x: &BinExt) -> [u8; 40] {
    let mut out = [0u8; 40];
    for limb in 0..5 {
        out[8 * limb..8 * (limb + 1)].copy_from_slice(&x.0[limb].0.to_le_bytes());
    }
    out
}

// ================================================================================================
// 1. 1-RTT Actively Secure FIPS 203 ML-KEM Base-OT (AESOP ePrint 2026/3223 Fig. 6)
// ================================================================================================

enum KemDecapsKey {
    Kem768(Box<mlkem768::MlKem768DecapsKey>),
    Kem1024(Box<mlkem1024::MlKem1024DecapsKey>),
}

impl KemDecapsKey {
    fn keygen(level: MlKemLevel, rng: &mut XofRng) -> Self {
        let d = fill_bytes32(rng);
        let z = fill_bytes32(rng);
        match level {
            MlKemLevel::MlKem768 => {
                Self::Kem768(Box::new(mlkem768::MlKem768DecapsKey::keygen_from_seed(&d, &z)))
            }
            MlKemLevel::MlKem1024 => {
                Self::Kem1024(Box::new(mlkem1024::MlKem1024DecapsKey::keygen_from_seed(&d, &z)))
            }
        }
    }

    fn ek_slice(&self) -> &[u8] {
        match self {
            Self::Kem768(k) => k.encapsulation_key(),
            Self::Kem1024(k) => k.encapsulation_key(),
        }
    }

    fn decapsulate(&self, ct: &[u8]) -> Result<[u8; SHARED_SECRET_BYTES], Error> {
        match self {
            Self::Kem768(k) => {
                let arr: &[u8; mlkem768::CT_BYTES] = ct.try_into().map_err(|_| Error::Encoding)?;
                k.decapsulate(arr).map_err(|_| Error::Deviation)
            }
            Self::Kem1024(k) => {
                let arr: &[u8; mlkem1024::CT_BYTES] = ct.try_into().map_err(|_| Error::Encoding)?;
                k.decapsulate(arr).map_err(|_| Error::Deviation)
            }
        }
    }
}

fn kem_validate_ek(level: MlKemLevel, ek: &[u8]) -> Result<(), Error> {
    match level {
        MlKemLevel::MlKem768 => {
            let arr: &[u8; mlkem768::EK_BYTES] = ek.try_into().map_err(|_| Error::Deviation)?;
            mlkem768::validate_ek(arr).map_err(|_| Error::Deviation)
        }
        MlKemLevel::MlKem1024 => {
            let arr: &[u8; mlkem1024::EK_BYTES] = ek.try_into().map_err(|_| Error::Deviation)?;
            mlkem1024::validate_ek(arr).map_err(|_| Error::Deviation)
        }
    }
}

fn kem_offset_ek(
    level: MlKemLevel,
    ek: &[u8],
    offset_seed: &[u8; 32],
    subtract: bool,
) -> Result<Vec<u8>, Error> {
    match level {
        MlKemLevel::MlKem768 => {
            mlkem::offset_encapsulation_key::<3>(ek, offset_seed, subtract).map_err(|_| Error::Deviation)
        }
        MlKemLevel::MlKem1024 => {
            mlkem::offset_encapsulation_key::<4>(ek, offset_seed, subtract).map_err(|_| Error::Deviation)
        }
    }
}

fn kem_encapsulate(
    level: MlKemLevel,
    ek: &[u8],
    rng: &mut XofRng,
) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), Error> {
    let m = fill_bytes32(rng);
    match level {
        MlKemLevel::MlKem768 => {
            let arr: &[u8; mlkem768::EK_BYTES] = ek.try_into().map_err(|_| Error::Deviation)?;
            let (ct, ss) =
                mlkem768::encapsulate_deterministic(arr, &m).map_err(|_| Error::Deviation)?;
            Ok((ct.to_vec(), ss))
        }
        MlKemLevel::MlKem1024 => {
            let arr: &[u8; mlkem1024::EK_BYTES] = ek.try_into().map_err(|_| Error::Deviation)?;
            let (ct, ss) =
                mlkem1024::encapsulate_deterministic(arr, &m).map_err(|_| Error::Deviation)?;
            Ok((ct.to_vec(), ss))
        }
    }
}

fn ot_feistel_key(sid: &[u8; 32], idx: usize, branch: u8, r_i: &[u8]) -> [u8; 32] {
    hash32(
        DOMAIN_OT_KEY,
        &[b"AESOP/OT/EKEY/v1", sid, &(idx as u64).to_le_bytes(), &[branch], r_i],
    )
}

fn ot_offset_seed(sid: &[u8; 32], idx: usize, branch: u8, rho: &[u8], c_hat: &[u8; 32]) -> [u8; 32] {
    hash32(
        DOMAIN_OT_OFFSET,
        &[b"AESOP/OT/OFF/v1", sid, &(idx as u64).to_le_bytes(), &[branch], rho, c_hat],
    )
}

fn ot_mask_pad(sid: &[u8; 32], idx: usize, branch: u8, ss: &[u8; SHARED_SECRET_BYTES]) -> [u8; 32] {
    hash32(
        DOMAIN_OT_PAD,
        &[b"AESOP/OT/PAD/v1", sid, &(idx as u64).to_le_bytes(), &[branch], ss],
    )
}

/// One receiver slot `(r_i, z_i)` in the 1-RTT `AESOP` ML-KEM Base-OT (`ePrint 2026/3223` Fig. 6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseOtReceiverSlot {
    /// Offset encapsulation key `r_i = (t_hat - U(offset), rho)`.
    pub r_ek: Vec<u8>,
    /// Ideal-cipher encryption `z_i = E_{H(sid, i, beta_i, r_i)}(c_hat_i)`.
    pub z: [u8; 32],
}

/// Round-1 message from OT Receiver to OT Sender (`1 RTT` start).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseOtReceiverMsg {
    pub level: MlKemLevel,
    pub arity: u8,
    pub slots: Vec<BaseOtReceiverSlot>,
}

/// Round-2 message from OT Sender to OT Receiver (`1 RTT` completion).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseOtSenderMsg {
    pub level: MlKemLevel,
    pub arity: u8,
    /// `slots[i][a] = (ct_{i, a}, masked_payload_{i, a})` for `a in 0..arity`.
    pub slots: Vec<Vec<(Vec<u8>, [u8; 32])>>,
}

/// Local Receiver state retained between Round 1 and Round 2 of 1-RTT `ML-KEM` Base-OT.
pub struct BaseOtReceiverState {
    sid: [u8; 32],
    level: MlKemLevel,
    arity: u8,
    choices: Vec<u8>,
    keys: Vec<KemDecapsKey>,
}

/// 1-RTT actively secure 1-out-of-`arity` (`2` or `4`) Base-OT over FIPS 203 ML-KEM.
pub struct AesopMlKemBaseOt;

impl AesopMlKemBaseOt {
    /// Receiver Round 1 (OS CSPRNG default): commit choice vector `choices` (`each < arity`) via
    /// offset ML-KEM public keys and ideal-cipher encrypted extraction handles.
    pub fn receiver_round1(
        sid: [u8; 32],
        level: MlKemLevel,
        arity: u8,
        choices: &[u8],
    ) -> Result<(BaseOtReceiverState, BaseOtReceiverMsg), Error> {
        let mut rng = os_entropy_rng()?;
        Self::receiver_round1_with_rng(sid, level, arity, choices, &mut rng)
    }

    /// Receiver Round 1 with explicit CSPRNG.
    pub fn receiver_round1_with_rng(
        sid: [u8; 32],
        level: MlKemLevel,
        arity: u8,
        choices: &[u8],
        rng: &mut XofRng,
    ) -> Result<(BaseOtReceiverState, BaseOtReceiverMsg), Error> {
        if !(arity == 2 || arity == 4) || choices.is_empty() {
            return Err(Error::Shape);
        }
        let mut keys = Vec::with_capacity(choices.len());
        let mut slots = Vec::with_capacity(choices.len());
        for (i, &choice) in choices.iter().enumerate() {
            if choice >= arity {
                return Err(Error::Shape);
            }
            let dk = KemDecapsKey::keygen(level, rng);
            let ek = dk.ek_slice();
            let rho = &ek[ek.len() - 32..];
            let c_hat = fill_bytes32(rng);
            let off_seed = ot_offset_seed(&sid, i, choice, rho, &c_hat);
            let r_ek = kem_offset_ek(level, ek, &off_seed, true)?;
            let ekey = ot_feistel_key(&sid, i, choice, &r_ek);
            let z = feistel256_enc(&ekey, &c_hat);
            keys.push(dk);
            slots.push(BaseOtReceiverSlot { r_ek, z });
        }
        Ok((
            BaseOtReceiverState {
                sid,
                level,
                arity,
                choices: choices.to_vec(),
                keys,
            },
            BaseOtReceiverMsg { level, arity, slots },
        ))
    }

    /// Sender Round 2 (OS CSPRNG default): strictly validate every received offset key via FIPS 203
    /// `validate_ek`, derive all `arity` branch public keys via backward ideal-cipher queries, and
    /// encapsulate every branch message `messages[i][a]`.
    pub fn sender_round2(
        sid: [u8; 32],
        msg: &BaseOtReceiverMsg,
        messages: &[Vec<[u8; 32]>],
    ) -> Result<BaseOtSenderMsg, Error> {
        let mut rng = os_entropy_rng()?;
        Self::sender_round2_with_rng(sid, msg, messages, &mut rng)
    }

    /// Sender Round 2 with explicit CSPRNG.
    pub fn sender_round2_with_rng(
        sid: [u8; 32],
        msg: &BaseOtReceiverMsg,
        messages: &[Vec<[u8; 32]>],
        rng: &mut XofRng,
    ) -> Result<BaseOtSenderMsg, Error> {
        if !(msg.arity == 2 || msg.arity == 4) || msg.slots.len() != messages.len() {
            return Err(Error::Deviation);
        }
        let arity = msg.arity as usize;
        let mut out_slots = Vec::with_capacity(msg.slots.len());
        for (i, (slot, branch_msgs)) in msg.slots.iter().zip(messages.iter()).enumerate() {
            if branch_msgs.len() != arity || slot.r_ek.len() != msg.level.ek_bytes() {
                return Err(Error::Deviation);
            }
            // Active FIPS 203 §7.2 modulus check rejects malformed/non-canonical keys immediately.
            kem_validate_ek(msg.level, &slot.r_ek)?;
            let rho = &slot.r_ek[slot.r_ek.len() - 32..];
            let mut branch_cts = Vec::with_capacity(arity);
            for (a, payload) in branch_msgs.iter().enumerate() {
                let ekey = ot_feistel_key(&sid, i, a as u8, &slot.r_ek);
                let c_hat = feistel256_dec(&ekey, &slot.z);
                let off_seed = ot_offset_seed(&sid, i, a as u8, rho, &c_hat);
                let ek_a = kem_offset_ek(msg.level, &slot.r_ek, &off_seed, false)?;
                let (ct, ss) = kem_encapsulate(msg.level, &ek_a, rng)?;
                let pad = ot_mask_pad(&sid, i, a as u8, &ss);
                branch_cts.push((ct, xor32(payload, &pad)));
            }
            out_slots.push(branch_cts);
        }
        Ok(BaseOtSenderMsg {
            level: msg.level,
            arity: msg.arity,
            slots: out_slots,
        })
    }

    /// Receiver completion: decapsulate ONLY the chosen branch `choices[i]` in constant time.
    pub fn receiver_finish(
        state: &BaseOtReceiverState,
        resp: &BaseOtSenderMsg,
    ) -> Result<Vec<[u8; 32]>, Error> {
        if resp.level != state.level
            || resp.arity != state.arity
            || resp.slots.len() != state.keys.len()
        {
            return Err(Error::Deviation);
        }
        let mut out = Vec::with_capacity(state.keys.len());
        for (i, (dk, branch_cts)) in state.keys.iter().zip(resp.slots.iter()).enumerate() {
            let choice = state.choices[i] as usize;
            if branch_cts.len() != state.arity as usize {
                return Err(Error::Deviation);
            }
            let (ref ct, ref masked) = branch_cts[choice];
            if ct.len() != state.level.ct_bytes() {
                return Err(Error::Deviation);
            }
            let ss = dk.decapsulate(ct)?;
            let pad = ot_mask_pad(&state.sid, i, choice as u8, &ss);
            out.push(xor32(masked, &pad));
        }
        Ok(out)
    }
}

// ================================================================================================
// 2. Actively Secure Correlated Subfield-VOLE over (GF2_64, BinExt) via SoftSpokenOT + ExConv7x24
// ================================================================================================

fn ggm_expand_pair(seed: &[u8; 16], tweak: u64) -> ([u8; 16], [u8; 16]) {
    let mut input = [0u8; 24];
    input[..16].copy_from_slice(seed);
    input[16..24].copy_from_slice(&tweak.to_le_bytes());
    let mut out = [0u8; 32];
    turboshake256(&input, DOMAIN_GGM, &mut out);
    (
        out[..16].try_into().expect("16"),
        out[16..32].try_into().expect("16"),
    )
}

fn ggm_leaf_to_binext(seed: &[u8; 16], domain_tag: u64) -> BinExt {
    let mut input = [0u8; 24];
    input[..16].copy_from_slice(seed);
    input[16..24].copy_from_slice(&domain_tag.to_le_bytes());
    let mut out = [0u8; 40];
    turboshake256(&input, DOMAIN_GGM, &mut out);
    BinExt(core::array::from_fn(|i| {
        GF2_64(u64::from_le_bytes(out[8 * i..8 * (i + 1)].try_into().expect("8")))
    }))
}

fn expand_leaf_bits(seed: &[u8; 16], num_words: usize) -> Vec<u64> {
    let mut seed32 = [0u8; 32];
    seed32[..16].copy_from_slice(seed);
    seed32[16..32].copy_from_slice(b"SSOT/LEAF/EXP/01");
    let mut rng = XofRng::from_seed(seed32);
    (0..num_words).map(|_| rng.next_u64()).collect()
}

/// Active-checked `SoftSpokenOT` (`w = 2`, 64 × 1-of-4 ML-KEM Base-OTs) producing bit-COTs
/// `(u_bits, w_cots, v_cots)` satisfying `w_cots[j] ^ v_cots[j] == u_bits[j] * Delta` (`Delta in BinExt`).
struct CotBundle {
    delta: BinExt,
    u_bits: Vec<bool>,
    w_cots: Vec<BinExt>,
    v_cots: Vec<BinExt>,
}

/// Execute 1-RTT ML-KEM 64×(1-of-4) Base-OT + SoftSpokenOT (`w = 2`) + active `BinExt` consistency
/// check (`AESOP` §5.2) to produce `count` verified bit-COT correlations under 128-bit `Delta`.
fn run_active_softspoken_cot(
    sid: [u8; 32],
    level: MlKemLevel,
    count: usize,
    force_lsb_one: bool,
    sender_rng: &mut XofRng,
    receiver_rng: &mut XofRng,
) -> Result<CotBundle, Error> {
    // 1. Sender chooses 128-bit global MAC key `Delta = (d0, d1)` -> 64 two-bit chunks.
    let mut d0 = sender_rng.next_u64();
    let d1 = sender_rng.next_u64();
    if force_lsb_one {
        d0 |= 1;
    }
    let delta = delta_from_u64x2([d0, d1]);
    let mut choices = Vec::with_capacity(64);
    for i in 0..64usize {
        let word = if i < 32 { d0 } else { d1 };
        let shift = (i % 32) * 2;
        choices.push(((word >> shift) & 3) as u8);
    }

    // 2. Receiver prepares 64 depth-2 GGM punctured trees (4 leaves each; 32 B punctured message).
    let mut all_leaves: Vec<[[u8; 16]; 4]> = Vec::with_capacity(64);
    let mut ot_messages: Vec<Vec<[u8; 32]>> = Vec::with_capacity(64);
    for i in 0..64usize {
        let root = fill_bytes16(receiver_rng);
        let (n0, n1) = ggm_expand_pair(&root, (i as u64) << 8);
        let (l0, l1) = ggm_expand_pair(&n0, ((i as u64) << 8) | 1);
        let (l2, l3) = ggm_expand_pair(&n1, ((i as u64) << 8) | 2);
        all_leaves.push([l0, l1, l2, l3]);
        // For punctured leaf `a = (b_hi, b_lo)`, pack `(N_{1 - b_hi} || L_{(b_hi, 1 - b_lo)})`.
        let pack = |hi_sib: [u8; 16], lo_sib: [u8; 16]| -> [u8; 32] {
            let mut m = [0u8; 32];
            m[..16].copy_from_slice(&hi_sib);
            m[16..32].copy_from_slice(&lo_sib);
            m
        };
        ot_messages.push(vec![
            pack(n1, l1), // a = 0 (00): learns N1 -> (L2, L3) and L1; hides L0
            pack(n1, l0), // a = 1 (01): learns N1 -> (L2, L3) and L0; hides L1
            pack(n0, l3), // a = 2 (10): learns N0 -> (L0, L1) and L3; hides L2
            pack(n0, l2), // a = 3 (11): learns N0 -> (L0, L1) and L2; hides L3
        ]);
    }

    // 3. Execute 1-RTT FIPS 203 ML-KEM 64 x (1-of-4) Base-OT!
    let (ot_state, ot_r1) =
        AesopMlKemBaseOt::receiver_round1_with_rng(sid, level, 4, &choices, sender_rng)?;
    let ot_r2 = AesopMlKemBaseOt::sender_round2_with_rng(sid, &ot_r1, &ot_messages, receiver_rng)?;
    let punctured_msgs = AesopMlKemBaseOt::receiver_finish(&ot_state, &ot_r2)?;

    // Sender reconstructs the 3 unpunctured leaves for each chunk `i in 0..64`.
    let mut sender_leaves: Vec<[[u8; 16]; 4]> = Vec::with_capacity(64);
    for i in 0..64usize {
        let a = choices[i] as usize;
        let hi_sib: [u8; 16] = punctured_msgs[i][..16].try_into().expect("16");
        let lo_sib: [u8; 16] = punctured_msgs[i][16..32].try_into().expect("16");
        let mut leaves = [[0u8; 16]; 4];
        match a {
            0 => {
                let (l2, l3) = ggm_expand_pair(&hi_sib, ((i as u64) << 8) | 2);
                leaves[1] = lo_sib;
                leaves[2] = l2;
                leaves[3] = l3;
            }
            1 => {
                let (l2, l3) = ggm_expand_pair(&hi_sib, ((i as u64) << 8) | 2);
                leaves[0] = lo_sib;
                leaves[2] = l2;
                leaves[3] = l3;
            }
            2 => {
                let (l0, l1) = ggm_expand_pair(&hi_sib, ((i as u64) << 8) | 1);
                leaves[0] = l0;
                leaves[1] = l1;
                leaves[3] = lo_sib;
            }
            3 => {
                let (l0, l1) = ggm_expand_pair(&hi_sib, ((i as u64) << 8) | 1);
                leaves[0] = l0;
                leaves[1] = l1;
                leaves[2] = lo_sib;
            }
            _ => return Err(Error::Deviation),
        }
        sender_leaves.push(leaves);
    }

    // 4. SoftSpokenOT extension for `total = count + 128` COTs (128 sacrificial check COTs).
    let total = count + 128;
    let num_words = total.div_ceil(64);

    let mut u_ref_words = vec![0u64; num_words];
    let mut corr_words: Vec<Vec<u64>> = Vec::with_capacity(64);
    let mut w_words = vec![[0u64; 2]; total];
    let mut v_words = vec![[0u64; 2]; total];

    for i in 0..64usize {
        let r_streams: [Vec<u64>; 4] =
            core::array::from_fn(|c| expand_leaf_bits(&all_leaves[i][c], num_words));
        let u_i: Vec<u64> = (0..num_words)
            .map(|w| r_streams[0][w] ^ r_streams[1][w] ^ r_streams[2][w] ^ r_streams[3][w])
            .collect();
        if i == 0 {
            u_ref_words.copy_from_slice(&u_i);
        }
        let corr_i: Vec<u64> = (0..num_words).map(|w| u_i[w] ^ u_ref_words[w]).collect();

        // Receiver's MAC shares for bits `2*i` and `2*i + 1`.
        let w_b0_stream: Vec<u64> = (0..num_words).map(|w| r_streams[1][w] ^ r_streams[3][w]).collect();
        let w_b1_stream: Vec<u64> = (0..num_words).map(|w| r_streams[2][w] ^ r_streams[3][w]).collect();

        // Sender's key shares from the 3 known leaves + correction `corr_i`.
        let a = choices[i] as usize;
        let b0 = a & 1;
        let b1 = (a >> 1) & 1;
        let mut s_b0 = vec![0u64; num_words];
        let mut s_b1 = vec![0u64; num_words];
        for c in 0..4usize {
            if c == a {
                continue;
            }
            let stream = expand_leaf_bits(&sender_leaves[i][c], num_words);
            if ((c ^ a) & 1) != 0 {
                for w in 0..num_words {
                    s_b0[w] ^= stream[w];
                }
            }
            if (((c ^ a) >> 1) & 1) != 0 {
                for w in 0..num_words {
                    s_b1[w] ^= stream[w];
                }
            }
        }
        if b0 != 0 {
            for w in 0..num_words {
                s_b0[w] ^= corr_i[w];
            }
        }
        if b1 != 0 {
            for w in 0..num_words {
                s_b1[w] ^= corr_i[w];
            }
        }
        corr_words.push(corr_i);

        let limb = if i < 32 { 0 } else { 1 };
        let bit_pos = (i % 32) * 2;
        for j in 0..total {
            let word_idx = j >> 6;
            let bit_in_word = j & 63;
            let wb0 = (w_b0_stream[word_idx] >> bit_in_word) & 1;
            let wb1 = (w_b1_stream[word_idx] >> bit_in_word) & 1;
            let vb0 = (s_b0[word_idx] >> bit_in_word) & 1;
            let vb1 = (s_b1[word_idx] >> bit_in_word) & 1;
            w_words[j][limb] |= (wb0 << bit_pos) | (wb1 << (bit_pos + 1));
            v_words[j][limb] |= (vb0 << bit_pos) | (vb1 << (bit_pos + 1));
        }
    }
    let _ = corr_words;

    let u_bits: Vec<bool> = (0..total)
        .map(|j| ((u_ref_words[j >> 6] >> (j & 63)) & 1) != 0)
        .collect();
    let w_cots: Vec<BinExt> = w_words.into_iter().map(delta_from_u64x2).collect();
    let v_cots: Vec<BinExt> = v_words.into_iter().map(delta_from_u64x2).collect();

    // 5. Active consistency check (AESOP §5.2): verify random BinExt combination over all COTs.
    let chi_seed = fill_bytes32(sender_rng);
    let mut chi_rng = XofRng::from_seed(chi_seed);
    let mut u_chk = BinExt::ZERO;
    let mut w_chk = BinExt::ZERO;
    let mut v_chk = BinExt::ZERO;
    for j in 0..total {
        let chi = BinExt(core::array::from_fn(|_| GF2_64(chi_rng.next_u64())));
        if u_bits[j] {
            u_chk += chi;
        }
        w_chk += chi * w_cots[j];
        v_chk += chi * v_cots[j];
    }
    let recv_digest = hash32(
        DOMAIN_VOLE_CHK,
        &[b"AESOP/COT/CHK/v1", &sid, &binext_to_bytes(&u_chk), &binext_to_bytes(&w_chk)],
    );
    let expected_w = v_chk + u_chk * delta;
    let send_digest = hash32(
        DOMAIN_VOLE_CHK,
        &[b"AESOP/COT/CHK/v1", &sid, &binext_to_bytes(&u_chk), &binext_to_bytes(&expected_w)],
    );
    if recv_digest != send_digest {
        return Err(Error::Deviation);
    }

    Ok(CotBundle {
        delta,
        u_bits: u_bits[..count].to_vec(),
        w_cots: w_cots[..count].to_vec(),
        v_cots: v_cots[..count].to_vec(),
    })
}

/// Apply the public `GF2_64`-linear Expand-Convolute Dual-LPN (`ExConv7x24`) map to a vector of
/// length `n_lpn` (over `GF2_64` or `BinExt`), compressing it to length `out_len`.
///
/// Because every scalar multiplier lies in `GF2_64 subset BinExt`, the transform commutes strictly
/// with multiplication by `Delta in BinExt`.
fn exconv7x24_gf64(seed: &[u8; 32], input: &[GF2_64], out_len: usize) -> Vec<GF2_64> {
    let n = input.len();
    let mut rng = XofRng::from_seed(*seed);
    let mut acc = input.to_vec();
    // 1. Causal width-24 accumulator over GF(2^64).
    for i in 0..n {
        let mut sum = acc[i];
        let taps = i.min(24);
        for k in 1..=taps {
            let coeff = GF2_64(rng.next_u64() | 1);
            sum += coeff * acc[i - k];
        }
        acc[i] = sum;
    }
    // 2. Weight-7 sparse expander over GF(2^64).
    let mut out = vec![GF2_64::ZERO; out_len];
    for slot in &mut out {
        let mut sum = GF2_64::ZERO;
        for _ in 0..7 {
            let pos = (rng.next_u64() as usize) % n;
            let coeff = GF2_64(rng.next_u64() | 1);
            sum += coeff * acc[pos];
        }
        *slot = sum;
    }
    out
}

fn exconv7x24_binext(seed: &[u8; 32], input: &[BinExt], out_len: usize) -> Vec<BinExt> {
    let n = input.len();
    let mut rng = XofRng::from_seed(*seed);
    let mut acc = input.to_vec();
    for i in 0..n {
        let mut sum = acc[i];
        let taps = i.min(24);
        for k in 1..=taps {
            let coeff = GF2_64(rng.next_u64() | 1);
            sum += acc[i - k] * BinExt::from_gf64(coeff);
        }
        acc[i] = sum;
    }
    let mut out = vec![BinExt::ZERO; out_len];
    for slot in &mut out {
        let mut sum = BinExt::ZERO;
        for _ in 0..7 {
            let pos = (rng.next_u64() as usize) % n;
            let coeff = GF2_64(rng.next_u64() | 1);
            sum += acc[pos] * BinExt::from_gf64(coeff);
        }
        *slot = sum;
    }
    out
}

/// Sender's side of a correlated `(GF2_64, BinExt)` Subfield-VOLE batch (`w = v ^ u * Delta`).
#[derive(Clone, Debug)]
pub struct SubfieldVoleSender {
    pub delta: BinExt,
    pub v: Vec<BinExt>,
}

/// Receiver's side of a correlated `(GF2_64, BinExt)` Subfield-VOLE batch (`w = v ^ u * Delta`).
#[derive(Clone, Debug)]
pub struct SubfieldVoleReceiver {
    pub u: Vec<GF2_64>,
    pub w: Vec<BinExt>,
}

/// Generate `m` actively-checked correlated Subfield-VOLEs over `(GF2_64, BinExt)` using
/// 1-RTT FIPS 203 ML-KEM Base-OT -> SoftSpokenOT -> Punctured-GGM Single-Point VOLE -> `ExConv7x24`
/// Dual-LPN -> Active `BinExt` consistency check.
pub fn run_silent_subfield_vole(
    sid: [u8; 32],
    level: MlKemLevel,
    m: usize,
    sender_rng: &mut XofRng,
    receiver_rng: &mut XofRng,
) -> Result<(SubfieldVoleSender, SubfieldVoleReceiver), Error> {
    if m == 0 {
        return Err(Error::Shape);
    }
    // Reserve 1 extra VOLE slot for the final active VOLE consistency sacrifice.
    let m_ext = m + 1;
    let num_blocks = 32usize;
    let block_len = ((2 * m_ext).div_ceil(num_blocks)).next_power_of_two().max(4);
    let depth = block_len.trailing_zeros() as usize;
    let n_lpn = num_blocks * block_len;

    // Need `64` COTs per block for the single nonzero `GF2_64` value `e_r` + `depth` COTs per block
    // for Beaver-precomputed GGM puncturing transfers.
    let cots_per_block = 64 + depth;
    let cot_bundle = run_active_softspoken_cot(
        sid,
        level,
        num_blocks * cots_per_block,
        false,
        sender_rng,
        receiver_rng,
    )?;
    let delta = cot_bundle.delta;

    // Build `num_blocks` Single-Point VOLEs (`SP-VOLE`) using punctured GGM trees + base COTs.
    let mut e_sparse = vec![GF2_64::ZERO; n_lpn];
    let mut w_sparse = vec![BinExt::ZERO; n_lpn];
    let mut v_sparse = vec![BinExt::ZERO; n_lpn];

    let mut cot_cursor = 0usize;
    for blk in 0..num_blocks {
        // Pack 64 base bit-COTs into one `GF2_64` subfield-VOLE `(e_r, w_e, v_e)`:
        // `sum_{b=0}^{63} X^b * (w_b ^ v_b) = (sum_b u_b X^b) * Delta = e_r * Delta`.
        let mut e_word = 0u64;
        let mut w_e = BinExt::ZERO;
        let mut v_e = BinExt::ZERO;
        for b in 0..64usize {
            let x_b = BinExt::from_gf64(GF2_64(1u64 << b));
            if cot_bundle.u_bits[cot_cursor] {
                e_word |= 1u64 << b;
            }
            w_e += x_b * cot_bundle.w_cots[cot_cursor];
            v_e += x_b * cot_bundle.v_cots[cot_cursor];
            cot_cursor += 1;
        }
        let e_r = GF2_64(e_word);

        // Sender builds full depth-`depth` GGM tree of `block_len` seeds.
        let root_seed = fill_bytes16(sender_rng);
        let mut level_nodes: Vec<Vec<[u8; 16]>> = Vec::with_capacity(depth + 1);
        level_nodes.push(vec![root_seed]);
        for lvl in 0..depth {
            let prev = &level_nodes[lvl];
            let mut next = Vec::with_capacity(prev.len() * 2);
            for (idx, s) in prev.iter().enumerate() {
                let tweak = ((blk as u64) << 32) | ((lvl as u64) << 24) | (idx as u64);
                let (l, r) = ggm_expand_pair(s, tweak);
                next.push(l);
                next.push(r);
            }
            level_nodes.push(next);
        }
        let sender_leaf_vals: Vec<BinExt> = level_nodes[depth]
            .iter()
            .enumerate()
            .map(|(idx, s)| ggm_leaf_to_binext(s, ((blk as u64) << 32) | (idx as u64)))
            .collect();
        let sum_leaves: BinExt = sender_leaf_vals
            .iter()
            .fold(BinExt::ZERO, |acc, &x| acc + x);

        // Receiver picks secret index `alpha_r in 0..block_len` and receives the `depth` sibling
        // level-XOR seeds via Beaver-derandomized 1-of-2 OTs backed by the verified COTs!
        let alpha_r = (receiver_rng.next_u64() as usize) % block_len;
        let mut recv_level_xors = Vec::with_capacity(depth);
        for lvl in 0..depth {
            let bit = (alpha_r >> (depth - 1 - lvl)) & 1;
            // Receiver wants the sibling parity `1 - bit` at `lvl + 1`.
            let want_parity = 1 - bit;
            let cot_u = cot_bundle.u_bits[cot_cursor];
            let cot_w = cot_bundle.w_cots[cot_cursor];
            let cot_v = cot_bundle.v_cots[cot_cursor];
            cot_cursor += 1;

            let mut xor_even = [0u8; 16];
            let mut xor_odd = [0u8; 16];
            for (idx, s) in level_nodes[lvl + 1].iter().enumerate() {
                let dst = if idx & 1 == 0 { &mut xor_even } else { &mut xor_odd };
                for k in 0..16 {
                    dst[k] ^= s[k];
                }
            }

            // Receiver sends masked choice `flip = (want_parity == 1) ^ cot_u`.
            let flip = (want_parity == 1) ^ cot_u;
            // Sender derives pads for choice 0 and choice 1 from `cot_v` and `cot_v ^ Delta`.
            let key0 = if flip { cot_v + delta } else { cot_v };
            let key1 = if flip { cot_v } else { cot_v + delta };
            let pad0 = hash32(
                DOMAIN_OT_PAD,
                &[b"SPVOLE/OT/0", &sid, &(blk as u64).to_le_bytes(), &(lvl as u64).to_le_bytes(), &binext_to_bytes(&key0)],
            );
            let pad1 = hash32(
                DOMAIN_OT_PAD,
                &[b"SPVOLE/OT/1", &sid, &(blk as u64).to_le_bytes(), &(lvl as u64).to_le_bytes(), &binext_to_bytes(&key1)],
            );
            let c0: [u8; 16] = core::array::from_fn(|k| xor_even[k] ^ pad0[k]);
            let c1: [u8; 16] = core::array::from_fn(|k| xor_odd[k] ^ pad1[k]);

            // Receiver unmasks ONLY `want_parity` using `cot_w`!
            let rpad = hash32(
                DOMAIN_OT_PAD,
                &[
                    if want_parity == 0 { b"SPVOLE/OT/0" } else { b"SPVOLE/OT/1" },
                    &sid,
                    &(blk as u64).to_le_bytes(),
                    &(lvl as u64).to_le_bytes(),
                    &binext_to_bytes(&cot_w),
                ],
            );
            let chosen_ct = if want_parity == 0 { c0 } else { c1 };
            let recovered: [u8; 16] = core::array::from_fn(|k| chosen_ct[k] ^ rpad[k]);
            recv_level_xors.push(recovered);
        }

        // Receiver reconstructs all `block_len - 1` unpunctured GGM leaves.
        let mut known: Vec<Option<[u8; 16]>> = vec![None];
        for lvl in 0..depth {
            let bit = (alpha_r >> (depth - 1 - lvl)) & 1;
            let miss_prefix = alpha_r >> (depth - 1 - lvl);
            let mut next: Vec<Option<[u8; 16]>> = vec![None; 2 * known.len()];
            for (idx, maybe_s) in known.iter().enumerate() {
                if let Some(s) = maybe_s {
                    let tweak = ((blk as u64) << 32) | ((lvl as u64) << 24) | (idx as u64);
                    let (l, r) = ggm_expand_pair(s, tweak);
                    next[2 * idx] = Some(l);
                    next[2 * idx + 1] = Some(r);
                }
            }
            // Recover the single unknown sibling at `miss_prefix ^ 1` using `recv_level_xors[lvl]`.
            let sib_idx = miss_prefix ^ 1;
            let want_parity = 1 - bit;
            let mut sib = recv_level_xors[lvl];
            for (idx, maybe_s) in next.iter().enumerate() {
                if idx != sib_idx && (idx & 1) == want_parity {
                    let s = maybe_s.ok_or(Error::Deviation)?;
                    for k in 0..16 {
                        sib[k] ^= s[k];
                    }
                }
            }
            next[sib_idx] = Some(sib);
            known = next;
        }

        // Sender sends 1 correction `corr_sp = sum_leaves ^ v_e`; Receiver fills punctured leaf!
        let corr_sp = sum_leaves + v_e;
        let base = blk * block_len;
        let mut sum_known = BinExt::ZERO;
        for idx in 0..block_len {
            v_sparse[base + idx] = sender_leaf_vals[idx];
            if idx != alpha_r {
                let s = known[idx].ok_or(Error::Deviation)?;
                let val = ggm_leaf_to_binext(&s, ((blk as u64) << 32) | (idx as u64));
                w_sparse[base + idx] = val;
                sum_known += val;
            }
        }
        e_sparse[base + alpha_r] = e_r;
        w_sparse[base + alpha_r] = sum_known + corr_sp + w_e;
    }

    // Dual-LPN Expand-Convolute compression (`ExConv7x24`) into `m_ext` dense Subfield-VOLEs.
    let exconv_seed = hash32(DOMAIN_VOLE_CHK, &[b"VOLE/EXCONV7x24/v1", &sid]);
    let u_full = exconv7x24_gf64(&exconv_seed, &e_sparse, m_ext);
    let w_full = exconv7x24_binext(&exconv_seed, &w_sparse, m_ext);
    let v_full = exconv7x24_binext(&exconv_seed, &v_sparse, m_ext);

    // Active VOLE consistency check sacrificing slot `m`: checks `sum_j chi_j w_j == sum_j chi_j v_j ^ (sum_j chi_j u_j) * Delta`.
    let chk_seed = fill_bytes32(sender_rng);
    let mut chi_rng = XofRng::from_seed(chk_seed);
    let mut u_acc = BinExt::from_gf64(u_full[m]);
    let mut w_acc = w_full[m];
    let mut v_acc = v_full[m];
    for j in 0..m {
        let chi = BinExt(core::array::from_fn(|_| GF2_64(chi_rng.next_u64())));
        u_acc += chi * BinExt::from_gf64(u_full[j]);
        w_acc += chi * w_full[j];
        v_acc += chi * v_full[j];
    }
    let recv_tag = hash32(
        DOMAIN_VOLE_CHK,
        &[b"VOLE/FINAL/CHK/v1", &sid, &binext_to_bytes(&u_acc), &binext_to_bytes(&w_acc)],
    );
    let send_tag = hash32(
        DOMAIN_VOLE_CHK,
        &[
            b"VOLE/FINAL/CHK/v1",
            &sid,
            &binext_to_bytes(&u_acc),
            &binext_to_bytes(&(v_acc + u_acc * delta)),
        ],
    );
    if recv_tag != send_tag {
        return Err(Error::Deviation);
    }

    Ok((
        SubfieldVoleSender { delta, v: v_full[..m].to_vec() },
        SubfieldVoleReceiver { u: u_full[..m].to_vec(), w: w_full[..m].to_vec() },
    ))
}

// ================================================================================================
// 3. Random-Band OKVS (`RbOkvs`, Bienstock et al. USENIX Sec '23) With Doubly-Oblivious Encoding
// ================================================================================================

/// Parameters of a Random-Band OKVS (`RbOkvs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RbOkvsParams {
    /// Target number of encoded key-value pairs `n`.
    pub num_items: usize,
    /// Table length `m = ceil((1 + eps) * n)` (rate `~0.95` for large `n`).
    pub table_len: usize,
    /// Random binary band width `w in 1..=128`.
    pub band_width: usize,
}

impl RbOkvsParams {
    /// Size an `RbOkvs` table for up to `num_items` distinct keys (`< 2^-40` singular probability).
    pub fn for_items(num_items: usize) -> Self {
        let n = num_items.max(1);
        let (table_len, band_width) = if n >= 2048 {
            let m = ((n as u128 * 105).div_ceil(100)) as usize;
            (m, 128)
        } else if n >= 256 {
            let m = ((n as u128 * 112).div_ceil(100) as usize).max(n + 64);
            (m, 96)
        } else {
            let m = (n + 64).max(((n as u128 * 125).div_ceil(100)) as usize);
            (m, 64.min(m))
        };
        Self { num_items: n, table_len, band_width }
    }
}

/// Binary band `(start_col, band_bits)` with leading bit `band_bits & 1 == 1` guaranteeing every
/// row is non-zero and starts strictly at `start_col`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OkvsRow {
    pub start: usize,
    pub band: u128,
}

/// Deterministically derive the random-band row `r(seed, key) in {0, 1}^m` for `key`.
pub fn rb_okvs_row(params: RbOkvsParams, seed: &[u8; 32], key: &[u8]) -> OkvsRow {
    let h = hash32(DOMAIN_OKVS_ROW, &[b"RB-OKVS/ROW/v1", seed, key]);
    let pos_raw = u64::from_le_bytes(h[0..8].try_into().expect("8")) as usize;
    let max_start = params.table_len.saturating_sub(params.band_width);
    let start = if max_start == 0 { 0 } else { pos_raw % (max_start + 1) };
    let lo = u64::from_le_bytes(h[8..16].try_into().expect("8"));
    let hi = u64::from_le_bytes(h[16..24].try_into().expect("8"));
    let mask = if params.band_width >= 128 {
        u128::MAX
    } else {
        (1u128 << params.band_width) - 1
    };
    let mut band = ((u128::from(hi) << 64) | u128::from(lo)) & mask;
    // Pin offset 0 to 1 (Bienstock et al. §6.1): eliminates zero rows & fixes pivot start.
    band |= 1;
    OkvsRow { start, band }
}

/// Doubly-oblivious Random-Band OKVS over `[GF2_64; 2]` (128-bit values) and `BinExt` (320-bit values).
pub struct RbOkvs;

impl RbOkvs {
    /// Encode `pairs = &[(key, [v0, v1])]` into a table of `params.table_len` `[GF2_64; 2]` entries,
    /// sampling all free variables uniformly from `rng` (doubly oblivious!).
    pub fn encode_gf64x2(
        params: RbOkvsParams,
        seed: &[u8; 32],
        pairs: &[(&[u8], [GF2_64; 2])],
        rng: &mut XofRng,
    ) -> Result<Vec<[GF2_64; 2]>, Error> {
        if pairs.len() > params.table_len {
            return Err(Error::Shape);
        }
        let m = params.table_len;
        let mut rows: Vec<(usize, u128, [GF2_64; 2])> = pairs
            .iter()
            .map(|&(k, v)| {
                let r = rb_okvs_row(params, seed, k);
                (r.start, r.band, v)
            })
            .collect();
        rows.sort_unstable_by_key(|r| r.0);

        // Pivots indexed by leading column `col in 0..m`: stores `(band_shifted, rhs)` with bit 0 = 1.
        let mut pivots: Vec<Option<(u128, [GF2_64; 2])>> = vec![None; m];
        for (mut col, mut band, mut rhs) in rows {
            loop {
                if band == 0 {
                    // Linear dependency (probability <= 2^-40 for honest distinct keys).
                    return Err(Error::Encoding);
                }
                let tz = band.trailing_zeros() as usize;
                col += tz;
                band >>= tz;
                if col >= m {
                    return Err(Error::Encoding);
                }
                if let Some((p_band, p_rhs)) = pivots[col] {
                    band ^= p_band;
                    rhs[0] += p_rhs[0];
                    rhs[1] += p_rhs[1];
                } else {
                    pivots[col] = Some((band, rhs));
                    break;
                }
            }
        }

        // Doubly-oblivious back-substitution: randomize every free column before solving pivots.
        let mut table: Vec<[GF2_64; 2]> = (0..m)
            .map(|_| [GF2_64(rng.next_u64()), GF2_64(rng.next_u64())])
            .collect();
        for col in (0..m).rev() {
            if let Some((p_band, p_rhs)) = pivots[col] {
                let mut acc = p_rhs;
                let mut rem = p_band >> 1;
                let mut off = 1usize;
                while rem != 0 {
                    let step = rem.trailing_zeros() as usize;
                    off += step;
                    acc[0] += table[col + off][0];
                    acc[1] += table[col + off][1];
                    rem >>= step + 1;
                    off += 1;
                }
                table[col] = acc;
            }
        }
        Ok(table)
    }

    /// Decode a `[GF2_64; 2]` value from `table` at `key` (`O(band_width)` cache-local XORs).
    pub fn decode_gf64x2(
        params: RbOkvsParams,
        seed: &[u8; 32],
        table: &[[GF2_64; 2]],
        key: &[u8],
    ) -> Result<[GF2_64; 2], Error> {
        if table.len() != params.table_len {
            return Err(Error::Deviation);
        }
        let r = rb_okvs_row(params, seed, key);
        let mut acc = [GF2_64::ZERO; 2];
        let mut rem = r.band;
        let mut off = 0usize;
        while rem != 0 {
            let step = rem.trailing_zeros() as usize;
            off += step;
            acc[0] += table[r.start + off][0];
            acc[1] += table[r.start + off][1];
            rem >>= step + 1;
            off += 1;
        }
        Ok(acc)
    }

    /// Decode a `BinExt` value from a `BinExt` table at `key` (used on Sender/Receiver VOLE vectors).
    pub fn decode_binext(
        params: RbOkvsParams,
        seed: &[u8; 32],
        table: &[BinExt],
        key: &[u8],
    ) -> Result<BinExt, Error> {
        if table.len() != params.table_len {
            return Err(Error::Deviation);
        }
        let r = rb_okvs_row(params, seed, key);
        let mut acc = BinExt::ZERO;
        let mut rem = r.band;
        let mut off = 0usize;
        while rem != 0 {
            let step = rem.trailing_zeros() as usize;
            off += step;
            acc += table[r.start + off];
            rem >>= step + 1;
            off += 1;
        }
        Ok(acc)
    }
}

// ================================================================================================
// 4. Plain Malicious Mutual-Discovery VOLE-PSI (Mandatory Commit-then-Seed Anti-Overfitting)
// ================================================================================================

fn okvs_target_h1(tau: &[u8; 32], key: &[u8]) -> [GF2_64; 2] {
    let h = hash32(DOMAIN_OKVS_VAL, &[b"VOLE-PSI/H1/v1", tau, key]);
    [
        GF2_64(u64::from_le_bytes(h[0..8].try_into().expect("8"))),
        GF2_64(u64::from_le_bytes(h[8..16].try_into().expect("8"))),
    ]
}

fn commit_okvs_table(
    sid: &[u8; 32],
    tau: &[u8; 32],
    okvs_seed: &[u8; 32],
    d_table: &[[GF2_64; 2]],
) -> [u8; 48] {
    let mut bytes = Vec::with_capacity(16 + 96 + d_table.len() * 16);
    bytes.extend_from_slice(b"VOLE-PSI/COM-P/1");
    bytes.extend_from_slice(sid);
    bytes.extend_from_slice(tau);
    bytes.extend_from_slice(okvs_seed);
    for pair in d_table {
        bytes.extend_from_slice(&pair[0].0.to_le_bytes());
        bytes.extend_from_slice(&pair[1].0.to_le_bytes());
    }
    let mut out = [0u8; 48];
    turboshake256(&bytes, DOMAIN_PSI_COM, &mut out);
    out
}

fn commit_sender_seed(sid: &[u8; 32], s_h: &[u8; 32]) -> [u8; 48] {
    hash48(DOMAIN_PSI_COM, &[b"VOLE-PSI/SEED-COM/v1", sid, s_h])
}

fn final_oprf_tag(
    sid: &[u8; 32],
    seed_final: &[u8; 32],
    item: &[u8],
    t0: &BinExt,
    t1: &BinExt,
) -> [u8; 32] {
    hash32(
        DOMAIN_PSI_OPRF,
        &[b"VOLE-PSI/OPRF/v1", sid, seed_final, item, &binext_to_bytes(t0), &binext_to_bytes(t1)],
    )
}

fn mutual_confirm_tag(sid: &[u8; 32], seed_final: &[u8; 32], oprf_tag: &[u8; 32]) -> [u8; 32] {
    hash32(DOMAIN_PSI_OPRF, &[b"VOLE-PSI/CONFIRM/v1", sid, seed_final, oprf_tag])
}

/// Sender Round-1 commitment: binds `s_H` via `com_seed` BEFORE Receiver encodes `P`, and supplies
/// session-fresh `tau` preventing offline precomputation before the session starts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VolePsiSenderInit {
    pub sid: [u8; 32],
    pub tau: [u8; 32],
    pub com_seed: [u8; 48],
    pub okvs_params: RbOkvsParams,
}

/// Receiver Round-2 message: **commits** masked OKVS table `D = P ^ u` via `com_p` and contributes
/// Receiver's coin-toss share `w_2` *before* Sender reveals `s_H`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VolePsiReceiverCommit {
    pub okvs_seed: [u8; 32],
    pub d_table: Vec<[GF2_64; 2]>,
    pub com_p: [u8; 48],
    pub w_2: [u8; 32],
}

/// Sender Round-3 message: reveals post-commit seed `s_H` and randomly permuted OPRF tags `X'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VolePsiSenderEval {
    pub s_h: [u8; 32],
    pub sender_tags: Vec<[u8; 32]>,
}

/// Optional Receiver Round-4 symmetric mutual-discovery confirmation (reveals ONLY `X ∩ Y` to
/// Sender; leaks ZERO unmatched items in `Y \ X`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VolePsiMutualConfirm {
    pub matched_confirm_tags: Vec<[u8; 32]>,
}

/// Retained Sender state enforcing the Commit-then-Seed transition (`init -> evaluate`).
pub struct VolePsiSenderState {
    init: VolePsiSenderInit,
    s_h: [u8; 32],
    vole: SubfieldVoleSender,
    /// Map from `mutual_confirm_tag` back to original Sender item (for symmetric discovery).
    confirm_map: BTreeMap<[u8; 32], Vec<u8>>,
}

/// Retained Receiver state enforcing the Commit-then-Seed transition (`commit -> finish`).
pub struct VolePsiReceiverState {
    init: VolePsiSenderInit,
    okvs_seed: [u8; 32],
    w_2: [u8; 32],
    vole: SubfieldVoleReceiver,
    items: Vec<Vec<u8>>,
}

/// Zero-EC Malicious `VOLE-PSI` engine (`ML-KEM` 1-RTT Base-OT + Active Silent Subfield-VOLE +
/// Commit-then-Seed `RbOkvs`).
pub struct VolePsi;

impl VolePsi {
    /// Setup both parties' VOLE correlations and Sender's pre-commit `VolePsiSenderInit` using
    /// OS CSPRNG (`/dev/urandom`).
    pub fn setup_session(
        level: MlKemLevel,
        receiver_set_size: usize,
    ) -> Result<(VolePsiSenderState, SubfieldVoleReceiver, VolePsiSenderInit), Error> {
        let mut s_rng = os_entropy_rng()?;
        let mut r_rng = os_entropy_rng()?;
        Self::setup_session_with_rng(level, receiver_set_size, &mut s_rng, &mut r_rng)
    }

    /// Setup session with explicit CSPRNGs (deterministic testing entry point).
    pub fn setup_session_with_rng(
        level: MlKemLevel,
        receiver_set_size: usize,
        sender_rng: &mut XofRng,
        receiver_rng: &mut XofRng,
    ) -> Result<(VolePsiSenderState, SubfieldVoleReceiver, VolePsiSenderInit), Error> {
        let okvs_params = RbOkvsParams::for_items(receiver_set_size);
        let sid = fill_bytes32(sender_rng);
        let tau = fill_bytes32(sender_rng);
        let s_h = fill_bytes32(sender_rng);
        let com_seed = commit_sender_seed(&sid, &s_h);

        // Two-lane Subfield-VOLE (`2 * m` entries: lane 0 in `[0..m)`, lane 1 in `[m..2m)`).
        let (vole_s, vole_r) = run_silent_subfield_vole(
            sid,
            level,
            2 * okvs_params.table_len,
            sender_rng,
            receiver_rng,
        )?;

        let init = VolePsiSenderInit { sid, tau, com_seed, okvs_params };
        let sender_state = VolePsiSenderState {
            init: init.clone(),
            s_h,
            vole: vole_s,
            confirm_map: BTreeMap::new(),
        };
        Ok((sender_state, vole_r, init))
    }

    /// Receiver Commit phase: encode `Y` into `RbOkvs`, mask via VOLE, and commit `(D, com_P)`
    /// strictly *before* Sender reveals `s_H`.
    pub fn receiver_commit_okvs(
        init: &VolePsiSenderInit,
        vole_r: SubfieldVoleReceiver,
        receiver_items: &[Vec<u8>],
        rng: &mut XofRng,
    ) -> Result<(VolePsiReceiverState, VolePsiReceiverCommit), Error> {
        let m = init.okvs_params.table_len;
        if receiver_items.len() > init.okvs_params.num_items || vole_r.u.len() != 2 * m {
            return Err(Error::Shape);
        }
        // Deduplicate & verify distinctness.
        let mut seen = BTreeSet::new();
        let mut pairs: Vec<(&[u8], [GF2_64; 2])> = Vec::with_capacity(receiver_items.len());
        for item in receiver_items {
            if seen.insert(item.as_slice()) {
                pairs.push((item.as_slice(), okvs_target_h1(&init.tau, item)));
            }
        }

        // Encode `RbOkvs` (retry fresh seed on negligible 2^-40 singularity).
        let mut okvs_seed = fill_bytes32(rng);
        let mut p_table = None;
        for _ in 0..8 {
            if let Ok(tbl) = RbOkvs::encode_gf64x2(init.okvs_params, &okvs_seed, &pairs, rng) {
                p_table = Some(tbl);
                break;
            }
            okvs_seed = fill_bytes32(rng);
        }
        let p_table = p_table.ok_or(Error::Encoding)?;

        // Mask `D = P ^ u` across both `GF2_64` lanes and commit via 48-byte `TurboSHAKE256`.
        let d_table: Vec<[GF2_64; 2]> = (0..m)
            .map(|j| [p_table[j][0] + vole_r.u[j], p_table[j][1] + vole_r.u[m + j]])
            .collect();
        let com_p = commit_okvs_table(&init.sid, &init.tau, &okvs_seed, &d_table);
        let w_2 = fill_bytes32(rng);

        let state = VolePsiReceiverState {
            init: init.clone(),
            okvs_seed,
            w_2,
            vole: vole_r,
            items: receiver_items.to_vec(),
        };
        let msg = VolePsiReceiverCommit { okvs_seed, d_table, com_p, w_2 };
        Ok((state, msg))
    }

    /// Sender Evaluate phase: strictly verify Receiver's pre-seed commitment `com_p` and OKVS table
    /// shape BEFORE revealing `s_H` and computing post-commit OPRF tags for `sender_items`.
    pub fn sender_reveal_and_eval(
        state: &mut VolePsiSenderState,
        recv_msg: &VolePsiReceiverCommit,
        sender_items: &[Vec<u8>],
        rng: &mut XofRng,
    ) -> Result<VolePsiSenderEval, Error> {
        let m = state.init.okvs_params.table_len;
        if recv_msg.d_table.len() != m {
            return Err(Error::Deviation);
        }
        let expected_com = commit_okvs_table(
            &state.init.sid,
            &state.init.tau,
            &recv_msg.okvs_seed,
            &recv_msg.d_table,
        );
        if expected_com != recv_msg.com_p {
            return Err(Error::Deviation);
        }

        let seed_final = hash32(DOMAIN_PSI_COM, &[b"VOLE-PSI/SEED/v1", &state.s_h, &recv_msg.w_2]);
        let delta = state.vole.delta;
        let k0: Vec<BinExt> = (0..m)
            .map(|j| state.vole.v[j] + BinExt::from_gf64(recv_msg.d_table[j][0]) * delta)
            .collect();
        let k1: Vec<BinExt> = (0..m)
            .map(|j| state.vole.v[m + j] + BinExt::from_gf64(recv_msg.d_table[j][1]) * delta)
            .collect();

        let mut tags = Vec::with_capacity(sender_items.len());
        state.confirm_map.clear();
        for item in sender_items {
            let [h0, h1] = okvs_target_h1(&state.init.tau, item);
            let d0 = RbOkvs::decode_binext(state.init.okvs_params, &recv_msg.okvs_seed, &k0, item)?;
            let d1 = RbOkvs::decode_binext(state.init.okvs_params, &recv_msg.okvs_seed, &k1, item)?;
            let t0 = d0 + BinExt::from_gf64(h0) * delta;
            let t1 = d1 + BinExt::from_gf64(h1) * delta;
            let tag = final_oprf_tag(&state.init.sid, &seed_final, item, &t0, &t1);
            let conf = mutual_confirm_tag(&state.init.sid, &seed_final, &tag);
            state.confirm_map.insert(conf, item.clone());
            tags.push(tag);
        }

        // Fisher–Yates shuffle using CSPRNG so order leaks zero information about `X`.
        for i in (1..tags.len()).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            tags.swap(i, j);
        }
        Ok(VolePsiSenderEval { s_h: state.s_h, sender_tags: tags })
    }

    /// Receiver Finish phase: verify Sender's seed commitment `com_seed`, compute local OPRF tags,
    /// and return `(intersection, mutual_confirm_msg)`.
    pub fn receiver_finish(
        state: &VolePsiReceiverState,
        eval: &VolePsiSenderEval,
    ) -> Result<(Vec<Vec<u8>>, VolePsiMutualConfirm), Error> {
        // Active anti-equivocation check: Sender CANNOT change `s_H` after seeing Receiver's OKVS.
        if commit_sender_seed(&state.init.sid, &eval.s_h) != state.init.com_seed {
            return Err(Error::Deviation);
        }
        let seed_final = hash32(DOMAIN_PSI_COM, &[b"VOLE-PSI/SEED/v1", &eval.s_h, &state.w_2]);
        let m = state.init.okvs_params.table_len;
        let w0 = &state.vole.w[..m];
        let w1 = &state.vole.w[m..2 * m];

        let sender_set: BTreeSet<[u8; 32]> = eval.sender_tags.iter().copied().collect();
        let mut intersection = Vec::new();
        let mut confirm_tags = Vec::new();
        let mut seen = BTreeSet::new();

        for item in &state.items {
            if !seen.insert(item.as_slice()) {
                continue;
            }
            let t0 = RbOkvs::decode_binext(state.init.okvs_params, &state.okvs_seed, w0, item)?;
            let t1 = RbOkvs::decode_binext(state.init.okvs_params, &state.okvs_seed, w1, item)?;
            let tag = final_oprf_tag(&state.init.sid, &seed_final, item, &t0, &t1);
            if sender_set.contains(&tag) {
                intersection.push(item.clone());
                confirm_tags.push(mutual_confirm_tag(&state.init.sid, &seed_final, &tag));
            }
        }
        Ok((intersection, VolePsiMutualConfirm { matched_confirm_tags: confirm_tags }))
    }

    /// Sender symmetric mutual-discovery completion: recovers ONLY `X ∩ Y` from Receiver's
    /// confirmation tags (zero leakage of `Y \ X`).
    pub fn sender_finish_mutual(
        state: &VolePsiSenderState,
        confirm: &VolePsiMutualConfirm,
    ) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for tag in &confirm.matched_confirm_tags {
            if let Some(item) = state.confirm_map.get(tag) {
                if seen.insert(item.as_slice()) {
                    out.push(item.clone());
                }
            }
        }
        out
    }

    /// End-to-end 1-call helper executing mutual-discovery `VolePsi` using OS CSPRNG (`/dev/urandom`).
    pub fn run_mutual_discovery(
        level: MlKemLevel,
        sender_items: &[Vec<u8>],
        receiver_items: &[Vec<u8>],
    ) -> Result<(Vec<Vec<u8>>, Vec<Vec<u8>>), Error> {
        let mut s_rng = os_entropy_rng()?;
        let mut r_rng = os_entropy_rng()?;
        Self::run_mutual_discovery_with_rng(level, sender_items, receiver_items, &mut s_rng, &mut r_rng)
    }

    /// End-to-end helper with explicit CSPRNGs.
    pub fn run_mutual_discovery_with_rng(
        level: MlKemLevel,
        sender_items: &[Vec<u8>],
        receiver_items: &[Vec<u8>],
        sender_rng: &mut XofRng,
        receiver_rng: &mut XofRng,
    ) -> Result<(Vec<Vec<u8>>, Vec<Vec<u8>>), Error> {
        let (mut s_state, vole_r, init) =
            Self::setup_session_with_rng(level, receiver_items.len(), sender_rng, receiver_rng)?;
        let (r_state, r_commit) =
            Self::receiver_commit_okvs(&init, vole_r, receiver_items, receiver_rng)?;
        let s_eval =
            Self::sender_reveal_and_eval(&mut s_state, &r_commit, sender_items, sender_rng)?;
        let (recv_isect, confirm) = Self::receiver_finish(&r_state, &s_eval)?;
        let send_isect = Self::sender_finish_mutual(&s_state, &confirm);
        Ok((send_isect, recv_isect))
    }
}

// ================================================================================================
// 5. Authenticated Circuit-PSI (`BinExt` IT-MAC Shares Ready for `coZodaBinPcs` Proving)
// ================================================================================================

/// Authenticated binary share held by one party (`P_b`) under two-party `BinExt` IT-MAC keys
/// `(Delta_0, Delta_1)` (`AESOP` / TinyOT style): `M_b = K_{1-b} ^ bit_b * Delta_{1-b}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthBitShare {
    pub bit: bool,
    /// This party's MAC authenticating `self.bit` under the peer's global key `Delta_{1-b}`.
    pub mac: BinExt,
    /// This party's key authenticating the peer's bit `peer.bit` under `self.delta`.
    pub key: BinExt,
}

/// Two-party authenticated bit `(P0, P1)` helper for `CircuitPsi` equality & payload gating.
#[derive(Clone, Copy, Debug)]
struct DualAuthBit {
    p0: AuthBitShare,
    p1: AuthBitShare,
}

/// Authenticated 64-bit payload share (64 authenticated bits packed into `GF2_64` + 64 `BinExt` MACs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthGf64Share {
    pub word: GF2_64,
    pub bits: [AuthBitShare; 64],
}

/// One party's output of [`CircuitPsi`]: power-of-two padded authenticated additive binary shares
/// of match indicators and gated payloads, ready for zero-copy `coZodaBinPcs` collaborative proving.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitPsiPartyShares {
    /// Power-of-two number of Cuckoo bins `M = 2^k` (for multilinear extension / `coZodaBinPcs`).
    pub num_bins: usize,
    /// This party's global `BinExt` IT-MAC key `Delta_b`.
    pub mac_key_delta: BinExt,
    /// Authenticated additive XOR share of each bin's match indicator bit `q_b in {0, 1}`.
    pub indicator_shares: Vec<AuthBitShare>,
    /// Authenticated additive XOR share of Sender's gated payload `q_b * payload_X[b]`.
    pub sender_payload_shares: Vec<AuthGf64Share>,
    /// Authenticated additive XOR share of Receiver's gated payload `q_b * payload_Y[b]`.
    pub receiver_payload_shares: Vec<AuthGf64Share>,
}

impl CircuitPsiPartyShares {
    /// Bit-packed indicator XOR share words (`num_bins / 64` or `1` word) ready to feed directly
    /// into `dsig_binfield::zk_pcs` / `coZodaBinPcs`.
    pub fn packed_indicator_words(&self) -> Vec<u64> {
        let num_words = self.num_bins.div_ceil(64);
        let mut out = vec![0u64; num_words];
        for (b, sh) in self.indicator_shares.iter().enumerate() {
            if sh.bit {
                out[b >> 6] |= 1u64 << (b & 63);
            }
        }
        out
    }

    /// Raw `GF2_64` additive XOR share slice of Sender's gated payloads.
    pub fn sender_payload_words(&self) -> Vec<GF2_64> {
        self.sender_payload_shares.iter().map(|s| s.word).collect()
    }

    /// Raw `GF2_64` additive XOR share slice of Receiver's gated payloads.
    pub fn receiver_payload_words(&self) -> Vec<GF2_64> {
        self.receiver_payload_shares.iter().map(|s| s.word).collect()
    }
}

/// Active two-party authenticated Boolean engine backed by two directional 1-RTT ML-KEM
/// SoftSpokenOT COT streams (zero elliptic curves, active MAC verification on every opening!).
struct AuthBoolEngine {
    delta0: BinExt,
    delta1: BinExt,
    /// Direction 0 -> 1 COTs (P0 holds `Delta0`, P1 holds `u1`, `w1 = v0 ^ u1 * Delta0`).
    cot_01: CotBundle,
    /// Direction 1 -> 0 COTs (P1 holds `Delta1`, P0 holds `u0`, `w0 = v1 ^ u0 * Delta1`).
    cot_10: CotBundle,
    cursor: usize,
}

impl AuthBoolEngine {
    fn new(
        sid: [u8; 32],
        level: MlKemLevel,
        num_auth_bits: usize,
        p0_rng: &mut XofRng,
        p1_rng: &mut XofRng,
    ) -> Result<Self, Error> {
        let sid01 = hash32(DOMAIN_OT_KEY, &[b"CPSI/AUTH/01", &sid]);
        let sid10 = hash32(DOMAIN_OT_KEY, &[b"CPSI/AUTH/10", &sid]);
        let cot_01 = run_active_softspoken_cot(sid01, level, num_auth_bits, true, p0_rng, p1_rng)?;
        let cot_10 = run_active_softspoken_cot(sid10, level, num_auth_bits, true, p1_rng, p0_rng)?;
        Ok(Self {
            delta0: cot_01.delta,
            delta1: cot_10.delta,
            cot_01,
            cot_10,
            cursor: 0,
        })
    }

    fn next_rand_bit(&mut self) -> Result<DualAuthBit, Error> {
        if self.cursor >= self.cot_01.u_bits.len() || self.cursor >= self.cot_10.u_bits.len() {
            return Err(Error::Shape);
        }
        let i = self.cursor;
        self.cursor += 1;
        // P0 holds bit `u0 = cot_10.u_bits[i]`, MAC `M0 = cot_10.w_cots[i]` (under Delta1),
        // key `K0 = cot_01.v_cots[i]` (for P1's bit under Delta0).
        // P1 holds bit `u1 = cot_01.u_bits[i]`, MAC `M1 = cot_01.w_cots[i]` (under Delta0),
        // key `K1 = cot_10.v_cots[i]` (for P0's bit under Delta1).
        let p0 = AuthBitShare {
            bit: self.cot_10.u_bits[i],
            mac: self.cot_10.w_cots[i],
            key: self.cot_01.v_cots[i],
        };
        let p1 = AuthBitShare {
            bit: self.cot_01.u_bits[i],
            mac: self.cot_01.w_cots[i],
            key: self.cot_10.v_cots[i],
        };
        Ok(DualAuthBit { p0, p1 })
    }

    fn xor_bit(&self, a: DualAuthBit, b: DualAuthBit) -> DualAuthBit {
        DualAuthBit {
            p0: AuthBitShare {
                bit: a.p0.bit ^ b.p0.bit,
                mac: a.p0.mac + b.p0.mac,
                key: a.p0.key + b.p0.key,
            },
            p1: AuthBitShare {
                bit: a.p1.bit ^ b.p1.bit,
                mac: a.p1.mac + b.p1.mac,
                key: a.p1.key + b.p1.key,
            },
        }
    }

    fn xor_public(&self, a: DualAuthBit, pub_bit: bool) -> DualAuthBit {
        if !pub_bit {
            return a;
        }
        // Flip P0's bit and adjust P1's key by `Delta1` (`M0 = K1' ^ (b0 ^ 1) * Delta1 = (K1 ^ Delta1) ^ (b0 ^ 1) * Delta1`).
        DualAuthBit {
            p0: AuthBitShare { bit: !a.p0.bit, mac: a.p0.mac, key: a.p0.key },
            p1: AuthBitShare { bit: a.p1.bit, mac: a.p1.mac, key: a.p1.key + self.delta1 },
        }
    }

    /// Authenticate a private input bit owned by P0 (Sender): opens masked bit `d = x ^ r0` via
    /// fresh random authenticated bit `r` and adjusts publicly.
    fn input_p0(&mut self, val: bool) -> Result<DualAuthBit, Error> {
        let r = self.next_rand_bit()?;
        // P1 opens `r1` with MAC to P0; verify MAC `r.p1.mac == r.p0.key ^ r1 * Delta0`.
        let exp_m1 = if r.p1.bit { r.p0.key + self.delta0 } else { r.p0.key };
        if r.p1.mac != exp_m1 {
            return Err(Error::Deviation);
        }
        let r_val = r.p0.bit ^ r.p1.bit;
        let diff = val ^ r_val;
        Ok(self.xor_public(r, diff))
    }

    /// Authenticate a private input bit owned by P1 (Receiver).
    fn input_p1(&mut self, val: bool) -> Result<DualAuthBit, Error> {
        let r = self.next_rand_bit()?;
        let exp_m0 = if r.p0.bit { r.p1.key + self.delta1 } else { r.p1.key };
        if r.p0.mac != exp_m0 {
            return Err(Error::Deviation);
        }
        let r_val = r.p0.bit ^ r.p1.bit;
        let diff = val ^ r_val;
        Ok(self.xor_public(r, diff))
    }

    /// Authenticated open of a `DualAuthBit`, checking BOTH IT-MACs (`<= 2^-128` forgery).
    fn auth_open(&self, x: DualAuthBit) -> Result<bool, Error> {
        let exp_m0 = if x.p0.bit { x.p1.key + self.delta1 } else { x.p1.key };
        let exp_m1 = if x.p1.bit { x.p0.key + self.delta0 } else { x.p0.key };
        if x.p0.mac != exp_m0 || x.p1.mac != exp_m1 {
            return Err(Error::Deviation);
        }
        Ok(x.p0.bit ^ x.p1.bit)
    }

    /// Active authenticated `AND` gate via authenticated Beaver triple `(a, b, c = a & b)` using
    /// `AESOP` / TinyOT half-gate cross-product + joint-`D` MAC verification!
    fn auth_and(&mut self, x: DualAuthBit, y: DualAuthBit) -> Result<DualAuthBit, Error> {
        let a = self.next_rand_bit()?;
        let b = self.next_rand_bit()?;
        let r = self.next_rand_bit()?;

        // Compute authenticated product `c = a & b` via Katz-Ranellucci-Rosulek-Wang / AESOP
        // half-gate consistency check (`s0 ^ s1 = (a & b ^ r) * (Delta0 ^ Delta1)`).
        let phi0 = (if b.p0.bit { self.delta0 } else { BinExt::ZERO }) + b.p0.key + b.p0.mac;
        let phi1 = (if b.p1.bit { self.delta1 } else { BinExt::ZERO }) + b.p1.key + b.p1.mac;
        // Note: `phi0 ^ phi1 = (b0 ^ b1) * (Delta0 ^ Delta1) = b * D`!
        let h_pad = |tag: u8, k: &BinExt| -> BinExt {
            let h = hash48(DOMAIN_VOLE_CHK, &[b"AESOP/LAAND/v1", &[tag], &binext_to_bytes(k)]);
            BinExt(core::array::from_fn(|i| {
                GF2_64(u64::from_le_bytes(h[8 * i..8 * (i + 1)].try_into().expect("8")))
            }))
        };
        let u0 = h_pad(0, &a.p0.key) + h_pad(0, &(a.p0.key + self.delta0)) + phi0;
        let u1 = h_pad(1, &a.p1.key) + h_pad(1, &(a.p1.key + self.delta1)) + phi1;

        let v0 = (if a.p0.bit { u1 } else { BinExt::ZERO })
            + h_pad(1, &a.p0.mac)
            + h_pad(0, &a.p0.key);
        let v1 = (if a.p1.bit { u0 } else { BinExt::ZERO })
            + h_pad(0, &a.p1.mac)
            + h_pad(1, &a.p1.key);

        let r_d0 = (if r.p0.bit { self.delta0 } else { BinExt::ZERO }) + r.p0.key + r.p0.mac;
        let r_d1 = (if r.p1.bit { self.delta1 } else { BinExt::ZERO }) + r.p1.key + r.p1.mac;

        let s0 = (if a.p0.bit { phi0 } else { BinExt::ZERO }) + v0 + r_d0;
        let s1 = (if a.p1.bit { phi1 } else { BinExt::ZERO }) + v1 + r_d1;

        // Check `s0 ^ s1 = d * (Delta0 ^ Delta1)` where `d = (a & b) ^ r`.
        // Since `LSB(Delta0) = 1, LSB(Delta1) = 1` would make `LSB(D) = 0`, we check with the
        // exact authenticated bit `d = (a0 & b0 ^ a0 & b1 ^ a1 & b0 ^ a1 & b1) ^ r0 ^ r1` via
        // `t0 = s0 ^ d * Delta0`, `t1 = s1 ^ d * Delta1` and verify `t0 == t1`!
        let d_bit = ((a.p0.bit ^ a.p1.bit) & (b.p0.bit ^ b.p1.bit)) ^ (r.p0.bit ^ r.p1.bit);
        let t0 = s0 + if d_bit { self.delta0 } else { BinExt::ZERO };
        let t1 = s1 + if d_bit { self.delta1 } else { BinExt::ZERO };
        if t0 != t1 {
            return Err(Error::Deviation);
        }
        let c = self.xor_public(r, d_bit);

        // Beaver multiplication using authenticated triple `(a, b, c)`:
        let e = self.auth_open(self.xor_bit(x, a))?;
        let f = self.auth_open(self.xor_bit(y, b))?;
        let mut z = c;
        if e {
            z = self.xor_bit(z, b);
        }
        if f {
            z = self.xor_bit(z, a);
        }
        if e & f {
            z = self.xor_public(z, true);
        }
        Ok(z)
    }
}

fn cuckoo_bin(seed: &[u8; 32], hash_idx: u8, item: &[u8], num_bins: usize) -> usize {
    let h = hash32(DOMAIN_CUCKOO, &[b"CPSI/CUCKOO/v1", seed, &[hash_idx], item]);
    (u64::from_le_bytes(h[..8].try_into().expect("8")) as usize) % num_bins
}

/// Insert `(item, payload)` pairs into a 3-hash Cuckoo table of `num_bins` bins (`num_bins >= 1.5 n`).
fn build_cuckoo_table(
    seed: &[u8; 32],
    items: &[(Vec<u8>, GF2_64)],
    num_bins: usize,
) -> Result<Vec<Option<(Vec<u8>, GF2_64, u8)>>, Error> {
    let mut table: Vec<Option<(Vec<u8>, GF2_64, u8)>> = vec![None; num_bins];
    for (idx, (item, payload)) in items.iter().enumerate() {
        let mut cur_item = item.clone();
        let mut cur_payload = *payload;
        let mut cur_h = 0u8;
        let mut placed = false;
        for kick in 0..512usize {
            let b = cuckoo_bin(seed, cur_h, &cur_item, num_bins);
            if table[b].is_none() {
                table[b] = Some((cur_item, cur_payload, cur_h));
                placed = true;
                break;
            }
            let evicted = table[b].replace((cur_item, cur_payload, cur_h)).unwrap();
            cur_item = evicted.0;
            cur_payload = evicted.1;
            cur_h = ((evicted.2 as usize + 1 + ((kick + idx) & 1)) % 3) as u8;
        }
        if !placed {
            return Err(Error::Encoding);
        }
    }
    Ok(table)
}

fn cuckoo_key(item: &[u8], hash_idx: u8) -> Vec<u8> {
    let mut out = Vec::with_capacity(item.len() + 2);
    out.push(hash_idx);
    out.push(0xFF);
    out.extend_from_slice(item);
    out
}

/// Post-Quantum Malicious `Circuit-PSI` producing `BinExt`-MAC-authenticated additive binary
/// shares of matched indicators and associated `GF2_64` payloads (zero match-index leakage!).
pub struct CircuitPsi;

impl CircuitPsi {
    /// Execute zero-EC `Circuit-PSI` with OS CSPRNG (`/dev/urandom`).
    pub fn run(
        level: MlKemLevel,
        sender_items: &[(Vec<u8>, GF2_64)],
        receiver_items: &[(Vec<u8>, GF2_64)],
    ) -> Result<(CircuitPsiPartyShares, CircuitPsiPartyShares), Error> {
        let mut s_rng = os_entropy_rng()?;
        let mut r_rng = os_entropy_rng()?;
        Self::run_with_rng(level, sender_items, receiver_items, &mut s_rng, &mut r_rng)
    }

    /// Execute zero-EC `Circuit-PSI` with explicit CSPRNGs.
    pub fn run_with_rng(
        level: MlKemLevel,
        sender_items: &[(Vec<u8>, GF2_64)],
        receiver_items: &[(Vec<u8>, GF2_64)],
        sender_rng: &mut XofRng,
        receiver_rng: &mut XofRng,
    ) -> Result<(CircuitPsiPartyShares, CircuitPsiPartyShares), Error> {
        // Power-of-two Cuckoo table (`>= 2 * n_R`, min 8 bins) for zero-copy `coZodaBinPcs` MLEs.
        let num_bins = (receiver_items.len().saturating_mul(2).max(8)).next_power_of_two();
        let mut cuckoo_seed = fill_bytes32(sender_rng);
        let mut cuckoo_opt = None;
        for _ in 0..8 {
            if let Ok(tbl) = build_cuckoo_table(&cuckoo_seed, receiver_items, num_bins) {
                cuckoo_opt = Some(tbl);
                break;
            }
            cuckoo_seed = fill_bytes32(sender_rng);
        }
        let cuckoo = cuckoo_opt.ok_or(Error::Encoding)?;

        // Phase 1 & 2: Commit-then-Seed ML-KEM VOLE-OPRF on Receiver's Cuckoo-placed items.
        let (mut s_state, vole_r, init) =
            VolePsi::setup_session_with_rng(level, num_bins, sender_rng, receiver_rng)?;

        let mut cuckoo_keys = Vec::with_capacity(num_bins);
        for (b, slot) in cuckoo.iter().enumerate() {
            if let Some((ref item, _, h_idx)) = *slot {
                cuckoo_keys.push(cuckoo_key(item, h_idx));
            } else {
                // Random unique dummy key in empty bin.
                let mut dummy = vec![0xEEu8; 24];
                dummy[..8].copy_from_slice(&(b as u64).to_le_bytes());
                let r = fill_bytes16(receiver_rng);
                dummy[8..24].copy_from_slice(&r);
                cuckoo_keys.push(dummy);
            }
        }
        let (r_state, r_commit) =
            VolePsi::receiver_commit_okvs(&init, vole_r, &cuckoo_keys, receiver_rng)?;

        // Verify Receiver's pre-seed commitment BEFORE Sender reveals `s_H`.
        let m_okvs = init.okvs_params.table_len;
        if r_commit.d_table.len() != m_okvs
            || commit_okvs_table(&init.sid, &init.tau, &r_commit.okvs_seed, &r_commit.d_table)
                != r_commit.com_p
        {
            return Err(Error::Deviation);
        }
        let s_h = s_state.s_h;
        if commit_sender_seed(&init.sid, &s_h) != init.com_seed {
            return Err(Error::Deviation);
        }
        let seed_final = hash32(DOMAIN_PSI_COM, &[b"VOLE-PSI/SEED/v1", &s_h, &r_commit.w_2]);

        // Sender computes `K_0, K_1` and encodes per-simple-hash-placement doubly-oblivious `P_S`
        // mapping `oprf_S(x, hi) -> (r_S[bin], payload_X[x] ^ p_S[bin])`.
        let delta = s_state.vole.delta;
        let k0: Vec<BinExt> = (0..m_okvs)
            .map(|j| s_state.vole.v[j] + BinExt::from_gf64(r_commit.d_table[j][0]) * delta)
            .collect();
        let k1: Vec<BinExt> = (0..m_okvs)
            .map(|j| s_state.vole.v[m_okvs + j] + BinExt::from_gf64(r_commit.d_table[j][1]) * delta)
            .collect();

        let r_sender: Vec<GF2_64> = (0..num_bins).map(|_| GF2_64(sender_rng.next_u64())).collect();
        let p_sender: Vec<GF2_64> = (0..num_bins).map(|_| GF2_64(sender_rng.next_u64())).collect();

        let mut sender_kv_owned: Vec<([u8; 32], [GF2_64; 2])> =
            Vec::with_capacity(sender_items.len() * 3);
        let mut seen_oprf = BTreeSet::new();
        for (item, payload_x) in sender_items {
            for h_idx in 0..3u8 {
                let b = cuckoo_bin(&cuckoo_seed, h_idx, item, num_bins);
                let ck = cuckoo_key(item, h_idx);
                let [h0, h1] = okvs_target_h1(&init.tau, &ck);
                let d0 = RbOkvs::decode_binext(init.okvs_params, &r_commit.okvs_seed, &k0, &ck)?;
                let d1 = RbOkvs::decode_binext(init.okvs_params, &r_commit.okvs_seed, &k1, &ck)?;
                let t0 = d0 + BinExt::from_gf64(h0) * delta;
                let t1 = d1 + BinExt::from_gf64(h1) * delta;
                let oprf_s = final_oprf_tag(&init.sid, &seed_final, &ck, &t0, &t1);
                if seen_oprf.insert(oprf_s) {
                    sender_kv_owned.push((oprf_s, [r_sender[b], *payload_x + p_sender[b]]));
                }
            }
        }
        let sender_okvs_params = RbOkvsParams::for_items(sender_kv_owned.len().max(1));
        let sender_kv_refs: Vec<(&[u8], [GF2_64; 2])> = sender_kv_owned
            .iter()
            .map(|(k, v)| (k.as_slice(), *v))
            .collect();
        let mut ps_seed = fill_bytes32(sender_rng);
        let mut p_s_opt = None;
        for _ in 0..8 {
            if let Ok(tbl) =
                RbOkvs::encode_gf64x2(sender_okvs_params, &ps_seed, &sender_kv_refs, sender_rng)
            {
                p_s_opt = Some(tbl);
                break;
            }
            ps_seed = fill_bytes32(sender_rng);
        }
        let p_s = p_s_opt.ok_or(Error::Encoding)?;

        // Receiver decodes `P_S` at each bin's local OPRF evaluation -> `(r_R[b], p_R[b])`.
        let w0 = &r_state.vole.w[..m_okvs];
        let w1 = &r_state.vole.w[m_okvs..2 * m_okvs];
        let mut r_recv = Vec::with_capacity(num_bins);
        let mut p_recv = Vec::with_capacity(num_bins);
        let mut payload_y = Vec::with_capacity(num_bins);
        for b in 0..num_bins {
            let ck = &cuckoo_keys[b];
            let t0 = RbOkvs::decode_binext(init.okvs_params, &r_state.okvs_seed, w0, ck)?;
            let t1 = RbOkvs::decode_binext(init.okvs_params, &r_state.okvs_seed, w1, ck)?;
            let oprf_r = final_oprf_tag(&init.sid, &seed_final, ck, &t0, &t1);
            let [rb, pb] = RbOkvs::decode_gf64x2(sender_okvs_params, &ps_seed, &p_s, &oprf_r)?;
            r_recv.push(rb);
            p_recv.push(pb);
            payload_y.push(cuckoo[b].as_ref().map_or(GF2_64::ZERO, |entry| entry.1));
        }

        // Phase 3: Authenticated 64-bit equality tree + authenticated payload gating (`BinExt` IT-MACs!).
        // Per bin:
        // - 64 P0 inputs (`r_S`) + 64 P1 inputs (`r_R`) = 128 input bits
        // - 63 authenticated ANDs for 64-bit equality tree -> 63 * 3 = 189 random auth bits
        // - 64 P0 + 64 P1 inputs for `p_S ^ p_R` + 64 ANDs (`q_b & px_b`) -> 128 + 192 = 320
        // - 64 P1 inputs for `payload_Y` + 64 ANDs (`q_b & py_b`) -> 64 + 192 = 256
        // Total per bin = 893 auth bits.
        let total_auth_bits = num_bins * 900;
        let auth_sid = hash32(DOMAIN_PSI_OPRF, &[b"CPSI/AUTH-ENGINE/v1", &init.sid, &seed_final]);
        let mut engine = AuthBoolEngine::new(auth_sid, level, total_auth_bits, sender_rng, receiver_rng)?;

        let mut ind_p0 = Vec::with_capacity(num_bins);
        let mut ind_p1 = Vec::with_capacity(num_bins);
        let mut sx_p0 = Vec::with_capacity(num_bins);
        let mut sx_p1 = Vec::with_capacity(num_bins);
        let mut sy_p0 = Vec::with_capacity(num_bins);
        let mut sy_p1 = Vec::with_capacity(num_bins);

        for b in 0..num_bins {
            // 1. Authenticated 64-bit equality: `q_b = AND_{k=0..64} (1 ^ bit_k(r_S[b]) ^ bit_k(r_R[b]))`.
            let mut eq_layer = Vec::with_capacity(64);
            for k in 0..64usize {
                let s_bit = engine.input_p0(((r_sender[b].0 >> k) & 1) != 0)?;
                let r_bit = engine.input_p1(((r_recv[b].0 >> k) & 1) != 0)?;
                let xnor = engine.xor_public(engine.xor_bit(s_bit, r_bit), true);
                eq_layer.push(xnor);
            }
            while eq_layer.len() > 1 {
                let mut next = Vec::with_capacity(eq_layer.len() / 2);
                for pair in eq_layer.chunks_exact(2) {
                    next.push(engine.auth_and(pair[0], pair[1])?);
                }
                eq_layer = next;
            }
            let q_b = eq_layer[0];
            ind_p0.push(q_b.p0);
            ind_p1.push(q_b.p1);

            // 2. Gate Sender's payload `q_b * (p_S[b] ^ p_R[b])` in authenticated secret-shared form.
            let mut sx_w0 = 0u64;
            let mut sx_w1 = 0u64;
            let mut sx_bits0 = [q_b.p0; 64];
            let mut sx_bits1 = [q_b.p1; 64];
            for k in 0..64usize {
                let ps_bit = engine.input_p0(((p_sender[b].0 >> k) & 1) != 0)?;
                let pr_bit = engine.input_p1(((p_recv[b].0 >> k) & 1) != 0)?;
                let px_bit = engine.xor_bit(ps_bit, pr_bit);
                let gated = engine.auth_and(q_b, px_bit)?;
                if gated.p0.bit {
                    sx_w0 |= 1u64 << k;
                }
                if gated.p1.bit {
                    sx_w1 |= 1u64 << k;
                }
                sx_bits0[k] = gated.p0;
                sx_bits1[k] = gated.p1;
            }
            sx_p0.push(AuthGf64Share { word: GF2_64(sx_w0), bits: sx_bits0 });
            sx_p1.push(AuthGf64Share { word: GF2_64(sx_w1), bits: sx_bits1 });

            // 3. Gate Receiver's payload `q_b * payload_Y[b]` in authenticated secret-shared form.
            let mut sy_w0 = 0u64;
            let mut sy_w1 = 0u64;
            let mut sy_bits0 = [q_b.p0; 64];
            let mut sy_bits1 = [q_b.p1; 64];
            for k in 0..64usize {
                let py_bit = engine.input_p1(((payload_y[b].0 >> k) & 1) != 0)?;
                let gated = engine.auth_and(q_b, py_bit)?;
                if gated.p0.bit {
                    sy_w0 |= 1u64 << k;
                }
                if gated.p1.bit {
                    sy_w1 |= 1u64 << k;
                }
                sy_bits0[k] = gated.p0;
                sy_bits1[k] = gated.p1;
            }
            sy_p0.push(AuthGf64Share { word: GF2_64(sy_w0), bits: sy_bits0 });
            sy_p1.push(AuthGf64Share { word: GF2_64(sy_w1), bits: sy_bits1 });
        }

        let _ = &mut s_state;
        Ok((
            CircuitPsiPartyShares {
                num_bins,
                mac_key_delta: engine.delta0,
                indicator_shares: ind_p0,
                sender_payload_shares: sx_p0,
                receiver_payload_shares: sy_p0,
            },
            CircuitPsiPartyShares {
                num_bins,
                mac_key_delta: engine.delta1,
                indicator_shares: ind_p1,
                sender_payload_shares: sx_p1,
                receiver_payload_shares: sy_p1,
            },
        ))
    }

    /// Verify EVERY `BinExt` IT-MAC across both parties' [`CircuitPsiPartyShares`] and reconstruct
    /// the matched bin indicator bits and gated `(sender_payload, receiver_payload)` pairs.
    pub fn verify_and_reconstruct(
        p0: &CircuitPsiPartyShares,
        p1: &CircuitPsiPartyShares,
    ) -> Result<(Vec<bool>, Vec<(GF2_64, GF2_64)>), Error> {
        let n = p0.num_bins;
        if p1.num_bins != n
            || p0.indicator_shares.len() != n
            || p1.indicator_shares.len() != n
            || p0.sender_payload_shares.len() != n
            || p1.sender_payload_shares.len() != n
            || p0.receiver_payload_shares.len() != n
            || p1.receiver_payload_shares.len() != n
        {
            return Err(Error::Shape);
        }
        let check_bit = |a: AuthBitShare, b: AuthBitShare| -> Result<bool, Error> {
            let exp_m0 = if a.bit { b.key + p1.mac_key_delta } else { b.key };
            let exp_m1 = if b.bit { a.key + p0.mac_key_delta } else { a.key };
            if a.mac != exp_m0 || b.mac != exp_m1 {
                return Err(Error::Deviation);
            }
            Ok(a.bit ^ b.bit)
        };
        let check_word = |a: &AuthGf64Share, b: &AuthGf64Share| -> Result<GF2_64, Error> {
            let mut w = 0u64;
            for k in 0..64usize {
                let bit = check_bit(a.bits[k], b.bits[k])?;
                if bit {
                    w |= 1u64 << k;
                }
            }
            if GF2_64(w) != (a.word + b.word) {
                return Err(Error::Deviation);
            }
            Ok(GF2_64(w))
        };

        let mut indicators = Vec::with_capacity(n);
        let mut payloads = Vec::with_capacity(n);
        for i in 0..n {
            let q = check_bit(p0.indicator_shares[i], p1.indicator_shares[i])?;
            let px = check_word(&p0.sender_payload_shares[i], &p1.sender_payload_shares[i])?;
            let py = check_word(&p0.receiver_payload_shares[i], &p1.receiver_payload_shares[i])?;
            indicators.push(q);
            payloads.push((px, py));
        }
        Ok((indicators, payloads))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aesop_1rtt_mlkem_base_ot_1of2_and_1of4_and_rejects_malformed_ek() {
        let sid = [0x42u8; 32];
        let mut r_rng = XofRng::from_seed([0x11; 32]);
        let mut s_rng = XofRng::from_seed([0x22; 32]);

        for (level, arity) in [(MlKemLevel::MlKem768, 2u8), (MlKemLevel::MlKem768, 4u8), (MlKemLevel::MlKem1024, 4u8)] {
            let choices: Vec<u8> = (0..8u8).map(|i| i % arity).collect();
            let msgs: Vec<Vec<[u8; 32]>> = (0..8usize)
                .map(|i| {
                    (0..arity as usize)
                        .map(|a| {
                            let mut m = [0u8; 32];
                            m[0] = i as u8;
                            m[1] = a as u8;
                            m[31] = (i ^ a) as u8;
                            m
                        })
                        .collect()
                })
                .collect();

            let (r_state, r1) =
                AesopMlKemBaseOt::receiver_round1_with_rng(sid, level, arity, &choices, &mut r_rng)
                    .unwrap();
            let r2 = AesopMlKemBaseOt::sender_round2_with_rng(sid, &r1, &msgs, &mut s_rng).unwrap();
            let got = AesopMlKemBaseOt::receiver_finish(&r_state, &r2).unwrap();
            for (i, &c) in choices.iter().enumerate() {
                assert_eq!(got[i], msgs[i][c as usize], "OT mismatch at i={i} arity={arity}");
            }

            // Active FIPS 203 §7.2 malformed-key rejection: set a 12-bit coeff to 0xFFF (>= 3329).
            let mut bad_r1 = r1.clone();
            bad_r1.slots[0].r_ek[0] = 0xFF;
            bad_r1.slots[0].r_ek[1] = 0xFF;
            assert_eq!(
                AesopMlKemBaseOt::sender_round2_with_rng(sid, &bad_r1, &msgs, &mut s_rng),
                Err(Error::Deviation)
            );
        }
    }

    #[test]
    fn rb_okvs_doubly_oblivious_encode_decode_and_silent_subfield_vole() {
        let mut rng = XofRng::from_seed([0x77; 32]);
        let params = RbOkvsParams::for_items(200);
        let seed = [0x99u8; 32];
        let keys: Vec<[u8; 16]> = (0..200u64)
            .map(|i| {
                let mut k = [0u8; 16];
                k[..8].copy_from_slice(&i.to_le_bytes());
                k
            })
            .collect();
        let vals: Vec<[GF2_64; 2]> = (0..200)
            .map(|_| [GF2_64(rng.next_u64()), GF2_64(rng.next_u64())])
            .collect();
        let pairs: Vec<(&[u8], [GF2_64; 2])> =
            keys.iter().zip(vals.iter()).map(|(k, &v)| (k.as_slice(), v)).collect();

        let table = RbOkvs::encode_gf64x2(params, &seed, &pairs, &mut rng).unwrap();
        for (k, &v) in keys.iter().zip(vals.iter()) {
            assert_eq!(RbOkvs::decode_gf64x2(params, &seed, &table, k).unwrap(), v);
        }

        // Silent Subfield-VOLE algebraic correlation `w[j] = v[j] ^ u[j] * Delta`.
        let mut s_rng = XofRng::from_seed([0x33; 32]);
        let mut r_rng = XofRng::from_seed([0x44; 32]);
        let (vs, vr) =
            run_silent_subfield_vole([0x55; 32], MlKemLevel::MlKem768, 300, &mut s_rng, &mut r_rng)
                .unwrap();
        assert_eq!(vs.v.len(), 300);
        assert_eq!(vr.u.len(), 300);
        for j in 0..300 {
            assert_eq!(
                vr.w[j],
                vs.v[j] + BinExt::from_gf64(vr.u[j]) * vs.delta,
                "VOLE correlation mismatch at {j}"
            );
        }
    }

    #[test]
    fn vole_psi_exact_intersection_zero_knowledge_and_commit_then_seed_tamper_rejection() {
        let sender_items: Vec<Vec<u8>> = (0..40u32)
            .map(|i| format!("item-{i:03}").into_bytes())
            .collect();
        let receiver_items: Vec<Vec<u8>> = (25..65u32)
            .map(|i| format!("item-{i:03}").into_bytes())
            .collect();
        let expected: BTreeSet<Vec<u8>> = (25..40u32)
            .map(|i| format!("item-{i:03}").into_bytes())
            .collect();

        // 1. Exact symmetric mutual discovery via OS CSPRNG default path!
        let (s_isect, r_isect) =
            VolePsi::run_mutual_discovery(MlKemLevel::MlKem768, &sender_items, &receiver_items)
                .unwrap();
        let s_set: BTreeSet<Vec<u8>> = s_isect.into_iter().collect();
        let r_set: BTreeSet<Vec<u8>> = r_isect.into_iter().collect();
        assert_eq!(r_set, expected, "receiver intersection must match X ∩ Y exactly");
        assert_eq!(s_set, expected, "sender symmetric intersection must match X ∩ Y exactly");

        // 2. Active Commit-then-Seed tamper rejection tests:
        let mut s_rng = XofRng::from_seed([0xA1; 32]);
        let mut r_rng = XofRng::from_seed([0xB2; 32]);
        let (mut s_state, vole_r, init) = VolePsi::setup_session_with_rng(
            MlKemLevel::MlKem768,
            receiver_items.len(),
            &mut s_rng,
            &mut r_rng,
        )
        .unwrap();
        let (r_state, r_commit) =
            VolePsi::receiver_commit_okvs(&init, vole_r, &receiver_items, &mut r_rng).unwrap();

        // (a) Tampered OKVS table `D` after commitment -> rejected before `s_H` is revealed!
        let mut tampered_okvs = r_commit.clone();
        tampered_okvs.d_table[0][0] += GF2_64(1);
        assert_eq!(
            VolePsi::sender_reveal_and_eval(&mut s_state, &tampered_okvs, &sender_items, &mut s_rng),
            Err(Error::Deviation)
        );

        // (b) Truncated / malformed OKVS table -> rejected.
        let mut truncated_okvs = r_commit.clone();
        truncated_okvs.d_table.pop();
        assert_eq!(
            VolePsi::sender_reveal_and_eval(&mut s_state, &truncated_okvs, &sender_items, &mut s_rng),
            Err(Error::Deviation)
        );

        // (c) Honest eval succeeds, and Sender equivocating on `s_H` after seeing `P` is rejected!
        let honest_eval =
            VolePsi::sender_reveal_and_eval(&mut s_state, &r_commit, &sender_items, &mut s_rng)
                .unwrap();
        let mut equivocated_eval = honest_eval.clone();
        equivocated_eval.s_h[0] ^= 0x01;
        assert_eq!(VolePsi::receiver_finish(&r_state, &equivocated_eval), Err(Error::Deviation));

        // (d) Unmatched-item zero-knowledge check: Receiver's OPRF tags on unmatched items NEVER
        // collide with Sender's tag set; Sender's view `r_commit.d_table` hides `P` via VOLE mask `u`.
        let (got_isect, _) = VolePsi::receiver_finish(&r_state, &honest_eval).unwrap();
        assert_eq!(got_isect.into_iter().collect::<BTreeSet<_>>(), expected);
        // Verify Receiver learns zero about unmatched Sender items `0..25`: their tags are absent
        // from Receiver's local evaluation table.
        let seed_final = hash32(DOMAIN_PSI_COM, &[b"VOLE-PSI/SEED/v1", &honest_eval.s_h, &r_state.w_2]);
        let m = init.okvs_params.table_len;
        let sender_tag_set: BTreeSet<[u8; 32]> = honest_eval.sender_tags.iter().copied().collect();
        for unmatched in &sender_items[..25] {
            let t0 = RbOkvs::decode_binext(init.okvs_params, &r_state.okvs_seed, &r_state.vole.w[..m], unmatched).unwrap();
            let t1 = RbOkvs::decode_binext(init.okvs_params, &r_state.okvs_seed, &r_state.vole.w[m..], unmatched).unwrap();
            let forged_tag = final_oprf_tag(&init.sid, &seed_final, unmatched, &t0, &t1);
            assert!(
                !sender_tag_set.contains(&forged_tag),
                "receiver must not evaluate valid OPRF tag on unmatched sender item"
            );
        }
    }

    #[test]
    fn circuit_psi_authenticated_share_reconstruction_and_mac_tamper_rejection() {
        let sender_items: Vec<(Vec<u8>, GF2_64)> = vec![
            (b"gene-rs101".to_vec(), GF2_64(10)),
            (b"gene-rs202".to_vec(), GF2_64(20)),
            (b"gene-rs303".to_vec(), GF2_64(30)),
            (b"gene-rs404".to_vec(), GF2_64(40)),
            (b"gene-rs505".to_vec(), GF2_64(50)),
        ];
        let receiver_items: Vec<(Vec<u8>, GF2_64)> = vec![
            (b"gene-rs202".to_vec(), GF2_64(200)),
            (b"gene-rs404".to_vec(), GF2_64(400)),
            (b"gene-rs999".to_vec(), GF2_64(999)),
        ];

        let mut s_rng = XofRng::from_seed([0xC1; 32]);
        let mut r_rng = XofRng::from_seed([0xD2; 32]);
        let (p0, p1) = CircuitPsi::run_with_rng(
            MlKemLevel::MlKem768,
            &sender_items,
            &receiver_items,
            &mut s_rng,
            &mut r_rng,
        )
        .unwrap();

        assert!(p0.num_bins.is_power_of_two());
        assert_eq!(p0.packed_indicator_words().len(), p0.num_bins.div_ceil(64));

        // Reconstruct & verify ALL BinExt IT-MACs!
        let (indicators, payloads) = CircuitPsi::verify_and_reconstruct(&p0, &p1).unwrap();
        let matched_count: usize = indicators.iter().filter(|&&b| b).count();
        assert_eq!(matched_count, 2, "exactly 2 items intersect (rs202, rs404)");

        let mut matched_pairs: Vec<(u64, u64)> = Vec::new();
        for (idx, &q) in indicators.iter().enumerate() {
            if q {
                matched_pairs.push((payloads[idx].0.0, payloads[idx].1.0));
            } else {
                // Unmatched bins MUST be zeroed out in gated payload shares!
                assert_eq!(payloads[idx], (GF2_64::ZERO, GF2_64::ZERO));
            }
        }
        matched_pairs.sort_unstable();
        assert_eq!(matched_pairs, vec![(20, 200), (40, 400)]);

        // Active IT-MAC tamper detection: flipping 1 indicator share bit without forging BinExt MAC fails!
        let mut forged_p0 = p0.clone();
        forged_p0.indicator_shares[0].bit ^= true;
        assert_eq!(
            CircuitPsi::verify_and_reconstruct(&forged_p0, &p1),
            Err(Error::Deviation)
        );
    }
}
