//! Zero-knowledge WebAuthn passkey proof system composing:
//!
//! 1. **Native `Circle-P256` half ([`CircleEcdsaLinked`]):** Native Circle-BaseFold + depth-9
//!    Zero-Knowledge Quad-GKR + multiplicative `GF(2^128)` `MacLink` directly over `C(F_{p_256})`
//!    (`v_2(p_256 + 1) = 96`, zero `Fp61` limb emulation, zero heuristic-FS `Ring71Tail`, `< 8 MB`
//!    RSS).
//! 2. **Binary half (Unified `GF(2^64)` Binary Spine — default — OR `panzk-voleith`):**
//!    * **Default ([`ZkSpinePasskeyProof`]):** Unified `GF(2^64)` `ZK-Ligero` + Frigo–shelat
//!      Trace Bit-Packing (`ZkSpineProver`) running `XorAndZkCo` (lowered Pancake glue, three
//!      SHA-256 compressions, and the `clientDataJSON` DFA) plus one batched linear coprocessor
//!      checking all fixed statement bits, output claims, and 384 `GF(2^128)` `MacLink` forms.
//!    * **VOLEitH mode ([`ZkPasskeyProof`]):** `panzk-voleith` (`everyday_80`, `qrom_s` at
//!      `tau = 22`, or `faest_128s`) linked to `CircleEcdsaLinked`.
//! 3. **Two security tiers (default: [`PasskeyProfile::Everyday80`]):**
//!    * [`PasskeyProfile::Everyday80`]: `>= 80`-bit QROM (`t = 2^40`) & `>= 128`-bit classical ROM.
//!    * [`PasskeyProfile::Standard128`]: `128`-bit `[CDHZ25]` QROM at `t = 2^64` (400-bit Merkle).

use std::collections::BTreeMap;

use dsig_binfield::poly::eq_table;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, BinZkProfile};
use dsig_circle_p256::{CircleEcdsaLinked, CircleLinkedProof, CircleP256Profile};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_spine::layout::Layout;
use dsig_spine::zk::{
    Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkOpening, ZkProved, ZkSpineProver,
    ZkSpineVerifier,
};
use panzk_xorand::zk::{XorAndZkCo, XorAndZkProof, ZkShape};
use panzk_xorand::{Circuit, Lin, Row};
use zeroize::Zeroizing;

use crate::mac;
use crate::statement::{
    AUTH_DATA_LEN, Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, PoolStatement,
    PoolWitness, Statement,
};
use crate::vole::VoleSystem;
use crate::PasskeyError;

const _: () = assert!(dsig_circle_p256::mac_link::REPS == mac::REPS);

/// Effective link-round RBR security in bits: `128 * 3 = 384` (exceeding `265`-bit QROM-128 floor)
/// with 320-bit (`40 B`) joint `link_challenge` entropy (`min(384, 320) = 320`).
pub const LINK_RBR_BITS: usize = 320;

const SPINE_PASSKEY_PROTOCOL: &[u8] = b"panzk-passkey/spine-circle/v1";
const SPINE_PASSKEY_WIRE_MAGIC: &[u8; 4] = b"ZKP2";
const VOLE_PASSKEY_WIRE_MAGIC: &[u8; 4] = b"ZKV2";
const LINEAR_CO_LABEL: &[u8] = b"panzk-passkey/linear-mac/v1";
const LINEAR_CO_ROUND: &[u8] = b"panzk-passkey/linear-mac/round";
const LINEAR_CO_VALUE: &[u8] = b"panzk-passkey/linear-mac/value";

/// First-class security tier for WebAuthn passkey proofs (`Everyday80` default + `Standard128` QROM-128).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PasskeyProfile {
    /// Default shipping profile: `>= 80`-bit QROM (`t = 2^40`) and `>= 128`-bit classical ROM.
    #[default]
    Everyday80,
    /// Reference `128`-bit `[CDHZ25]` QROM at `t = 2^64` (400-bit TurboSHAKE256 Merkle).
    Standard128,
}

impl PasskeyProfile {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Everyday80 => 0,
            Self::Standard128 => 1,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "everyday-80",
            Self::Standard128 => "standard-128",
        }
    }

    pub const fn bin_profile(self) -> BinZkProfile {
        match self {
            Self::Everyday80 => BinZkProfile::Everyday80,
            Self::Standard128 => BinZkProfile::Standard128,
        }
    }

    pub const fn circle_profile(self) -> CircleP256Profile {
        match self {
            Self::Everyday80 => CircleP256Profile::Everyday80,
            Self::Standard128 => CircleP256Profile::Standard128,
        }
    }

    /// Map a `panzk-voleith` parameter set to the matching native `Circle-P256` profile.
    pub const fn circle_profile_for_vole(params: &panzk_voleith::Params) -> CircleP256Profile {
        match params.level {
            panzk_voleith::Level::Qrom => CircleP256Profile::Standard128,
            panzk_voleith::Level::Everyday80 | panzk_voleith::Level::Classical => {
                CircleP256Profile::Everyday80
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Unified Binary-Spine Linear + MacLink Coprocessor (`PasskeyLinearCo`)
// ------------------------------------------------------------------------------------------------

/// Round evaluations `[p(0), p(1), p(node_2)]` of a degree-2 product round from the sums
/// `c0 = sum w0 m0`, `c1 = sum w1 m1`, `c2 = sum (w0 + w1)(m0 + m1)` over the pairs.
fn linear_round_evals(c0: BinExt, c1: BinExt, c2: BinExt) -> Vec<BinExt> {
    let x2 = <BinExt as dsig_field::Field>::domain_node(2);
    let p2 = c0 ^ ((c0 ^ c1 ^ c2) * x2) ^ (c2 * x2.square());
    vec![c0, c1, p2]
}

/// The masked sumcheck witness of `sum_x W(x) m(x)` for a public `W` with few nonzero entries
/// (the fixed bits, claims and `MacLink` forms) and the committed table bits `m`.
///
/// Every round's terms vanish off the support of `W`, so while that support is small the prover
/// keeps `W` sparse and evaluates the bound `m_k(j) = sum_x eq(r_<k, x) m(j 2^k + x)` only at the
/// support's pairs, straight from the packed bits. Once that would cost more than one pass over
/// the bits it folds all of `m` to the current round in one pass and finishes densely.
struct LinearProdOracle {
    /// The table bits, packed (`2^n` bits: the data half, then the blinding half).
    bits: Vec<u64>,
    /// Variables of the table.
    n: usize,
    /// `eq(r_0..r_{k-1}, x)` for the `k` rounds bound so far, `x` the low `k` bits.
    eq: Vec<BinExt>,
    phase: LinearPhase,
}

enum LinearPhase {
    /// Nonzero `(j, W_k(j))`, sorted by `j`.
    Sparse(Vec<(usize, BinExt)>),
    /// `W_k` and `m_k` in full.
    Dense { w: Vec<BinExt>, m: Vec<BinExt> },
}

impl LinearProdOracle {
    fn new(bits: Vec<u64>, n: usize, w: Vec<(usize, BinExt)>) -> Self {
        debug_assert!(bits.len() << 6 >= 1 << n && w.windows(2).all(|p| p[0].0 < p[1].0));
        Self { bits, n, eq: vec![BinExt::ONE], phase: LinearPhase::Sparse(w) }
    }

    fn bound_vars(&self) -> usize {
        self.eq.len().trailing_zeros() as usize
    }

    /// `m_k(j)` for the `k` rounds bound so far.
    fn folded_bit(&self, j: usize) -> BinExt {
        let k = self.bound_vars();
        let base = j << k;
        let mut acc = BinExt::ZERO;
        if k < 6 {
            let mut word = (self.bits[base >> 6] >> (base & 63)) & ((1u64 << (1 << k)) - 1);
            while word != 0 {
                acc ^= self.eq[word.trailing_zeros() as usize];
                word &= word - 1;
            }
        } else {
            for (wi, &word) in self.bits[base >> 6..(base >> 6) + (1 << (k - 6))].iter().enumerate() {
                let mut word = word;
                while word != 0 {
                    acc ^= self.eq[(wi << 6) | word.trailing_zeros() as usize];
                    word &= word - 1;
                }
            }
        }
        acc
    }

    /// The final value `m~(r)` after every round.
    fn value(&self) -> BinExt {
        match &self.phase {
            LinearPhase::Dense { m, .. } => m[0],
            LinearPhase::Sparse(_) => self.folded_bit(0),
        }
    }

    /// Switch to the dense phase when the sparse round would read more bits than the table has.
    fn densify_if_cheaper(&mut self) {
        let LinearPhase::Sparse(w) = &self.phase else { return };
        let k = self.bound_vars();
        let mut pairs = 0usize;
        let mut last = usize::MAX;
        for &(j, _) in w {
            if j >> 1 != last {
                pairs += 1;
                last = j >> 1;
            }
        }
        if (pairs << (k + 1)) < (1usize << self.n) {
            return;
        }
        let len = 1usize << (self.n - k);
        let mut dense_w = vec![BinExt::ZERO; len];
        for &(j, wt) in w {
            dense_w[j] = wt;
        }
        let m = dsig_field::par::map_range(len, 256, |j| self.folded_bit(j));
        self.phase = LinearPhase::Dense { w: dense_w, m };
    }
}

impl RoundOracle for LinearProdOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        self.densify_if_cheaper();
        let (mut c0, mut c1, mut c2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        match &self.phase {
            LinearPhase::Dense { w, m } => {
                for (wp, mp) in w.chunks_exact(2).zip(m.chunks_exact(2)) {
                    let (w0, w1) = (wp[0], wp[1]);
                    let (m0, m1) = (mp[0], mp[1]);
                    c0 ^= w0 * m0;
                    c1 ^= w1 * m1;
                    c2 ^= (w0 ^ w1) * (m0 ^ m1);
                }
            }
            LinearPhase::Sparse(w) => {
                let mut i = 0;
                while i < w.len() {
                    let pair = w[i].0 >> 1;
                    let (mut w0, mut w1) = (BinExt::ZERO, BinExt::ZERO);
                    while i < w.len() && w[i].0 >> 1 == pair {
                        if w[i].0 & 1 == 0 { w0 = w[i].1 } else { w1 = w[i].1 }
                        i += 1;
                    }
                    let (m0, m1) = (self.folded_bit(2 * pair), self.folded_bit(2 * pair + 1));
                    c0 ^= w0 * m0;
                    c1 ^= w1 * m1;
                    c2 ^= (w0 ^ w1) * (m0 ^ m1);
                }
            }
        }
        linear_round_evals(c0, c1, c2)
    }

    fn bind(&mut self, r: BinExt) {
        match &mut self.phase {
            LinearPhase::Dense { w, m } => {
                *w = w.chunks_exact(2).map(|p| p[0] ^ r * (p[0] ^ p[1])).collect();
                *m = m.chunks_exact(2).map(|p| p[0] ^ r * (p[0] ^ p[1])).collect();
            }
            LinearPhase::Sparse(w) => {
                let mut out: Vec<(usize, BinExt)> = Vec::with_capacity(w.len());
                let mut i = 0;
                while i < w.len() {
                    let pair = w[i].0 >> 1;
                    let (mut w0, mut w1) = (BinExt::ZERO, BinExt::ZERO);
                    while i < w.len() && w[i].0 >> 1 == pair {
                        if w[i].0 & 1 == 0 { w0 = w[i].1 } else { w1 = w[i].1 }
                        i += 1;
                    }
                    let folded = w0 ^ r * (w0 ^ w1);
                    if folded != BinExt::ZERO {
                        out.push((pair, folded));
                    }
                }
                *w = out;
                let not_r = BinExt::ONE ^ r;
                let mut eq = Vec::with_capacity(2 * self.eq.len());
                eq.extend(self.eq.iter().map(|&e| e * not_r));
                eq.extend(self.eq.iter().map(|&e| e * r));
                self.eq = eq;
            }
        }
    }
}

/// Checks arbitrary public `GF(2)` linear equations `L_i(w) = target_i` (combining fixed statement
/// bits, output claims, and the 384 `GF(2^128)` `MacLink` forms) in ONE masked degree-2 sumcheck.
struct PasskeyLinearCo {
    /// Table bit positions of `(wire_pos, bit_value)` constants.
    fixed: Vec<(usize, bool)>,
    /// General `GF(2)` linear forms `(table_positions, const_rhs)` where `XOR_{p in pos} m[p] == rhs`.
    forms: Vec<(Vec<usize>, bool)>,
    /// Joint 40-byte `link_challenge` absorbed into the transcript before drawing batch weights.
    link_challenge: [u8; 40],
    /// Revealed MAC tags absorbed into the transcript before drawing batch weights.
    macs: [u128; mac::REPS],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyLinearProof {
    pub sumcheck: ZkSumcheckProof,
    pub value: BinExt,
}

impl PasskeyLinearProof {
    pub fn byte_len(&self) -> usize {
        self.sumcheck.to_bytes().len() + BIN_EXT_BYTES
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let sc = self.sumcheck.to_bytes();
        let mut out = Vec::with_capacity(4 + sc.len() + BIN_EXT_BYTES);
        out.extend_from_slice(&(sc.len() as u32).to_le_bytes());
        out.extend_from_slice(&sc);
        out.extend_from_slice(&self.value.to_bytes());
        out
    }

    pub fn from_bytes(input: &mut &[u8]) -> Option<Self> {
        if input.len() < 4 {
            return None;
        }
        let sc_len = u32::from_le_bytes(input[..4].try_into().ok()?) as usize;
        *input = &input[4..];
        if input.len() < sc_len + BIN_EXT_BYTES {
            return None;
        }
        let sumcheck = ZkSumcheckProof::from_bytes(&input[..sc_len])?;
        *input = &input[sc_len..];
        let val_bytes: [u8; BIN_EXT_BYTES] = input[..BIN_EXT_BYTES].try_into().ok()?;
        *input = &input[BIN_EXT_BYTES..];
        Some(Self { sumcheck, value: BinExt::from_bytes(&val_bytes) })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinearCoError {
    Shape,
    Final,
}

impl PasskeyLinearCo {
    fn vars(layout: &Layout) -> usize {
        layout.bit_vars() + 1
    }

    fn mask_shape(layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![2; Self::vars(layout)]]
    }

    /// Accumulate sparse per-position weights `pos -> BinExt` and target scalar from transcript.
    fn sparse_weights(&self, t: &mut BinTranscript) -> (BTreeMap<usize, BinExt>, BinExt) {
        t.absorb(LINEAR_CO_LABEL, &self.link_challenge);
        for &m in &self.macs {
            t.absorb(LINEAR_CO_LABEL, &m.to_le_bytes());
        }
        let total_eqs = self.fixed.len() + self.forms.len();
        let e = t.challenge_exts(total_eqs);
        let mut pos_w: BTreeMap<usize, BinExt> = BTreeMap::new();
        let mut target = BinExt::ZERO;
        for (i, &(pos, rhs)) in self.fixed.iter().enumerate() {
            let ei = e[i];
            *pos_w.entry(pos).or_insert(BinExt::ZERO) ^= ei;
            if rhs {
                target ^= ei;
            }
        }
        let off = self.fixed.len();
        for (j, (positions, rhs)) in self.forms.iter().enumerate() {
            let ej = e[off + j];
            for &pos in positions {
                *pos_w.entry(pos).or_insert(BinExt::ZERO) ^= ej;
            }
            if *rhs {
                target ^= ej;
            }
        }
        (pos_w, target)
    }
}

impl ZkCoProver for PasskeyLinearCo {
    type Proof = PasskeyLinearProof;
    type Error = LinearCoError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        Self::mask_shape(layout)
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<Self::Proof>, Self::Error> {
        let n = Self::vars(table.layout);
        let [mask] = masks else { return Err(LinearCoError::Shape) };
        let (pos_w, target) = self.sparse_weights(t);

        let half = 1usize << table.layout.bit_vars();
        if pos_w.keys().next_back().is_some_and(|&pos| pos >= half) {
            return Err(LinearCoError::Shape);
        }
        let w: Vec<(usize, BinExt)> = pos_w.into_iter().filter(|&(_, wt)| wt != BinExt::ZERO).collect();
        let mut bits = vec![0u64; (1usize << n).div_ceil(64)];
        bits[..table.data_words.len()].copy_from_slice(table.data_words);
        let blind = table.blind_prefix.len().min(bits.len() - half / 64);
        bits[half / 64..half / 64 + blind].copy_from_slice(&table.blind_prefix[..blind]);
        let mut oracle = LinearProdOracle::new(bits, n, w);
        let (sumcheck, rho) = zk_sumcheck::prove(target, &mut oracle, &vec![2; n], mask, LINEAR_CO_ROUND, t);
        let value = oracle.value();
        t.absorb_ext(LINEAR_CO_VALUE, &[value]);
        let queries = vec![MaskQueries { point: rho.clone(), evals: sumcheck.mask_evals.clone() }];
        let claim = ZkClaim { point: rho, value, blind: Blinding::Table };
        Ok((PasskeyLinearProof { sumcheck, value }, vec![claim], queries))
    }
}

impl ZkCoVerifier for PasskeyLinearCo {
    type Proof = PasskeyLinearProof;
    type Error = LinearCoError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        Self::mask_shape(layout)
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), Self::Error> {
        let n = Self::vars(layout);
        let (pos_w, target) = self.sparse_weights(t);
        let (rho, f_final, q) =
            zk_sumcheck::verify(target, &proof.sumcheck, &vec![2; n], LINEAR_CO_ROUND, t)
                .ok_or(LinearCoError::Shape)?;
        t.absorb_ext(LINEAR_CO_VALUE, &[proof.value]);

        // Evaluate `W~(rho)` in `O(|pos_w|)` using factored `eq_table` (`<= 1,600` distinct positions!).
        let h = n / 2;
        let (lo, hi) = (eq_table(&rho[..h]), eq_table(&rho[h..]));
        let lo_mask = (1usize << h) - 1;
        let mut w_eval = BinExt::ZERO;
        for (&pos, &wt) in &pos_w {
            if pos >= (1usize << layout.bit_vars()) {
                return Err(LinearCoError::Shape);
            }
            w_eval ^= wt * (lo[pos & lo_mask] * hi[pos >> h]);
        }
        if f_final != w_eval * proof.value {
            return Err(LinearCoError::Final);
        }
        let claim = ZkClaim { point: rho, value: proof.value, blind: Blinding::Table };
        Ok((vec![claim], vec![q]))
    }
}

// ------------------------------------------------------------------------------------------------
// Helpers for `XorAndZkProof` wire encoding
// ------------------------------------------------------------------------------------------------

fn write_xorand_zk_proof(p: &XorAndZkProof, out: &mut Vec<u8>) {
    let ob = p.outer.to_bytes();
    let ib = p.inner.to_bytes();
    out.extend_from_slice(&(ob.len() as u32).to_le_bytes());
    out.extend_from_slice(&ob);
    for f in &p.finals {
        out.extend_from_slice(&f.to_bytes());
    }
    out.extend_from_slice(&(ib.len() as u32).to_le_bytes());
    out.extend_from_slice(&ib);
    out.extend_from_slice(&p.value.to_bytes());
}

fn read_xorand_zk_proof(input: &mut &[u8]) -> Option<XorAndZkProof> {
    if input.len() < 4 {
        return None;
    }
    let ob_len = u32::from_le_bytes(input[..4].try_into().ok()?) as usize;
    *input = &input[4..];
    if input.len() < ob_len + 3 * BIN_EXT_BYTES + 4 {
        return None;
    }
    let outer = ZkSumcheckProof::from_bytes(&input[..ob_len])?;
    *input = &input[ob_len..];
    let mut finals = [BinExt::ZERO; 3];
    for slot in &mut finals {
        let arr: [u8; BIN_EXT_BYTES] = input[..BIN_EXT_BYTES].try_into().ok()?;
        *slot = BinExt::from_bytes(&arr);
        *input = &input[BIN_EXT_BYTES..];
    }
    let ib_len = u32::from_le_bytes(input[..4].try_into().ok()?) as usize;
    *input = &input[4..];
    if input.len() < ib_len + BIN_EXT_BYTES {
        return None;
    }
    let inner = ZkSumcheckProof::from_bytes(&input[..ib_len])?;
    *input = &input[ib_len..];
    let arr: [u8; BIN_EXT_BYTES] = input[..BIN_EXT_BYTES].try_into().ok()?;
    *input = &input[BIN_EXT_BYTES..];
    let value = BinExt::from_bytes(&arr);
    Some(XorAndZkProof { outer, finals, inner, value })
}

/// Canonical length-framed statement bytes absorbed into Round 0 of the binary spine transcript
/// (pinned-key mode).
fn passkey_statement_bytes(stmt: &Statement) -> Vec<u8> {
    let mut out = Vec::with_capacity(128 + stmt.rp_id.len() + stmt.challenge.len() + stmt.origin.len());
    out.extend_from_slice(b"panzk-passkey/statement/v1");
    out.extend_from_slice(&stmt.base.to_le_bytes());
    out.extend_from_slice(&(stmt.rp_id.len() as u64).to_le_bytes());
    out.extend_from_slice(&stmt.rp_id);
    out.extend_from_slice(&(stmt.challenge.len() as u64).to_le_bytes());
    out.extend_from_slice(&stmt.challenge);
    out.extend_from_slice(&(stmt.origin.len() as u64).to_le_bytes());
    out.extend_from_slice(stmt.origin.as_bytes());
    out.extend_from_slice(&stmt.stored_sign_count.to_le_bytes());
    out.push(u8::from(stmt.require_uv));
    out.extend_from_slice(&stmt.key_commitment);
    out.extend_from_slice(&(stmt.cdj_len as u64).to_le_bytes());
    out
}

/// Canonical length-framed statement bytes absorbed into Round 0 of the binary spine transcript
/// (anonymous Merkle-pool mode, binding `pool_id` and `depth`).
fn passkey_pool_statement_bytes(stmt: &Statement, pool: &PoolStatement) -> Vec<u8> {
    let mut out = Vec::with_capacity(320 + stmt.rp_id.len() + stmt.challenge.len() + stmt.origin.len());
    out.extend_from_slice(b"panzk-passkey/pool-statement/v2");
    out.extend_from_slice(&stmt.base.to_le_bytes());
    out.extend_from_slice(&(stmt.rp_id.len() as u64).to_le_bytes());
    out.extend_from_slice(&stmt.rp_id);
    out.extend_from_slice(&(stmt.challenge.len() as u64).to_le_bytes());
    out.extend_from_slice(&stmt.challenge);
    out.extend_from_slice(&(stmt.origin.len() as u64).to_le_bytes());
    out.extend_from_slice(stmt.origin.as_bytes());
    out.extend_from_slice(&stmt.stored_sign_count.to_le_bytes());
    out.push(u8::from(stmt.require_uv));
    out.extend_from_slice(&(stmt.cdj_len as u64).to_le_bytes());
    out.extend_from_slice(&(pool.depth as u32).to_le_bytes());
    out.extend_from_slice(&pool.pool_id);
    out.extend_from_slice(&pool.pool_root);
    out.extend_from_slice(&pool.channel_pda);
    out.extend_from_slice(&pool.ticket_nonce);
    out.extend_from_slice(&pool.chan_nym);
    out.extend_from_slice(&pool.nullifier);
    out
}

// ------------------------------------------------------------------------------------------------
// Default Composed Proof: Unified GF(2^64) Binary Spine + Native Circle-P256 (`ZkSpinePasskeyProof`)
// ------------------------------------------------------------------------------------------------

/// Default zero-knowledge WebAuthn passkey proof composing the unified `GF(2^64)` `ZK-Ligero`
/// binary spine with native `Circle-P256` ECDSA + 3-rep `GF(2^128)` `MacLink`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkSpinePasskeyProof {
    pub profile: PasskeyProfile,
    pub bin_rows: XorAndZkProof,
    pub bin_linear: PasskeyLinearProof,
    pub bin_opening: ZkOpening,
    pub p256: CircleLinkedProof,
    pub macs: [u128; mac::REPS],
}

/// Exact encoded byte breakdown of a [`ZkSpinePasskeyProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkSpinePasskeySize {
    pub bin_bytes: usize,
    pub p256_bytes: usize,
    pub mac_bytes: usize,
    pub total_bytes: usize,
}

impl ZkSpinePasskeyProof {
    pub fn size_breakdown(&self) -> ZkSpinePasskeySize {
        let mut bin_buf = Vec::new();
        write_xorand_zk_proof(&self.bin_rows, &mut bin_buf);
        let lin_b = self.bin_linear.to_bytes();
        let op_b = self.bin_opening.to_bytes();
        let bin_bytes = bin_buf.len() + 4 + lin_b.len() + 4 + op_b.len();
        let p256_bytes = self.p256.byte_len();
        let mac_bytes = 16 * mac::REPS;
        let total_bytes = 5 + bin_bytes + mac_bytes + 4 + p256_bytes;
        ZkSpinePasskeySize { bin_bytes, p256_bytes, mac_bytes, total_bytes }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(SPINE_PASSKEY_WIRE_MAGIC);
        out.push(self.profile.tag());
        write_xorand_zk_proof(&self.bin_rows, &mut out);
        let lin_b = self.bin_linear.to_bytes();
        out.extend_from_slice(&(lin_b.len() as u32).to_le_bytes());
        out.extend_from_slice(&lin_b);
        let op_b = self.bin_opening.to_bytes();
        out.extend_from_slice(&(op_b.len() as u32).to_le_bytes());
        out.extend_from_slice(&op_b);
        for &m in &self.macs {
            out.extend_from_slice(&m.to_le_bytes());
        }
        let p256_b = self.p256.to_bytes();
        out.extend_from_slice(&(p256_b.len() as u32).to_le_bytes());
        out.extend_from_slice(&p256_b);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PasskeyError> {
        let err = |msg: &str| PasskeyError::Rejected { coprocessor: "codec", reason: msg.into() };
        if bytes.len() < 5 || &bytes[0..4] != SPINE_PASSKEY_WIRE_MAGIC {
            return Err(err("invalid ZkSpinePasskeyProof magic"));
        }
        let profile = PasskeyProfile::from_tag(bytes[4]).ok_or_else(|| err("invalid PasskeyProfile tag"))?;
        let mut rest = &bytes[5..];
        let bin_rows = read_xorand_zk_proof(&mut rest).ok_or_else(|| err("invalid XorAndZkProof"))?;
        if rest.len() < 4 {
            return Err(err("truncated bin_linear length"));
        }
        let lin_len = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        rest = &rest[4..];
        if rest.len() < lin_len + 4 {
            return Err(err("truncated bin_linear"));
        }
        let mut lin_sl = &rest[..lin_len];
        let bin_linear = PasskeyLinearProof::from_bytes(&mut lin_sl).ok_or_else(|| err("invalid bin_linear"))?;
        if !lin_sl.is_empty() {
            return Err(err("trailing bytes in bin_linear"));
        }
        rest = &rest[lin_len..];

        let op_len = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        rest = &rest[4..];
        if rest.len() < op_len + 16 * mac::REPS + 4 {
            return Err(err("truncated bin_opening"));
        }
        let bin_opening = ZkOpening::from_bytes(&rest[..op_len]).ok_or_else(|| err("invalid ZkOpening"))?;
        rest = &rest[op_len..];

        let mut macs = [0u128; mac::REPS];
        for slot in &mut macs {
            *slot = u128::from_le_bytes(rest[..16].try_into().unwrap());
            rest = &rest[16..];
        }
        let p256_len = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        rest = &rest[4..];
        if rest.len() != p256_len {
            return Err(err("invalid p256 length or trailing bytes"));
        }
        let p256 = CircleLinkedProof::from_bytes(rest).ok_or_else(|| err("invalid CircleLinkedProof"))?;
        Ok(Self { profile, bin_rows, bin_linear, bin_opening, p256, macs })
    }
}

// ------------------------------------------------------------------------------------------------
// VOLEitH + Native Circle-P256 Composed Proof (`ZkPasskeyProof`)
// ------------------------------------------------------------------------------------------------

/// Composed zero-knowledge WebAuthn passkey proof pairing `panzk-voleith` (binary half) with
/// native `Circle-P256` (`CircleLinkedProof`).
#[derive(Clone, Debug)]
pub struct ZkPasskeyProof {
    /// Zero-knowledge VOLE-in-the-head proof of the binary half plus its 384 late linear MAC claims.
    pub vole: panzk_voleith::Proof,
    /// Native `Circle-P256` ECDSA + 3-rep `GF(2^128)` `MacLink` proof over `C(F_{p_256})`.
    pub p256: CircleLinkedProof,
    /// The three revealed one-time-padded `GF(2^128)` MACs tying `(qx, qy, e)` across both halves.
    pub macs: [u128; mac::REPS],
}

/// Byte-size breakdown of a [`ZkPasskeyProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkPasskeySize {
    pub vole_bytes: usize,
    pub p256_bytes: usize,
    pub mac_bytes: usize,
    pub total_bytes: usize,
}

impl ZkPasskeyProof {
    pub fn size_breakdown(
        &self,
        sys: &ZkPasskeySystem,
        stmt: &Statement,
        params: &panzk_voleith::Params,
    ) -> Result<ZkPasskeySize, PasskeyError> {
        let shape = sys.vole.shape(stmt, params)?;
        let vole_bytes = self.vole.byte_len(&shape, params);
        let p256_bytes = self.p256.byte_len();
        let mac_bytes = 16 * mac::REPS;
        Ok(ZkPasskeySize {
            vole_bytes,
            p256_bytes,
            mac_bytes,
            total_bytes: 4 + vole_bytes + p256_bytes + mac_bytes,
        })
    }

    pub fn to_bytes(
        &self,
        sys: &ZkPasskeySystem,
        stmt: &Statement,
        params: &panzk_voleith::Params,
    ) -> Result<Vec<u8>, PasskeyError> {
        sys.vole.check_statement(stmt)?;
        params.check_linked(LINK_RBR_BITS).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let shape = sys.vole.shape(stmt, params)?;
        let vole_bytes = self.vole.to_bytes(&shape, params).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let p256_bytes = self.p256.to_bytes();
        let mut out = Vec::with_capacity(4 + vole_bytes.len() + 16 * mac::REPS + p256_bytes.len());
        out.extend_from_slice(VOLE_PASSKEY_WIRE_MAGIC);
        out.extend_from_slice(&vole_bytes);
        for &m in &self.macs {
            out.extend_from_slice(&m.to_le_bytes());
        }
        out.extend_from_slice(&p256_bytes);
        Ok(out)
    }

    pub fn from_bytes(
        bytes: &[u8],
        sys: &ZkPasskeySystem,
        stmt: &Statement,
        params: &panzk_voleith::Params,
    ) -> Result<Self, PasskeyError> {
        sys.vole.check_statement(stmt)?;
        params
            .check_linked(LINK_RBR_BITS)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        if bytes.len() < 4 || &bytes[0..4] != VOLE_PASSKEY_WIRE_MAGIC {
            return Err(PasskeyError::Rejected { coprocessor: "codec", reason: "invalid ZkPasskeyProof magic".into() });
        }
        let body = &bytes[4..];
        let shape = sys
            .vole
            .shape(stmt, params)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let open_bytes: usize = params
            .k
            .iter()
            .map(|&k| params.seed.bytes() * k + panzk_voleith::ro::DIGEST_BYTES)
            .sum();
        let vole_len = 16
            + panzk_voleith::ro::DIGEST_BYTES
            + (params.tau() - 1) * shape.lhat.div_ceil(8)
            + 40 * params.hash_rows
            + panzk_voleith::ro::DIGEST_BYTES
            + shape.ell.div_ceil(8)
            + 80
            + 4
            + open_bytes;
        let mac_len = 16 * mac::REPS;
        if body.len() <= vole_len + mac_len {
            return Err(PasskeyError::Rejected { coprocessor: "codec", reason: "truncated ZkPasskeyProof".into() });
        }
        let vole = panzk_voleith::Proof::from_bytes(&body[..vole_len], &shape, params)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let mac_slice = &body[vole_len..vole_len + mac_len];
        let macs: [u128; mac::REPS] = core::array::from_fn(|r| {
            u128::from_le_bytes(mac_slice[16 * r..16 * (r + 1)].try_into().unwrap())
        });
        let p256 = CircleLinkedProof::from_bytes(&body[vole_len + mac_len..])
            .ok_or_else(|| PasskeyError::Rejected { coprocessor: "circle-p256", reason: "invalid CircleLinkedProof".into() })?;
        Ok(Self { vole, p256, macs })
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-Knowledge Passkey Proof System (`ZkPasskeySystem`)
// ------------------------------------------------------------------------------------------------

/// Zero-knowledge passkey proof system for one WebAuthn statement shape (`cdj_len`, `prefix_len`).
pub struct ZkPasskeySystem {
    vole: VoleSystem,
    /// Merged circuit for the binary spine path (`vole.circuit()` + linear rows for static claims).
    spine_circuit: Circuit,
    spine_layout: Layout,
    spine_claim_count: usize,
}

impl ZkPasskeySystem {
    fn from_vole_and_claims(vole: VoleSystem, claims: Vec<(Lin, bool)>) -> Result<Self, PasskeyError> {
        let c = vole.circuit();
        let mut rows = dsig_field::par::map_range(c.rows().len(), 1 << 12, |k| c.rows()[k].clone());
        rows.reserve_exact(claims.len());
        let base_wires = c.wires();
        for (k, (l, _)) in claims.iter().enumerate() {
            rows.push(Row {
                out: (base_wires + k) as u32,
                a: Lin::one(),
                b: l.clone(),
                c: Lin::zero(),
            });
        }
        let spine_circuit = Circuit::from_rows(c.inputs(), rows, Vec::new())
            .map_err(|e| PasskeyError::Artifact(format!("spine passkey circuit build: {e:?}")))?;
        let spine_layout = Layout::new(&[("bin", XorAndZkCo::segment_vars(&spine_circuit))])
            .map_err(|e| PasskeyError::Artifact(format!("spine passkey layout: {e:?}")))?;
        Ok(Self { vole, spine_circuit, spine_layout, spine_claim_count: claims.len() })
    }

    /// Build the zero-knowledge proof system for any valid `(cdj_len, prefix_len)` statement shape
    /// in pinned-key `keygate` mode.
    pub fn new(stmt: &Statement) -> Result<Self, PasskeyError> {
        let vole = VoleSystem::new(stmt)?;
        let (_, claims, _) = vole.instance(stmt);
        Self::from_vole_and_claims(vole, claims)
    }

    /// Build the zero-knowledge proof system in **anonymous `D`-level `sol_blake3` Merkle-pool
    /// mode** (`DEFAULT_POOL_DEPTH = 20` for `1,048,576` users, `FAST_POOL_DEPTH = 10` for `1,024`
    /// users). Keeps the `Circle-P256` half and 768-bit `MacLink` `(qx, qy, e)` 100% untouched.
    pub fn new_pool(stmt: &Statement, depth: usize) -> Result<Self, PasskeyError> {
        let vole = VoleSystem::new_pool(stmt, depth)?;
        let dummy = PoolStatement {
            depth,
            pool_id: [0; 32],
            pool_root: [0; 32],
            channel_pda: [0; 32],
            ticket_nonce: [0; 32],
            chan_nym: [0; 32],
            nullifier: [0; 32],
        };
        let (_, claims, _) = vole.instance_pool(stmt, &dummy)?;
        Self::from_vole_and_claims(vole, claims)
    }

    /// Merkle pool depth `Some(D)` when built via [`Self::new_pool`], or `None` in pinned-key mode.
    pub fn pool_depth(&self) -> Option<usize> {
        self.vole.pool_depth()
    }

    /// Binary spine circuit geometry: `(rows, wires, row_vars, seg_vars)`.
    pub fn spine_geometry(&self) -> (usize, usize, usize, usize) {
        let sh = ZkShape::of(&self.spine_circuit);
        (self.spine_circuit.rows().len(), self.spine_circuit.wires(), sh.row_vars, sh.vars)
    }

    /// Underlying binary VOLE system.
    pub fn vole(&self) -> &VoleSystem {
        &self.vole
    }

    /// Run `f` while another thread computes the spine circuit's transcript digest, which the
    /// binary spine absorbs only after the witness and both commitments.
    fn with_spine_digest<R>(&self, f: impl FnOnce() -> R) -> R {
        if dsig_field::par::threads() <= 1 {
            return f();
        }
        std::thread::scope(|s| {
            s.spawn(|| {
                self.spine_circuit.digest();
            });
            f()
        })
    }

    /// The spine assignment from the binary half's evaluated assignment `w_base`: the spine's rows
    /// are the binary half's followed by one claim row each.
    fn spine_witness(&self, mut w_base: Vec<bool>) -> Vec<bool> {
        let base_rows = self.vole.circuit().rows().len();
        assert_eq!(w_base.len(), self.vole.circuit().wires(), "an evaluated binary-half assignment");
        w_base.reserve(self.spine_claim_count);
        for r in &self.spine_circuit.rows()[base_rows..] {
            let v = (r.a.eval(&w_base) & r.b.eval(&w_base)) ^ r.c.eval(&w_base);
            w_base.push(v);
        }
        w_base
    }

    /// Extract the 768 interface bits `(qx, qy, e)` directly from an assertion.
    fn interface_inputs(a: &Assertion) -> Result<([u8; 32], [u8; 32], [u8; 32]), PasskeyError> {
        if a.auth_data.len() != AUTH_DATA_LEN || a.cose_key.len() != COSE_KEY_LEN {
            return Err(PasskeyError::Witness("assertion auth_data or cose_key has wrong length".into()));
        }
        if !COSE_CONSTANTS.iter().all(|&(off, byte)| a.cose_key[off] == byte) {
            return Err(PasskeyError::Witness("cose_key does not match the ES256 template".into()));
        }
        let qx: [u8; 32] = a.cose_key[COSE_X..COSE_X + 32].try_into().unwrap();
        let qy: [u8; 32] = a.cose_key[COSE_Y..COSE_Y + 32].try_into().unwrap();
        let cdj_hash = sha256(&a.client_data_json);
        let mut msg = Vec::with_capacity(AUTH_DATA_LEN + 32);
        msg.extend_from_slice(&a.auth_data);
        msg.extend_from_slice(&cdj_hash);
        let e = sha256(&msg);
        Ok((qx, qy, e))
    }

    fn build_linear_co_from_instance(
        &self,
        fixed_wires: Vec<(u32, bool)>,
        claims: Vec<(Lin, bool)>,
        shared: Vec<Lin>,
        co: &XorAndZkCo<'_>,
        link_challenge: [u8; 40],
        macs: [u128; mac::REPS],
    ) -> Result<PasskeyLinearCo, PasskeyError> {
        if claims.len() != self.spine_claim_count {
            return Err(PasskeyError::Witness("statement claim count changed".into()));
        }
        let base_wires = self.vole.circuit().wires();
        let mut fixed = Vec::with_capacity(fixed_wires.len() + claims.len());
        for (w, b) in fixed_wires {
            fixed.push((co.position(&self.spine_layout, w as usize), b));
        }
        for (k, (_, b)) in claims.into_iter().enumerate() {
            fixed.push((co.position(&self.spine_layout, base_wires + k), b));
        }
        let a = mac::challenges(&link_challenge);
        let mask_lin = self.vole.mask();
        let mac_forms = mac::all_forms(&a, &shared, &mask_lin);
        let mut forms = Vec::with_capacity(mac_forms.len());
        for (idx, lin) in mac_forms.into_iter().enumerate() {
            let mac_bit = ((macs[idx / 128] >> (idx % 128)) & 1) == 1;
            let rhs = mac_bit ^ lin.c;
            let positions: Vec<usize> = lin
                .ws
                .into_iter()
                .map(|w| co.position(&self.spine_layout, w as usize))
                .collect();
            forms.push((positions, rhs));
        }
        Ok(PasskeyLinearCo { fixed, forms, link_challenge, macs })
    }

    fn build_linear_co(
        &self,
        stmt: &Statement,
        co: &XorAndZkCo<'_>,
        link_challenge: [u8; 40],
        macs: [u128; mac::REPS],
    ) -> Result<PasskeyLinearCo, PasskeyError> {
        let (fixed_wires, claims, shared) = self.vole.try_instance(stmt)?;
        self.build_linear_co_from_instance(fixed_wires, claims, shared, co, link_challenge, macs)
    }

    fn build_linear_co_pool(
        &self,
        stmt: &Statement,
        pool: &PoolStatement,
        co: &XorAndZkCo<'_>,
        link_challenge: [u8; 40],
        macs: [u128; mac::REPS],
    ) -> Result<PasskeyLinearCo, PasskeyError> {
        let (fixed_wires, claims, shared) = self.vole.instance_pool(stmt, pool)?;
        self.build_linear_co_from_instance(fixed_wires, claims, shared, co, link_challenge, macs)
    }

    fn prove_spine_core(
        &self,
        assertion: &Assertion,
        w_base: Vec<bool>,
        stmt_bytes: Vec<u8>,
        profile: PasskeyProfile,
        mut bin_rng: XofRng,
        mut p256_rng: XofRng,
        masks: Zeroizing<[u128; mac::REPS]>,
        build_lin: impl FnOnce(&XorAndZkCo<'_>, [u8; 40], [u128; mac::REPS]) -> Result<PasskeyLinearCo, PasskeyError>,
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        let (qx, qy, e) = Self::interface_inputs(assertion)?;
        let w_spine = self.spine_witness(w_base);
        let co = XorAndZkCo::new(&self.spine_layout, "bin", &self.spine_circuit)
            .map_err(|err| PasskeyError::Prove(format!("XorAndZkCo: {err:?}")))?;
        let shapes = vec![
            ZkCoProver::mask_degrees(&co, &self.spine_layout),
            PasskeyLinearCo::mask_shape(&self.spine_layout),
        ];
        let mut words = vec![0u64; self.spine_layout.words()];
        co.fill(&self.spine_layout, &w_spine, &mut words, &mut bin_rng);

        let mut tr = BinTranscript::new(SPINE_PASSKEY_PROTOCOL);

        // Phase 1: Commit binary spine (`GF(2^64)` ZK-Ligero) and Circle-P256 concurrently.
        let (bin_res, p256_res) = if dsig_field::par::threads() <= 1 {
            let b = ZkSpineProver::commit_with_profile(
                self.spine_layout.clone(),
                &words,
                &shapes,
                &stmt_bytes,
                profile.bin_profile(),
                &mut bin_rng,
                &mut tr,
            );
            let p = CircleEcdsaLinked::commit_linked(
                &qx,
                &qy,
                &e,
                &assertion.sig_r,
                &assertion.sig_s,
                &*masks,
                profile.circle_profile(),
                &mut p256_rng,
            );
            (b, p)
        } else {
            std::thread::scope(|s| {
                let bh = s.spawn(|| {
                    ZkSpineProver::commit_with_profile(
                        self.spine_layout.clone(),
                        &words,
                        &shapes,
                        &stmt_bytes,
                        profile.bin_profile(),
                        &mut bin_rng,
                        &mut tr,
                    )
                });
                let p = CircleEcdsaLinked::commit_linked(
                    &qx,
                    &qy,
                    &e,
                    &assertion.sig_r,
                    &assertion.sig_s,
                    &*masks,
                    profile.circle_profile(),
                    &mut p256_rng,
                );
                (bh.join().expect("binary spine commit thread"), p)
            })
        };
        let mut prover = bin_res.map_err(|err| PasskeyError::Prove(format!("ZkSpine commit: {err:?}")))?;
        let p256_p1 = p256_res.map_err(|err| PasskeyError::Witness(format!("Circle-P256 commit: {err:?}")))?;

        // Phase 2: Bind binary spine root into Circle-P256 -> joint 40-byte `link_challenge` + `macs`.
        let bin_root = prover.commitment_root();
        let p256_p2 = p256_p1.draw_phase2(&bin_root);
        let macs = *p256_p2.macs();
        let link_challenge = p256_p2.link_challenge();
        let lin_co = build_lin(&co, link_challenge, macs)?;

        // Phase 3: Finish binary spine and Circle-P256 concurrently.
        let (bin_fin, p256_fin) = if dsig_field::par::threads() <= 1 {
            let b = (|| -> Result<_, PasskeyError> {
                let rows = prover.run(&co, &mut bin_rng, &mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                let lin = prover.run(&lin_co, &mut bin_rng, &mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                let opening = prover.open(&mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                Ok((rows, lin, opening))
            })();
            let p = p256_p2.finish_linked();
            (b, p)
        } else {
            std::thread::scope(|s| {
                let bh = s.spawn(|| -> Result<_, PasskeyError> {
                    let rows = prover.run(&co, &mut bin_rng, &mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                    let lin = prover.run(&lin_co, &mut bin_rng, &mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                    let opening = prover.open(&mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                    Ok((rows, lin, opening))
                });
                let p = p256_p2.finish_linked();
                (bh.join().expect("binary spine open thread"), p)
            })
        };
        let (bin_rows, bin_linear, bin_opening) = bin_fin?;
        let p256 = p256_fin.map_err(|err| PasskeyError::Prove(format!("Circle-P256 open: {err:?}")))?;

        Ok(ZkSpinePasskeyProof { profile, bin_rows, bin_linear, bin_opening, p256, macs })
    }

    fn verify_spine_core(
        &self,
        stmt_bytes: Vec<u8>,
        profile: PasskeyProfile,
        proof: &ZkSpinePasskeyProof,
        build_lin: impl FnOnce(&XorAndZkCo<'_>, [u8; 40], [u128; mac::REPS]) -> Result<PasskeyLinearCo, PasskeyError>,
    ) -> Result<(), PasskeyError> {
        if proof.profile != profile || proof.bin_opening.profile() != profile.bin_profile() {
            return Err(PasskeyError::Rejected {
                coprocessor: "profile",
                reason: format!("expected {}, proof carried {}", profile.name(), proof.profile.name()),
            });
        }
        // 1. Verify native Circle-P256 against the binary spine's Merkle root, recovering `link_challenge`.
        let bin_root = proof.bin_opening.commitment_root();
        let link_challenge = CircleEcdsaLinked::verify_linked(
            bin_root,
            &proof.macs,
            profile.circle_profile(),
            &proof.p256,
        )
        .map_err(|e| PasskeyError::Rejected { coprocessor: "circle-p256", reason: format!("{e:?}") })?;

        // 2. Verify unified binary spine (`XorAndZkCo` + `PasskeyLinearCo` at `link_challenge`, `proof.macs`).
        let co = XorAndZkCo::new(&self.spine_layout, "bin", &self.spine_circuit)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "bin-spine", reason: format!("{e:?}") })?;
        let lin_co = build_lin(&co, link_challenge, proof.macs)?;
        let shapes = vec![
            ZkCoProver::mask_degrees(&co, &self.spine_layout),
            PasskeyLinearCo::mask_shape(&self.spine_layout),
        ];
        let mut tr = BinTranscript::new(SPINE_PASSKEY_PROTOCOL);
        let mut verifier = ZkSpineVerifier::new_with_profile(
            self.spine_layout.clone(),
            &shapes,
            &proof.bin_opening,
            &stmt_bytes,
            profile.bin_profile(),
            &mut tr,
        )
        .map_err(|e| PasskeyError::Rejected { coprocessor: "bin-spine", reason: format!("{e:?}") })?;
        verifier
            .run(&co, &proof.bin_rows, &mut tr)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "bin-rows", reason: format!("{e:?}") })?;
        verifier
            .run(&lin_co, &proof.bin_linear, &mut tr)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "bin-mac", reason: format!("{e:?}") })?;
        verifier
            .finish(&proof.bin_opening, &mut tr)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "bin-open", reason: format!("{e:?}") })?;
        Ok(())
    }

    fn split_prover_seeds(seed: [u8; 32]) -> (XofRng, XofRng, Zeroizing<[u128; mac::REPS]>) {
        let mut master = XofRng::from_seed(seed);
        let mut bin_seed = Zeroizing::new([0u8; 32]);
        let mut p256_seed = Zeroizing::new([0u8; 32]);
        master.fill(&mut *bin_seed);
        master.fill(&mut *p256_seed);
        let masks: Zeroizing<[u128; mac::REPS]> = Zeroizing::new(core::array::from_fn(|_| {
            let mut b = Zeroizing::new([0u8; 16]);
            master.fill(&mut *b);
            u128::from_le_bytes(*b)
        }));
        (XofRng::from_seed(*bin_seed), XofRng::from_seed(*p256_seed), masks)
    }

    /// Prove using the default shipping profile ([`PasskeyProfile::Everyday80`]) on the unified
    /// `GF(2^64)` Binary Spine + native `Circle-P256` (pinned-key mode).
    pub fn prove_spine(
        &self,
        stmt: &Statement,
        assertion: &Assertion,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        self.prove_spine_with_profile(stmt, assertion, PasskeyProfile::Everyday80, seed)
    }

    /// Prove on the unified `GF(2^64)` Binary Spine + native `Circle-P256` at `profile`
    /// (`Everyday80` default or `Standard128` QROM-128) in pinned-key mode.
    pub fn prove_spine_with_profile(
        &self,
        stmt: &Statement,
        assertion: &Assertion,
        profile: PasskeyProfile,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        if self.pool_depth().is_some() {
            return Err(PasskeyError::Prove("use prove_pool_spine_with_profile for anonymous-pool system".into()));
        }
        self.vole.check_statement(stmt)?;
        self.with_spine_digest(|| {
            let (bin_rng, p256_rng, masks) = Self::split_prover_seeds(seed);
            let w_base = self.vole.witness_masked(stmt, assertion, *masks)?;
            let stmt_bytes = passkey_statement_bytes(stmt);
            self.prove_spine_core(assertion, w_base, stmt_bytes, profile, bin_rng, p256_rng, masks, |co, ch, macs| {
                self.build_linear_co(stmt, co, ch, macs)
            })
        })
    }

    /// Verify a pinned-key [`ZkSpinePasskeyProof`] under the default [`PasskeyProfile::Everyday80`].
    pub fn verify_spine(
        &self,
        stmt: &Statement,
        proof: &ZkSpinePasskeyProof,
    ) -> Result<(), PasskeyError> {
        self.verify_spine_with_profile(stmt, PasskeyProfile::Everyday80, proof)
    }

    /// Verify a pinned-key [`ZkSpinePasskeyProof`], enforcing expected `profile` (never allowing downgrade).
    pub fn verify_spine_with_profile(
        &self,
        stmt: &Statement,
        profile: PasskeyProfile,
        proof: &ZkSpinePasskeyProof,
    ) -> Result<(), PasskeyError> {
        if self.pool_depth().is_some() {
            return Err(PasskeyError::Rejected {
                coprocessor: "mode",
                reason: "use verify_pool_spine_with_profile for anonymous-pool system".into(),
            });
        }
        self.vole.check_statement(stmt)?;
        let stmt_bytes = passkey_statement_bytes(stmt);
        self.with_spine_digest(|| {
            self.verify_spine_core(stmt_bytes, profile, proof, |co, ch, macs| {
                self.build_linear_co(stmt, co, ch, macs)
            })
        })
    }

    /// Prove an anonymous `D`-level `sol_blake3` Merkle-pool WebAuthn assertion using
    /// [`PasskeyProfile::Everyday80`].
    pub fn prove_pool_spine(
        &self,
        stmt: &Statement,
        pool_stmt: &PoolStatement,
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        self.prove_pool_spine_with_profile(stmt, pool_stmt, assertion, pool_witness, PasskeyProfile::Everyday80, seed)
    }

    /// Prove an anonymous `D`-level `sol_blake3` Merkle-pool WebAuthn assertion at `profile`
    /// (`Everyday80` or `Standard128`), keeping `(qx, qy)`, `nk`, and the Merkle path hidden.
    pub fn prove_pool_spine_with_profile(
        &self,
        stmt: &Statement,
        pool_stmt: &PoolStatement,
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        profile: PasskeyProfile,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        self.vole.check_pool_statement(stmt, pool_stmt)?;
        self.with_spine_digest(|| {
            let (bin_rng, p256_rng, masks) = Self::split_prover_seeds(seed);
            let w_base = self.vole.witness_pool_masked(stmt, pool_stmt, assertion, pool_witness, *masks)?;
            if !self.vole.pool_instance_holds(stmt, pool_stmt, &w_base) {
                return Err(PasskeyError::Witness(
                    "anonymous-pool witness does not satisfy statement (wrong nk, Merkle path, chan_nym, nullifier, or assertion)".into(),
                ));
            }
            let stmt_bytes = passkey_pool_statement_bytes(stmt, pool_stmt);
            self.prove_spine_core(assertion, w_base, stmt_bytes, profile, bin_rng, p256_rng, masks, |co, ch, macs| {
                self.build_linear_co_pool(stmt, pool_stmt, co, ch, macs)
            })
        })
    }

    /// Verify an anonymous Merkle-pool [`ZkSpinePasskeyProof`] under [`PasskeyProfile::Everyday80`].
    pub fn verify_pool_spine(
        &self,
        stmt: &Statement,
        pool_stmt: &PoolStatement,
        proof: &ZkSpinePasskeyProof,
    ) -> Result<(), PasskeyError> {
        self.verify_pool_spine_with_profile(stmt, pool_stmt, PasskeyProfile::Everyday80, proof)
    }

    /// Verify an anonymous Merkle-pool [`ZkSpinePasskeyProof`], enforcing `profile` and exact
    /// `(pool_root, channel_pda, ticket_nonce, chan_nym, nullifier)` binding.
    pub fn verify_pool_spine_with_profile(
        &self,
        stmt: &Statement,
        pool_stmt: &PoolStatement,
        profile: PasskeyProfile,
        proof: &ZkSpinePasskeyProof,
    ) -> Result<(), PasskeyError> {
        self.vole.check_pool_statement(stmt, pool_stmt)?;
        let stmt_bytes = passkey_pool_statement_bytes(stmt, pool_stmt);
        self.with_spine_digest(|| {
            self.verify_spine_core(stmt_bytes, profile, proof, |co, ch, macs| {
                self.build_linear_co_pool(stmt, pool_stmt, co, ch, macs)
            })
        })
    }

    /// Prove `(stmt, assertion)` using `panzk-voleith` (binary half, e.g., `Params::everyday_80()`
    /// or `Params::qrom_s()` at `tau = 22`) linked to native `Circle-P256`.
    pub fn prove(
        &self,
        stmt: &Statement,
        assertion: &Assertion,
        params: &panzk_voleith::Params,
        seed: [u8; 32],
    ) -> Result<ZkPasskeyProof, PasskeyError> {
        if self.pool_depth().is_some() {
            return Err(PasskeyError::Rejected {
                coprocessor: "mode",
                reason: "VOLEitH prove is unsupported on anonymous-pool systems; use prove_pool_spine_with_profile".into(),
            });
        }
        self.vole.check_statement(stmt)?;
        params.check_linked(LINK_RBR_BITS).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let (qx, qy, e) = Self::interface_inputs(assertion)?;
        let circle_profile = PasskeyProfile::circle_profile_for_vole(params);

        let mut master = XofRng::from_seed(seed);
        let mut vole_seed = Zeroizing::new([0u8; 32]);
        let mut p256_seed = Zeroizing::new([0u8; 32]);
        master.fill(&mut *vole_seed);
        master.fill(&mut *p256_seed);
        let masks: Zeroizing<[u128; mac::REPS]> = Zeroizing::new(core::array::from_fn(|_| {
            let mut b = Zeroizing::new([0u8; 16]);
            master.fill(&mut *b);
            u128::from_le_bytes(*b)
        }));
        let mut p256_rng = XofRng::from_seed(*p256_seed);

        let (vole_res, p256_res) = if dsig_field::par::threads() <= 1 {
            let v = self.vole.commit_linked(stmt, assertion, params, *vole_seed, *masks);
            let p = CircleEcdsaLinked::commit_linked(
                &qx,
                &qy,
                &e,
                &assertion.sig_r,
                &assertion.sig_s,
                &*masks,
                circle_profile,
                &mut p256_rng,
            );
            (v, p)
        } else {
            std::thread::scope(|s| {
                let vh = s.spawn(|| self.vole.commit_linked(stmt, assertion, params, *vole_seed, *masks));
                let p = CircleEcdsaLinked::commit_linked(
                    &qx,
                    &qy,
                    &e,
                    &assertion.sig_r,
                    &assertion.sig_s,
                    &*masks,
                    circle_profile,
                    &mut p256_rng,
                );
                (vh.join().expect("vole commit thread"), p)
            })
        };
        let vole_linked = vole_res?;
        let p256_p1 = p256_res.map_err(|e| PasskeyError::Witness(format!("Circle-P256 failed: {e:?}")))?;

        let vole_com = vole_linked.commitment();
        let p256_p2 = p256_p1.draw_phase2(&vole_com);
        let p256_macs = *p256_p2.macs();
        let ch_bytes = p256_p2.link_challenge();

        let (vole_fin, p256_fin) = if dsig_field::par::threads() <= 1 {
            let v = vole_linked.finish_with_mac_link(&ch_bytes);
            let p = p256_p2.finish_linked();
            (v, p)
        } else {
            std::thread::scope(|s| {
                let vh = s.spawn(|| vole_linked.finish_with_mac_link(&ch_bytes));
                let p = p256_p2.finish_linked();
                (vh.join().expect("vole finish thread"), p)
            })
        };
        let (vole_proof, vole_macs) = vole_fin?;
        let p256_proof = p256_fin.map_err(|e| PasskeyError::Prove(format!("Circle-P256 finish: {e:?}")))?;
        if vole_macs != p256_macs {
            return Err(PasskeyError::Prove("MAC link mismatch between binary VOLE and Circle-P256".into()));
        }

        Ok(ZkPasskeyProof { vole: vole_proof, p256: p256_proof, macs: p256_macs })
    }

    /// Verify a VOLE + native `Circle-P256` [`ZkPasskeyProof`] against `stmt` and `params`.
    pub fn verify(
        &self,
        stmt: &Statement,
        params: &panzk_voleith::Params,
        proof: &ZkPasskeyProof,
    ) -> Result<(), PasskeyError> {
        if self.pool_depth().is_some() {
            return Err(PasskeyError::Rejected {
                coprocessor: "mode",
                reason: "VOLEitH verify is unsupported on anonymous-pool systems; use verify_pool_spine_with_profile".into(),
            });
        }
        self.vole.check_statement(stmt)?;
        params
            .check_linked(LINK_RBR_BITS)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let circle_profile = PasskeyProfile::circle_profile_for_vole(params);

        let vole_com = self.vole.linked_commitment(stmt, params, &proof.vole)?;
        let ch_bytes = CircleEcdsaLinked::verify_linked(&vole_com, &proof.macs, circle_profile, &proof.p256)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "circle-p256", reason: format!("{e:?}") })?;
        self.vole.verify_linked_with_mac_link(stmt, params, &proof.vole, &ch_bytes, &proof.macs)?;
        Ok(())
    }
}
