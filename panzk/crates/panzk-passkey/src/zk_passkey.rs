//! Zero-knowledge WebAuthn passkey proof system composing:
//!
//! 1. **Native `Circle-P256` half ([`CircleEcdsaLinked`]):** Native Circle-BaseFold + depth-9
//!    Zero-Knowledge Quad-GKR + multiplicative `GF(2^128)` `MacLink` directly over `C(F_{p_256})`
//!    (`v_2(p_256 + 1) = 96`, zero `Fp61` limb emulation, zero heuristic-FS `Ring71Tail`, `< 8 MB`
//!    RSS).
//! 2. **Binary half ([`ZkSpinePasskeyProof`]):** Unified `GF(2^64)` `ZK-Ligero` + Frigo–shelat
//!    Trace Bit-Packing (`ZkSlabProver`) running `XorAndZkCo` (lowered Pancake glue, the SHA-256
//!    compressions, and the `clientDataJSON` DFA) plus one batched linear coprocessor checking
//!    all fixed statement bits, output claims, and 384 `GF(2^128)` `MacLink` forms. This is the
//!    only proof engine of the binary half.
//! 3. **Two security tiers (default: [`PasskeyProfile::Standard128`]):**
//!    * [`PasskeyProfile::Standard128`]: `128`-bit `[CDHZ25]` QROM at `t = 2^64` (400-bit Merkle).
//!      Every unsuffixed `prove_*` / `verify_*` entry point runs at this tier.
//!    * [`PasskeyProfile::Everyday80`]: `>= 80`-bit QROM (`t = 2^40`) & `>= 128`-bit classical ROM,
//!      reachable only through the `*_everyday80` entry points or an explicit `*_with_profile`.

use std::collections::BTreeMap;

use dsig_binfield::poly::eq_table;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, BinZkProfile};
use dsig_circle_p256::{CircleEcdsaLinked, CircleLinkedProof, CircleP256Profile};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::layout::Layout;
use dsig_slab::zk::{
    Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkOpening, ZkProved, ZkSlabProver,
    ZkSlabVerifier,
};
use panzk_xorand::zk::{XorAndZkCo, XorAndZkProof, ZkShape};
use panzk_xorand::{Circuit, Lin, Row};
use zeroize::Zeroizing;

use crate::mac;
use crate::statement::{
    AUTH_DATA_LEN, Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, PoolStatement,
    PoolWitness, Statement,
};
use crate::binary_half::BinaryHalf;
use crate::PasskeyError;

const _: () = assert!(dsig_circle_p256::mac_link::REPS == mac::REPS);

/// Effective link-round RBR security in bits: `128 * 3 = 384` (exceeding `265`-bit QROM-128 floor)
/// with 320-bit (`40 B`) joint `link_challenge` entropy (`min(384, 320) = 320`).
pub const LINK_RBR_BITS: usize = 320;

/// Proof-size budget of a [`PasskeyProfile::Standard128`] [`ZkSpinePasskeyProof`], in canonical
/// wire bytes ([`ZkSpinePasskeyProof::to_bytes`]): 300 KiB.
pub const STANDARD128_PROOF_BUDGET_BYTES: usize = 300 * 1024;

const SPINE_PASSKEY_PROTOCOL: &[u8] = b"panzk-passkey/spine-circle/v1";
const SPINE_PASSKEY_WIRE_MAGIC: &[u8; 4] = b"ZKP2";
const LINEAR_CO_LABEL: &[u8] = b"panzk-passkey/linear-mac/v1";
const LINEAR_CO_ROUND: &[u8] = b"panzk-passkey/linear-mac/round";
const LINEAR_CO_VALUE: &[u8] = b"panzk-passkey/linear-mac/value";

/// First-class security tier for WebAuthn passkey proofs (`Standard128` QROM-128 default; `Everyday80`
/// is opt-in by name). The wire tags are fixed: `Everyday80 = 0`, `Standard128 = 1`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PasskeyProfile {
    /// Opt-in fast tier: `>= 80`-bit QROM (`t = 2^40`) and `>= 128`-bit classical ROM.
    Everyday80,
    /// Default shipping profile: `128`-bit `[CDHZ25]` QROM at `t = 2^64` (400-bit TurboSHAKE256 Merkle).
    #[default]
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
    claim: BinExt,
    last_c0: BinExt,
    last_c2: BinExt,
    phase: LinearPhase,
}

enum LinearPhase {
    /// Nonzero `(j, W_k(j))`, sorted by `j`.
    Sparse(Vec<(usize, BinExt)>),
    /// `W_k` and `m_k` in full.
    Dense { w: Vec<BinExt>, m: Vec<BinExt> },
}

impl LinearProdOracle {
    fn new(bits: Vec<u64>, n: usize, w: Vec<(usize, BinExt)>, claim: BinExt) -> Self {
        debug_assert!(bits.len() << 6 >= 1 << n && w.windows(2).all(|p| p[0].0 < p[1].0));
        Self {
            bits,
            n,
            eq: vec![BinExt::ONE],
            claim,
            last_c0: BinExt::ZERO,
            last_c2: BinExt::ZERO,
            phase: LinearPhase::Sparse(w),
        }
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
        let [c0, c2] = match &self.phase {
            LinearPhase::Dense { w, m } => dsig_field::sumcheck::quadratic_message(w, m),
            LinearPhase::Sparse(w) => {
                let (mut s0, mut s2) = (BinExt::ZERO, BinExt::ZERO);
                let mut i = 0;
                while i < w.len() {
                    let pair = w[i].0 >> 1;
                    let (mut w0, mut w1) = (BinExt::ZERO, BinExt::ZERO);
                    while i < w.len() && w[i].0 >> 1 == pair {
                        if w[i].0 & 1 == 0 { w0 = w[i].1 } else { w1 = w[i].1 }
                        i += 1;
                    }
                    let (m0, m1) = (self.folded_bit(2 * pair), self.folded_bit(2 * pair + 1));
                    if w0 != BinExt::ZERO && m0 != BinExt::ZERO {
                        s0 ^= w0 * m0;
                    }
                    let dw = w0 ^ w1;
                    let dm = m0 ^ m1;
                    if dw != BinExt::ZERO && dm != BinExt::ZERO {
                        s2 ^= dw * dm;
                    }
                }
                [s0, s2]
            }
        };
        self.last_c0 = c0;
        self.last_c2 = c2;
        linear_round_evals(c0, self.claim ^ c0, c2)
    }

    fn bind(&mut self, r: BinExt) {
        self.claim = self.last_c0 ^ (r * ((self.claim ^ self.last_c2) ^ (r * self.last_c2)));
        match &mut self.phase {
            LinearPhase::Dense { w, m } => {
                *w = dsig_field::poly::fold(w, r);
                *m = dsig_field::poly::fold(m, r);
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
                    let folded = w0 ^ (r * (w0 ^ w1));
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
        let (len_bytes, rest) = input.split_at_checked(4)?;
        let sc_len = u32::from_le_bytes(len_bytes.try_into().ok()?) as usize;
        let (sc_bytes, rest) = rest.split_at_checked(sc_len)?;
        let (val_slice, rest) = rest.split_at_checked(BIN_EXT_BYTES)?;
        let sumcheck = ZkSumcheckProof::from_bytes(sc_bytes)?;
        let val_bytes: [u8; BIN_EXT_BYTES] = val_slice.try_into().ok()?;
        *input = rest;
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
        let link: [u64; 5] = core::array::from_fn(|i| u64::from_le_bytes(self.link_challenge[8 * i..8 * i + 8].try_into().unwrap()));
        t.absorb_words(LINEAR_CO_LABEL, &link);
        for &m in &self.macs {
            t.absorb_words(LINEAR_CO_LABEL, &[m as u64, (m >> 64) as u64]);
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
        let mut oracle = LinearProdOracle::new(bits, n, w, target);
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
    let (ob_len_bytes, rest) = input.split_at_checked(4)?;
    let ob_len = u32::from_le_bytes(ob_len_bytes.try_into().ok()?) as usize;
    let (ob_bytes, mut rest) = rest.split_at_checked(ob_len)?;
    let outer = ZkSumcheckProof::from_bytes(ob_bytes)?;
    let mut finals = [BinExt::ZERO; 3];
    for slot in &mut finals {
        let (arr_sl, next) = rest.split_at_checked(BIN_EXT_BYTES)?;
        let arr: [u8; BIN_EXT_BYTES] = arr_sl.try_into().ok()?;
        *slot = BinExt::from_bytes(&arr);
        rest = next;
    }
    let (ib_len_bytes, rest) = rest.split_at_checked(4)?;
    let ib_len = u32::from_le_bytes(ib_len_bytes.try_into().ok()?) as usize;
    let (ib_bytes, rest) = rest.split_at_checked(ib_len)?;
    let (val_sl, rest) = rest.split_at_checked(BIN_EXT_BYTES)?;
    let inner = ZkSumcheckProof::from_bytes(ib_bytes)?;
    let arr: [u8; BIN_EXT_BYTES] = val_sl.try_into().ok()?;
    let value = BinExt::from_bytes(&arr);
    *input = rest;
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
    let mut out = Vec::with_capacity(352 + stmt.rp_id.len() + stmt.challenge.len() + stmt.origin.len());
    out.extend_from_slice(b"panzk-passkey/pool-statement/v3");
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
    out.extend_from_slice(&pool.pq_key_id);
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

// The binary spine of a passkey or pool-spend proof carries the private WebAuthn / spend
// witness: it is opened by the hiding `ZkSlabProver` opening, never a transparent `SlabOpening`.
const _: () = dsig_slab::zk::assert_hiding::<ZkOpening>();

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
        let (lin_len_bytes, next) = rest.split_at_checked(4).ok_or_else(|| err("truncated bin_linear length"))?;
        let lin_len = u32::from_le_bytes(lin_len_bytes.try_into().unwrap()) as usize;
        let (mut lin_sl, next) = next.split_at_checked(lin_len).ok_or_else(|| err("truncated bin_linear"))?;
        let bin_linear = PasskeyLinearProof::from_bytes(&mut lin_sl).ok_or_else(|| err("invalid bin_linear"))?;
        if !lin_sl.is_empty() {
            return Err(err("trailing bytes in bin_linear"));
        }

        let (op_len_bytes, next) = next.split_at_checked(4).ok_or_else(|| err("truncated bin_opening length"))?;
        let op_len = u32::from_le_bytes(op_len_bytes.try_into().unwrap()) as usize;
        let (op_sl, mut next) = next.split_at_checked(op_len).ok_or_else(|| err("truncated bin_opening"))?;
        let bin_opening = ZkOpening::from_bytes(op_sl).ok_or_else(|| err("invalid ZkOpening"))?;

        let mut macs = [0u128; mac::REPS];
        for slot in &mut macs {
            let (m_sl, after) = next.split_at_checked(16).ok_or_else(|| err("truncated macs"))?;
            *slot = u128::from_le_bytes(m_sl.try_into().unwrap());
            next = after;
        }
        let (p256_len_bytes, rest) = next.split_at_checked(4).ok_or_else(|| err("truncated p256 length"))?;
        let p256_len = u32::from_le_bytes(p256_len_bytes.try_into().unwrap()) as usize;
        if rest.len() != p256_len {
            return Err(err("invalid p256 length or trailing bytes"));
        }
        let p256 = CircleLinkedProof::from_bytes(rest).ok_or_else(|| err("invalid CircleLinkedProof"))?;
        Ok(Self { profile, bin_rows, bin_linear, bin_opening, p256, macs })
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-Knowledge Passkey Proof System (`ZkPasskeySystem`)
// ------------------------------------------------------------------------------------------------

/// Zero-knowledge passkey proof system for one WebAuthn statement shape (`cdj_len`, `prefix_len`).
/// Extracted `(qx, qy, e)` 256-bit P-256 interface values.
type InterfaceInputs = ([u8; 32], [u8; 32], [u8; 32]);

pub struct ZkPasskeySystem {
    binary: BinaryHalf,
    /// The spine circuit: `binary.circuit()` followed by one linear row per static claim.
    spine_circuit: Circuit,
    spine_layout: Layout,
    spine_claim_count: usize,
}

impl ZkPasskeySystem {
    fn from_binary_and_claims(binary: BinaryHalf, claims: Vec<(Lin, bool)>) -> Result<Self, PasskeyError> {
        let c = binary.circuit();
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
        Ok(Self { binary, spine_circuit, spine_layout, spine_claim_count: claims.len() })
    }

    /// Build the zero-knowledge proof system for any valid `(cdj_len, prefix_len)` statement shape
    /// in pinned-key `keygate` mode.
    pub fn new(stmt: &Statement) -> Result<Self, PasskeyError> {
        let binary = BinaryHalf::new(stmt)?;
        let (_, claims, _) = binary.instance(stmt);
        Self::from_binary_and_claims(binary, claims)
    }

    /// Build the zero-knowledge proof system in **anonymous `D`-level `sol_blake3` Merkle-pool
    /// mode** (`DEFAULT_POOL_DEPTH = 20` for `1,048,576` users, `FAST_POOL_DEPTH = 10` for `1,024`
    /// users). Keeps the `Circle-P256` half and 768-bit `MacLink` `(qx, qy, e)` 100% untouched.
    pub fn new_pool(stmt: &Statement, depth: usize) -> Result<Self, PasskeyError> {
        let binary = BinaryHalf::new_pool(stmt, depth)?;
        let dummy = PoolStatement {
            depth,
            pool_id: [0; 32],
            pool_root: [0; 32],
            channel_pda: [0; 32],
            ticket_nonce: [0; 32],
            chan_nym: [0; 32],
            nullifier: [0; 32],
            pq_key_id: [0; 32],
        };
        let (_, claims, _) = binary.instance_pool(stmt, &dummy)?;
        Self::from_binary_and_claims(binary, claims)
    }

    /// Merkle pool depth `Some(D)` when built via [`Self::new_pool`], or `None` in pinned-key mode.
    pub fn pool_depth(&self) -> Option<usize> {
        self.binary.pool_depth()
    }

    /// Binary spine circuit geometry: `(rows, wires, row_vars, seg_vars)`.
    pub fn spine_geometry(&self) -> (usize, usize, usize, usize) {
        let sh = ZkShape::of(&self.spine_circuit);
        (self.spine_circuit.rows().len(), self.spine_circuit.wires(), sh.row_vars, sh.vars)
    }

    /// The binary half: its XOR-AND circuit, statement instance and witness builder.
    pub fn binary_half(&self) -> &BinaryHalf {
        &self.binary
    }

    /// Run `f` while another thread computes the spine circuit's transcript digest, which the
    /// binary spine absorbs only after the witness and both commitments.
    fn with_spine_digest<R: Send>(&self, f: impl FnOnce() -> R + Send) -> R {
        if dsig_field::par::threads() <= 1 {
            return f();
        }
        dsig_field::par::join(
            || {
                self.spine_circuit.digest();
            },
            f,
        )
        .1
    }

    /// The spine assignment from the binary half's evaluated assignment `w_base`: the spine's rows
    /// are the binary half's followed by one claim row each.
    fn spine_witness(&self, mut w_base: Vec<bool>) -> Vec<bool> {
        let base_rows = self.binary.circuit().rows().len();
        assert_eq!(w_base.len(), self.binary.circuit().wires(), "an evaluated binary-half assignment");
        w_base.reserve(self.spine_claim_count);
        for r in &self.spine_circuit.rows()[base_rows..] {
            let v = (r.a.eval(&w_base) & r.b.eval(&w_base)) ^ r.c.eval(&w_base);
            w_base.push(v);
        }
        w_base
    }

    /// Extract the 768 interface bits `(qx, qy, e)` directly from an assertion.
    fn interface_inputs(a: &Assertion) -> Result<InterfaceInputs, PasskeyError> {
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
        let base_wires = self.binary.circuit().wires();
        let mut fixed = Vec::with_capacity(fixed_wires.len() + claims.len());
        for (w, b) in fixed_wires {
            fixed.push((co.position(&self.spine_layout, w as usize), b));
        }
        for (k, (_, b)) in claims.into_iter().enumerate() {
            fixed.push((co.position(&self.spine_layout, base_wires + k), b));
        }
        let a = mac::challenges(&link_challenge);
        let mask_lin = self.binary.mask();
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
        let (fixed_wires, claims, shared) = self.binary.try_instance(stmt)?;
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
        let (fixed_wires, claims, shared) = self.binary.instance_pool(stmt, pool)?;
        self.build_linear_co_from_instance(fixed_wires, claims, shared, co, link_challenge, macs)
    }

    #[allow(clippy::too_many_arguments)]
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

        // Phase 1: Commit binary spine (`GF(2^64)` ZK-Ligero) and Circle-P256 concurrently on the shared pool.
        let (bin_res, p256_res) = dsig_field::par::join(
            || {
                ZkSlabProver::commit_with_profile(
                    self.spine_layout.clone(),
                    &words,
                    &shapes,
                    &stmt_bytes,
                    profile.bin_profile(),
                    &mut bin_rng,
                    &mut tr,
                )
            },
            || {
                CircleEcdsaLinked::commit_linked(
                    &qx,
                    &qy,
                    &e,
                    &assertion.sig_r,
                    &assertion.sig_s,
                    &masks,
                    profile.circle_profile(),
                    &mut p256_rng,
                )
            },
        );
        let mut prover = bin_res.map_err(|err| PasskeyError::Prove(format!("ZkSpine commit: {err:?}")))?;
        let p256_p1 = p256_res.map_err(|err| PasskeyError::Witness(format!("Circle-P256 commit: {err:?}")))?;

        // Phase 2: Bind binary spine root into Circle-P256 -> joint 40-byte `link_challenge` + `macs`.
        let bin_root = prover.commitment_root();
        let p256_p2 = p256_p1.draw_phase2(&bin_root);
        let macs = *p256_p2.macs();
        let link_challenge = p256_p2.link_challenge();
        let lin_co = build_lin(&co, link_challenge, macs)?;

        // Phase 3: Finish binary spine and Circle-P256 concurrently on the shared pool.
        let (bin_fin, p256_fin) = dsig_field::par::join(
            || -> Result<_, PasskeyError> {
                let rows = prover.run(&co, &mut bin_rng, &mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                let lin = prover.run(&lin_co, &mut bin_rng, &mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                let opening = prover.open(&mut tr).map_err(|err| PasskeyError::Prove(format!("{err:?}")))?;
                Ok((rows, lin, opening))
            },
            || p256_p2.finish_linked(),
        );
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
        let mut verifier = ZkSlabVerifier::new_with_profile(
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

    /// Prove using the default shipping profile ([`PasskeyProfile::Standard128`]) on the unified
    /// `GF(2^64)` Binary Spine + native `Circle-P256` (pinned-key mode).
    pub fn prove_spine(
        &self,
        stmt: &Statement,
        assertion: &Assertion,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        self.prove_spine_with_profile(stmt, assertion, PasskeyProfile::Standard128, seed)
    }

    /// [`Self::prove_spine`] at the opt-in 80-bit QROM tier ([`PasskeyProfile::Everyday80`]).
    pub fn prove_spine_everyday80(
        &self,
        stmt: &Statement,
        assertion: &Assertion,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        self.prove_spine_with_profile(stmt, assertion, PasskeyProfile::Everyday80, seed)
    }

    /// Prove on the unified `GF(2^64)` Binary Spine + native `Circle-P256` at `profile`
    /// (`Standard128` QROM-128 default or opt-in `Everyday80`) in pinned-key mode.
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
        self.binary.check_statement(stmt)?;
        self.with_spine_digest(|| {
            let (bin_rng, p256_rng, masks) = Self::split_prover_seeds(seed);
            let w_base = self.binary.witness_masked(stmt, assertion, *masks)?;
            let stmt_bytes = passkey_statement_bytes(stmt);
            self.prove_spine_core(assertion, w_base, stmt_bytes, profile, bin_rng, p256_rng, masks, |co, ch, macs| {
                self.build_linear_co(stmt, co, ch, macs)
            })
        })
    }

    /// Verify a pinned-key [`ZkSpinePasskeyProof`] under the default [`PasskeyProfile::Standard128`].
    pub fn verify_spine(
        &self,
        stmt: &Statement,
        proof: &ZkSpinePasskeyProof,
    ) -> Result<(), PasskeyError> {
        self.verify_spine_with_profile(stmt, PasskeyProfile::Standard128, proof)
    }

    /// [`Self::verify_spine`] at the opt-in 80-bit QROM tier ([`PasskeyProfile::Everyday80`]).
    pub fn verify_spine_everyday80(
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
        self.binary.check_statement(stmt)?;
        let stmt_bytes = passkey_statement_bytes(stmt);
        self.with_spine_digest(|| {
            self.verify_spine_core(stmt_bytes, profile, proof, |co, ch, macs| {
                self.build_linear_co(stmt, co, ch, macs)
            })
        })
    }

    /// Prove an anonymous `D`-level `sol_blake3` Merkle-pool WebAuthn assertion using the default
    /// [`PasskeyProfile::Standard128`].
    pub fn prove_pool_spine(
        &self,
        stmt: &Statement,
        pool_stmt: &PoolStatement,
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        seed: [u8; 32],
    ) -> Result<ZkSpinePasskeyProof, PasskeyError> {
        self.prove_pool_spine_with_profile(stmt, pool_stmt, assertion, pool_witness, PasskeyProfile::Standard128, seed)
    }

    /// [`Self::prove_pool_spine`] at the opt-in 80-bit QROM tier ([`PasskeyProfile::Everyday80`]).
    pub fn prove_pool_spine_everyday80(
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
        self.binary.check_pool_statement(stmt, pool_stmt)?;
        self.with_spine_digest(|| {
            let (bin_rng, p256_rng, masks) = Self::split_prover_seeds(seed);
            let w_base = self.binary.witness_pool_masked(stmt, pool_stmt, assertion, pool_witness, *masks)?;
            if !self.binary.pool_instance_holds(stmt, pool_stmt, &w_base) {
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

    /// Verify an anonymous Merkle-pool [`ZkSpinePasskeyProof`] under the default
    /// [`PasskeyProfile::Standard128`].
    pub fn verify_pool_spine(
        &self,
        stmt: &Statement,
        pool_stmt: &PoolStatement,
        proof: &ZkSpinePasskeyProof,
    ) -> Result<(), PasskeyError> {
        self.verify_pool_spine_with_profile(stmt, pool_stmt, PasskeyProfile::Standard128, proof)
    }

    /// [`Self::verify_pool_spine`] at the opt-in 80-bit QROM tier ([`PasskeyProfile::Everyday80`]).
    pub fn verify_pool_spine_everyday80(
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
        self.binary.check_pool_statement(stmt, pool_stmt)?;
        let stmt_bytes = passkey_pool_statement_bytes(stmt, pool_stmt);
        self.with_spine_digest(|| {
            self.verify_spine_core(stmt_bytes, profile, proof, |co, ch, macs| {
                self.build_linear_co_pool(stmt, pool_stmt, co, ch, macs)
            })
        })
    }
}

#[cfg(test)]
mod codec_hardening_tests {
    use super::*;

    #[test]
    fn overflow_length_headers_are_rejected_without_panic() {
        let mut max_len = &[0xffu8, 0xff, 0xff, 0xff, 0, 0, 0, 0][..];
        assert!(PasskeyLinearProof::from_bytes(&mut max_len).is_none());

        let mut max_xor = &[0xffu8, 0xff, 0xff, 0xff, 0, 0, 0, 0][..];
        assert!(read_xorand_zk_proof(&mut max_xor).is_none());

        let mut bad_spine = Vec::new();
        bad_spine.extend_from_slice(SPINE_PASSKEY_WIRE_MAGIC);
        bad_spine.push(PasskeyProfile::Everyday80.tag());
        bad_spine.extend_from_slice(&u32::MAX.to_le_bytes());
        assert!(ZkSpinePasskeyProof::from_bytes(&bad_spine).is_err());
    }
}
