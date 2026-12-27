// SPDX-License-Identifier: AGPL-3.0-or-later
//! True zero-dealer 3-party `(1, 3)` replicated secret sharing (RSS) preprocessing
//! generating `ZLSTK001` `ZeroLeakSeatStock` bytes accepted directly by
//! [`super::flow_zero_leak::ZeroLeakSeatStock::from_bytes`] and
//! [`super::flow_zero_leak::run_zero_leak_clearing_with_stock`].
//!
//! Mirrors the mechanized specification in Aurora (`DealerlessTrioFlowClearing.lean`):
//! - **Zero dealer**: No function in this module accepts all three pairwise seeds
//!   `(s_01, s_12, s_20)`. Each [`DealerlessTrioParty`] holds ONLY its own two pairwise
//!   keys `(seed_right, seed_left)` in `Zeroizing<[u8; 32]>`.
//! - **Active security against 1 malicious (including rushing) party**:
//!   - Every `GF(2)` Beaver triple `(a_i, b_i, c_i)` and its `GF(2^128)` SPDZ MAC
//!     `m_{a, i} = Δ · a_i` is verified via 2 independent commit-reveal Horner MAC checks
//!     (RSS Compare-View) + 2 commit-reveal quadratic sacrifice checks (`< 2^-222` / `2^-127`
//!     error, zero selective failure).
//!   - Every `DaBitShare` is lifted from a `(1, 3)` RSS bit `b = b_01 ⊕ b_12 ⊕ b_20` into
//!     `𝔽_{Q1}` via exact 2-step arithmetic XOR (`x + y - 2xy mod Q1`), verified across both
//!     `𝔽_{Q1}^2` MAC limbs (`Q1^-2 < 2^-121` error).
//!   - Every `BitMask61Share` draws 61 verified daBits and runs the 6-depth `lt_const(..., Q1)`
//!     circuit in authenticated MPC (opening ONLY the single boolean `in_range`, verified by a
//!     commit-reveal `GF(2^128)` SPDZ MAC check) so `R = ∑ 2^k b_k < Q1` is strictly uniform on
//!     `[0, Q1)` (`TV = 0`, zero modular wraparound).
//!   - Final additive shares stored in `ZeroLeakSeatPrep` are zero-sum re-randomized from
//!     independent pairwise streams so no party learns any other party's additive share.
//! - **Point-to-point reshares**: a Round-1 or Round-2 reshare from party `p` completes party
//!   `p + 1`'s RSS views and must reach `p + 1` alone. Party `p - 1` already holds the two other
//!   components of every value reshared, so a copy reaching it reveals `Δ`, both `α` keys and every
//!   triple, and all three Round-1 reshares together open `c` and `Δ · a` of every triple to
//!   anyone at all. So a reshare leaves its party hidden under a stream of the pairwise seed that
//!   `p` and `p + 1` share, fresh for each run: whoever carries it (a relay, the sequencer) and
//!   whoever else is handed it reads nothing. [`TrioMsg::recipient_view`] says what each party may
//!   receive; [`DealerlessTrioParty::step`] refuses a reshare addressed to someone else.
//! - **One run per pair of seeds**: a party that runs twice from the same two seeds opens the same
//!   masked sums under two challenges, which is a linear relation on its secrets each time. The
//!   seeds come from one handshake each ([`TrioSeatSecret::encapsulate_pair_seed`]); a caller must
//!   not start a second run from a handshake packet it has already used.
//! - **Fresh challenge coins**: each party's coin is drawn from the operating system per run, so
//!   a run restarted with the same seeds and slot does not repeat challenges a cheating party saw in
//!   the aborted run. The emitted stock does not depend on the coins.

#![forbid(unsafe_code)]

use curve25519_dalek::{
    constants::RISTRETTO_BASEPOINT_POINT,
    ristretto::{CompressedRistretto, RistrettoPoint},
    scalar::Scalar,
};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use ed25519_dalek::{Signature, Signer as _, SigningKey, VerifyingKey};
use libcrux_ml_kem::mlkem768 as kem;
use zeroize::{Zeroize, Zeroizing};

use super::flow_curve::{FLOW_TICKS, FlowError, Q1, add_mod, mul_mod, sub_mod};
use super::flow_zero_leak::{
    AuthBit, BeaverTripleShare, BitMask61Share, DaBitShare, MAX_PHASE1_AND_GATES,
    MAX_PHASE2_AND_GATES, ZeroLeakSeatPrep, gf128_mul,
};

const GAP_COUNT: usize = FLOW_TICKS - 1; // 127
const STOCK_MAGIC: &[u8; 8] = b"ZLSTK001";
const EXTRA_MASK_CANDIDATES: usize = 4;

const PUB_MAGIC: &[u8; 8] = b"ATRPUB01";
const SEC_MAGIC: &[u8; 8] = b"ATRSEC01";
const KEM_MAGIC: &[u8; 8] = b"ATRKEM01";
const MSG_MAGIC: &[u8; 8] = b"ATRMSG01";
const MLKEM768_EK_BYTES: usize = 1184;
const MLKEM768_CT_BYTES: usize = 1088;
const MLKEM768_KEYGEN_SEED_BYTES: usize = 64;
const HANDSHAKE_PACKET_BYTES: usize = 8 + 2 + 2 + 32 + MLKEM768_CT_BYTES + 64;
const SECRET_WIRE_BYTES: usize =
    8 + TrioSeatPublic::WIRE_BYTES + 32 + 32 + MLKEM768_KEYGEN_SEED_BYTES;
/// Most mask candidates a run compares with `Q1` (the reserve has five terms).
const MAX_MASK_CANDIDATES: usize = GAP_COUNT + 5 + EXTRA_MASK_CANDIDATES;
/// A 61-leaf comparator tree has 60 inner nodes of at most two AND gates, and one at its root.
const MAX_RANGE_AND_PER_CANDIDATE: usize = 2 * 60 - 1;
/// Most triples [`DealerlessTrioParty::new_with_config`] admits: both phases at twice the
/// production budget, and the range check's own.
const MAX_WIRE_TRIPLE_COUNT: usize = 2 * (MAX_PHASE1_AND_GATES + MAX_PHASE2_AND_GATES)
    + MAX_MASK_CANDIDATES * MAX_RANGE_AND_PER_CANDIDATE;
const MAX_WIRE_DABIT_COUNT: usize = GAP_COUNT + MAX_MASK_CANDIDATES * 61;
const MAX_WIRE_RANGE_LAYERS: usize = 16;
const MAX_WIRE_RANGE_PAYLOAD_BYTES: usize = 4096;
const MAX_WIRE_RANGE_OUTPUT_BYTES: usize = 64;

const FLAG_ROUND2_REDACTED: u8 = 0x00;
const FLAG_ROUND2_FULL_RESHARE: u8 = 0x01;

// ============================================================================
// 1. Fast Byte-Table GF(2^128) Multiplier (Bit-Identical to `flow_zero_leak::gf128_mul`)
// ============================================================================

/// Precomputed 16×256 byte table for `gf128_mul(x, chi)` (built in 128 `gf128_mul` calls).
struct Gf128ConstMul {
    tab: [[u128; 256]; 16],
}

impl Gf128ConstMul {
    fn new(chi: u128) -> Self {
        let mut tab = [[0u128; 256]; 16];
        for byte_idx in 0..16 {
            let mut basis = [0u128; 8];
            for bit in 0..8 {
                basis[bit] = gf128_mul(1u128 << (byte_idx * 8 + bit), chi);
            }
            for m in 1..256usize {
                let lsb = m.trailing_zeros() as usize;
                tab[byte_idx][m] = tab[byte_idx][m ^ (1 << lsb)] ^ basis[lsb];
            }
        }
        Self { tab }
    }

    #[inline]
    fn mul(&self, x: u128) -> u128 {
        let b = x.to_le_bytes();
        self.tab[0][b[0] as usize]
            ^ self.tab[1][b[1] as usize]
            ^ self.tab[2][b[2] as usize]
            ^ self.tab[3][b[3] as usize]
            ^ self.tab[4][b[4] as usize]
            ^ self.tab[5][b[5] as usize]
            ^ self.tab[6][b[6] as usize]
            ^ self.tab[7][b[7] as usize]
            ^ self.tab[8][b[8] as usize]
            ^ self.tab[9][b[9] as usize]
            ^ self.tab[10][b[10] as usize]
            ^ self.tab[11][b[11] as usize]
            ^ self.tab[12][b[12] as usize]
            ^ self.tab[13][b[13] as usize]
            ^ self.tab[14][b[14] as usize]
            ^ self.tab[15][b[15] as usize]
    }
}

// ============================================================================
// 2. Pairwise XOF Streams & Bit Packing Helpers
// ============================================================================

struct PairXof {
    xof: TurboShake256,
    buf: [u8; 136],
    pos: usize,
}

impl Drop for PairXof {
    fn drop(&mut self) {
        self.buf.zeroize();
        self.pos = 136;
    }
}

impl PairXof {
    fn new(parts: &[&[u8]]) -> Self {
        let mut xof = TurboShake256::new(0x1f);
        for p in parts {
            xof.absorb(p);
        }
        Self { xof, buf: [0; 136], pos: 136 }
    }

    fn next_u64(&mut self) -> u64 {
        if self.pos + 8 > self.buf.len() {
            self.xof.squeeze(&mut self.buf);
            self.pos = 0;
        }
        let w = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap());
        self.pos += 8;
        w
    }

    fn next_u128(&mut self) -> u128 {
        let lo = self.next_u64() as u128;
        let hi = self.next_u64() as u128;
        lo | (hi << 64)
    }

    fn next_q1(&mut self) -> u64 {
        let mask = (1u64 << 61) - 1;
        loop {
            let v = self.next_u64() & mask;
            if v < Q1 {
                return v;
            }
        }
    }

    fn next_bits(&mut self, count: usize) -> Vec<bool> {
        let mut out = Vec::with_capacity(count);
        let mut word = 0u64;
        let mut avail = 0u32;
        for _ in 0..count {
            if avail == 0 {
                word = self.next_u64();
                avail = 64;
            }
            out.push((word & 1) == 1);
            word >>= 1;
            avail -= 1;
        }
        out
    }
}

fn pack_bits(bits: &[bool]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (i, &b) in bits.iter().enumerate() {
        if b {
            out[i / 8] |= 1u8 << (i % 8);
        }
    }
    out
}

fn unpack_bits(bytes: &[u8], count: usize) -> Result<Vec<bool>, FlowError> {
    if bytes.len() != count.div_ceil(8) {
        return Err(FlowError::MalformedWireBytes);
    }
    let rem = count % 8;
    if rem != 0 {
        let mask = !((1u8 << rem) - 1);
        if (bytes[bytes.len() - 1] & mask) != 0 {
            return Err(FlowError::MalformedWireBytes);
        }
    }
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(((bytes[i / 8] >> (i % 8)) & 1) == 1);
    }
    Ok(out)
}

fn pack_bit_pairs(pairs: &[(bool, bool)]) -> Vec<u8> {
    let mut bits = Vec::with_capacity(pairs.len() * 2);
    for &(a, b) in pairs {
        bits.push(a);
        bits.push(b);
    }
    pack_bits(&bits)
}

fn unpack_bit_pairs(bytes: &[u8], count: usize) -> Result<Vec<(bool, bool)>, FlowError> {
    let bits = unpack_bits(bytes, count * 2)?;
    Ok(bits.chunks_exact(2).map(|c| (c[0], c[1])).collect())
}

fn hash_bytes(domain: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(domain);
    for p in parts {
        ts.absorb(p);
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

// ============================================================================
// 3. Exact `ZLSTK001` Explicit Wire Serializer (Decoded by `ZeroLeakSeatStock::from_bytes`)
// ============================================================================

fn encode_prep_compact(prep: &ZeroLeakSeatPrep, out: &mut Vec<u8>) {
    out.push(u8::from(prep.is_lead));
    out.extend_from_slice(&prep.delta_mac.to_le_bytes());
    out.extend_from_slice(&prep.alpha_q1[0].to_le_bytes());
    out.extend_from_slice(&prep.alpha_q1[1].to_le_bytes());
    let encode_mask = |m: &BitMask61Share, dst: &mut Vec<u8>| {
        dst.extend_from_slice(&m.value_q1.to_le_bytes());
        let mut bitpack = 0u64;
        for (k, b) in m.bits.iter().enumerate() {
            if b.share {
                bitpack |= 1u64 << k;
            }
        }
        dst.extend_from_slice(&bitpack.to_le_bytes());
        for b in &m.bits {
            dst.extend_from_slice(&b.mac.to_le_bytes());
        }
    };
    for m in &prep.gap_masks {
        encode_mask(m, out);
    }
    let da_bits_packed = pack_bits(&prep.da_bits.iter().map(|d| d.bit.share).collect::<Vec<_>>());
    out.extend_from_slice(&da_bits_packed);
    for d in &prep.da_bits {
        out.extend_from_slice(&d.bit.mac.to_le_bytes());
        out.extend_from_slice(&d.q1_share.to_le_bytes());
        out.extend_from_slice(&d.q1_mac[0].to_le_bytes());
        out.extend_from_slice(&d.q1_mac[1].to_le_bytes());
    }
    for m in &prep.term_masks {
        encode_mask(m, out);
    }
    let encode_triples = |ts: &[BeaverTripleShare], dst: &mut Vec<u8>| {
        let mut bits = Vec::with_capacity(ts.len() * 3);
        for t in ts {
            bits.push(t.a.share);
            bits.push(t.b.share);
            bits.push(t.c.share);
        }
        dst.extend_from_slice(&pack_bits(&bits));
        for t in ts {
            dst.extend_from_slice(&t.a.mac.to_le_bytes());
            dst.extend_from_slice(&t.b.mac.to_le_bytes());
            dst.extend_from_slice(&t.c.mac.to_le_bytes());
        }
    };
    encode_triples(&prep.phase1_triples, out);
    encode_triples(&prep.phase2_triples, out);
}

fn encode_stock_explicit_bytes(
    seat: u16,
    roster: [u16; 3],
    cfg: DealerlessTrioConfig,
    prep: &ZeroLeakSeatPrep,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 + 140_000 + (cfg.n_and_p1 + cfg.n_and_p2) * 50);
    out.extend_from_slice(STOCK_MAGIC);
    out.extend_from_slice(&seat.to_le_bytes());
    out.push(u8::from(cfg.reserve));
    out.extend_from_slice(&(cfg.n_and_p1 as u32).to_le_bytes());
    out.extend_from_slice(&(cfg.n_and_p2 as u32).to_le_bytes());
    out.extend_from_slice(&1u32.to_le_bytes()); // n_entries = 1
    out.extend_from_slice(&3u16.to_le_bytes()); // roster len = 3
    for s in roster {
        out.extend_from_slice(&s.to_le_bytes());
    }
    out.extend_from_slice(&cfg.slot_idx.to_le_bytes());
    out.push(1u8); // tag 1 = Explicit
    encode_prep_compact(prep, &mut out);
    out
}

// ============================================================================
// 4. Balanced 6-Depth `lt_const(..., Q1)` GF(2) Circuit for `< Q1` Mask Filtering
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wire(usize);

#[derive(Clone, Copy, Debug)]
enum Gate {
    Xor(Wire, Wire),
    XorConst1(Wire),
    And(Wire, Wire),
}

struct LtQ1Circuit {
    n_inputs: usize,
    gates: Vec<Gate>,
    depths: Vec<usize>,
    and_layers: Vec<Vec<usize>>,
    linear_layers: Vec<Vec<usize>>,
    out_wires: Vec<Wire>,
    n_and: usize,
}

impl LtQ1Circuit {
    const ZERO: Wire = Wire(0);
    const ONE: Wire = Wire(1);

    fn build(n_cand: usize) -> Self {
        let n_inputs = n_cand * 61;
        let mut c = Self {
            n_inputs,
            gates: Vec::new(),
            depths: vec![0; 2 + n_inputs],
            and_layers: Vec::new(),
            linear_layers: vec![Vec::new()],
            out_wires: Vec::with_capacity(n_cand),
            n_and: 0,
        };
        for cand in 0..n_cand {
            let r: Vec<Wire> = (0..61).map(|k| Wire(2 + cand * 61 + k)).collect();
            let lt = c.lt_const(&r, Q1);
            c.out_wires.push(lt);
        }
        c
    }

    fn push_linear(&mut self, gate: Gate, depth: usize) -> Wire {
        let w = Wire(2 + self.n_inputs + self.gates.len());
        self.gates.push(gate);
        self.depths.push(depth);
        if self.linear_layers.len() <= depth {
            self.linear_layers.resize_with(depth + 1, Vec::new);
        }
        self.linear_layers[depth].push(w.0);
        w
    }

    fn not(&mut self, a: Wire) -> Wire {
        if a == Self::ZERO {
            Self::ONE
        } else if a == Self::ONE {
            Self::ZERO
        } else {
            let d = self.depths[a.0];
            self.push_linear(Gate::XorConst1(a), d)
        }
    }

    fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Self::ZERO {
            return b;
        }
        if b == Self::ZERO {
            return a;
        }
        if a == b {
            return Self::ZERO;
        }
        if a == Self::ONE {
            return self.not(b);
        }
        if b == Self::ONE {
            return self.not(a);
        }
        let d = self.depths[a.0].max(self.depths[b.0]);
        self.push_linear(Gate::Xor(a, b), d)
    }

    fn and(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Self::ZERO || b == Self::ZERO {
            return Self::ZERO;
        }
        if a == Self::ONE {
            return b;
        }
        if b == Self::ONE {
            return a;
        }
        if a == b {
            return a;
        }
        let layer = 1 + self.depths[a.0].max(self.depths[b.0]);
        let w = Wire(2 + self.n_inputs + self.gates.len());
        self.gates.push(Gate::And(a, b));
        self.depths.push(layer);
        if self.and_layers.len() < layer {
            self.and_layers.resize_with(layer, Vec::new);
        }
        if self.linear_layers.len() <= layer {
            self.linear_layers.resize_with(layer + 1, Vec::new);
        }
        self.and_layers[layer - 1].push(w.0);
        self.n_and += 1;
        w
    }

    /// Balanced binary `(lt, eq)` comparator matching `flow_zero_leak::LayeredCircuit::lt_const`.
    fn lt_const(&mut self, r: &[Wire], bound: u64) -> Wire {
        let mut nodes: Vec<(Wire, Wire)> = (0..r.len())
            .map(|k| {
                let bk = ((bound >> k) & 1) == 1;
                let lt_k = if bk { self.not(r[k]) } else { Self::ZERO };
                let eq_k = if bk { r[k] } else { self.not(r[k]) };
                (lt_k, eq_k)
            })
            .collect();
        while nodes.len() > 1 {
            let mut next = Vec::with_capacity(nodes.len().div_ceil(2));
            let is_final = nodes.len() == 2;
            let mut i = 0;
            while i < nodes.len() {
                if i + 1 < nodes.len() {
                    let (lt_lo, eq_lo) = nodes[i];
                    let (lt_hi, eq_hi) = nodes[i + 1];
                    let eq_and_lt = self.and(eq_hi, lt_lo);
                    let lt = self.xor(lt_hi, eq_and_lt);
                    let eq = if is_final { Self::ZERO } else { self.and(eq_hi, eq_lo) };
                    next.push((lt, eq));
                } else {
                    next.push(nodes[i]);
                }
                i += 2;
            }
            nodes = next;
        }
        nodes[0].0
    }
}

struct RangeEvalState {
    circuit: LtQ1Circuit,
    wires: Vec<AuthBit>,
    next_layer: usize,
    triple_cursor: usize,
    pending: Vec<(usize, AuthBit, AuthBit, BeaverTripleShare)>,
    mac_log: Vec<(u128, bool)>,
    transcript: TurboShake256,
    in_range: Vec<bool>,
    own_sigma: u128,
    sigma_commits: [[u8; 32]; 3],
}

impl RangeEvalState {
    fn new(
        circuit: LtQ1Circuit,
        inputs: &[AuthBit],
        is_lead: bool,
        delta_mac: u128,
        ctx_seed: &[u8; 32],
    ) -> Self {
        let total = 2 + circuit.n_inputs + circuit.gates.len();
        let mut wires = vec![AuthBit::default(); total];
        wires[0] = AuthBit::constant(false, is_lead, delta_mac);
        wires[1] = AuthBit::constant(true, is_lead, delta_mac);
        wires[2..2 + circuit.n_inputs].copy_from_slice(inputs);
        let mut th = TurboShake256::new(0x1f);
        th.absorb(b"ssq/aurora-trio/range-mac/v1").absorb(ctx_seed);
        let mut st = Self {
            circuit,
            wires,
            next_layer: 0,
            triple_cursor: 0,
            pending: Vec::new(),
            mac_log: Vec::with_capacity(32_000),
            transcript: th,
            in_range: Vec::new(),
            own_sigma: 0,
            sigma_commits: [[0u8; 32]; 3],
        };
        st.eval_linear_layer(0, is_lead, delta_mac);
        st
    }

    fn eval_linear_layer(&mut self, depth: usize, is_lead: bool, delta_mac: u128) {
        let base = 2 + self.circuit.n_inputs;
        if let Some(layer) = self.circuit.linear_layers.get(depth) {
            for &w in layer {
                match self.circuit.gates[w - base] {
                    Gate::Xor(a, b) => self.wires[w] = self.wires[a.0].xor(self.wires[b.0]),
                    Gate::XorConst1(a) => {
                        self.wires[w] = self.wires[a.0].xor_const(true, is_lead, delta_mac);
                    }
                    Gate::And(..) => unreachable!(),
                }
            }
        }
    }

    fn begin_layer(&mut self, triples: &[BeaverTripleShare]) -> Result<Vec<u8>, FlowError> {
        let base = 2 + self.circuit.n_inputs;
        let layer = &self.circuit.and_layers[self.next_layer];
        if self.triple_cursor + layer.len() > triples.len() {
            return Err(FlowError::InvalidParameters);
        }
        let mut pairs = Vec::with_capacity(layer.len());
        self.pending.clear();
        self.pending.reserve(layer.len());
        for &w in layer {
            let Gate::And(a, b) = self.circuit.gates[w - base] else { unreachable!() };
            let t = triples[self.triple_cursor];
            self.triple_cursor += 1;
            let d = self.wires[a.0].xor(t.a);
            let e = self.wires[b.0].xor(t.b);
            pairs.push((d.share, e.share));
            self.pending.push((w, d, e, t));
        }
        Ok(pack_bit_pairs(&pairs))
    }

    fn finish_layer(
        &mut self,
        opened_bytes: &[u8],
        is_lead: bool,
        delta_mac: u128,
    ) -> Result<(), FlowError> {
        self.transcript.absorb(opened_bytes);
        let opened = unpack_bit_pairs(opened_bytes, self.pending.len())?;
        for (&(w, d_auth, e_auth, t), &(d_open, e_open)) in self.pending.iter().zip(&opened) {
            self.mac_log.push((d_auth.mac, d_open));
            self.mac_log.push((e_auth.mac, e_open));
            let mut z = t.c;
            if d_open {
                z = z.xor(t.b);
            }
            if e_open {
                z = z.xor(t.a);
            }
            if d_open && e_open {
                z = z.xor_const(true, is_lead, delta_mac);
            }
            self.wires[w] = z;
        }
        self.pending.clear();
        self.next_layer += 1;
        self.eval_linear_layer(self.next_layer, is_lead, delta_mac);
        Ok(())
    }
}

// ============================================================================
// 5. Public Types & Messages for `DealerlessTrioParty`
// ============================================================================

/// Parameters for one single-use `(roster, slot_idx)` dealerless 3-party preprocessing run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DealerlessTrioConfig {
    pub slot_idx: u32,
    pub reserve: bool,
    pub n_and_p1: usize,
    pub n_and_p2: usize,
}

impl DealerlessTrioConfig {
    /// Full production triple budget (`34,000` Phase-1 + `42,000` Phase-2 AND gates).
    pub const fn production(slot_idx: u32, reserve: bool) -> Self {
        Self {
            slot_idx,
            reserve,
            n_and_p1: MAX_PHASE1_AND_GATES,
            n_and_p2: MAX_PHASE2_AND_GATES,
        }
    }

    /// Custom triple budget for smaller fixtures or benchmarks.
    pub const fn custom(slot_idx: u32, reserve: bool, n_and_p1: usize, n_and_p2: usize) -> Self {
        Self { slot_idx, reserve, n_and_p1, n_and_p2 }
    }
}

/// Round-1 reshare message sent from party `from_pos` to party `(from_pos + 1) % 3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrioRound1Msg {
    pub from_pos: u8,
    pub to_pos: u8,
    /// Drawn fresh for this run. Every value below is hidden under the stream that the seed of
    /// the pair `(from_pos, to_pos)` gives for this nonce.
    pub mask_nonce: [u8; 32],
    /// Packed `c_i` bits for all `M` Beaver triples.
    pub beaver_c_bits: Vec<u8>,
    /// Reshared `m_{a, i} = Δ · a_i` (`M` × `u128`).
    pub beaver_ma: Vec<u128>,
    /// Reshared `m_{r_gf2}[0..2]` for the 2 linear GF(2^128) MAC checks.
    pub mr_gf2: [u128; 2],
    /// Reshared `P_{1, d} = B_{0, d} · B_{1, d}` in `𝔽_{Q1}` (`D` entries).
    pub dabit_p1: Vec<u64>,
    /// Reshared `M^{(0, 1)}_{B0, d} = α_k · B_{0, d}` in `𝔽_{Q1}^2` (`D` entries).
    pub dabit_mb0: Vec<[u64; 2]>,
    /// Reshared `M^{(0, 1)}_{r1_q1}` for the Step-1 `𝔽_{Q1}^2` MAC check.
    pub mr1_q1: [u64; 2],
}

/// Round-2 daBit-lift reshare (`p → p+1`) + broadcast coin commitment. The reshare is hidden under
/// the stream that the seed of the pair `(from_pos, to_pos)` gives for `coin_commit`, which is
/// fresh for each run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrioRound2Msg {
    pub from_pos: u8,
    pub to_pos: u8,
    /// Reshared `P_{2, d} = X_{1, d} · B_{2, d}` in `𝔽_{Q1}` (`D` entries).
    pub dabit_p2: Vec<u64>,
    /// Reshared `M^{(0, 1)}_{X1, d} = α_k · X_{1, d}` in `𝔽_{Q1}^2` (`D` entries).
    pub dabit_mx1: Vec<[u64; 2]>,
    /// Reshared `M^{(0, 1)}_{r2_q1}` for the Step-2 `𝔽_{Q1}^2` MAC check.
    pub mr2_q1: [u64; 2],
    /// Broadcast commitment `H(coin_p)` binding the unbiased sacrifice challenge.
    pub coin_commit: [u8; 32],
}

/// Round-3 broadcast coin reveal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrioRound3Msg {
    pub from_pos: u8,
    pub coin: [u8; 32],
}

/// Round-4 broadcast RSS Compare-View opening of linear masks `v` + commitment to sacrifice `T_p`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrioRound4Msg {
    pub from_pos: u8,
    pub v_gf2_rl: [(u128, u128); 2],
    pub v_q1_1_rl: [(u64, u64); 2],
    pub v_q1_2_rl: [(u64, u64); 2],
    pub sacrifice_commit: [u8; 32],
}

/// Round-5 broadcast RSS Compare-View opening of MAC checks `z` + reveal of sacrifice `T_p`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrioRound5Msg {
    pub from_pos: u8,
    pub z_gf2_rl: [(u128, u128); 2],
    pub z_q1_1_rl: [(u64, u64); 2],
    pub z_q1_2_rl: [(u64, u64); 2],
    pub t_gf2: [u128; 2],
    pub t_q1_1: [u64; 2],
    pub t_q1_2: [u64; 2],
}

/// Typed round message exchanged between the 3 isolated parties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrioMsg {
    Round1(TrioRound1Msg),
    Round2(TrioRound2Msg),
    Round3(TrioRound3Msg),
    Round4(TrioRound4Msg),
    Round5(TrioRound5Msg),
    RangeLayer { from_pos: u8, layer: usize, payload: Vec<u8> },
    RangeOutputs { from_pos: u8, payload: Vec<u8> },
    RangeMacCommit { from_pos: u8, commit: [u8; 32] },
    RangeMacReveal { from_pos: u8, sigma: u128 },
}

impl TrioMsg {
    /// What party `to` may receive of this message. Round-1 reshares go to their addressee only;
    /// a Round-2 message goes whole to its addressee and to everyone else as its coin commitment
    /// alone; every later message is a broadcast.
    pub fn recipient_view(&self, to: usize) -> Option<TrioMsg> {
        match self {
            TrioMsg::Round1(r) => (usize::from(r.to_pos) == to).then(|| self.clone()),
            TrioMsg::Round2(r) if usize::from(r.to_pos) == to => Some(self.clone()),
            TrioMsg::Round2(r) => Some(TrioMsg::Round2(TrioRound2Msg {
                from_pos: r.from_pos,
                to_pos: r.to_pos,
                dabit_p2: Vec::new(),
                dabit_mx1: Vec::new(),
                mr2_q1: [0; 2],
                coin_commit: r.coin_commit,
            })),
            _ => Some(self.clone()),
        }
    }

    /// Compact binary wire encoding of a `TrioMsg` (magic `b"ATRMSG01"`, strict length bounds).
    /// NOTE: callers transporting over a network MUST serialize `msg.recipient_view(to)` per target `to`!
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        match self {
            TrioMsg::Round1(r) => {
                let cap = 8 + 1 + 1 + 2 + 32 + 32 + 16 + 4 + 4 + r.beaver_c_bits.len()
                    + r.beaver_ma.len() * 16 + 4 + 4 + r.dabit_p1.len() * 8
                    + r.dabit_mb0.len() * 16;
                let mut out = Vec::with_capacity(cap);
                out.extend_from_slice(MSG_MAGIC);
                out.push(1u8);
                out.push(0u8);
                out.push(r.from_pos);
                out.push(r.to_pos);
                out.extend_from_slice(&r.mask_nonce);
                out.extend_from_slice(&r.mr_gf2[0].to_le_bytes());
                out.extend_from_slice(&r.mr_gf2[1].to_le_bytes());
                out.extend_from_slice(&r.mr1_q1[0].to_le_bytes());
                out.extend_from_slice(&r.mr1_q1[1].to_le_bytes());
                out.extend_from_slice(&(r.beaver_ma.len() as u32).to_le_bytes());
                out.extend_from_slice(&(r.beaver_c_bits.len() as u32).to_le_bytes());
                out.extend_from_slice(&r.beaver_c_bits);
                for &ma in &r.beaver_ma {
                    out.extend_from_slice(&ma.to_le_bytes());
                }
                out.extend_from_slice(&(r.dabit_p1.len() as u32).to_le_bytes());
                out.extend_from_slice(&(r.dabit_mb0.len() as u32).to_le_bytes());
                for &p1 in &r.dabit_p1 {
                    out.extend_from_slice(&p1.to_le_bytes());
                }
                for &[m0, m1] in &r.dabit_mb0 {
                    out.extend_from_slice(&m0.to_le_bytes());
                    out.extend_from_slice(&m1.to_le_bytes());
                }
                out
            }
            TrioMsg::Round2(r) => {
                let is_redacted =
                    r.dabit_p2.is_empty() && r.dabit_mx1.is_empty() && r.mr2_q1 == [0; 2];
                let flags = if is_redacted {
                    FLAG_ROUND2_REDACTED
                } else {
                    FLAG_ROUND2_FULL_RESHARE
                };
                let cap = if is_redacted {
                    8 + 1 + 1 + 2 + 32
                } else {
                    8 + 1 + 1 + 2 + 32 + 16 + 4 + 4 + r.dabit_p2.len() * 8
                        + r.dabit_mx1.len() * 16
                };
                let mut out = Vec::with_capacity(cap);
                out.extend_from_slice(MSG_MAGIC);
                out.push(2u8);
                out.push(flags);
                out.push(r.from_pos);
                out.push(r.to_pos);
                out.extend_from_slice(&r.coin_commit);
                if !is_redacted {
                    out.extend_from_slice(&r.mr2_q1[0].to_le_bytes());
                    out.extend_from_slice(&r.mr2_q1[1].to_le_bytes());
                    out.extend_from_slice(&(r.dabit_p2.len() as u32).to_le_bytes());
                    out.extend_from_slice(&(r.dabit_mx1.len() as u32).to_le_bytes());
                    for &p2 in &r.dabit_p2 {
                        out.extend_from_slice(&p2.to_le_bytes());
                    }
                    for &[m0, m1] in &r.dabit_mx1 {
                        out.extend_from_slice(&m0.to_le_bytes());
                        out.extend_from_slice(&m1.to_le_bytes());
                    }
                }
                out
            }
            TrioMsg::Round3(r) => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 32);
                out.extend_from_slice(MSG_MAGIC);
                out.push(3u8);
                out.push(0u8);
                out.push(r.from_pos);
                out.extend_from_slice(&r.coin);
                out
            }
            TrioMsg::Round4(r) => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 64 + 32 + 32 + 32);
                out.extend_from_slice(MSG_MAGIC);
                out.push(4u8);
                out.push(0u8);
                out.push(r.from_pos);
                for &(a, b) in &r.v_gf2_rl {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                for &(a, b) in &r.v_q1_1_rl {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                for &(a, b) in &r.v_q1_2_rl {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                out.extend_from_slice(&r.sacrifice_commit);
                out
            }
            TrioMsg::Round5(r) => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 64 + 32 + 32 + 32 + 16 + 16);
                out.extend_from_slice(MSG_MAGIC);
                out.push(5u8);
                out.push(0u8);
                out.push(r.from_pos);
                for &(a, b) in &r.z_gf2_rl {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                for &(a, b) in &r.z_q1_1_rl {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                for &(a, b) in &r.z_q1_2_rl {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
                for &x in &r.t_gf2 {
                    out.extend_from_slice(&x.to_le_bytes());
                }
                for &x in &r.t_q1_1 {
                    out.extend_from_slice(&x.to_le_bytes());
                }
                for &x in &r.t_q1_2 {
                    out.extend_from_slice(&x.to_le_bytes());
                }
                out
            }
            TrioMsg::RangeLayer { from_pos, layer, payload } => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 4 + 4 + payload.len());
                out.extend_from_slice(MSG_MAGIC);
                out.push(6u8);
                out.push(0u8);
                out.push(*from_pos);
                out.extend_from_slice(&(*layer as u32).to_le_bytes());
                out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
                out.extend_from_slice(payload);
                out
            }
            TrioMsg::RangeOutputs { from_pos, payload } => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 4 + payload.len());
                out.extend_from_slice(MSG_MAGIC);
                out.push(7u8);
                out.push(0u8);
                out.push(*from_pos);
                out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
                out.extend_from_slice(payload);
                out
            }
            TrioMsg::RangeMacCommit { from_pos, commit } => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 32);
                out.extend_from_slice(MSG_MAGIC);
                out.push(8u8);
                out.push(0u8);
                out.push(*from_pos);
                out.extend_from_slice(commit);
                out
            }
            TrioMsg::RangeMacReveal { from_pos, sigma } => {
                let mut out = Vec::with_capacity(8 + 1 + 1 + 1 + 16);
                out.extend_from_slice(MSG_MAGIC);
                out.push(9u8);
                out.push(0u8);
                out.push(*from_pos);
                out.extend_from_slice(&sigma.to_le_bytes());
                out
            }
        }
    }

    /// Bounded binary wire decoder. Refuses trailing bytes, more triples or daBits than a run can
    /// have, a residue that is not below `Q1`, set padding bits, flags it does not know, and a
    /// reshare from `p` addressed to anyone but `p + 1`.
    pub fn from_wire_bytes(b: &[u8]) -> Result<Self, FlowError> {
        let mut cur = b;
        if &take_bytes::<8>(&mut cur)? != MSG_MAGIC {
            return Err(FlowError::MalformedWireBytes);
        }
        let tag = read_u8(&mut cur)?;
        let flags = read_u8(&mut cur)?;
        if tag != 2 && flags != 0 {
            return Err(FlowError::MalformedWireBytes);
        }
        let msg = match tag {
            1 => {
                let (from_pos, to_pos) = read_reshare_route(&mut cur)?;
                let mask_nonce = take_bytes::<32>(&mut cur)?;
                let mr_gf2 = [read_u128(&mut cur)?, read_u128(&mut cur)?];
                let mr1_q1 = [read_q1(&mut cur)?, read_q1(&mut cur)?];
                let n_triples = read_u32(&mut cur)? as usize;
                let c_bits_len = read_u32(&mut cur)? as usize;
                if n_triples > MAX_WIRE_TRIPLE_COUNT || c_bits_len != n_triples.div_ceil(8) {
                    return Err(FlowError::MalformedWireBytes);
                }
                let ma_bytes =
                    n_triples.checked_mul(16).ok_or(FlowError::MalformedWireBytes)?;
                let min_after_triples =
                    c_bits_len.checked_add(ma_bytes).and_then(|v| v.checked_add(8))
                        .ok_or(FlowError::MalformedWireBytes)?;
                if cur.len() < min_after_triples {
                    return Err(FlowError::MalformedWireBytes);
                }
                let c_slice = take_slice(&mut cur, c_bits_len)?;
                let rem = n_triples % 8;
                if rem != 0 {
                    let pad_mask = !((1u8 << rem) - 1);
                    if (c_slice[c_bits_len - 1] & pad_mask) != 0 {
                        return Err(FlowError::MalformedWireBytes);
                    }
                }
                let beaver_c_bits = c_slice.to_vec();
                let mut beaver_ma = Vec::with_capacity(n_triples);
                for _ in 0..n_triples {
                    beaver_ma.push(read_u128(&mut cur)?);
                }
                let n_dabits = read_u32(&mut cur)? as usize;
                let n_mb0 = read_u32(&mut cur)? as usize;
                if n_dabits != n_mb0 || n_dabits > MAX_WIRE_DABIT_COUNT {
                    return Err(FlowError::MalformedWireBytes);
                }
                let dabit_bytes =
                    n_dabits.checked_mul(24).ok_or(FlowError::MalformedWireBytes)?;
                if cur.len() != dabit_bytes {
                    return Err(FlowError::MalformedWireBytes);
                }
                let mut dabit_p1 = Vec::with_capacity(n_dabits);
                for _ in 0..n_dabits {
                    dabit_p1.push(read_q1(&mut cur)?);
                }
                let mut dabit_mb0 = Vec::with_capacity(n_dabits);
                for _ in 0..n_dabits {
                    let m0 = read_q1(&mut cur)?;
                    let m1 = read_q1(&mut cur)?;
                    dabit_mb0.push([m0, m1]);
                }
                TrioMsg::Round1(TrioRound1Msg {
                    from_pos,
                    to_pos,
                    mask_nonce,
                    beaver_c_bits,
                    beaver_ma,
                    mr_gf2,
                    dabit_p1,
                    dabit_mb0,
                    mr1_q1,
                })
            }
            2 => {
                if flags != FLAG_ROUND2_REDACTED && flags != FLAG_ROUND2_FULL_RESHARE {
                    return Err(FlowError::MalformedWireBytes);
                }
                let (from_pos, to_pos) = read_reshare_route(&mut cur)?;
                let coin_commit = take_bytes::<32>(&mut cur)?;
                if flags == FLAG_ROUND2_REDACTED {
                    TrioMsg::Round2(TrioRound2Msg {
                        from_pos,
                        to_pos,
                        dabit_p2: Vec::new(),
                        dabit_mx1: Vec::new(),
                        mr2_q1: [0; 2],
                        coin_commit,
                    })
                } else {
                    let mr2_q1 = [read_q1(&mut cur)?, read_q1(&mut cur)?];
                    let n_p2 = read_u32(&mut cur)? as usize;
                    let n_mx1 = read_u32(&mut cur)? as usize;
                    if n_p2 != n_mx1
                        || n_p2 > MAX_WIRE_DABIT_COUNT
                        || (n_p2 == 0 && mr2_q1 == [0; 2])
                    {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    let dabit_bytes =
                        n_p2.checked_mul(24).ok_or(FlowError::MalformedWireBytes)?;
                    if cur.len() != dabit_bytes {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    let mut dabit_p2 = Vec::with_capacity(n_p2);
                    for _ in 0..n_p2 {
                        dabit_p2.push(read_q1(&mut cur)?);
                    }
                    let mut dabit_mx1 = Vec::with_capacity(n_p2);
                    for _ in 0..n_p2 {
                        let m0 = read_q1(&mut cur)?;
                        let m1 = read_q1(&mut cur)?;
                        dabit_mx1.push([m0, m1]);
                    }
                    TrioMsg::Round2(TrioRound2Msg {
                        from_pos,
                        to_pos,
                        dabit_p2,
                        dabit_mx1,
                        mr2_q1,
                        coin_commit,
                    })
                }
            }
            3 => {
                let from_pos = read_pos(&mut cur)?;
                let coin = take_bytes::<32>(&mut cur)?;
                TrioMsg::Round3(TrioRound3Msg { from_pos, coin })
            }
            4 => {
                let from_pos = read_pos(&mut cur)?;
                let v_gf2_rl = [
                    (read_u128(&mut cur)?, read_u128(&mut cur)?),
                    (read_u128(&mut cur)?, read_u128(&mut cur)?),
                ];
                let v_q1_1_rl = [
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                ];
                let v_q1_2_rl = [
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                ];
                let sacrifice_commit = take_bytes::<32>(&mut cur)?;
                TrioMsg::Round4(TrioRound4Msg {
                    from_pos,
                    v_gf2_rl,
                    v_q1_1_rl,
                    v_q1_2_rl,
                    sacrifice_commit,
                })
            }
            5 => {
                let from_pos = read_pos(&mut cur)?;
                let z_gf2_rl = [
                    (read_u128(&mut cur)?, read_u128(&mut cur)?),
                    (read_u128(&mut cur)?, read_u128(&mut cur)?),
                ];
                let z_q1_1_rl = [
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                ];
                let z_q1_2_rl = [
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                    (read_q1(&mut cur)?, read_q1(&mut cur)?),
                ];
                let t_gf2 = [read_u128(&mut cur)?, read_u128(&mut cur)?];
                let t_q1_1 = [read_q1(&mut cur)?, read_q1(&mut cur)?];
                let t_q1_2 = [read_q1(&mut cur)?, read_q1(&mut cur)?];
                TrioMsg::Round5(TrioRound5Msg {
                    from_pos,
                    z_gf2_rl,
                    z_q1_1_rl,
                    z_q1_2_rl,
                    t_gf2,
                    t_q1_1,
                    t_q1_2,
                })
            }
            6 => {
                let from_pos = read_pos(&mut cur)?;
                let layer = read_u32(&mut cur)? as usize;
                let payload_len = read_u32(&mut cur)? as usize;
                if layer > MAX_WIRE_RANGE_LAYERS
                    || payload_len > MAX_WIRE_RANGE_PAYLOAD_BYTES
                    || cur.len() != payload_len
                {
                    return Err(FlowError::MalformedWireBytes);
                }
                let payload = take_slice(&mut cur, payload_len)?.to_vec();
                TrioMsg::RangeLayer { from_pos, layer, payload }
            }
            7 => {
                let from_pos = read_pos(&mut cur)?;
                let payload_len = read_u32(&mut cur)? as usize;
                if payload_len > MAX_WIRE_RANGE_OUTPUT_BYTES || cur.len() != payload_len {
                    return Err(FlowError::MalformedWireBytes);
                }
                let payload = take_slice(&mut cur, payload_len)?.to_vec();
                TrioMsg::RangeOutputs { from_pos, payload }
            }
            8 => {
                let from_pos = read_pos(&mut cur)?;
                let commit = take_bytes::<32>(&mut cur)?;
                TrioMsg::RangeMacCommit { from_pos, commit }
            }
            9 => {
                let from_pos = read_pos(&mut cur)?;
                let sigma = read_u128(&mut cur)?;
                TrioMsg::RangeMacReveal { from_pos, sigma }
            }
            _ => return Err(FlowError::MalformedWireBytes),
        };
        if !cur.is_empty() {
            return Err(FlowError::MalformedWireBytes);
        }
        Ok(msg)
    }
}

fn take_bytes<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], FlowError> {
    let (chunk, rest) = input.split_first_chunk::<N>().ok_or(FlowError::MalformedWireBytes)?;
    *input = rest;
    Ok(*chunk)
}

fn take_slice<'a>(input: &mut &'a [u8], len: usize) -> Result<&'a [u8], FlowError> {
    if input.len() < len {
        return Err(FlowError::MalformedWireBytes);
    }
    let (head, rest) = input.split_at(len);
    *input = rest;
    Ok(head)
}

fn read_u8(input: &mut &[u8]) -> Result<u8, FlowError> {
    Ok(take_bytes::<1>(input)?[0])
}

fn read_pos(input: &mut &[u8]) -> Result<u8, FlowError> {
    let p = read_u8(input)?;
    if p >= 3 {
        return Err(FlowError::MalformedWireBytes);
    }
    Ok(p)
}

/// Sender and addressee of a reshare: party `p` reshares to party `p + 1` and to no other.
fn read_reshare_route(input: &mut &[u8]) -> Result<(u8, u8), FlowError> {
    let from_pos = read_pos(input)?;
    let to_pos = read_pos(input)?;
    if to_pos != (from_pos + 1) % 3 {
        return Err(FlowError::MalformedWireBytes);
    }
    Ok((from_pos, to_pos))
}

fn read_u32(input: &mut &[u8]) -> Result<u32, FlowError> {
    Ok(u32::from_le_bytes(take_bytes::<4>(input)?))
}

fn read_u64(input: &mut &[u8]) -> Result<u64, FlowError> {
    Ok(u64::from_le_bytes(take_bytes::<8>(input)?))
}

fn read_q1(input: &mut &[u8]) -> Result<u64, FlowError> {
    let v = read_u64(input)?;
    if v >= Q1 {
        return Err(FlowError::NonCanonicalResidue);
    }
    Ok(v)
}

fn read_u128(input: &mut &[u8]) -> Result<u128, FlowError> {
    Ok(u128::from_le_bytes(take_bytes::<16>(input)?))
}

// ============================================================================
// 5b. Hybrid Post-Quantum Seat Identities & Authenticated Pairwise Seed Agreement
// ============================================================================

fn seat_id_signing_digest(
    seat: u16,
    ristretto_pk: &[u8; 32],
    mlkem_ek: &[u8; MLKEM768_EK_BYTES],
) -> [u8; 32] {
    hash_bytes(
        b"ssq/aurora-trio/id/v1",
        &[&seat.to_le_bytes(), ristretto_pk, mlkem_ek],
    )
}

/// Every key of both identities, the session and the ciphertext, each of fixed length: two seats
/// that hold different identities of one another sign and derive different things.
fn absorb_handshake(
    ts: &mut TurboShake256,
    lower: &TrioSeatPublic,
    higher: &TrioSeatPublic,
    session_ctx: &[u8; 32],
    mlkem_ct: &[u8; MLKEM768_CT_BYTES],
) {
    for id in [lower, higher] {
        ts.absorb(&id.seat.to_le_bytes())
            .absorb(&id.ed25519_vk)
            .absorb(&id.ristretto_pk)
            .absorb(&id.mlkem_ek);
    }
    ts.absorb(session_ctx).absorb(mlkem_ct);
}

fn handshake_signing_digest(
    lower: &TrioSeatPublic,
    higher: &TrioSeatPublic,
    session_ctx: &[u8; 32],
    mlkem_ct: &[u8; MLKEM768_CT_BYTES],
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/aurora-trio/kem-sig/v1");
    absorb_handshake(&mut ts, lower, higher, session_ctx, mlkem_ct);
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

fn derive_pairwise_seed(
    dh_bytes: &[u8; 32],
    mlkem_ss: &[u8; 32],
    lower: &TrioSeatPublic,
    higher: &TrioSeatPublic,
    session_ctx: &[u8; 32],
    mlkem_ct: &[u8; MLKEM768_CT_BYTES],
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/aurora-trio/pair-seed/v1").absorb(dh_bytes).absorb(mlkem_ss);
    absorb_handshake(&mut ts, lower, higher, session_ctx, mlkem_ct);
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Public dealerless trio identity for one committee seat:
/// seat index + Ristretto255 public point (32 B) + ML-KEM-768 encapsulation key (1,184 B)
/// + Ed25519 binding signature (64 B) over `("ssq/aurora-trio/id/v1", seat, ristretto_pk, mlkem_ek)`.
#[derive(Clone, PartialEq, Eq)]
pub struct TrioSeatPublic {
    seat: u16,
    ristretto_pk: [u8; 32],
    mlkem_ek: [u8; MLKEM768_EK_BYTES],
    ed25519_vk: [u8; 32],
    binding_sig: [u8; 64],
}

impl core::fmt::Debug for TrioSeatPublic {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TrioSeatPublic")
            .field("seat", &self.seat)
            .field("ed25519_vk", &self.ed25519_vk)
            .field("ristretto_pk", &self.ristretto_pk)
            .field("mlkem_ek_len", &self.mlkem_ek.len())
            .finish_non_exhaustive()
    }
}

impl TrioSeatPublic {
    pub const WIRE_BYTES: usize = 8 + 2 + 32 + MLKEM768_EK_BYTES + 32 + 64;

    pub fn seat(&self) -> u16 {
        self.seat
    }

    pub fn ed25519_vk(&self) -> &[u8; 32] {
        &self.ed25519_vk
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(PUB_MAGIC);
        out.extend_from_slice(&self.seat.to_le_bytes());
        out.extend_from_slice(&self.ristretto_pk);
        out.extend_from_slice(&self.mlkem_ek);
        out.extend_from_slice(&self.ed25519_vk);
        out.extend_from_slice(&self.binding_sig);
        out
    }

    fn verify_crypto(&self) -> Option<RistrettoPoint> {
        let pt = CompressedRistretto(self.ristretto_pk).decompress()?;
        if pt == RistrettoPoint::default() || pt.compress().to_bytes() != self.ristretto_pk {
            return None;
        }
        let ek = kem::MlKem768PublicKey::from(self.mlkem_ek);
        if !kem::validate_public_key(&ek) {
            return None;
        }
        let vk = VerifyingKey::from_bytes(&self.ed25519_vk).ok()?;
        let sig = Signature::from_bytes(&self.binding_sig);
        let digest = seat_id_signing_digest(self.seat, &self.ristretto_pk, &self.mlkem_ek);
        vk.verify_strict(&digest, &sig).ok()?;
        Some(pt)
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::WIRE_BYTES || &b[0..8] != PUB_MAGIC {
            return None;
        }
        let seat = u16::from_le_bytes(b[8..10].try_into().ok()?);
        let ristretto_pk: [u8; 32] = b[10..42].try_into().ok()?;
        let mlkem_ek: [u8; MLKEM768_EK_BYTES] = b[42..42 + MLKEM768_EK_BYTES].try_into().ok()?;
        let vk_off = 42 + MLKEM768_EK_BYTES;
        let ed25519_vk: [u8; 32] = b[vk_off..vk_off + 32].try_into().ok()?;
        let binding_sig: [u8; 64] = b[vk_off + 32..vk_off + 96].try_into().ok()?;
        let candidate = Self { seat, ristretto_pk, mlkem_ek, ed25519_vk, binding_sig };
        candidate.verify_crypto()?;
        Some(candidate)
    }

    pub fn verify_owner(&self, expected_seat: u16, expected_ed25519_vk: &[u8; 32]) -> bool {
        self.seat == expected_seat
            && &self.ed25519_vk == expected_ed25519_vk
            && self.verify_crypto().is_some()
    }
}

/// Private dealerless trio identity for one committee seat (`Zeroize` on drop, redacted `Debug`, mode `0600` on disk).
pub struct TrioSeatSecret {
    public: TrioSeatPublic,
    ed25519_sk: Zeroizing<[u8; 32]>,
    ristretto_sk: Zeroizing<Scalar>,
    mlkem_coins: Zeroizing<[u8; MLKEM768_KEYGEN_SEED_BYTES]>,
    mlkem_dk: kem::MlKem768PrivateKey,
}

impl core::fmt::Debug for TrioSeatSecret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TrioSeatSecret")
            .field("seat", &self.public.seat)
            .field("ed25519_vk", &self.public.ed25519_vk)
            .finish_non_exhaustive()
    }
}

impl Drop for TrioSeatSecret {
    fn drop(&mut self) {
        self.ristretto_sk.zeroize();
        self.ed25519_sk.zeroize();
        self.mlkem_coins.zeroize();
    }
}

impl TrioSeatSecret {
    /// Generate a fresh seat identity from OS randomness (`dsig_field::rng::XofRng::from_os()`),
    /// binding it with an Ed25519 signature from `ed25519_signing_key_bytes`. Zero dealer!
    pub fn generate_os(
        seat: u16,
        ed25519_signing_key_bytes: &[u8; 32],
    ) -> Result<(Self, TrioSeatPublic), FlowError> {
        let mut rng = XofRng::from_os().map_err(|_| FlowError::InvalidParameters)?;
        let mut wide = Zeroizing::new([0u8; 64]);
        let ristretto_sk = Zeroizing::new(loop {
            rng.fill(&mut *wide);
            let s = Scalar::from_bytes_mod_order_wide(&wide);
            if s != Scalar::ZERO {
                break s;
            }
        });
        let ristretto_pt = *ristretto_sk * RISTRETTO_BASEPOINT_POINT;
        if ristretto_pt == RistrettoPoint::default() {
            return Err(FlowError::InvalidParameters);
        }
        let ristretto_pk = ristretto_pt.compress().to_bytes();

        let mut mlkem_coins = Zeroizing::new([0u8; MLKEM768_KEYGEN_SEED_BYTES]);
        rng.fill(&mut *mlkem_coins);
        let (mlkem_dk, mlkem_pk) = kem::generate_key_pair(*mlkem_coins).into_parts();
        if !kem::validate_public_key(&mlkem_pk) {
            return Err(FlowError::InvalidParameters);
        }
        let mlkem_ek = *mlkem_pk.as_slice();

        let ed25519_sk = Zeroizing::new(*ed25519_signing_key_bytes);
        let signing_key = SigningKey::from_bytes(&ed25519_sk);
        let ed25519_vk = signing_key.verifying_key().to_bytes();
        let digest = seat_id_signing_digest(seat, &ristretto_pk, &mlkem_ek);
        let binding_sig = signing_key.sign(&digest).to_bytes();

        let public = TrioSeatPublic { seat, ristretto_pk, mlkem_ek, ed25519_vk, binding_sig };
        let secret = Self {
            public: public.clone(),
            ed25519_sk,
            ristretto_sk,
            mlkem_coins,
            mlkem_dk,
        };
        Ok((secret, public))
    }

    pub fn seat(&self) -> u16 {
        self.public.seat
    }

    pub fn public(&self) -> &TrioSeatPublic {
        &self.public
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SECRET_WIRE_BYTES);
        out.extend_from_slice(SEC_MAGIC);
        out.extend_from_slice(&self.public.to_bytes());
        out.extend_from_slice(&*self.ed25519_sk);
        let r_bytes = Zeroizing::new(self.ristretto_sk.to_bytes());
        out.extend_from_slice(&*r_bytes);
        out.extend_from_slice(&*self.mlkem_coins);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != SECRET_WIRE_BYTES || &b[0..8] != SEC_MAGIC {
            return None;
        }
        let pub_end = 8 + TrioSeatPublic::WIRE_BYTES;
        let public = TrioSeatPublic::from_bytes(&b[8..pub_end])?;
        let ed25519_sk = Zeroizing::new(b[pub_end..pub_end + 32].try_into().ok()?);
        let signing_key = SigningKey::from_bytes(&ed25519_sk);
        if signing_key.verifying_key().to_bytes() != public.ed25519_vk {
            return None;
        }
        let r_bytes = Zeroizing::new(b[pub_end + 32..pub_end + 64].try_into().ok()?);
        let ristretto_sk = Zeroizing::new(Option::<Scalar>::from(Scalar::from_canonical_bytes(*r_bytes))?);
        if *ristretto_sk == Scalar::ZERO {
            return None;
        }
        let r_pt = *ristretto_sk * RISTRETTO_BASEPOINT_POINT;
        if r_pt == RistrettoPoint::default() || r_pt.compress().to_bytes() != public.ristretto_pk {
            return None;
        }
        let mlkem_coins = Zeroizing::new(
            b[pub_end + 64..pub_end + 64 + MLKEM768_KEYGEN_SEED_BYTES].try_into().ok()?,
        );
        let (mlkem_dk, mlkem_pk) = kem::generate_key_pair(*mlkem_coins).into_parts();
        if mlkem_pk.as_slice() != &public.mlkem_ek {
            return None;
        }
        Some(Self { public, ed25519_sk, ristretto_sk, mlkem_coins, mlkem_dk })
    }

    /// Directed hybrid Ristretto255 DH + ML-KEM-768 encapsulation from `lower` (`self.seat() < peer.seat()`)
    /// to `higher` (`peer`), bound to `session_ctx: &[u8; 32]` (e.g. `zero_leak_context`) and signed by `self`'s Ed25519 key.
    /// Returns `(pairwise_seed_32, handshake_packet_bytes)`.
    pub fn encapsulate_pair_seed(
        &self,
        peer: &TrioSeatPublic,
        session_ctx: &[u8; 32],
    ) -> Result<([u8; 32], Vec<u8>), FlowError> {
        if self.seat() >= peer.seat() {
            return Err(FlowError::InvalidParameters);
        }
        let peer_pt = peer.verify_crypto().ok_or(FlowError::InvalidShareSignature(peer.seat))?;
        let dh_pt = Zeroizing::new(*self.ristretto_sk * peer_pt);
        if *dh_pt == RistrettoPoint::default() {
            return Err(FlowError::InvalidParameters);
        }
        let dh_bytes = Zeroizing::new(dh_pt.compress().to_bytes());

        let mut kem_coins = Zeroizing::new([0u8; 32]);
        XofRng::from_os().map_err(|_| FlowError::InvalidParameters)?.fill(&mut *kem_coins);
        let peer_ek = kem::MlKem768PublicKey::from(peer.mlkem_ek);
        let (ct, mlkem_ss) = kem::encapsulate(&peer_ek, *kem_coins);
        let mlkem_ss = Zeroizing::new(mlkem_ss);
        let ct_bytes: &[u8; MLKEM768_CT_BYTES] = ct.as_slice();

        let sig_digest = handshake_signing_digest(&self.public, peer, session_ctx, ct_bytes);
        let signing_key = SigningKey::from_bytes(&self.ed25519_sk);
        let sig_bytes = signing_key.sign(&sig_digest).to_bytes();

        let mut pkt = Vec::with_capacity(HANDSHAKE_PACKET_BYTES);
        pkt.extend_from_slice(KEM_MAGIC);
        pkt.extend_from_slice(&self.public.seat.to_le_bytes());
        pkt.extend_from_slice(&peer.seat.to_le_bytes());
        pkt.extend_from_slice(session_ctx);
        pkt.extend_from_slice(ct_bytes);
        pkt.extend_from_slice(&sig_bytes);

        let seed =
            derive_pairwise_seed(&dh_bytes, &mlkem_ss, &self.public, peer, session_ctx, ct_bytes);
        Ok((seed, pkt))
    }

    /// Higher seat (`self.seat() > peer.seat()`) verifies `peer`'s Ed25519 signature on `handshake_packet_bytes`,
    /// computes Ristretto255 DH + ML-KEM-768 decapsulation, and derives the identical 32-byte `pairwise_seed`.
    pub fn decapsulate_pair_seed(
        &self,
        peer: &TrioSeatPublic,
        session_ctx: &[u8; 32],
        handshake_packet_bytes: &[u8],
    ) -> Result<[u8; 32], FlowError> {
        if self.seat() <= peer.seat() {
            return Err(FlowError::InvalidParameters);
        }
        if handshake_packet_bytes.len() != HANDSHAKE_PACKET_BYTES
            || &handshake_packet_bytes[0..8] != KEM_MAGIC
        {
            return Err(FlowError::MalformedWireBytes);
        }
        let pkt_lower = u16::from_le_bytes(
            handshake_packet_bytes[8..10].try_into().map_err(|_| FlowError::MalformedWireBytes)?,
        );
        let pkt_higher = u16::from_le_bytes(
            handshake_packet_bytes[10..12].try_into().map_err(|_| FlowError::MalformedWireBytes)?,
        );
        let pkt_ctx: &[u8; 32] = handshake_packet_bytes[12..44]
            .try_into()
            .map_err(|_| FlowError::MalformedWireBytes)?;
        if pkt_lower != peer.seat || pkt_higher != self.public.seat || pkt_ctx != session_ctx {
            return Err(FlowError::MalformedWireBytes);
        }
        let ct_bytes: &[u8; MLKEM768_CT_BYTES] = handshake_packet_bytes
            [44..44 + MLKEM768_CT_BYTES]
            .try_into()
            .map_err(|_| FlowError::MalformedWireBytes)?;
        let sig_bytes: &[u8; 64] = handshake_packet_bytes
            [44 + MLKEM768_CT_BYTES..44 + MLKEM768_CT_BYTES + 64]
            .try_into()
            .map_err(|_| FlowError::MalformedWireBytes)?;

        // Verify peer public key binding AND Ed25519 handshake signature BEFORE decapsulating.
        let peer_pt = peer.verify_crypto().ok_or(FlowError::InvalidShareSignature(peer.seat))?;
        let peer_vk = VerifyingKey::from_bytes(&peer.ed25519_vk)
            .map_err(|_| FlowError::InvalidShareSignature(peer.seat))?;
        let sig_digest = handshake_signing_digest(peer, &self.public, session_ctx, ct_bytes);
        let sig = Signature::from_bytes(sig_bytes);
        peer_vk
            .verify_strict(&sig_digest, &sig)
            .map_err(|_| FlowError::InvalidShareSignature(peer.seat))?;

        let dh_pt = Zeroizing::new(*self.ristretto_sk * peer_pt);
        if *dh_pt == RistrettoPoint::default() {
            return Err(FlowError::InvalidParameters);
        }
        let dh_bytes = Zeroizing::new(dh_pt.compress().to_bytes());

        let ct = kem::MlKem768Ciphertext::from(*ct_bytes);
        let mlkem_ss = Zeroizing::new(kem::decapsulate(&self.mlkem_dk, &ct));

        Ok(derive_pairwise_seed(&dh_bytes, &mlkem_ss, peer, &self.public, session_ctx, ct_bytes))
    }
}

/// Output of one step of [`DealerlessTrioParty::step`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrioStep {
    /// Emit this message to peers and continue.
    Send(TrioMsg),
    /// Protocol verified and complete: exact serialized `ZLSTK001` `ZeroLeakSeatStock` bytes.
    Finished(Vec<u8>),
}

// ============================================================================
// 6. Isolated 3-Party RSS State Machine (`DealerlessTrioParty`)
// ============================================================================

#[inline]
fn local_mul_gf2(u: (bool, bool), v: (bool, bool), pad: (bool, bool)) -> bool {
    (u.0 & v.0) ^ (u.0 & v.1) ^ (u.1 & v.0) ^ pad.0 ^ pad.1
}

#[inline]
fn local_mul_gf128_bool(u: (u128, u128), v: (bool, bool), pad: (u128, u128)) -> u128 {
    let t0 = if v.0 { u.0 } else { 0 };
    let t1 = if v.1 { u.0 } else { 0 };
    let t2 = if v.0 { u.1 } else { 0 };
    t0 ^ t1 ^ t2 ^ pad.0 ^ pad.1
}

#[inline]
fn local_mul_gf128_full(u: (u128, u128), v: (u128, u128), pad: (u128, u128)) -> u128 {
    gf128_mul(u.0, v.0) ^ gf128_mul(u.0, v.1) ^ gf128_mul(u.1, v.0) ^ pad.0 ^ pad.1
}

#[inline]
fn local_mul_q1(u: (u64, u64), v: (u64, u64), pad: (u64, u64)) -> u64 {
    let p0 = mul_mod(u.0, v.0, Q1);
    let p1 = mul_mod(u.0, v.1, Q1);
    let p2 = mul_mod(u.1, v.0, Q1);
    let sum = add_mod(add_mod(p0, p1, Q1), p2, Q1);
    add_mod(sum, sub_mod(pad.0, pad.1, Q1), Q1)
}

#[inline]
fn local_mul_q1_nopad(u: (u64, u64), v: (u64, u64)) -> u64 {
    let p0 = mul_mod(u.0, v.0, Q1);
    let p1 = mul_mod(u.0, v.1, Q1);
    let p2 = mul_mod(u.1, v.0, Q1);
    add_mod(add_mod(p0, p1, Q1), p2, Q1)
}

fn verify_rss_open_u128(rl: [(u128, u128); 3]) -> Result<u128, FlowError> {
    if rl[0].0 != rl[1].1 || rl[1].0 != rl[2].1 || rl[2].0 != rl[0].1 {
        return Err(FlowError::InconsistentShareCodeword);
    }
    Ok(rl[0].0 ^ rl[1].0 ^ rl[2].0)
}

fn verify_rss_open_q1(rl: [(u64, u64); 3]) -> Result<u64, FlowError> {
    for &(r, l) in &rl {
        if r >= Q1 || l >= Q1 {
            return Err(FlowError::NonCanonicalResidue);
        }
    }
    if rl[0].0 != rl[1].1 || rl[1].0 != rl[2].1 || rl[2].0 != rl[0].1 {
        return Err(FlowError::InconsistentShareCodeword);
    }
    Ok(add_mod(add_mod(rl[0].0, rl[1].0, Q1), rl[2].0, Q1))
}

fn sacrifice_commit_digest(
    pos: u8,
    t_gf2: &[u128; 2],
    t_q1_1: &[u64; 2],
    t_q1_2: &[u64; 2],
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/aurora-trio/sac-commit/v1")
        .absorb(&[pos])
        .absorb(&t_gf2[0].to_le_bytes())
        .absorb(&t_gf2[1].to_le_bytes())
        .absorb(&t_q1_1[0].to_le_bytes())
        .absorb(&t_q1_1[1].to_le_bytes())
        .absorb(&t_q1_2[0].to_le_bytes())
        .absorb(&t_q1_2[1].to_le_bytes());
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

enum PartyPhase {
    Init,
    AwaitRound1,
    AwaitRound2,
    AwaitRound3,
    AwaitRound4,
    AwaitRound5,
    RangeLayers(Box<RangeEvalState>),
    RangeAwaitOutputs(Box<RangeEvalState>),
    RangeAwaitMacCommits(Box<RangeEvalState>),
    RangeAwaitMacReveals(Box<RangeEvalState>),
    Done,
}

/// One isolated party in the zero-dealer 3-party `(1, 3)` RSS preprocessing protocol.
/// Holds ONLY its own two pairwise seeds `(seed_right, seed_left)` (never the 3rd pair's seed!).
/// `Debug` is redacted and all secret material is zeroized on drop.
pub struct DealerlessTrioParty {
    seat: u16,
    roster: [u16; 3],
    pos: usize,
    cfg: DealerlessTrioConfig,
    seed_right: Zeroizing<[u8; 32]>,
    seed_left: Zeroizing<[u8; 32]>,
    phase: PartyPhase,
    n_cand: usize,
    n_range_and: usize,
    n_triples: usize,
    n_dabits: usize,
    // Global RSS keys `(right, left)`
    delta_rl: (u128, u128),
    alpha_rl: [(u64, u64); 2],
    // GF(2) Beaver triple RSS shares `(right, left)`
    beav_a_rl: Vec<(bool, bool)>,
    beav_b_rl: Vec<(bool, bool)>,
    beav_c_rl: Vec<(bool, bool)>,
    beav_ma_rl: Vec<(u128, u128)>,
    r_gf2_rl: [(u128, u128); 2],
    mr_gf2_rl: [(u128, u128); 2],
    // daBit RSS shares `(right, left)`
    dabit_bit_rl: Vec<(bool, bool)>,
    dabit_b0_rl: Vec<(u64, u64)>,
    dabit_b1_rl: Vec<(u64, u64)>,
    dabit_b2_rl: Vec<(u64, u64)>,
    dabit_p1_rl: Vec<(u64, u64)>,
    dabit_mb0_rl: Vec<[(u64, u64); 2]>,
    dabit_x1_rl: Vec<(u64, u64)>,
    dabit_p2_rl: Vec<(u64, u64)>,
    dabit_mx1_rl: Vec<[(u64, u64); 2]>,
    r1_q1_rl: [(u64, u64); 2],
    mr1_q1_rl: [(u64, u64); 2],
    r2_q1_rl: [(u64, u64); 2],
    mr2_q1_rl: [(u64, u64); 2],
    // Active-check transient values
    own_coin: Zeroizing<[u8; 32]>,
    coin_commits: [[u8; 32]; 3],
    seed_chk: [u8; 32],
    m_agg_gf2_rl: [(u128, u128); 2],
    m_agg_q1_1_rl: [(u64, u64); 2],
    m_agg_q1_2_rl: [(u64, u64); 2],
    own_t_gf2: [u128; 2],
    own_t_q1_1: [u64; 2],
    own_t_q1_2: [u64; 2],
    sac_commits: [[u8; 32]; 3],
    // Verified re-randomized additive shares ready for range-check & ZLSTK001 assembly
    delta_add: u128,
    alpha_add: [u64; 2],
    verified_dabits: Vec<DaBitShare>,
    verified_p1_triples: Vec<BeaverTripleShare>,
    verified_p2_triples: Vec<BeaverTripleShare>,
    verified_range_triples: Vec<BeaverTripleShare>,
}

impl core::fmt::Debug for DealerlessTrioParty {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DealerlessTrioParty")
            .field("seat", &self.seat)
            .field("roster", &self.roster)
            .field("pos", &self.pos)
            .field("cfg", &self.cfg)
            .finish_non_exhaustive()
    }
}

impl Drop for DealerlessTrioParty {
    fn drop(&mut self) {
        self.delta_rl.0.zeroize();
        self.delta_rl.1.zeroize();
        for a in &mut self.alpha_rl {
            a.0.zeroize();
            a.1.zeroize();
        }
        self.beav_a_rl.clear();
        self.beav_b_rl.clear();
        self.beav_c_rl.clear();
        for m in &mut self.beav_ma_rl {
            m.0.zeroize();
            m.1.zeroize();
        }
        self.beav_ma_rl.clear();
        for x in &mut self.r_gf2_rl {
            x.0.zeroize();
            x.1.zeroize();
        }
        for x in &mut self.mr_gf2_rl {
            x.0.zeroize();
            x.1.zeroize();
        }
        for p in &mut self.dabit_p1_rl {
            p.0.zeroize();
            p.1.zeroize();
        }
        for m in &mut self.dabit_mb0_rl {
            for k in m {
                k.0.zeroize();
                k.1.zeroize();
            }
        }
        self.dabit_mb0_rl.clear();
        for p in &mut self.dabit_p2_rl {
            p.0.zeroize();
            p.1.zeroize();
        }
        for m in &mut self.dabit_mx1_rl {
            for k in m {
                k.0.zeroize();
                k.1.zeroize();
            }
        }
        self.dabit_mx1_rl.clear();
        for x in &mut self.dabit_x1_rl {
            x.0.zeroize();
            x.1.zeroize();
        }
        for arr in [&mut self.r1_q1_rl, &mut self.mr1_q1_rl, &mut self.r2_q1_rl, &mut self.mr2_q1_rl,
                    &mut self.m_agg_q1_1_rl, &mut self.m_agg_q1_2_rl] {
            for x in arr {
                x.0.zeroize();
                x.1.zeroize();
            }
        }
        for x in &mut self.m_agg_gf2_rl {
            x.0.zeroize();
            x.1.zeroize();
        }
        self.own_t_gf2.zeroize();
        self.own_t_q1_1.zeroize();
        self.own_t_q1_2.zeroize();
        self.delta_add.zeroize();
        self.alpha_add.zeroize();
        for d in &mut self.verified_dabits {
            d.bit.share = false;
            d.bit.mac.zeroize();
            d.q1_share.zeroize();
            d.q1_mac.zeroize();
        }
        self.verified_dabits.clear();
        for ts in [&mut self.verified_p1_triples, &mut self.verified_p2_triples, &mut self.verified_range_triples] {
            for t in ts.iter_mut() {
                t.a.share = false;
                t.a.mac.zeroize();
                t.b.share = false;
                t.b.mac.zeroize();
                t.c.share = false;
                t.c.mac.zeroize();
            }
            ts.clear();
        }
    }
}

impl DealerlessTrioParty {
    /// Initialize one isolated party with the production 48-order triple budget
    /// (`MAX_PHASE1_AND_GATES = 34_000`, `MAX_PHASE2_AND_GATES = 42_000`, `slot_idx = 0`, `reserve = false`).
    /// Accepts ONLY this party's two pairwise seeds `(seed_right, seed_left)`.
    pub fn new(
        seat: u16,
        roster: [u16; 3],
        seed_right: [u8; 32],
        seed_left: [u8; 32],
    ) -> Result<Self, FlowError> {
        Self::new_with_config(
            seat,
            roster,
            seed_right,
            seed_left,
            DealerlessTrioConfig::production(0, false),
        )
    }

    /// Initialize one isolated party with explicit [`DealerlessTrioConfig`].
    /// Accepts ONLY this party's two pairwise seeds `(seed_right, seed_left)`.
    pub fn new_with_config(
        seat: u16,
        roster: [u16; 3],
        seed_right: [u8; 32],
        seed_left: [u8; 32],
        cfg: DealerlessTrioConfig,
    ) -> Result<Self, FlowError> {
        if !(roster[0] < roster[1] && roster[1] < roster[2])
            || seed_right == seed_left
            || cfg.n_and_p1 > MAX_PHASE1_AND_GATES * 2
            || cfg.n_and_p2 > MAX_PHASE2_AND_GATES * 2
        {
            return Err(FlowError::InvalidParameters);
        }
        let pos = roster.iter().position(|&s| s == seat).ok_or(FlowError::InvalidParameters)?;
        let term_count = if cfg.reserve { 5 } else { 4 };
        let n_cand = GAP_COUNT + term_count + EXTRA_MASK_CANDIDATES;
        let range_circ = LtQ1Circuit::build(n_cand);
        let n_range_and = range_circ.n_and;
        let n_triples = cfg.n_and_p1 + cfg.n_and_p2 + n_range_and;
        let n_dabits = GAP_COUNT + n_cand * 61;
        Ok(Self {
            seat,
            roster,
            pos,
            cfg,
            seed_right: Zeroizing::new(seed_right),
            seed_left: Zeroizing::new(seed_left),
            phase: PartyPhase::Init,
            n_cand,
            n_range_and,
            n_triples,
            n_dabits,
            delta_rl: (0, 0),
            alpha_rl: [(0, 0); 2],
            beav_a_rl: Vec::new(),
            beav_b_rl: Vec::new(),
            beav_c_rl: Vec::new(),
            beav_ma_rl: Vec::new(),
            r_gf2_rl: [(0, 0); 2],
            mr_gf2_rl: [(0, 0); 2],
            dabit_bit_rl: Vec::new(),
            dabit_b0_rl: Vec::new(),
            dabit_b1_rl: Vec::new(),
            dabit_b2_rl: Vec::new(),
            dabit_p1_rl: Vec::new(),
            dabit_mb0_rl: Vec::new(),
            dabit_x1_rl: Vec::new(),
            dabit_p2_rl: Vec::new(),
            dabit_mx1_rl: Vec::new(),
            r1_q1_rl: [(0, 0); 2],
            mr1_q1_rl: [(0, 0); 2],
            r2_q1_rl: [(0, 0); 2],
            mr2_q1_rl: [(0, 0); 2],
            own_coin: Zeroizing::new([0u8; 32]),
            coin_commits: [[0u8; 32]; 3],
            seed_chk: [0u8; 32],
            m_agg_gf2_rl: [(0, 0); 2],
            m_agg_q1_1_rl: [(0, 0); 2],
            m_agg_q1_2_rl: [(0, 0); 2],
            own_t_gf2: [0; 2],
            own_t_q1_1: [0; 2],
            own_t_q1_2: [0; 2],
            sac_commits: [[0u8; 32]; 3],
            delta_add: 0,
            alpha_add: [0; 2],
            verified_dabits: Vec::new(),
            verified_p1_triples: Vec::new(),
            verified_p2_triples: Vec::new(),
            verified_range_triples: Vec::new(),
        })
    }

    pub fn seat(&self) -> u16 {
        self.seat
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    fn pair_xof(&self, is_right: bool, tag: &[u8]) -> PairXof {
        self.pair_xof_for(is_right, tag, &[])
    }

    /// The stream that hides a reshare between its two ends: the sender draws it from its right
    /// pair and the addressee from its left, which is the same pair. No third party holds that
    /// seed. The nonce keeps a second run of the same seeds from hiding other values under the
    /// same stream, whose difference would then be read off the two reshares.
    fn reshare_mask(&self, sending: bool, tag: &[u8], nonce: &[u8; 32]) -> PairXof {
        self.pair_xof_for(sending, tag, nonce)
    }

    fn pair_xof_for(&self, is_right: bool, tag: &[u8], nonce: &[u8]) -> PairXof {
        let (a_idx, b_idx, seed) = if is_right {
            (self.pos, (self.pos + 1) % 3, &*self.seed_right)
        } else {
            ((self.pos + 2) % 3, self.pos, &*self.seed_left)
        };
        let mut hdr = [0u8; 2 + 2 + 6 + 4 + 1 + 4 + 4];
        hdr[0..2].copy_from_slice(&(a_idx as u16).to_le_bytes());
        hdr[2..4].copy_from_slice(&(b_idx as u16).to_le_bytes());
        hdr[4..6].copy_from_slice(&self.roster[0].to_le_bytes());
        hdr[6..8].copy_from_slice(&self.roster[1].to_le_bytes());
        hdr[8..10].copy_from_slice(&self.roster[2].to_le_bytes());
        hdr[10..14].copy_from_slice(&self.cfg.slot_idx.to_le_bytes());
        hdr[14] = u8::from(self.cfg.reserve);
        hdr[15..19].copy_from_slice(&(self.cfg.n_and_p1 as u32).to_le_bytes());
        hdr[19..23].copy_from_slice(&(self.cfg.n_and_p2 as u32).to_le_bytes());
        PairXof::new(&[b"ssq/aurora-trio/pair/v1", tag, seed, &hdr, nonce])
    }

    /// Round 1: expand pairwise RSS inputs from `(seed_right, seed_left)` ONLY and emit the
    /// Round-1 reshare (`c_i`, `m_{a, i}`, `P_{1, d}`, `M_{B0, d}`) to party `(pos + 1) % 3`.
    pub fn round1_commit_and_reshare(&mut self) -> Result<TrioRound1Msg, FlowError> {
        if !matches!(self.phase, PartyPhase::Init) {
            return Err(FlowError::InvalidParameters);
        }
        let mut xr = self.pair_xof(true, b"r1-inputs");
        let mut xl = self.pair_xof(false, b"r1-inputs");
        let mut pr = self.pair_xof(true, b"r1-pads");
        let mut pl = self.pair_xof(false, b"r1-pads");

        self.delta_rl = (xr.next_u128(), xl.next_u128());
        self.alpha_rl = [
            (xr.next_q1(), xl.next_q1()),
            (xr.next_q1(), xl.next_q1()),
        ];

        // GF(2) Beaver triple inputs `(a, b)` + local RSS multiplication for `c = a & b` and `m_a = Δ·a`.
        let ar = xr.next_bits(self.n_triples);
        let al = xl.next_bits(self.n_triples);
        let br = xr.next_bits(self.n_triples);
        let bl = xl.next_bits(self.n_triples);
        let pad_cr = pr.next_bits(self.n_triples);
        let pad_cl = pl.next_bits(self.n_triples);

        self.beav_a_rl = ar.into_iter().zip(al).collect();
        self.beav_b_rl = br.into_iter().zip(bl).collect();
        self.beav_c_rl = Vec::with_capacity(self.n_triples);
        self.beav_ma_rl = Vec::with_capacity(self.n_triples);

        let mut c_right_bits = Vec::with_capacity(self.n_triples);
        let mut ma_right = Vec::with_capacity(self.n_triples);
        for i in 0..self.n_triples {
            let c_r = local_mul_gf2(self.beav_a_rl[i], self.beav_b_rl[i], (pad_cr[i], pad_cl[i]));
            c_right_bits.push(c_r);
            self.beav_c_rl.push((c_r, false));
            let ma_r = local_mul_gf128_bool(
                self.delta_rl,
                self.beav_a_rl[i],
                (pr.next_u128(), pl.next_u128()),
            );
            ma_right.push(ma_r);
            self.beav_ma_rl.push((ma_r, 0));
        }

        // Two random GF(2^128) masks `r_gf2[0..2]` and their MACs `m_{r_gf2} = Δ · r_gf2`.
        let mut mr_gf2 = [0u128; 2];
        for j in 0..2 {
            self.r_gf2_rl[j] = (xr.next_u128(), xl.next_u128());
            let mr = local_mul_gf128_full(
                self.delta_rl,
                self.r_gf2_rl[j],
                (pr.next_u128(), pl.next_u128()),
            );
            mr_gf2[j] = mr;
            self.mr_gf2_rl[j] = (mr, 0);
        }

        // daBit inputs `(b_01, b_12, b_20)` lifted to `(B0, B1, B2)` in `𝔽_{Q1}` + Step 1 `P1 = B0 * B1`.
        let dbr = xr.next_bits(self.n_dabits);
        let dbl = xl.next_bits(self.n_dabits);
        self.dabit_bit_rl = dbr.into_iter().zip(dbl).collect();
        self.dabit_b0_rl = Vec::with_capacity(self.n_dabits);
        self.dabit_b1_rl = Vec::with_capacity(self.n_dabits);
        self.dabit_b2_rl = Vec::with_capacity(self.n_dabits);
        self.dabit_p1_rl = Vec::with_capacity(self.n_dabits);
        self.dabit_mb0_rl = Vec::with_capacity(self.n_dabits);

        let mut p1_right = Vec::with_capacity(self.n_dabits);
        let mut mb0_right = Vec::with_capacity(self.n_dabits);
        for d in 0..self.n_dabits {
            let (br_d, bl_d) = self.dabit_bit_rl[d];
            let b0 = match self.pos {
                0 => (u64::from(br_d), 0),
                1 => (0, u64::from(bl_d)),
                _ => (0, 0),
            };
            let b1 = match self.pos {
                0 => (0, 0),
                1 => (u64::from(br_d), 0),
                _ => (0, u64::from(bl_d)),
            };
            let b2 = match self.pos {
                0 => (0, u64::from(bl_d)),
                1 => (0, 0),
                _ => (u64::from(br_d), 0),
            };
            self.dabit_b0_rl.push(b0);
            self.dabit_b1_rl.push(b1);
            self.dabit_b2_rl.push(b2);
            let p1 = local_mul_q1(b0, b1, (pr.next_q1(), pl.next_q1()));
            p1_right.push(p1);
            self.dabit_p1_rl.push((p1, 0));
            let m0 = local_mul_q1(self.alpha_rl[0], b0, (pr.next_q1(), pl.next_q1()));
            let m1 = local_mul_q1(self.alpha_rl[1], b0, (pr.next_q1(), pl.next_q1()));
            mb0_right.push([m0, m1]);
            self.dabit_mb0_rl.push([(m0, 0), (m1, 0)]);
        }

        // Step-1 `𝔽_{Q1}` independent random masks `r1_q1[0..2]` and their MACs (for full `Q1^-2` soundness).
        let mut mr1_q1 = [0u64; 2];
        for k in 0..2 {
            self.r1_q1_rl[k] = (xr.next_q1(), xl.next_q1());
            let mr = local_mul_q1(self.alpha_rl[k], self.r1_q1_rl[k], (pr.next_q1(), pl.next_q1()));
            mr1_q1[k] = mr;
            self.mr1_q1_rl[k] = (mr, 0);
        }

        // Hide the reshare from everyone but party `pos + 1`, whoever carries it there.
        let mut mask_nonce = [0u8; 32];
        XofRng::from_os().map_err(|_| FlowError::InvalidParameters)?.fill(&mut mask_nonce);
        let mut wm = self.reshare_mask(true, b"r1-wire", &mask_nonce);
        for (c, m) in c_right_bits.iter_mut().zip(wm.next_bits(self.n_triples)) {
            *c ^= m;
        }
        for ma in &mut ma_right {
            *ma ^= wm.next_u128();
        }
        for m in &mut mr_gf2 {
            *m ^= wm.next_u128();
        }
        for m in &mut mr1_q1 {
            *m = add_mod(*m, wm.next_q1(), Q1);
        }
        for (p1, mb0) in p1_right.iter_mut().zip(&mut mb0_right) {
            *p1 = add_mod(*p1, wm.next_q1(), Q1);
            mb0[0] = add_mod(mb0[0], wm.next_q1(), Q1);
            mb0[1] = add_mod(mb0[1], wm.next_q1(), Q1);
        }

        self.phase = PartyPhase::AwaitRound1;
        Ok(TrioRound1Msg {
            from_pos: self.pos as u8,
            to_pos: ((self.pos + 1) % 3) as u8,
            mask_nonce,
            beaver_c_bits: pack_bits(&c_right_bits),
            beaver_ma: ma_right,
            mr_gf2,
            dabit_p1: p1_right,
            dabit_mb0: mb0_right,
            mr1_q1,
        })
    }

    /// Round 2: absorb Round-1 reshare from `(pos + 2) % 3`, compute daBit Step-2 reshare
    /// `P_{2, d} = X_{1, d} · B_{2, d}` + `M_{X1, d}` (`p → p+1`), and commit to this party's
    /// coin `H(coin_p)`, drawn fresh from the operating system for this run.
    pub fn round2_dabit_lift_and_commit(
        &mut self,
        r1_from_prev: &TrioRound1Msg,
    ) -> Result<TrioRound2Msg, FlowError> {
        if !matches!(self.phase, PartyPhase::AwaitRound1) {
            return Err(FlowError::InvalidParameters);
        }
        let prev = (self.pos + 2) % 3;
        if usize::from(r1_from_prev.from_pos) != prev
            || usize::from(r1_from_prev.to_pos) != self.pos
            || r1_from_prev.beaver_ma.len() != self.n_triples
            || r1_from_prev.dabit_p1.len() != self.n_dabits
            || r1_from_prev.dabit_mb0.len() != self.n_dabits
        {
            return Err(FlowError::MalformedWireBytes);
        }
        let c_left = unpack_bits(&r1_from_prev.beaver_c_bits, self.n_triples)?;
        // The stream the sender hid the reshare under, drawn in the sender's order.
        let mut wm = self.reshare_mask(false, b"r1-wire", &r1_from_prev.mask_nonce);
        let c_mask = wm.next_bits(self.n_triples);
        for i in 0..self.n_triples {
            self.beav_c_rl[i].1 = c_left[i] ^ c_mask[i];
        }
        for i in 0..self.n_triples {
            self.beav_ma_rl[i].1 = r1_from_prev.beaver_ma[i] ^ wm.next_u128();
        }
        for j in 0..2 {
            self.mr_gf2_rl[j].1 = r1_from_prev.mr_gf2[j] ^ wm.next_u128();
        }
        for k in 0..2 {
            if r1_from_prev.mr1_q1[k] >= Q1 {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.mr1_q1_rl[k].1 = sub_mod(r1_from_prev.mr1_q1[k], wm.next_q1(), Q1);
        }
        for d in 0..self.n_dabits {
            if r1_from_prev.dabit_p1[d] >= Q1
                || r1_from_prev.dabit_mb0[d][0] >= Q1
                || r1_from_prev.dabit_mb0[d][1] >= Q1
            {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.dabit_p1_rl[d].1 = sub_mod(r1_from_prev.dabit_p1[d], wm.next_q1(), Q1);
            self.dabit_mb0_rl[d][0].1 = sub_mod(r1_from_prev.dabit_mb0[d][0], wm.next_q1(), Q1);
            self.dabit_mb0_rl[d][1].1 = sub_mod(r1_from_prev.dabit_mb0[d][1], wm.next_q1(), Q1);
        }

        let mut xr = self.pair_xof(true, b"r2-inputs");
        let mut xl = self.pair_xof(false, b"r2-inputs");
        let mut pr = self.pair_xof(true, b"r2-pads");
        let mut pl = self.pair_xof(false, b"r2-pads");

        self.dabit_x1_rl = Vec::with_capacity(self.n_dabits);
        self.dabit_p2_rl = Vec::with_capacity(self.n_dabits);
        self.dabit_mx1_rl = Vec::with_capacity(self.n_dabits);
        let mut p2_right = Vec::with_capacity(self.n_dabits);
        let mut mx1_right = Vec::with_capacity(self.n_dabits);

        for d in 0..self.n_dabits {
            let b0 = self.dabit_b0_rl[d];
            let b1 = self.dabit_b1_rl[d];
            let p1 = self.dabit_p1_rl[d];
            let x1_r = sub_mod(add_mod(b0.0, b1.0, Q1), add_mod(p1.0, p1.0, Q1), Q1);
            let x1_l = sub_mod(add_mod(b0.1, b1.1, Q1), add_mod(p1.1, p1.1, Q1), Q1);
            let x1 = (x1_r, x1_l);
            self.dabit_x1_rl.push(x1);
            let p2 = local_mul_q1(x1, self.dabit_b2_rl[d], (pr.next_q1(), pl.next_q1()));
            p2_right.push(p2);
            self.dabit_p2_rl.push((p2, 0));
            let m0 = local_mul_q1(self.alpha_rl[0], x1, (pr.next_q1(), pl.next_q1()));
            let m1 = local_mul_q1(self.alpha_rl[1], x1, (pr.next_q1(), pl.next_q1()));
            mx1_right.push([m0, m1]);
            self.dabit_mx1_rl.push([(m0, 0), (m1, 0)]);
        }

        let mut mr2_q1 = [0u64; 2];
        for k in 0..2 {
            self.r2_q1_rl[k] = (xr.next_q1(), xl.next_q1());
            let mr = local_mul_q1(self.alpha_rl[k], self.r2_q1_rl[k], (pr.next_q1(), pl.next_q1()));
            mr2_q1[k] = mr;
            self.mr2_q1_rl[k] = (mr, 0);
        }

        // A coin derived from the seeds alone would repeat on a run restarted with the same seeds
        // and slot, handing a cheating party (who saw it revealed in the aborted run) every
        // challenge before it commits its reshares; it then passes the sacrifice with corrupted
        // triples (a subset of `ψ^i` summing to zero exists once there are more than 256 triples).
        let mut fresh = Zeroizing::new([0u8; 32]);
        XofRng::from_os().map_err(|_| FlowError::InvalidParameters)?.fill(&mut *fresh);
        let coin = hash_bytes(
            b"ssq/aurora-trio/coin/v2",
            &[
                &[self.pos as u8],
                &self.seat.to_le_bytes(),
                &self.cfg.slot_idx.to_le_bytes(),
                &*fresh,
            ],
        );
        *self.own_coin = coin;
        let coin_commit = hash_bytes(b"ssq/aurora-trio/coin-commit/v1", &[&[self.pos as u8], &coin]);

        // Hide the reshare from everyone but party `pos + 1`. The coin commitment is fresh for
        // this run and travels with the reshare, so it is the nonce.
        let mut wm = self.reshare_mask(true, b"r2-wire", &coin_commit);
        for m in &mut mr2_q1 {
            *m = add_mod(*m, wm.next_q1(), Q1);
        }
        for (p2, mx1) in p2_right.iter_mut().zip(&mut mx1_right) {
            *p2 = add_mod(*p2, wm.next_q1(), Q1);
            mx1[0] = add_mod(mx1[0], wm.next_q1(), Q1);
            mx1[1] = add_mod(mx1[1], wm.next_q1(), Q1);
        }

        self.phase = PartyPhase::AwaitRound2;
        Ok(TrioRound2Msg {
            from_pos: self.pos as u8,
            to_pos: ((self.pos + 1) % 3) as u8,
            dabit_p2: p2_right,
            dabit_mx1: mx1_right,
            mr2_q1,
            coin_commit,
        })
    }

    /// Round 3: absorb Round-2 reshare from `(pos + 2) % 3` and all 3 coin commitments,
    /// then reveal this party's `coin_p`.
    pub fn round3_open_coin(
        &mut self,
        r2_from_prev: &TrioRound2Msg,
        all_coin_commits: [[u8; 32]; 3],
    ) -> Result<TrioRound3Msg, FlowError> {
        if !matches!(self.phase, PartyPhase::AwaitRound2) {
            return Err(FlowError::InvalidParameters);
        }
        let prev = (self.pos + 2) % 3;
        if usize::from(r2_from_prev.from_pos) != prev
            || usize::from(r2_from_prev.to_pos) != self.pos
            || r2_from_prev.dabit_p2.len() != self.n_dabits
            || r2_from_prev.dabit_mx1.len() != self.n_dabits
        {
            return Err(FlowError::MalformedWireBytes);
        }
        let mut wm = self.reshare_mask(false, b"r2-wire", &r2_from_prev.coin_commit);
        for k in 0..2 {
            if r2_from_prev.mr2_q1[k] >= Q1 {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.mr2_q1_rl[k].1 = sub_mod(r2_from_prev.mr2_q1[k], wm.next_q1(), Q1);
        }
        for d in 0..self.n_dabits {
            if r2_from_prev.dabit_p2[d] >= Q1
                || r2_from_prev.dabit_mx1[d][0] >= Q1
                || r2_from_prev.dabit_mx1[d][1] >= Q1
            {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.dabit_p2_rl[d].1 = sub_mod(r2_from_prev.dabit_p2[d], wm.next_q1(), Q1);
            self.dabit_mx1_rl[d][0].1 = sub_mod(r2_from_prev.dabit_mx1[d][0], wm.next_q1(), Q1);
            self.dabit_mx1_rl[d][1].1 = sub_mod(r2_from_prev.dabit_mx1[d][1], wm.next_q1(), Q1);
        }
        self.coin_commits = all_coin_commits;
        self.phase = PartyPhase::AwaitRound3;
        Ok(TrioRound3Msg { from_pos: self.pos as u8, coin: *self.own_coin })
    }

    /// Round 4: verify all 3 coin commitments, derive unbiased challenges, open RSS Compare-View
    /// linear masks `v`, and commit to quadratic sacrifice check shares `T_p`.
    pub fn round4_open_masks_and_commit_sacrifice(
        &mut self,
        all_r3: &[TrioRound3Msg; 3],
    ) -> Result<TrioRound4Msg, FlowError> {
        if !matches!(self.phase, PartyPhase::AwaitRound3) {
            return Err(FlowError::InvalidParameters);
        }
        for p in 0..3 {
            if usize::from(all_r3[p].from_pos) != p {
                return Err(FlowError::MalformedWireBytes);
            }
            let expected = hash_bytes(
                b"ssq/aurora-trio/coin-commit/v1",
                &[&[p as u8], &all_r3[p].coin],
            );
            if expected != self.coin_commits[p] {
                return Err(FlowError::InconsistentShareCodeword);
            }
        }
        let seed_chk = hash_bytes(
            b"ssq/aurora-trio/challenge-seed/v1",
            &[
                &self.roster[0].to_le_bytes(),
                &self.roster[1].to_le_bytes(),
                &self.roster[2].to_le_bytes(),
                &self.cfg.slot_idx.to_le_bytes(),
                &all_r3[0].coin,
                &all_r3[1].coin,
                &all_r3[2].coin,
            ],
        );
        self.seed_chk = seed_chk;

        let mut ch = PairXof::new(&[b"ssq/aurora-trio/challenges/v1", &seed_chk]);
        let chi_gf2 = [ch.next_u128(), ch.next_u128()];
        let psi_gf2 = [ch.next_u128(), ch.next_u128()];
        let chi_tab = [Gf128ConstMul::new(chi_gf2[0]), Gf128ConstMul::new(chi_gf2[1])];
        let psi_tab = [Gf128ConstMul::new(psi_gf2[0]), Gf128ConstMul::new(psi_gf2[1])];

        // 1. GF(2^128) linear MAC aggregation & quadratic Beaver triple sacrifice (2 independent Horner points)
        let mut pr = self.pair_xof(true, b"r4-sac-pads");
        let mut pl = self.pair_xof(false, b"r4-sac-pads");
        let mut v_gf2_rl = [(0u128, 0u128); 2];
        for j in 0..2 {
            let mut a_r = 0u128;
            let mut a_l = 0u128;
            let mut m_r = 0u128;
            let mut m_l = 0u128;
            let mut t_acc = 0u128;
            for i in 0..self.n_triples {
                let (ar, al) = self.beav_a_rl[i];
                let (mr, ml) = self.beav_ma_rl[i];
                a_r = chi_tab[j].mul(a_r) ^ u128::from(ar);
                a_l = chi_tab[j].mul(a_l) ^ u128::from(al);
                m_r = chi_tab[j].mul(m_r) ^ mr;
                m_l = chi_tab[j].mul(m_l) ^ ml;

                let lhs = local_mul_gf128_bool(self.beav_ma_rl[i], self.beav_b_rl[i], (0, 0));
                let rhs = local_mul_gf128_bool(self.delta_rl, self.beav_c_rl[i], (0, 0));
                t_acc = psi_tab[j].mul(t_acc) ^ (lhs ^ rhs);
            }
            // Shift the Horner polynomial up by one power of `χ` so `r_gf2` / `mr_gf2` sits alone
            // at degree 0 and wire `n - 1` sits at degree 1, preventing simultaneous Round-1
            // errors in `beaver_ma[n - 1]` and `mr_gf2` from cancelling at degree 0.
            a_r = chi_tab[j].mul(a_r);
            a_l = chi_tab[j].mul(a_l);
            m_r = chi_tab[j].mul(m_r);
            m_l = chi_tab[j].mul(m_l);
            v_gf2_rl[j] = (a_r ^ self.r_gf2_rl[j].0, a_l ^ self.r_gf2_rl[j].1);
            self.m_agg_gf2_rl[j] = (m_r ^ self.mr_gf2_rl[j].0, m_l ^ self.mr_gf2_rl[j].1);
            self.own_t_gf2[j] = t_acc ^ pr.next_u128() ^ pl.next_u128();
        }

        // 2. 𝔽_{Q1}^2 Step-1 (`P1 = B0 * B1`) and Step-2 (`P2 = X1 * B2`) linear MAC + quadratic sacrifice
        // Independent random challenges `(eta1, xi1, eta2, xi2)` per limb `k ∈ {0, 1}` achieve true `Q1^-2 < 2^-121` soundness.
        let mut b0_agg = [(0u64, 0u64); 2];
        let mut mb0_agg = [(0u64, 0u64); 2];
        let mut t1_acc = [0u64; 2];
        let mut x1_agg = [(0u64, 0u64); 2];
        let mut mx1_agg = [(0u64, 0u64); 2];
        let mut t2_acc = [0u64; 2];

        for d in 0..self.n_dabits {
            for k in 0..2 {
                let eta1 = ch.next_q1();
                let xi1 = ch.next_q1();
                let eta2 = ch.next_q1();
                let xi2 = ch.next_q1();

                b0_agg[k].0 = add_mod(b0_agg[k].0, mul_mod(eta1, self.dabit_b0_rl[d].0, Q1), Q1);
                b0_agg[k].1 = add_mod(b0_agg[k].1, mul_mod(eta1, self.dabit_b0_rl[d].1, Q1), Q1);
                x1_agg[k].0 = add_mod(x1_agg[k].0, mul_mod(eta2, self.dabit_x1_rl[d].0, Q1), Q1);
                x1_agg[k].1 = add_mod(x1_agg[k].1, mul_mod(eta2, self.dabit_x1_rl[d].1, Q1), Q1);

                mb0_agg[k].0 = add_mod(mb0_agg[k].0, mul_mod(eta1, self.dabit_mb0_rl[d][k].0, Q1), Q1);
                mb0_agg[k].1 = add_mod(mb0_agg[k].1, mul_mod(eta1, self.dabit_mb0_rl[d][k].1, Q1), Q1);
                let l1 = local_mul_q1_nopad(self.dabit_mb0_rl[d][k], self.dabit_b1_rl[d]);
                let r1 = local_mul_q1_nopad(self.alpha_rl[k], self.dabit_p1_rl[d]);
                t1_acc[k] = add_mod(t1_acc[k], mul_mod(xi1, sub_mod(l1, r1, Q1), Q1), Q1);

                mx1_agg[k].0 = add_mod(mx1_agg[k].0, mul_mod(eta2, self.dabit_mx1_rl[d][k].0, Q1), Q1);
                mx1_agg[k].1 = add_mod(mx1_agg[k].1, mul_mod(eta2, self.dabit_mx1_rl[d][k].1, Q1), Q1);
                let l2 = local_mul_q1_nopad(self.dabit_mx1_rl[d][k], self.dabit_b2_rl[d]);
                let r2 = local_mul_q1_nopad(self.alpha_rl[k], self.dabit_p2_rl[d]);
                t2_acc[k] = add_mod(t2_acc[k], mul_mod(xi2, sub_mod(l2, r2, Q1), Q1), Q1);
            }
        }

        let mut v_q1_1_rl = [(0u64, 0u64); 2];
        let mut v_q1_2_rl = [(0u64, 0u64); 2];
        for k in 0..2 {
            v_q1_1_rl[k] = (
                add_mod(b0_agg[k].0, self.r1_q1_rl[k].0, Q1),
                add_mod(b0_agg[k].1, self.r1_q1_rl[k].1, Q1),
            );
            v_q1_2_rl[k] = (
                add_mod(x1_agg[k].0, self.r2_q1_rl[k].0, Q1),
                add_mod(x1_agg[k].1, self.r2_q1_rl[k].1, Q1),
            );
            self.m_agg_q1_1_rl[k] = (
                add_mod(mb0_agg[k].0, self.mr1_q1_rl[k].0, Q1),
                add_mod(mb0_agg[k].1, self.mr1_q1_rl[k].1, Q1),
            );
            self.m_agg_q1_2_rl[k] = (
                add_mod(mx1_agg[k].0, self.mr2_q1_rl[k].0, Q1),
                add_mod(mx1_agg[k].1, self.mr2_q1_rl[k].1, Q1),
            );
            self.own_t_q1_1[k] = add_mod(t1_acc[k], sub_mod(pr.next_q1(), pl.next_q1(), Q1), Q1);
            self.own_t_q1_2[k] = add_mod(t2_acc[k], sub_mod(pr.next_q1(), pl.next_q1(), Q1), Q1);
        }

        let sacrifice_commit = sacrifice_commit_digest(
            self.pos as u8,
            &self.own_t_gf2,
            &self.own_t_q1_1,
            &self.own_t_q1_2,
        );
        self.phase = PartyPhase::AwaitRound4;
        Ok(TrioRound4Msg {
            from_pos: self.pos as u8,
            v_gf2_rl,
            v_q1_1_rl,
            v_q1_2_rl,
            sacrifice_commit,
        })
    }

    /// Round 5: verify Compare-View linear mask openings `v`, open MAC check shares `z`, and
    /// reveal committed sacrifice check shares `T_p`.
    pub fn round5_open_mac_checks_and_reveal_sacrifice(
        &mut self,
        all_r4: &[TrioRound4Msg; 3],
    ) -> Result<TrioRound5Msg, FlowError> {
        if !matches!(self.phase, PartyPhase::AwaitRound4) {
            return Err(FlowError::InvalidParameters);
        }
        for p in 0..3 {
            if usize::from(all_r4[p].from_pos) != p {
                return Err(FlowError::MalformedWireBytes);
            }
            self.sac_commits[p] = all_r4[p].sacrifice_commit;
        }
        let mut z_gf2_rl = [(0u128, 0u128); 2];
        for j in 0..2 {
            let v = verify_rss_open_u128([
                all_r4[0].v_gf2_rl[j],
                all_r4[1].v_gf2_rl[j],
                all_r4[2].v_gf2_rl[j],
            ])?;
            z_gf2_rl[j] = (
                self.m_agg_gf2_rl[j].0 ^ gf128_mul(v, self.delta_rl.0),
                self.m_agg_gf2_rl[j].1 ^ gf128_mul(v, self.delta_rl.1),
            );
        }
        let mut z_q1_1_rl = [(0u64, 0u64); 2];
        let mut z_q1_2_rl = [(0u64, 0u64); 2];
        for k in 0..2 {
            let v1 = verify_rss_open_q1([
                all_r4[0].v_q1_1_rl[k],
                all_r4[1].v_q1_1_rl[k],
                all_r4[2].v_q1_1_rl[k],
            ])?;
            let v2 = verify_rss_open_q1([
                all_r4[0].v_q1_2_rl[k],
                all_r4[1].v_q1_2_rl[k],
                all_r4[2].v_q1_2_rl[k],
            ])?;
            z_q1_1_rl[k] = (
                sub_mod(self.m_agg_q1_1_rl[k].0, mul_mod(v1, self.alpha_rl[k].0, Q1), Q1),
                sub_mod(self.m_agg_q1_1_rl[k].1, mul_mod(v1, self.alpha_rl[k].1, Q1), Q1),
            );
            z_q1_2_rl[k] = (
                sub_mod(self.m_agg_q1_2_rl[k].0, mul_mod(v2, self.alpha_rl[k].0, Q1), Q1),
                sub_mod(self.m_agg_q1_2_rl[k].1, mul_mod(v2, self.alpha_rl[k].1, Q1), Q1),
            );
        }

        self.phase = PartyPhase::AwaitRound5;
        Ok(TrioRound5Msg {
            from_pos: self.pos as u8,
            z_gf2_rl,
            z_q1_1_rl,
            z_q1_2_rl,
            t_gf2: self.own_t_gf2,
            t_q1_1: self.own_t_q1_1,
            t_q1_2: self.own_t_q1_2,
        })
    }

    /// Verify all active GF(2^128) and `𝔽_{Q1}^2` MAC & sacrifice checks, convert all verified
    /// RSS shares to freshly zero-sum re-randomized `(3, 3)` additive shares, and launch layer 0
    /// of the `lt_const(..., Q1)` range check on the `n_cand` candidate `BitMask61Share`s.
    pub fn verify_sacrifice_and_begin_range_check(
        &mut self,
        all_r5: &[TrioRound5Msg; 3],
    ) -> Result<TrioMsg, FlowError> {
        if !matches!(self.phase, PartyPhase::AwaitRound5) {
            return Err(FlowError::InvalidParameters);
        }
        for p in 0..3 {
            if usize::from(all_r5[p].from_pos) != p {
                return Err(FlowError::MalformedWireBytes);
            }
            for k in 0..2 {
                if all_r5[p].t_q1_1[k] >= Q1 || all_r5[p].t_q1_2[k] >= Q1 {
                    return Err(FlowError::NonCanonicalResidue);
                }
            }
            let expected = sacrifice_commit_digest(
                p as u8,
                &all_r5[p].t_gf2,
                &all_r5[p].t_q1_1,
                &all_r5[p].t_q1_2,
            );
            if expected != self.sac_commits[p] {
                return Err(FlowError::InconsistentShareCodeword);
            }
        }
        for j in 0..2 {
            let z = verify_rss_open_u128([
                all_r5[0].z_gf2_rl[j],
                all_r5[1].z_gf2_rl[j],
                all_r5[2].z_gf2_rl[j],
            ])?;
            let t = all_r5[0].t_gf2[j] ^ all_r5[1].t_gf2[j] ^ all_r5[2].t_gf2[j];
            if z != 0 || t != 0 {
                return Err(FlowError::InconsistentShareCodeword);
            }
        }
        for k in 0..2 {
            let z1 = verify_rss_open_q1([
                all_r5[0].z_q1_1_rl[k],
                all_r5[1].z_q1_1_rl[k],
                all_r5[2].z_q1_1_rl[k],
            ])?;
            let z2 = verify_rss_open_q1([
                all_r5[0].z_q1_2_rl[k],
                all_r5[1].z_q1_2_rl[k],
                all_r5[2].z_q1_2_rl[k],
            ])?;
            let t1 = add_mod(
                add_mod(all_r5[0].t_q1_1[k], all_r5[1].t_q1_1[k], Q1),
                all_r5[2].t_q1_1[k],
                Q1,
            );
            let t2 = add_mod(
                add_mod(all_r5[0].t_q1_2[k], all_r5[1].t_q1_2[k], Q1),
                all_r5[2].t_q1_2[k],
                Q1,
            );
            if z1 != 0 || z2 != 0 || t1 != 0 || t2 != 0 {
                return Err(FlowError::InconsistentShareCodeword);
            }
        }

        // All triples and daBits are actively verified! Now generate zero-sum re-randomized
        // `(3, 3)` additive shares (so no party knows any other party's final additive share).
        let mut pr = self.pair_xof(true, b"final-rerand");
        let mut pl = self.pair_xof(false, b"final-rerand");

        self.delta_add = self.delta_rl.0 ^ pr.next_u128() ^ pl.next_u128();
        self.alpha_add = [
            add_mod(self.alpha_rl[0].0, sub_mod(pr.next_q1(), pl.next_q1(), Q1), Q1),
            add_mod(self.alpha_rl[1].0, sub_mod(pr.next_q1(), pl.next_q1(), Q1), Q1),
        ];

        // Verified daBits
        let pad_db_r = pr.next_bits(self.n_dabits);
        let pad_db_l = pl.next_bits(self.n_dabits);
        self.verified_dabits = Vec::with_capacity(self.n_dabits);
        for d in 0..self.n_dabits {
            let x1 = self.dabit_x1_rl[d];
            let b2 = self.dabit_b2_rl[d];
            let p2 = self.dabit_p2_rl[d];
            let bq1 = (
                sub_mod(add_mod(x1.0, b2.0, Q1), add_mod(p2.0, p2.0, Q1), Q1),
                sub_mod(add_mod(x1.1, b2.1, Q1), add_mod(p2.1, p2.1, Q1), Q1),
            );
            let bit_share = self.dabit_bit_rl[d].0 ^ pad_db_r[d] ^ pad_db_l[d];
            let bit_mac = local_mul_gf128_bool(
                self.delta_rl,
                self.dabit_bit_rl[d],
                (pr.next_u128(), pl.next_u128()),
            );
            let q1_share = add_mod(bq1.0, sub_mod(pr.next_q1(), pl.next_q1(), Q1), Q1);
            let q1_mac0 = local_mul_q1(bq1, self.alpha_rl[0], (pr.next_q1(), pl.next_q1()));
            let q1_mac1 = local_mul_q1(bq1, self.alpha_rl[1], (pr.next_q1(), pl.next_q1()));
            self.verified_dabits.push(DaBitShare {
                bit: AuthBit { share: bit_share, mac: bit_mac },
                q1_share,
                q1_mac: [q1_mac0, q1_mac1],
            });
        }

        // Verified Beaver triples partitioned into `(phase1, phase2, range_check)`.
        let pad_ta_r = pr.next_bits(self.n_triples);
        let pad_ta_l = pl.next_bits(self.n_triples);
        let pad_tb_r = pr.next_bits(self.n_triples);
        let pad_tb_l = pl.next_bits(self.n_triples);
        let pad_tc_r = pr.next_bits(self.n_triples);
        let pad_tc_l = pl.next_bits(self.n_triples);
        let mut all_triples = Vec::with_capacity(self.n_triples);
        for i in 0..self.n_triples {
            let a_sh = self.beav_a_rl[i].0 ^ pad_ta_r[i] ^ pad_ta_l[i];
            let b_sh = self.beav_b_rl[i].0 ^ pad_tb_r[i] ^ pad_tb_l[i];
            let c_sh = self.beav_c_rl[i].0 ^ pad_tc_r[i] ^ pad_tc_l[i];
            let a_mac = self.beav_ma_rl[i].0 ^ pr.next_u128() ^ pl.next_u128();
            let b_mac = local_mul_gf128_bool(
                self.delta_rl,
                self.beav_b_rl[i],
                (pr.next_u128(), pl.next_u128()),
            );
            let c_mac = local_mul_gf128_bool(
                self.delta_rl,
                self.beav_c_rl[i],
                (pr.next_u128(), pl.next_u128()),
            );
            all_triples.push(BeaverTripleShare {
                a: AuthBit { share: a_sh, mac: a_mac },
                b: AuthBit { share: b_sh, mac: b_mac },
                c: AuthBit { share: c_sh, mac: c_mac },
            });
        }
        let mut tail = all_triples.split_off(self.cfg.n_and_p1);
        let range_triples = tail.split_off(self.cfg.n_and_p2);
        self.verified_p1_triples = all_triples;
        self.verified_p2_triples = tail;
        self.verified_range_triples = range_triples;

        // Free and zeroize intermediate RSS arrays now that verified additive shares are ready.
        self.beav_a_rl.clear();
        self.beav_b_rl.clear();
        self.beav_c_rl.clear();
        self.beav_ma_rl.clear();
        self.dabit_bit_rl.clear();
        self.dabit_b0_rl.clear();
        self.dabit_b1_rl.clear();
        self.dabit_b2_rl.clear();
        self.dabit_p1_rl.clear();
        self.dabit_mb0_rl.clear();
        self.dabit_x1_rl.clear();
        self.dabit_p2_rl.clear();
        self.dabit_mx1_rl.clear();

        // Build `lt_const(..., Q1)` over the `n_cand` mask candidates and begin layer 0.
        let circ = LtQ1Circuit::build(self.n_cand);
        debug_assert_eq!(circ.n_and, self.n_range_and);
        let mut inputs = Vec::with_capacity(self.n_cand * 61);
        for d in &self.verified_dabits[GAP_COUNT..] {
            inputs.push(d.bit);
        }
        let mut eval = RangeEvalState::new(
            circ,
            &inputs,
            self.pos == 0,
            self.delta_add,
            &self.seed_chk,
        );
        let payload = eval.begin_layer(&self.verified_range_triples)?;
        self.phase = PartyPhase::RangeLayers(Box::new(eval));
        Ok(TrioMsg::RangeLayer { from_pos: self.pos as u8, layer: 0, payload })
    }

    /// Unified state machine step: consumes the 3 messages from the previous round (or `&[]` on
    /// round 0) and returns either the next [`TrioMsg`] to send or [`TrioStep::Finished`] with
    /// this seat's serialized `ZLSTK001` `ZeroLeakSeatStock` bytes!
    pub fn step(&mut self, incoming: &[TrioMsg]) -> Result<TrioStep, FlowError> {
        let phase = core::mem::replace(&mut self.phase, PartyPhase::Done);
        match phase {
            PartyPhase::Init => {
                if !incoming.is_empty() {
                    return Err(FlowError::MalformedWireBytes);
                }
                self.phase = PartyPhase::Init;
                Ok(TrioStep::Send(TrioMsg::Round1(self.round1_commit_and_reshare()?)))
            }
            PartyPhase::AwaitRound1 => {
                let prev = (self.pos + 2) % 3;
                let mut msg = None;
                for m in incoming {
                    match m {
                        // Every Round-1 message is a reshare: one addressed elsewhere means the
                        // transport broke confidentiality, so stop rather than go on.
                        TrioMsg::Round1(r)
                            if usize::from(r.to_pos) == self.pos
                                && usize::from(r.from_pos) == prev
                                && msg.is_none() =>
                        {
                            msg = Some(r);
                        }
                        _ => return Err(FlowError::MalformedWireBytes),
                    }
                }
                let msg = msg.ok_or(FlowError::MalformedWireBytes)?;
                self.phase = PartyPhase::AwaitRound1;
                Ok(TrioStep::Send(TrioMsg::Round2(self.round2_dabit_lift_and_commit(msg)?)))
            }
            PartyPhase::AwaitRound2 => {
                let prev = (self.pos + 2) % 3;
                let mut prev_msg = None;
                let mut commits = [[0u8; 32]; 3];
                let mut seen = [false; 3];
                for m in incoming {
                    let TrioMsg::Round2(r) = m else {
                        return Err(FlowError::MalformedWireBytes);
                    };
                    let fp = usize::from(r.from_pos);
                    // Party `fp` reshares to party `fp + 1` and to no other.
                    if fp >= 3 || seen[fp] || usize::from(r.to_pos) != (fp + 1) % 3 {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    let carries_reshare =
                        !r.dabit_p2.is_empty() || !r.dabit_mx1.is_empty() || r.mr2_q1 != [0; 2];
                    if usize::from(r.to_pos) != self.pos && carries_reshare {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    seen[fp] = true;
                    commits[fp] = r.coin_commit;
                    if fp == prev {
                        if usize::from(r.to_pos) != self.pos {
                            return Err(FlowError::MalformedWireBytes);
                        }
                        prev_msg = Some(r);
                    }
                }
                if !seen.iter().all(|&s| s) {
                    return Err(FlowError::MalformedWireBytes);
                }
                self.phase = PartyPhase::AwaitRound2;
                Ok(TrioStep::Send(TrioMsg::Round3(
                    self.round3_open_coin(prev_msg.unwrap(), commits)?,
                )))
            }
            PartyPhase::AwaitRound3 => {
                let mut msgs: [Option<TrioRound3Msg>; 3] = [None, None, None];
                for m in incoming {
                    let TrioMsg::Round3(r) = m else {
                        return Err(FlowError::MalformedWireBytes);
                    };
                    let fp = usize::from(r.from_pos);
                    if fp >= 3 || msgs[fp].is_some() {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    msgs[fp] = Some(r.clone());
                }
                let arr = [
                    msgs[0].take().ok_or(FlowError::MalformedWireBytes)?,
                    msgs[1].take().ok_or(FlowError::MalformedWireBytes)?,
                    msgs[2].take().ok_or(FlowError::MalformedWireBytes)?,
                ];
                self.phase = PartyPhase::AwaitRound3;
                Ok(TrioStep::Send(TrioMsg::Round4(
                    self.round4_open_masks_and_commit_sacrifice(&arr)?,
                )))
            }
            PartyPhase::AwaitRound4 => {
                let mut msgs: [Option<TrioRound4Msg>; 3] = [None, None, None];
                for m in incoming {
                    let TrioMsg::Round4(r) = m else {
                        return Err(FlowError::MalformedWireBytes);
                    };
                    let fp = usize::from(r.from_pos);
                    if fp >= 3 || msgs[fp].is_some() {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    msgs[fp] = Some(r.clone());
                }
                let arr = [
                    msgs[0].take().ok_or(FlowError::MalformedWireBytes)?,
                    msgs[1].take().ok_or(FlowError::MalformedWireBytes)?,
                    msgs[2].take().ok_or(FlowError::MalformedWireBytes)?,
                ];
                self.phase = PartyPhase::AwaitRound4;
                Ok(TrioStep::Send(TrioMsg::Round5(
                    self.round5_open_mac_checks_and_reveal_sacrifice(&arr)?,
                )))
            }
            PartyPhase::AwaitRound5 => {
                let mut msgs: [Option<TrioRound5Msg>; 3] = [None, None, None];
                for m in incoming {
                    let TrioMsg::Round5(r) = m else {
                        return Err(FlowError::MalformedWireBytes);
                    };
                    let fp = usize::from(r.from_pos);
                    if fp >= 3 || msgs[fp].is_some() {
                        return Err(FlowError::MalformedWireBytes);
                    }
                    msgs[fp] = Some(r.clone());
                }
                let arr = [
                    msgs[0].take().ok_or(FlowError::MalformedWireBytes)?,
                    msgs[1].take().ok_or(FlowError::MalformedWireBytes)?,
                    msgs[2].take().ok_or(FlowError::MalformedWireBytes)?,
                ];
                self.phase = PartyPhase::AwaitRound5;
                Ok(TrioStep::Send(self.verify_sacrifice_and_begin_range_check(&arr)?))
            }
            PartyPhase::RangeLayers(mut eval) => {
                let expected_layer = eval.next_layer;
                let expected_len = (eval.pending.len() * 2).div_ceil(8);
                let mut combined = vec![0u8; expected_len];
                let mut seen = [false; 3];
                for m in incoming {
                    if let TrioMsg::RangeLayer { from_pos, layer, payload } = m {
                        let fp = usize::from(*from_pos);
                        if fp >= 3 || seen[fp] || *layer != expected_layer || payload.len() != expected_len {
                            return Err(FlowError::MalformedWireBytes);
                        }
                        seen[fp] = true;
                        for (a, &b) in combined.iter_mut().zip(payload) {
                            *a ^= b;
                        }
                    }
                }
                if !seen.iter().all(|&s| s) {
                    return Err(FlowError::MalformedWireBytes);
                }
                eval.finish_layer(&combined, self.pos == 0, self.delta_add)?;
                if eval.next_layer < eval.circuit.and_layers.len() {
                    let layer = eval.next_layer;
                    let payload = eval.begin_layer(&self.verified_range_triples)?;
                    self.phase = PartyPhase::RangeLayers(eval);
                    Ok(TrioStep::Send(TrioMsg::RangeLayer {
                        from_pos: self.pos as u8,
                        layer,
                        payload,
                    }))
                } else {
                    let shares: Vec<bool> =
                        eval.circuit.out_wires.iter().map(|&w| eval.wires[w.0].share).collect();
                    self.phase = PartyPhase::RangeAwaitOutputs(eval);
                    Ok(TrioStep::Send(TrioMsg::RangeOutputs {
                        from_pos: self.pos as u8,
                        payload: pack_bits(&shares),
                    }))
                }
            }
            PartyPhase::RangeAwaitOutputs(mut eval) => {
                let expected_len = self.n_cand.div_ceil(8);
                let mut combined = vec![0u8; expected_len];
                let mut seen = [false; 3];
                for m in incoming {
                    if let TrioMsg::RangeOutputs { from_pos, payload } = m {
                        let fp = usize::from(*from_pos);
                        if fp >= 3 || seen[fp] || payload.len() != expected_len {
                            return Err(FlowError::MalformedWireBytes);
                        }
                        seen[fp] = true;
                        for (a, &b) in combined.iter_mut().zip(payload) {
                            *a ^= b;
                        }
                    }
                }
                if !seen.iter().all(|&s| s) {
                    return Err(FlowError::MalformedWireBytes);
                }
                eval.transcript.absorb(&combined);
                let opened = unpack_bits(&combined, self.n_cand)?;
                for (&w, &v) in eval.circuit.out_wires.iter().zip(&opened) {
                    eval.mac_log.push((eval.wires[w.0].mac, v));
                }
                eval.in_range = opened;

                let mut chi_b = [0u8; 16];
                eval.transcript.squeeze(&mut chi_b);
                let chi = u128::from_le_bytes(chi_b);
                let tab = Gf128ConstMul::new(chi);
                let mut sigma = 0u128;
                for &(m_i, v) in &eval.mac_log {
                    let err_i = m_i ^ if v { self.delta_add } else { 0 };
                    sigma = tab.mul(sigma) ^ err_i;
                }
                eval.own_sigma = sigma;
                let commit = hash_bytes(
                    b"ssq/aurora-trio/range-mac-commit/v1",
                    &[&[self.pos as u8], &sigma.to_le_bytes()],
                );
                self.phase = PartyPhase::RangeAwaitMacCommits(eval);
                Ok(TrioStep::Send(TrioMsg::RangeMacCommit { from_pos: self.pos as u8, commit }))
            }
            PartyPhase::RangeAwaitMacCommits(mut eval) => {
                let mut seen = [false; 3];
                for m in incoming {
                    if let TrioMsg::RangeMacCommit { from_pos, commit } = m {
                        let fp = usize::from(*from_pos);
                        if fp >= 3 || seen[fp] {
                            return Err(FlowError::MalformedWireBytes);
                        }
                        seen[fp] = true;
                        eval.sigma_commits[fp] = *commit;
                    }
                }
                if !seen.iter().all(|&s| s) {
                    return Err(FlowError::MalformedWireBytes);
                }
                let sigma = eval.own_sigma;
                self.phase = PartyPhase::RangeAwaitMacReveals(eval);
                Ok(TrioStep::Send(TrioMsg::RangeMacReveal { from_pos: self.pos as u8, sigma }))
            }
            PartyPhase::RangeAwaitMacReveals(eval) => {
                let bytes = self.round2_sacrifice_and_finish(&eval, incoming)?;
                self.phase = PartyPhase::Done;
                Ok(TrioStep::Finished(bytes))
            }
            PartyPhase::Done => Err(FlowError::InvalidParameters),
        }
    }

    /// Finalize active SPDZ MAC verification on the `< Q1` range-check openings, assemble the
    /// uniform `[0, Q1)` `gap_masks` and `term_masks` from verified daBits, and serialize this
    /// seat's exact `ZLSTK001` `ZeroLeakSeatStock` bytes (`tag = 1 = Explicit`).
    fn round2_sacrifice_and_finish(
        &mut self,
        eval: &RangeEvalState,
        incoming: &[TrioMsg],
    ) -> Result<Vec<u8>, FlowError> {
        let mut total_sigma = 0u128;
        let mut seen = [false; 3];
        for m in incoming {
            if let TrioMsg::RangeMacReveal { from_pos, sigma } = m {
                let fp = usize::from(*from_pos);
                if fp >= 3 || seen[fp] {
                    return Err(FlowError::MalformedWireBytes);
                }
                let expected = hash_bytes(
                    b"ssq/aurora-trio/range-mac-commit/v1",
                    &[&[*from_pos], &sigma.to_le_bytes()],
                );
                if expected != eval.sigma_commits[fp] {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                seen[fp] = true;
                total_sigma ^= *sigma;
            }
        }
        if !seen.iter().all(|&s| s) || total_sigma != 0 {
            return Err(FlowError::InconsistentShareCodeword);
        }

        let term_count = if self.cfg.reserve { 5 } else { 4 };
        let need_masks = GAP_COUNT + term_count;
        let accepted: Vec<usize> = eval
            .in_range
            .iter()
            .enumerate()
            .filter_map(|(idx, &ok)| ok.then_some(idx))
            .take(need_masks)
            .collect();
        if accepted.len() < need_masks {
            return Err(FlowError::InvalidParameters);
        }

        let assemble_mask = |cand_idx: usize| -> BitMask61Share {
            let slice = &self.verified_dabits[GAP_COUNT + cand_idx * 61..GAP_COUNT + (cand_idx + 1) * 61];
            let mut value_q1 = 0u64;
            let mut pow2 = 1u64;
            let bits = core::array::from_fn(|k| {
                value_q1 = add_mod(value_q1, mul_mod(pow2, slice[k].q1_share, Q1), Q1);
                pow2 = add_mod(pow2, pow2, Q1);
                slice[k].bit
            });
            BitMask61Share { value_q1, bits }
        };

        let gap_masks: Vec<BitMask61Share> =
            accepted[..GAP_COUNT].iter().map(|&idx| assemble_mask(idx)).collect();
        let term_masks: Vec<BitMask61Share> =
            accepted[GAP_COUNT..need_masks].iter().map(|&idx| assemble_mask(idx)).collect();
        let da_bits = self.verified_dabits[..GAP_COUNT].to_vec();

        let prep = ZeroLeakSeatPrep {
            seat: self.seat,
            is_lead: self.pos == 0,
            delta_mac: self.delta_add,
            alpha_q1: self.alpha_add,
            gap_masks,
            da_bits,
            term_masks,
            phase1_triples: core::mem::take(&mut self.verified_p1_triples),
            phase2_triples: core::mem::take(&mut self.verified_p2_triples),
        };
        self.verified_dabits.clear();
        self.verified_range_triples.clear();
        Ok(encode_stock_explicit_bytes(self.seat, self.roster, self.cfg, &prep))
    }
}

/// Drive three already-initialized isolated [`DealerlessTrioParty`] instances through all rounds,
/// delivering each party only its [`TrioMsg::recipient_view`] of every message (reshares
/// point-to-point, everything else broadcast), and return each seat's `ZLSTK001` wire bytes.
/// Accepts no seeds, only the three party state machines.
pub fn run_dealerless_trio_protocol(
    parties: &mut [DealerlessTrioParty; 3],
) -> Result<[Vec<u8>; 3], FlowError> {
    let mut incoming: Vec<TrioMsg> = Vec::new();
    for _round in 0..32 {
        let mut next_msgs = Vec::with_capacity(3);
        let mut finished: [Option<Vec<u8>>; 3] = [None, None, None];
        for (idx, p) in parties.iter_mut().enumerate() {
            let to = p.pos();
            let inbox: Vec<TrioMsg> = incoming.iter().filter_map(|m| m.recipient_view(to)).collect();
            match p.step(&inbox)? {
                TrioStep::Send(m) => next_msgs.push(m),
                TrioStep::Finished(bytes) => finished[idx] = Some(bytes),
            }
        }
        if finished.iter().all(Option::is_some) {
            return Ok([
                finished[0].take().unwrap(),
                finished[1].take().unwrap(),
                finished[2].take().unwrap(),
            ]);
        }
        if finished.iter().any(Option::is_some) {
            return Err(FlowError::InvalidParameters);
        }
        incoming = next_msgs;
    }
    Err(FlowError::InvalidParameters)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::flow_zero_leak::ZeroLeakSeatStock;

    #[test]
    fn gf128_table_matches_flow_zero_leak_gf128_mul() {
        let chis = [
            0u128,
            1u128,
            0x87u128,
            0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128,
            u128::MAX,
        ];
        let xs = [
            0u128,
            1u128,
            1u128 << 127,
            0xdead_beef_cafe_babe_1122_3344_5566_7788u128,
            0x8000_0000_0000_0000_0000_0000_0000_0001u128,
        ];
        for chi in chis {
            let tab = Gf128ConstMul::new(chi);
            for x in xs {
                assert_eq!(tab.mul(x), gf128_mul(x, chi));
            }
        }
    }

    #[test]
    fn dealerless_trio_small_stock_decodes_and_verifies_all_invariants() {
        let s01 = [0x11u8; 32];
        let s12 = [0x22u8; 32];
        let s20 = [0x33u8; 32];
        let roster = [0u16, 1, 2];
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        let mut parties = [
            DealerlessTrioParty::new_with_config(0, roster, s01, s20, cfg).unwrap(),
            DealerlessTrioParty::new_with_config(1, roster, s12, s01, cfg).unwrap(),
            DealerlessTrioParty::new_with_config(2, roster, s20, s12, cfg).unwrap(),
        ];
        // Debug redaction: secret seeds and keys must never appear in `{:?}` output.
        let dbg = format!("{:?}", parties[0]);
        assert!(!dbg.contains("seed_right") && !dbg.contains("seed_left") && !dbg.contains("delta"), "{dbg}");
        let raw = run_dealerless_trio_protocol(&mut parties).unwrap();
        let mut stocks: Vec<ZeroLeakSeatStock> = raw
            .iter()
            .map(|b| ZeroLeakSeatStock::from_bytes(b).expect("ZLSTK001 decode"))
            .collect();
        let p0 = stocks[0].take_slot(&roster, 0).unwrap();
        let p1 = stocks[1].take_slot(&roster, 0).unwrap();
        let p2 = stocks[2].take_slot(&roster, 0).unwrap();

        let delta = p0.delta_mac ^ p1.delta_mac ^ p2.delta_mac;
        let alpha0 = add_mod(add_mod(p0.alpha_q1[0], p1.alpha_q1[0], Q1), p2.alpha_q1[0], Q1);
        let alpha1 = add_mod(add_mod(p0.alpha_q1[1], p1.alpha_q1[1], Q1), p2.alpha_q1[1], Q1);
        assert_ne!(delta, 0);
        for m in 0..GAP_COUNT {
            let mut r_bits = 0u64;
            for k in 0..61 {
                let b = p0.gap_masks[m].bits[k].share
                    ^ p1.gap_masks[m].bits[k].share
                    ^ p2.gap_masks[m].bits[k].share;
                let mac = p0.gap_masks[m].bits[k].mac
                    ^ p1.gap_masks[m].bits[k].mac
                    ^ p2.gap_masks[m].bits[k].mac;
                assert_eq!(mac, if b { delta } else { 0 });
                if b {
                    r_bits |= 1u64 << k;
                }
            }
            assert!(r_bits < Q1);
            let r_q1 = add_mod(
                add_mod(p0.gap_masks[m].value_q1, p1.gap_masks[m].value_q1, Q1),
                p2.gap_masks[m].value_q1,
                Q1,
            );
            assert_eq!(r_q1, r_bits);
        }
        for i in 0..GAP_COUNT {
            let b = p0.da_bits[i].bit.share ^ p1.da_bits[i].bit.share ^ p2.da_bits[i].bit.share;
            let mac = p0.da_bits[i].bit.mac ^ p1.da_bits[i].bit.mac ^ p2.da_bits[i].bit.mac;
            assert_eq!(mac, if b { delta } else { 0 });
            let q = add_mod(
                add_mod(p0.da_bits[i].q1_share, p1.da_bits[i].q1_share, Q1),
                p2.da_bits[i].q1_share,
                Q1,
            );
            assert_eq!(q, u64::from(b));
            let m0 = add_mod(
                add_mod(p0.da_bits[i].q1_mac[0], p1.da_bits[i].q1_mac[0], Q1),
                p2.da_bits[i].q1_mac[0],
                Q1,
            );
            let m1 = add_mod(
                add_mod(p0.da_bits[i].q1_mac[1], p1.da_bits[i].q1_mac[1], Q1),
                p2.da_bits[i].q1_mac[1],
                Q1,
            );
            assert_eq!(m0, mul_mod(q, alpha0, Q1));
            assert_eq!(m1, mul_mod(q, alpha1, Q1));
        }
        for i in 0..16 {
            let a = p0.phase1_triples[i].a.share ^ p1.phase1_triples[i].a.share ^ p2.phase1_triples[i].a.share;
            let b = p0.phase1_triples[i].b.share ^ p1.phase1_triples[i].b.share ^ p2.phase1_triples[i].b.share;
            let c = p0.phase1_triples[i].c.share ^ p1.phase1_triples[i].c.share ^ p2.phase1_triples[i].c.share;
            assert_eq!(c, a & b);
            assert_eq!(
                p0.phase1_triples[i].c.mac ^ p1.phase1_triples[i].c.mac ^ p2.phase1_triples[i].c.mac,
                if c { delta } else { 0 }
            );
        }
    }

    fn small_parties(cfg: DealerlessTrioConfig) -> [DealerlessTrioParty; 3] {
        let roster = [0u16, 1, 2];
        [
            DealerlessTrioParty::new_with_config(0, roster, [0x11; 32], [0x33; 32], cfg).unwrap(),
            DealerlessTrioParty::new_with_config(1, roster, [0x22; 32], [0x11; 32], cfg).unwrap(),
            DealerlessTrioParty::new_with_config(2, roster, [0x33; 32], [0x22; 32], cfg).unwrap(),
        ]
    }

    /// One routed round: each party gets its `recipient_view` of the previous round's messages.
    fn routed_round(parties: &mut [DealerlessTrioParty; 3], incoming: &[TrioMsg]) -> Vec<TrioMsg> {
        parties
            .iter_mut()
            .map(|p| {
                let to = p.pos();
                let inbox: Vec<TrioMsg> = incoming.iter().filter_map(|m| m.recipient_view(to)).collect();
                match p.step(&inbox).unwrap() {
                    TrioStep::Send(m) => m,
                    TrioStep::Finished(_) => panic!("finished early"),
                }
            })
            .collect()
    }

    #[test]
    fn round1_reshares_open_every_triple_under_the_pair_streams_and_nothing_without_them() {
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        let roster = [0u16, 1, 2];
        let mut runners = small_parties(cfg);
        let raw = run_dealerless_trio_protocol(&mut runners).unwrap();
        let mut stocks: Vec<ZeroLeakSeatStock> =
            raw.iter().map(|b| ZeroLeakSeatStock::from_bytes(b).unwrap()).collect();
        let p0 = stocks[0].take_slot(&roster, 0).unwrap();
        let p1 = stocks[1].take_slot(&roster, 0).unwrap();
        let p2 = stocks[2].take_slot(&roster, 0).unwrap();

        let mut parties = small_parties(cfg);
        let r1 = routed_round(&mut parties, &[]);
        let TrioMsg::Round1(m0) = &r1[0] else { panic!() };
        let TrioMsg::Round1(m1) = &r1[1] else { panic!() };
        let TrioMsg::Round1(m2) = &r1[2] else { panic!() };
        // What the three addressees take off their reshares: each the stream of the pair it
        // shares with the sender, which nobody else can draw.
        let n = parties[0].n_triples;
        let mut c_streams = vec![false; n];
        let mut ma_streams = vec![0u128; n];
        for m in [m0, m1, m2] {
            let mut wm = parties[usize::from(m.to_pos)].reshare_mask(false, b"r1-wire", &m.mask_nonce);
            for (acc, bit) in c_streams.iter_mut().zip(wm.next_bits(n)) {
                *acc ^= bit;
            }
            for acc in &mut ma_streams {
                *acc ^= wm.next_u128();
            }
        }
        let delta = p0.delta_mac ^ p1.delta_mac ^ p2.delta_mac;
        let mut read_off_the_wire = 0;
        for i in 0..16 {
            let bit = |m: &TrioRound1Msg| (m.beaver_c_bits[i / 8] >> (i % 8)) & 1 == 1;
            let c = p0.phase1_triples[i].c.share ^ p1.phase1_triples[i].c.share ^ p2.phase1_triples[i].c.share;
            let ma = p0.phase1_triples[i].a.mac ^ p1.phase1_triples[i].a.mac ^ p2.phase1_triples[i].a.mac;
            assert!(ma == 0 || ma == delta);
            // Under the three streams, all three reshares are `c` and `Δ · a` of every triple outright.
            assert_eq!(bit(m0) ^ bit(m1) ^ bit(m2) ^ c_streams[i], c);
            let carried = m0.beaver_ma[i] ^ m1.beaver_ma[i] ^ m2.beaver_ma[i];
            assert_eq!(carried ^ ma_streams[i], ma);
            // Whoever carries all three and holds no seed has neither `Δ · a` nor `Δ`.
            read_off_the_wire += usize::from(carried == 0 || carried == delta);
        }
        assert_eq!(read_off_the_wire, 0, "the reshares as carried open Δ · a");
        // The routing still hands each party its left neighbour's reshare and nothing else ...
        for to in 0..3 {
            let inbox: Vec<TrioMsg> = r1.iter().filter_map(|m| m.recipient_view(to)).collect();
            assert_eq!(inbox.len(), 1);
            let TrioMsg::Round1(r) = &inbox[0] else { panic!() };
            assert_eq!((usize::from(r.from_pos), usize::from(r.to_pos)), ((to + 2) % 3, to));
        }
        // ... and a party handed another pair's reshare refuses to go on.
        assert_eq!(parties[0].step(&r1).unwrap_err(), FlowError::MalformedWireBytes);
    }

    #[test]
    fn round2_reshare_addressed_elsewhere_and_duplicate_round1_are_refused() {
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        let mut parties = small_parties(cfg);
        let r1 = routed_round(&mut parties, &[]);
        let inbox1: Vec<TrioMsg> = r1.iter().filter_map(|m| m.recipient_view(1)).collect();
        let doubled = [inbox1[0].clone(), inbox1[0].clone()];
        assert_eq!(parties[1].step(&doubled).unwrap_err(), FlowError::MalformedWireBytes);

        let mut parties = small_parties(cfg);
        let r1 = routed_round(&mut parties, &[]);
        let r2 = routed_round(&mut parties, &r1);
        // Party 0 handed party 1's full Round-2 message (a reshare for party 2) refuses it.
        let mut inbox0: Vec<TrioMsg> = r2.iter().filter_map(|m| m.recipient_view(0)).collect();
        inbox0[1] = r2[1].clone();
        assert_eq!(parties[0].step(&inbox0).unwrap_err(), FlowError::MalformedWireBytes);

        // The codec carries a whole reshare for whoever asks it to, so the refusals hold for
        // messages that came off the wire as well.
        let mut parties = small_parties(cfg);
        let r1 = routed_round(&mut parties, &[]);
        let off_wire = TrioMsg::from_wire_bytes(&r1[1].to_wire_bytes()).unwrap();
        assert_eq!(off_wire, r1[1]);
        assert_eq!(parties[0].step(&[off_wire]).unwrap_err(), FlowError::MalformedWireBytes);

        let mut parties = small_parties(cfg);
        let r1 = routed_round(&mut parties, &[]);
        let r2 = routed_round(&mut parties, &r1);
        let mut inbox0: Vec<TrioMsg> = r2.iter().filter_map(|m| m.recipient_view(0)).collect();
        inbox0[1] = TrioMsg::from_wire_bytes(&r2[1].to_wire_bytes()).unwrap();
        assert_eq!(inbox0[1], r2[1]);
        assert_eq!(parties[0].step(&inbox0).unwrap_err(), FlowError::MalformedWireBytes);

        // Party 1 reshares to party 2. Its reshare relabelled for party 0 is refused as well.
        let mut parties = small_parties(cfg);
        let r1 = routed_round(&mut parties, &[]);
        let r2 = routed_round(&mut parties, &r1);
        let mut inbox0: Vec<TrioMsg> = r2.iter().filter_map(|m| m.recipient_view(0)).collect();
        let TrioMsg::Round2(mut relabelled) = r2[1].clone() else { panic!() };
        relabelled.to_pos = 0;
        inbox0[1] = TrioMsg::Round2(relabelled);
        assert_eq!(parties[0].step(&inbox0).unwrap_err(), FlowError::MalformedWireBytes);
    }

    #[test]
    fn a_restarted_run_draws_fresh_coins_and_emits_the_same_stock() {
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        let mut first = small_parties(cfg);
        let mut second = small_parties(cfg);
        let a1 = routed_round(&mut first, &[]);
        let b1 = routed_round(&mut second, &[]);
        // The reshares are a function of the seeds, and each run hides them under a stream of its
        // own: a second run under the first one's stream would show where the two differ.
        for p in 0..3 {
            let (TrioMsg::Round1(x), TrioMsg::Round1(y)) = (&a1[p], &b1[p]) else { panic!() };
            assert_ne!(x.mask_nonce, y.mask_nonce, "party {p} reused its Round-1 stream");
            assert_ne!(x.beaver_ma, y.beaver_ma);
            assert_ne!(x.dabit_p1, y.dabit_p1);
        }
        let a2 = routed_round(&mut first, &a1);
        let b2 = routed_round(&mut second, &b1);
        for p in 0..3 {
            let (TrioMsg::Round2(x), TrioMsg::Round2(y)) = (&a2[p], &b2[p]) else { panic!() };
            assert_ne!(x.coin_commit, y.coin_commit, "party {p} reused its challenge coin");
            assert_ne!(x.dabit_p2, y.dabit_p2, "party {p} reused its Round-2 stream");
        }
        let s1 = run_dealerless_trio_protocol(&mut small_parties(cfg)).unwrap();
        let s2 = run_dealerless_trio_protocol(&mut small_parties(cfg)).unwrap();
        assert_eq!(s1, s2);
    }

    #[test]
    fn a_party_whose_two_pairwise_seeds_coincide_is_refused() {
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        assert_eq!(
            DealerlessTrioParty::new_with_config(0, [0, 1, 2], [0x44; 32], [0x44; 32], cfg).unwrap_err(),
            FlowError::InvalidParameters
        );
    }

    #[test]
    fn trio_seat_identity_roundtrip_debug_redaction_and_tamper_rejection() {
        let ed_sk = [0x5au8; 32];
        let (sec, pub_id) = TrioSeatSecret::generate_os(7, &ed_sk).unwrap();
        assert_eq!(sec.seat(), 7);
        assert_eq!(pub_id.seat(), 7);
        assert_eq!(sec.public(), &pub_id);
        let expected_vk = SigningKey::from_bytes(&ed_sk).verifying_key().to_bytes();
        assert_eq!(pub_id.ed25519_vk(), &expected_vk);
        assert!(pub_id.verify_owner(7, &expected_vk));
        assert!(!pub_id.verify_owner(8, &expected_vk));
        let mut wrong_vk = expected_vk;
        wrong_vk[0] ^= 1;
        assert!(!pub_id.verify_owner(7, &wrong_vk));

        // Redacted Debug on TrioSeatSecret must never leak secret key material.
        let dbg = format!("{sec:?}");
        assert!(
            !dbg.contains("ed25519_sk")
                && !dbg.contains("ristretto_sk")
                && !dbg.contains("mlkem_coins")
                && !dbg.contains("mlkem_dk"),
            "{dbg}"
        );

        // Public serialization roundtrip & tamper rejection.
        let pub_bytes = pub_id.to_bytes();
        assert_eq!(pub_bytes.len(), TrioSeatPublic::WIRE_BYTES);
        assert_eq!(TrioSeatPublic::from_bytes(&pub_bytes).unwrap(), pub_id);

        // Wrong magic, truncated, trailing byte, and corrupted fields must all return None.
        let mut bad_magic = pub_bytes.clone();
        bad_magic[7] = b'2';
        assert!(TrioSeatPublic::from_bytes(&bad_magic).is_none());
        assert!(TrioSeatPublic::from_bytes(&pub_bytes[..pub_bytes.len() - 1]).is_none());
        let mut trailing = pub_bytes.clone();
        trailing.push(0);
        assert!(TrioSeatPublic::from_bytes(&trailing).is_none());
        for idx in [8, 10, 42, 42 + MLKEM768_EK_BYTES, TrioSeatPublic::WIRE_BYTES - 1] {
            let mut flipped = pub_bytes.clone();
            flipped[idx] ^= 0x01;
            assert!(
                TrioSeatPublic::from_bytes(&flipped).is_none(),
                "corrupted TrioSeatPublic byte {idx} was accepted"
            );
        }

        // Even a validly signed identity Ristretto255 point ([0u8; 32]) must be rejected!
        let identity_pt = RistrettoPoint::default().compress().to_bytes();
        let signing_key = SigningKey::from_bytes(&ed_sk);
        let id_digest = seat_id_signing_digest(7, &identity_pt, &pub_id.mlkem_ek);
        let id_sig = signing_key.sign(&id_digest).to_bytes();
        let mut id_pub_bytes = pub_bytes.clone();
        id_pub_bytes[10..42].copy_from_slice(&identity_pt);
        id_pub_bytes[TrioSeatPublic::WIRE_BYTES - 64..].copy_from_slice(&id_sig);
        assert!(TrioSeatPublic::from_bytes(&id_pub_bytes).is_none());

        // Even a validly signed invalid ML-KEM-768 encapsulation key (all 0xff -> coeff 4095 >= 3329) must be rejected!
        let bad_mlkem_ek = [0xffu8; MLKEM768_EK_BYTES];
        let bad_ek_digest = seat_id_signing_digest(7, &pub_id.ristretto_pk, &bad_mlkem_ek);
        let bad_ek_sig = signing_key.sign(&bad_ek_digest).to_bytes();
        let mut bad_ek_pub_bytes = pub_bytes.clone();
        bad_ek_pub_bytes[42..42 + MLKEM768_EK_BYTES].copy_from_slice(&bad_mlkem_ek);
        bad_ek_pub_bytes[TrioSeatPublic::WIRE_BYTES - 64..].copy_from_slice(&bad_ek_sig);
        assert!(TrioSeatPublic::from_bytes(&bad_ek_pub_bytes).is_none());

        // Secret serialization roundtrip & tamper rejection.
        let sec_bytes = Zeroizing::new(sec.to_bytes());
        assert_eq!(sec_bytes.len(), SECRET_WIRE_BYTES);
        let sec2 = TrioSeatSecret::from_bytes(&sec_bytes).unwrap();
        assert_eq!(sec2.public(), &pub_id);
        assert_eq!(sec2.seat(), 7);
        assert!(TrioSeatSecret::from_bytes(&sec_bytes[..sec_bytes.len() - 1]).is_none());
        let mut sec_bad_magic = (*sec_bytes).clone();
        sec_bad_magic[0] ^= 0xff;
        assert!(TrioSeatSecret::from_bytes(&sec_bad_magic).is_none());
        // Mismatched ed25519_sk, ristretto_sk, and mlkem_coins must all fail validation.
        let pub_end = 8 + TrioSeatPublic::WIRE_BYTES;
        for idx in [pub_end, pub_end + 32, pub_end + 64] {
            let mut flipped = (*sec_bytes).clone();
            flipped[idx] ^= 0x01;
            assert!(
                TrioSeatSecret::from_bytes(&flipped).is_none(),
                "corrupted TrioSeatSecret byte {idx} was accepted"
            );
        }
    }

    #[test]
    fn pairwise_kem_agreement_and_mitm_replay_rejection() {
        let (sec1, pub1) = TrioSeatSecret::generate_os(1, &[0x11u8; 32]).unwrap();
        let (sec3, pub3) = TrioSeatSecret::generate_os(3, &[0x33u8; 32]).unwrap();
        let (sec4, pub4) = TrioSeatSecret::generate_os(4, &[0x44u8; 32]).unwrap();
        let ctx = [0xabu8; 32];

        let (seed_a, pkt_13) = sec1.encapsulate_pair_seed(&pub3, &ctx).unwrap();
        assert_eq!(pkt_13.len(), HANDSHAKE_PACKET_BYTES);
        let seed_b = sec3.decapsulate_pair_seed(&pub1, &ctx, &pkt_13).unwrap();
        assert_eq!(seed_a, seed_b);

        // Fresh encapsulation draws independent OS randomness and produces a distinct seed & packet.
        let (seed_a2, pkt_13_2) = sec1.encapsulate_pair_seed(&pub3, &ctx).unwrap();
        assert_ne!(pkt_13, pkt_13_2);
        assert_ne!(seed_a, seed_a2);
        assert_eq!(sec3.decapsulate_pair_seed(&pub1, &ctx, &pkt_13_2).unwrap(), seed_a2);

        // Swapped direction & self-encapsulation are rejected.
        assert_eq!(sec3.encapsulate_pair_seed(&pub1, &ctx).unwrap_err(), FlowError::InvalidParameters);
        assert_eq!(sec1.encapsulate_pair_seed(&pub1, &ctx).unwrap_err(), FlowError::InvalidParameters);
        assert_eq!(
            sec1.decapsulate_pair_seed(&pub3, &ctx, &pkt_13).unwrap_err(),
            FlowError::InvalidParameters
        );

        // Forged Ed25519 signature fails cleanly before decapsulation.
        let mut forged_sig = pkt_13.clone();
        *forged_sig.last_mut().unwrap() ^= 0x01;
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &ctx, &forged_sig).unwrap_err(),
            FlowError::InvalidShareSignature(1)
        );

        // Tampered ML-KEM-768 ciphertext fails Ed25519 verification before decapsulation.
        let mut tampered_ct = pkt_13.clone();
        tampered_ct[44] ^= 0x80;
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &ctx, &tampered_ct).unwrap_err(),
            FlowError::InvalidShareSignature(1)
        );

        // Wrong session_ctx replay fails both directly and if header ctx is rewritten.
        let wrong_ctx = [0xcdu8; 32];
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &wrong_ctx, &pkt_13).unwrap_err(),
            FlowError::MalformedWireBytes
        );
        let mut rewritten_ctx = pkt_13.clone();
        rewritten_ctx[12..44].copy_from_slice(&wrong_ctx);
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &wrong_ctx, &rewritten_ctx).unwrap_err(),
            FlowError::InvalidShareSignature(1)
        );

        // Replay to another higher seat fails cleanly.
        assert_eq!(
            sec4.decapsulate_pair_seed(&pub1, &ctx, &pkt_13).unwrap_err(),
            FlowError::MalformedWireBytes
        );
        let mut rewritten_higher = pkt_13.clone();
        rewritten_higher[10..12].copy_from_slice(&4u16.to_le_bytes());
        assert_eq!(
            sec4.decapsulate_pair_seed(&pub1, &ctx, &rewritten_higher).unwrap_err(),
            FlowError::InvalidShareSignature(1)
        );

        // Truncated, trailing, and bad-magic packets fail cleanly.
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &ctx, &pkt_13[..pkt_13.len() - 1]).unwrap_err(),
            FlowError::MalformedWireBytes
        );
        let mut trailing = pkt_13.clone();
        trailing.push(0);
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &ctx, &trailing).unwrap_err(),
            FlowError::MalformedWireBytes
        );
        let mut bad_magic = pkt_13.clone();
        bad_magic[0] = b'X';
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &ctx, &bad_magic).unwrap_err(),
            FlowError::MalformedWireBytes
        );

        // Seat 1 under the same Ed25519 and Ristretto keys and another ML-KEM key is another
        // identity. A seat that holds the first one does not agree with it on a seed.
        let coins_b = [0x77u8; MLKEM768_KEYGEN_SEED_BYTES];
        let (_, ek_b) = kem::generate_key_pair(coins_b).into_parts();
        let sig_b = SigningKey::from_bytes(&[0x11u8; 32])
            .sign(&seat_id_signing_digest(1, &pub1.ristretto_pk, ek_b.as_slice()))
            .to_bytes();
        let pub_end = 8 + TrioSeatPublic::WIRE_BYTES;
        let mut raw_b = Zeroizing::new(sec1.to_bytes());
        raw_b[8 + 42..8 + 42 + MLKEM768_EK_BYTES].copy_from_slice(ek_b.as_slice());
        raw_b[pub_end - 64..pub_end].copy_from_slice(&sig_b);
        raw_b[pub_end + 64..].copy_from_slice(&coins_b);
        let sec1_b = TrioSeatSecret::from_bytes(&raw_b).unwrap();
        assert_ne!(sec1_b.public(), &pub1);
        assert_eq!(sec1_b.public().ed25519_vk(), pub1.ed25519_vk());
        let (seed_1b, pkt_1b) = sec1_b.encapsulate_pair_seed(&pub3, &ctx).unwrap();
        assert_eq!(
            sec3.decapsulate_pair_seed(&pub1, &ctx, &pkt_1b).unwrap_err(),
            FlowError::InvalidShareSignature(1)
        );
        assert_eq!(sec3.decapsulate_pair_seed(sec1_b.public(), &ctx, &pkt_1b).unwrap(), seed_1b);

        // Sanity check sec4 agrees with pub3 too.
        let (s34_a, pkt_34) = sec3.encapsulate_pair_seed(&pub4, &ctx).unwrap();
        let s34_b = sec4.decapsulate_pair_seed(&pub3, &ctx, &pkt_34).unwrap();
        assert_eq!(s34_a, s34_b);
    }

    #[test]
    fn trio_msg_wire_codec_bounds_canonical_residues_and_flags() {
        let msgs = vec![
            TrioMsg::Round1(TrioRound1Msg {
                from_pos: 0,
                to_pos: 1,
                mask_nonce: [0x99; 32],
                beaver_c_bits: vec![0x05],
                beaver_ma: vec![1, 2, 3],
                mr_gf2: [10, 20],
                dabit_p1: vec![7, Q1 - 1],
                dabit_mb0: vec![[1, 2], [3, Q1 - 1]],
                mr1_q1: [11, 22],
            }),
            TrioMsg::Round2(TrioRound2Msg {
                from_pos: 1,
                to_pos: 2,
                dabit_p2: vec![42],
                dabit_mx1: vec![[3, 4]],
                mr2_q1: [5, 6],
                coin_commit: [0xaa; 32],
            }),
            TrioMsg::Round2(TrioRound2Msg {
                from_pos: 1,
                to_pos: 2,
                dabit_p2: Vec::new(),
                dabit_mx1: Vec::new(),
                mr2_q1: [0, 0],
                coin_commit: [0xbb; 32],
            }),
            TrioMsg::Round3(TrioRound3Msg { from_pos: 2, coin: [0xcc; 32] }),
            TrioMsg::Round4(TrioRound4Msg {
                from_pos: 0,
                v_gf2_rl: [(1, 2), (3, 4)],
                v_q1_1_rl: [(5, 6), (7, 8)],
                v_q1_2_rl: [(9, 10), (11, Q1 - 1)],
                sacrifice_commit: [0xdd; 32],
            }),
            TrioMsg::Round5(TrioRound5Msg {
                from_pos: 1,
                z_gf2_rl: [(1, 2), (3, 4)],
                z_q1_1_rl: [(5, 6), (7, 8)],
                z_q1_2_rl: [(9, 10), (11, 12)],
                t_gf2: [13, 14],
                t_q1_1: [15, 16],
                t_q1_2: [17, Q1 - 1],
            }),
            TrioMsg::RangeLayer { from_pos: 2, layer: 3, payload: vec![0xde, 0xad, 0xbe] },
            TrioMsg::RangeOutputs { from_pos: 0, payload: vec![0x01, 0x02] },
            TrioMsg::RangeMacCommit { from_pos: 1, commit: [0xee; 32] },
            TrioMsg::RangeMacReveal { from_pos: 2, sigma: 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210 },
        ];

        for m in &msgs {
            let wire = m.to_wire_bytes();
            assert_eq!(TrioMsg::from_wire_bytes(&wire).unwrap(), *m);
            // Truncation & trailing bytes must be rejected for every variant.
            assert_eq!(
                TrioMsg::from_wire_bytes(&wire[..wire.len() - 1]).unwrap_err(),
                FlowError::MalformedWireBytes
            );
            let mut trailing = wire.clone();
            trailing.push(0);
            assert_eq!(
                TrioMsg::from_wire_bytes(&trailing).unwrap_err(),
                FlowError::MalformedWireBytes
            );
        }

        // Redacted Round2 is compact (44 bytes) and carries flags == 0.
        let r2_redacted_wire = msgs[2].to_wire_bytes();
        assert_eq!(r2_redacted_wire.len(), 44);
        assert_eq!(r2_redacted_wire[9], FLAG_ROUND2_REDACTED);

        // Invalid flags rejected on both Round2 (flags = 2) and non-Round2 (flags = 1).
        let mut bad_r2_flag = r2_redacted_wire.clone();
        bad_r2_flag[9] = 2;
        assert_eq!(TrioMsg::from_wire_bytes(&bad_r2_flag).unwrap_err(), FlowError::MalformedWireBytes);
        let mut bad_r3_flag = msgs[3].to_wire_bytes();
        bad_r3_flag[9] = 1;
        assert_eq!(TrioMsg::from_wire_bytes(&bad_r3_flag).unwrap_err(), FlowError::MalformedWireBytes);

        // A triple count over `MAX_WIRE_TRIPLE_COUNT` is rejected
        // without allocating even on a tiny header-only buffer!
        let mut huge_r1 = Vec::new();
        huge_r1.extend_from_slice(MSG_MAGIC);
        huge_r1.push(1); // tag = Round1
        huge_r1.push(0); // flags
        huge_r1.push(0); // from_pos
        huge_r1.push(1); // to_pos
        huge_r1.extend_from_slice(&[0u8; 32]); // mask_nonce
        huge_r1.extend_from_slice(&[0u8; 32]); // mr_gf2
        huge_r1.extend_from_slice(&[0u8; 16]); // mr1_q1
        let over_max = (MAX_WIRE_TRIPLE_COUNT as u32) + 1;
        huge_r1.extend_from_slice(&over_max.to_le_bytes());
        huge_r1.extend_from_slice(&(over_max.div_ceil(8)).to_le_bytes());
        assert_eq!(TrioMsg::from_wire_bytes(&huge_r1).unwrap_err(), FlowError::MalformedWireBytes);

        // Non-zero high padding bit in Round1 beaver_c_bits rejected.
        let mut bad_pad_r1 = msgs[0].to_wire_bytes();
        // beaver_c_bits starts at offset 8+1+1+2+32+32+16+4+4 = 100, and n_triples = 3 so bit 3+ must be 0.
        assert_eq!(bad_pad_r1[100], 0x05);
        bad_pad_r1[100] |= 0x80;
        assert_eq!(TrioMsg::from_wire_bytes(&bad_pad_r1).unwrap_err(), FlowError::MalformedWireBytes);

        // Non-canonical F_Q1 residue (>= Q1) rejected with FlowError::NonCanonicalResidue.
        let mut bad_q1_r1 = msgs[0].to_wire_bytes();
        // mr1_q1[0] starts at offset 8+1+1+2+32+32 = 76.
        assert_eq!(bad_q1_r1[76..84], 11u64.to_le_bytes());
        bad_q1_r1[76..84].copy_from_slice(&Q1.to_le_bytes());
        assert_eq!(
            TrioMsg::from_wire_bytes(&bad_q1_r1).unwrap_err(),
            FlowError::NonCanonicalResidue
        );
        let mut bad_q1_r4 = msgs[4].to_wire_bytes();
        // v_q1_1_rl starts at offset 8+1+1+1+64 = 75.
        bad_q1_r4[75..83].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(
            TrioMsg::from_wire_bytes(&bad_q1_r4).unwrap_err(),
            FlowError::NonCanonicalResidue
        );

        // Out-of-range party position (>= 3) and self-addressed Round1/Round2 rejected.
        let mut bad_pos = msgs[3].to_wire_bytes();
        bad_pos[10] = 3;
        assert_eq!(TrioMsg::from_wire_bytes(&bad_pos).unwrap_err(), FlowError::MalformedWireBytes);
        let mut self_r1 = msgs[0].to_wire_bytes();
        self_r1[11] = self_r1[10];
        assert_eq!(TrioMsg::from_wire_bytes(&self_r1).unwrap_err(), FlowError::MalformedWireBytes);
        let mut self_r2 = r2_redacted_wire.clone();
        self_r2[11] = self_r2[10];
        assert_eq!(TrioMsg::from_wire_bytes(&self_r2).unwrap_err(), FlowError::MalformedWireBytes);

        // Full production budget Round1 (34,000 + 42,000 + range triples, reserve = true) round-trips cleanly.
        let prod_cfg = DealerlessTrioConfig::production(0, true);
        let mut prod_party =
            DealerlessTrioParty::new_with_config(0, [0, 1, 2], [0x11; 32], [0x33; 32], prod_cfg)
                .unwrap();
        let prod_r1 = TrioMsg::Round1(prod_party.round1_commit_and_reshare().unwrap());
        let prod_wire = prod_r1.to_wire_bytes();
        assert_eq!(TrioMsg::from_wire_bytes(&prod_wire).unwrap(), prod_r1);

        // The largest run `new_with_config` admits has more triples than twice the production
        // budget: the range check's own come on top. Its Round1 goes through the codec too.
        let widest = LtQ1Circuit::build(MAX_MASK_CANDIDATES);
        let widest_range = widest.n_and;
        assert!(widest_range > 0 && widest_range <= MAX_MASK_CANDIDATES * MAX_RANGE_AND_PER_CANDIDATE);
        // The range check's own messages at their largest are within the codec's bounds as well.
        assert!(widest.and_layers.len() <= MAX_WIRE_RANGE_LAYERS);
        assert!(widest
            .and_layers
            .iter()
            .all(|layer| (layer.len() * 2).div_ceil(8) <= MAX_WIRE_RANGE_PAYLOAD_BYTES));
        assert!(MAX_MASK_CANDIDATES.div_ceil(8) <= MAX_WIRE_RANGE_OUTPUT_BYTES);
        let max_cfg = DealerlessTrioConfig::custom(
            0,
            true,
            2 * MAX_PHASE1_AND_GATES,
            2 * MAX_PHASE2_AND_GATES,
        );
        let mut max_party =
            DealerlessTrioParty::new_with_config(0, [0, 1, 2], [0x11; 32], [0x33; 32], max_cfg)
                .unwrap();
        assert_eq!(
            max_party.n_triples,
            2 * (MAX_PHASE1_AND_GATES + MAX_PHASE2_AND_GATES) + widest_range
        );
        assert!(max_party.n_triples <= MAX_WIRE_TRIPLE_COUNT);
        assert_eq!(max_party.n_dabits, MAX_WIRE_DABIT_COUNT);
        let max_r1 = TrioMsg::Round1(max_party.round1_commit_and_reshare().unwrap());
        assert_eq!(TrioMsg::from_wire_bytes(&max_r1.to_wire_bytes()).unwrap(), max_r1);

        // Party `p` reshares to party `p + 1`: a reshare routed the other way round is refused.
        let mut backwards_r1 = msgs[0].to_wire_bytes();
        assert_eq!((backwards_r1[10], backwards_r1[11]), (0, 1));
        backwards_r1[11] = 2;
        assert_eq!(TrioMsg::from_wire_bytes(&backwards_r1).unwrap_err(), FlowError::MalformedWireBytes);
        let mut backwards_r2 = r2_redacted_wire.clone();
        assert_eq!((backwards_r2[10], backwards_r2[11]), (1, 2));
        backwards_r2[11] = 0;
        assert_eq!(TrioMsg::from_wire_bytes(&backwards_r2).unwrap_err(), FlowError::MalformedWireBytes);

        // Oversized RangeLayer payload length rejected without allocating.
        let mut huge_layer = Vec::new();
        huge_layer.extend_from_slice(MSG_MAGIC);
        huge_layer.push(6);
        huge_layer.push(0);
        huge_layer.push(0);
        huge_layer.extend_from_slice(&0u32.to_le_bytes());
        huge_layer.extend_from_slice(&(u32::MAX).to_le_bytes());
        assert_eq!(TrioMsg::from_wire_bytes(&huge_layer).unwrap_err(), FlowError::MalformedWireBytes);
    }

    fn run_end_to_end_via_kem_and_wire(roster: [u16; 3], slot_idx: u32, reserve: bool) {
        let session_ctx = hash_bytes(
            b"ssq/test/e2e-ctx/v1",
            &[
                &roster[0].to_le_bytes(),
                &roster[1].to_le_bytes(),
                &roster[2].to_le_bytes(),
                &slot_idx.to_le_bytes(),
            ],
        );

        // 1. Each seat independently generates its own OS identity (ZERO dealer).
        let ed_sks = [
            [0x10u8 ^ (roster[0] as u8); 32],
            [0x20u8 ^ (roster[1] as u8); 32],
            [0x30u8 ^ (roster[2] as u8); 32],
        ];
        let (sec0, pub0_raw) = TrioSeatSecret::generate_os(roster[0], &ed_sks[0]).unwrap();
        let (sec1, pub1_raw) = TrioSeatSecret::generate_os(roster[1], &ed_sks[1]).unwrap();
        let (sec2, pub2_raw) = TrioSeatSecret::generate_os(roster[2], &ed_sks[2]).unwrap();

        // Exchange & verify serialized TrioSeatPublic identities over the wire.
        let pub0 = TrioSeatPublic::from_bytes(&pub0_raw.to_bytes()).unwrap();
        let pub1 = TrioSeatPublic::from_bytes(&pub1_raw.to_bytes()).unwrap();
        let pub2 = TrioSeatPublic::from_bytes(&pub2_raw.to_bytes()).unwrap();
        assert!(pub0.verify_owner(roster[0], &SigningKey::from_bytes(&ed_sks[0]).verifying_key().to_bytes()));
        assert!(pub1.verify_owner(roster[1], &SigningKey::from_bytes(&ed_sks[1]).verifying_key().to_bytes()));
        assert!(pub2.verify_owner(roster[2], &SigningKey::from_bytes(&ed_sks[2]).verifying_key().to_bytes()));

        // 2. Establish 3 directed pairwise hybrid PQ seeds (lower -> higher), never pooling all 3 in one place.
        let (s01_a, pkt_01) = sec0.encapsulate_pair_seed(&pub1, &session_ctx).unwrap();
        let (s20_a, pkt_02) = sec0.encapsulate_pair_seed(&pub2, &session_ctx).unwrap();
        let (s12_a, pkt_12) = sec1.encapsulate_pair_seed(&pub2, &session_ctx).unwrap();

        let s01_b = sec1.decapsulate_pair_seed(&pub0, &session_ctx, &pkt_01).unwrap();
        let s20_b = sec2.decapsulate_pair_seed(&pub0, &session_ctx, &pkt_02).unwrap();
        let s12_b = sec2.decapsulate_pair_seed(&pub1, &session_ctx, &pkt_12).unwrap();
        assert_eq!(s01_a, s01_b);
        assert_eq!(s12_a, s12_b);
        assert_eq!(s20_a, s20_b);

        // 3. Drive all rounds of DealerlessTrioParty strictly through recipient_view -> to_wire_bytes -> from_wire_bytes.
        let cfg = DealerlessTrioConfig::custom(slot_idx, reserve, 16, 16);
        let mut parties = [
            DealerlessTrioParty::new_with_config(roster[0], roster, s01_a, s20_a, cfg).unwrap(),
            DealerlessTrioParty::new_with_config(roster[1], roster, s12_a, s01_b, cfg).unwrap(),
            DealerlessTrioParty::new_with_config(roster[2], roster, s20_b, s12_b, cfg).unwrap(),
        ];

        let mut inboxes: [Vec<Vec<u8>>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut finished: [Option<Vec<u8>>; 3] = [None, None, None];
        let mut saw_redacted_r2 = false;

        for _round in 0..32 {
            let mut outgoing = Vec::with_capacity(3);
            for (idx, party) in parties.iter_mut().enumerate() {
                let decoded: Vec<TrioMsg> = inboxes[idx]
                    .iter()
                    .map(|wire| TrioMsg::from_wire_bytes(wire).expect("valid TrioMsg wire frame"))
                    .collect();
                match party.step(&decoded).unwrap() {
                    TrioStep::Send(m) => outgoing.push(m),
                    TrioStep::Finished(bytes) => finished[idx] = Some(bytes),
                }
            }
            if finished.iter().all(Option::is_some) {
                break;
            }
            assert!(finished.iter().all(Option::is_none));
            inboxes = [Vec::new(), Vec::new(), Vec::new()];
            for m in &outgoing {
                for to in 0..3 {
                    if let Some(view) = m.recipient_view(to) {
                        let wire = view.to_wire_bytes();
                        if let TrioMsg::Round2(ref r2) = view {
                            if usize::from(r2.to_pos) != to {
                                assert_eq!(wire.len(), 44, "redacted Round2 must omit reshare bytes");
                                saw_redacted_r2 = true;
                            }
                        }
                        inboxes[to].push(wire);
                    }
                }
            }
        }
        assert!(saw_redacted_r2);

        // 4. Verify all 3 resulting ZLSTK001 ZeroLeakSeatStock blobs.
        let mut stocks: Vec<ZeroLeakSeatStock> = finished
            .into_iter()
            .map(|b| ZeroLeakSeatStock::from_bytes(&b.expect("finished")).expect("ZLSTK001 decode"))
            .collect();
        let p0 = stocks[0].take_slot(&roster, slot_idx).unwrap();
        let p1 = stocks[1].take_slot(&roster, slot_idx).unwrap();
        let p2 = stocks[2].take_slot(&roster, slot_idx).unwrap();

        let delta = p0.delta_mac ^ p1.delta_mac ^ p2.delta_mac;
        let alpha0 = add_mod(add_mod(p0.alpha_q1[0], p1.alpha_q1[0], Q1), p2.alpha_q1[0], Q1);
        let alpha1 = add_mod(add_mod(p0.alpha_q1[1], p1.alpha_q1[1], Q1), p2.alpha_q1[1], Q1);
        assert_ne!(delta, 0);
        assert_eq!(p0.term_masks.len(), if reserve { 5 } else { 4 });

        for m in 0..GAP_COUNT {
            let mut r_bits = 0u64;
            for k in 0..61 {
                let b = p0.gap_masks[m].bits[k].share
                    ^ p1.gap_masks[m].bits[k].share
                    ^ p2.gap_masks[m].bits[k].share;
                let mac = p0.gap_masks[m].bits[k].mac
                    ^ p1.gap_masks[m].bits[k].mac
                    ^ p2.gap_masks[m].bits[k].mac;
                assert_eq!(mac, if b { delta } else { 0 });
                if b {
                    r_bits |= 1u64 << k;
                }
            }
            assert!(r_bits < Q1);
            let r_q1 = add_mod(
                add_mod(p0.gap_masks[m].value_q1, p1.gap_masks[m].value_q1, Q1),
                p2.gap_masks[m].value_q1,
                Q1,
            );
            assert_eq!(r_q1, r_bits);
        }
        for i in 0..GAP_COUNT {
            let b = p0.da_bits[i].bit.share ^ p1.da_bits[i].bit.share ^ p2.da_bits[i].bit.share;
            let mac = p0.da_bits[i].bit.mac ^ p1.da_bits[i].bit.mac ^ p2.da_bits[i].bit.mac;
            assert_eq!(mac, if b { delta } else { 0 });
            let q = add_mod(
                add_mod(p0.da_bits[i].q1_share, p1.da_bits[i].q1_share, Q1),
                p2.da_bits[i].q1_share,
                Q1,
            );
            assert_eq!(q, u64::from(b));
            let m0 = add_mod(
                add_mod(p0.da_bits[i].q1_mac[0], p1.da_bits[i].q1_mac[0], Q1),
                p2.da_bits[i].q1_mac[0],
                Q1,
            );
            let m1 = add_mod(
                add_mod(p0.da_bits[i].q1_mac[1], p1.da_bits[i].q1_mac[1], Q1),
                p2.da_bits[i].q1_mac[1],
                Q1,
            );
            assert_eq!(m0, mul_mod(q, alpha0, Q1));
            assert_eq!(m1, mul_mod(q, alpha1, Q1));
        }
        for i in 0..16 {
            let a = p0.phase1_triples[i].a.share ^ p1.phase1_triples[i].a.share ^ p2.phase1_triples[i].a.share;
            let b = p0.phase1_triples[i].b.share ^ p1.phase1_triples[i].b.share ^ p2.phase1_triples[i].b.share;
            let c = p0.phase1_triples[i].c.share ^ p1.phase1_triples[i].c.share ^ p2.phase1_triples[i].c.share;
            assert_eq!(c, a & b);
            assert_eq!(
                p0.phase1_triples[i].c.mac ^ p1.phase1_triples[i].c.mac ^ p2.phase1_triples[i].c.mac,
                if c { delta } else { 0 }
            );
        }
    }

    #[test]
    fn dealerless_trio_end_to_end_via_os_identities_kem_and_wire_codec() {
        run_end_to_end_via_kem_and_wire([0, 1, 2], 0, false);
        run_end_to_end_via_kem_and_wire([1, 3, 4], 9, true);
    }

    #[test]
    fn horner_degree0_shift_catches_simultaneous_last_wire_and_mask_mac_error() {
        // Inject the same nonzero additive error `e` into both `beaver_ma[n - 1]` and `mr_gf2`
        // in Round 1. Without shifting the Horner polynomial by one factor of `χ`, `e` cancels
        // identically at degree 0 (`χ^0 = 1`) for every challenge `χ`. With the shift, the error
        // polynomial is `e · χ + e` (nonzero), so the Compare-View MAC check rejects.
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        let mut parties = small_parties(cfg);
        let mut r1 = routed_round(&mut parties, &[]);
        let err = 0xdead_beef_cafe_babe_0123_4567_89ab_cdefu128;
        let TrioMsg::Round1(ref mut m0) = r1[0] else { panic!() };
        *m0.beaver_ma.last_mut().unwrap() ^= err;
        m0.mr_gf2[0] ^= err;
        m0.mr_gf2[1] ^= err;

        let r2 = routed_round(&mut parties, &r1);
        let r3 = routed_round(&mut parties, &r2);
        let r4 = routed_round(&mut parties, &r3);
        let r5 = routed_round(&mut parties, &r4);
        let TrioMsg::Round5(ref m5_0) = r5[0] else { panic!() };
        let TrioMsg::Round5(ref m5_1) = r5[1] else { panic!() };
        let TrioMsg::Round5(ref m5_2) = r5[2] else { panic!() };
        // Specifically verify Compare-View MAC opening `z_gf2_rl` rejects (not only sacrifice `t_gf2`).
        for j in 0..2 {
            assert_eq!(
                verify_rss_open_u128([m5_0.z_gf2_rl[j], m5_1.z_gf2_rl[j], m5_2.z_gf2_rl[j]])
                    .unwrap_err(),
                FlowError::InconsistentShareCodeword
            );
        }
        for p in &mut parties {
            let to = p.pos();
            let inbox: Vec<TrioMsg> = r5.iter().filter_map(|m| m.recipient_view(to)).collect();
            assert_eq!(p.step(&inbox).unwrap_err(), FlowError::InconsistentShareCodeword);
        }
    }
}
