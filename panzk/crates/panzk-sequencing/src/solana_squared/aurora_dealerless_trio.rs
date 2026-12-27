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
//!   triple. [`TrioMsg::recipient_view`] says what each party may receive; [`DealerlessTrioParty::step`]
//!   refuses a reshare addressed to someone else.
//! - **Fresh challenge coins**: each party's coin is drawn from the operating system per run, so
//!   a run restarted with the same seeds and slot does not repeat challenges a cheating party saw in
//!   the aborted run. The emitted stock does not depend on the coins.

#![forbid(unsafe_code)]

use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use zeroize::{Zeroize, Zeroizing};

use super::flow_curve::{FLOW_TICKS, FlowError, Q1, add_mod, mul_mod, sub_mod};
use super::flow_zero_leak::{
    AuthBit, BeaverTripleShare, BitMask61Share, DaBitShare, MAX_PHASE1_AND_GATES,
    MAX_PHASE2_AND_GATES, ZeroLeakSeatPrep, gf128_mul,
};

const GAP_COUNT: usize = FLOW_TICKS - 1; // 127
const STOCK_MAGIC: &[u8; 8] = b"ZLSTK001";
const EXTRA_MASK_CANDIDATES: usize = 4;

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

/// Round-2 daBit-lift reshare (`p → p+1`) + broadcast coin commitment.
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
        PairXof::new(&[b"ssq/aurora-trio/pair/v1", tag, seed, &hdr])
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

        self.phase = PartyPhase::AwaitRound1;
        Ok(TrioRound1Msg {
            from_pos: self.pos as u8,
            to_pos: ((self.pos + 1) % 3) as u8,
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
        for i in 0..self.n_triples {
            self.beav_c_rl[i].1 = c_left[i];
            self.beav_ma_rl[i].1 = r1_from_prev.beaver_ma[i];
        }
        for j in 0..2 {
            self.mr_gf2_rl[j].1 = r1_from_prev.mr_gf2[j];
        }
        for k in 0..2 {
            if r1_from_prev.mr1_q1[k] >= Q1 {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.mr1_q1_rl[k].1 = r1_from_prev.mr1_q1[k];
        }
        for d in 0..self.n_dabits {
            if r1_from_prev.dabit_p1[d] >= Q1
                || r1_from_prev.dabit_mb0[d][0] >= Q1
                || r1_from_prev.dabit_mb0[d][1] >= Q1
            {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.dabit_p1_rl[d].1 = r1_from_prev.dabit_p1[d];
            self.dabit_mb0_rl[d][0].1 = r1_from_prev.dabit_mb0[d][0];
            self.dabit_mb0_rl[d][1].1 = r1_from_prev.dabit_mb0[d][1];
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
        for k in 0..2 {
            if r2_from_prev.mr2_q1[k] >= Q1 {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.mr2_q1_rl[k].1 = r2_from_prev.mr2_q1[k];
        }
        for d in 0..self.n_dabits {
            if r2_from_prev.dabit_p2[d] >= Q1
                || r2_from_prev.dabit_mx1[d][0] >= Q1
                || r2_from_prev.dabit_mx1[d][1] >= Q1
            {
                return Err(FlowError::NonCanonicalResidue);
            }
            self.dabit_p2_rl[d].1 = r2_from_prev.dabit_p2[d];
            self.dabit_mx1_rl[d][0].1 = r2_from_prev.dabit_mx1[d][0];
            self.dabit_mx1_rl[d][1].1 = r2_from_prev.dabit_mx1[d][1];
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
                    if fp >= 3 || seen[fp] {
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
    fn round1_reshares_reveal_every_triple_so_each_reaches_one_party_only() {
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
        // All three Round-1 reshares together give `c` and `Δ · a` of every triple outright.
        for i in 0..16 {
            let bit = |m: &TrioRound1Msg| (m.beaver_c_bits[i / 8] >> (i % 8)) & 1 == 1;
            let c = p0.phase1_triples[i].c.share ^ p1.phase1_triples[i].c.share ^ p2.phase1_triples[i].c.share;
            assert_eq!(bit(m0) ^ bit(m1) ^ bit(m2), c);
            let ma = p0.phase1_triples[i].a.mac ^ p1.phase1_triples[i].a.mac ^ p2.phase1_triples[i].a.mac;
            assert_eq!(m0.beaver_ma[i] ^ m1.beaver_ma[i] ^ m2.beaver_ma[i], ma);
        }
        // So the routing hands each party its left neighbour's reshare and nothing else ...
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
    }

    #[test]
    fn a_restarted_run_draws_fresh_coins_and_emits_the_same_stock() {
        let cfg = DealerlessTrioConfig::custom(0, false, 16, 16);
        let mut first = small_parties(cfg);
        let mut second = small_parties(cfg);
        let a1 = routed_round(&mut first, &[]);
        let b1 = routed_round(&mut second, &[]);
        assert_eq!(a1, b1, "reshares are a function of the seeds");
        let a2 = routed_round(&mut first, &a1);
        let b2 = routed_round(&mut second, &b1);
        for p in 0..3 {
            let (TrioMsg::Round2(x), TrioMsg::Round2(y)) = (&a2[p], &b2[p]) else { panic!() };
            assert_eq!(x.dabit_p2, y.dabit_p2);
            assert_ne!(x.coin_commit, y.coin_commit, "party {p} reused its challenge coin");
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
}
