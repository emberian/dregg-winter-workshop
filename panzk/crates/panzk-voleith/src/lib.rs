//! VOLE-in-the-head with a Quicksilver check, for the XOR-AND rows of [`panzk_xorand`].
//!
//! A circuit's rows are `w(out) = A(w) B(w) + C(w)` over `GF(2)` with XOR forms `A, B, C`. The
//! prover commits to the wires by VOLE-in-the-head ([`vole`]): for each committed wire `t` it
//! holds a bit `w_t` and a tag `v_t` in the MAC field `E = GF(2^320)` ([`field`]), and after the challenge `Delta` the verifier
//! holds the key `q_t = v_t + w_t Delta`. Keys and tags are linear, so a form `A` has tag
//! `v_A = sum v_i` and key `q_A = sum q_i + A.c Delta`, and for a row
//!
//! ```text
//! q_A q_B + Delta q_C' = v_A v_B + (a v_B + b v_A + v_C') Delta + (a b + c') Delta^2
//! ```
//!
//! with `C' = C + wire(out)` and `a, b, c'` the forms' bits. The row holds iff `a b + c' = 0`,
//! that is iff the left side is a polynomial of degree 1 in `Delta` whose coefficients
//! `(a0, a1) = (v_A v_B, a v_B + b v_A + v_C')` the prover knows. With `chi_k` uniform, the
//! prover sends `A~ = sum chi_k a1_k + u*` and `B~ = sum chi_k a0_k + v*`, where `(u*, v*)` is
//! a VOLE of a uniform field element (320 extra committed bits) that hides the sums, and the
//! verifier checks
//!
//! ```text
//! sum_k chi_k (q_A q_B + Delta q_C')_k + q* = B~ + A~ Delta.
//! ```
//!
//! A row that fails makes `sum_k chi_k (a b + c')_k` nonzero except with probability `2^-320`
//! over `chi`; then the two sides differ by a polynomial of degree exactly 2 in `Delta`, fixed
//! before `Delta`, which vanishes on at most two of the `2^{n_Delta}` keys. Lean:
//! `PanZk.Zkvm.VoleQs` (the check, the binding, and the composition with
//! `sha256_xorand_sound`).
//!
//! **Which wires are committed.** An input wire is either fixed (a public constant, its tag 0
//! and key `b Delta`) or committed. A row with `A` or `B` free of wires is linear in the wires
//! below it; its output is derived, with tag and key the linear combination, and no check.
//! Every other row's output is committed and checked. A public claim `L(w) = b` on a form is a
//! row with `A = B = 0` and `C' = L + b`, so it enters the same check.
//!
//! **Zero knowledge.** [`simulate`] is the honest-verifier simulator: given the three
//! challenges it samples the opened GGM leaves honestly, the corrections, `d`, the hash `u~`
//! and `A~` uniformly, and solves the verifier's two equations for `h_V` and `B~`. In the real
//! protocol those four uniform messages are masked by PRG output of the hidden leaves at
//! disjoint positions (corrections by tree `i`'s hidden leaf, the other three by tree 0's at the
//! witness, mask and hash-mask positions), so the distributions agree up to PRG security and
//! the hiding of the leaf commitments in the ROM. `tests/zk.rs` runs a deliberately non-hiding
//! variant ([`Masking::NoQsMask`]) and a distinguisher that recovers the secret from it.
//!
//! **Fiat-Shamir.** `chall1 = H(statement, iv, h_com, c)`, `chall2 = H(chall1, u~, h_V, d)`,
//! `chall3 = H(chall2, A~, B~, ctr)`: its low `n_Delta` bits are the hidden leaves, and the
//! `w_grind` bits above them must be zero (the prover increments `ctr`).
//!
//! **Soundness level.** [`Params::check`] requires every challenge round's round-by-round
//! error to be at most `2^-B`, with `B = 127` for the classical sets (FAEST-128's level) and
//! `B = 265` for the QROM sets: at `t = 2^64` quantum queries the QROM envelope charges
//! `t^2 eps` per round (Grover makes that tight), and `dsig-whir`'s envelope needs
//! `eps <= 2^-264.35` for 128 bits. The three rounds:
//!
//! * `chall1`, the consistency hash: `(2^{n_Delta})^3 2^{-320 r}` (FAEST v3 Corollary 10.27,
//!   over ordered triples);
//! * `chall2`, the batching: `2^-320`;
//! * `chall3`, `Delta` with grinding: `2 * 2^{-(n_Delta + w_grind)}` (a nonzero batched defect
//!   leaves a degree-2 polynomial in `Delta`).
//!
//! Lean: `PanZk.Zkvm.VoleQsRbr.Params.ok` is the same three conditions, and the round theorems
//! there take a parameter set satisfying it.

pub mod collab;
pub mod field;
pub mod ro;
pub mod vole;

use field::{FIELD_BITS, FIELD_WORDS, Gf, and_bit, at_bit, pack};
use panzk_xorand::{Circuit, Lin};
use ro::{DIGEST_BYTES, Digest, Ro};
use vole::{Com, Seed, SeedLen, VoleHash, words};
use zeroize::Zeroize;

/// Exact Fiat-Shamir challenge rounds of [`prove`] (`chall1`, `chall2`, `chall3`).
pub const PROVE_ROUNDS: usize = 3;
/// Exact Fiat-Shamir challenge rounds of [`prove_linked`] (`chall1`, `chall_link`, `chall2_linked`, `chall3`).
pub const LINKED_ROUNDS: usize = 4;

const QROM_RBR_CONST: f64 = 8.322;
const QROM_COLLISION_CONST: f64 = 12.640;
const QROM_SLACK: f64 = 0.023;
const LOG_QUERY_BUDGET: f64 = 64.0;
const DIGEST_BITS: f64 = (8 * DIGEST_BYTES) as f64;

fn sum_bits(a: f64, b: f64) -> f64 {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    if hi == f64::INFINITY {
        return lo;
    }
    lo - (1.0 + (lo - hi).exp2()).log2()
}

/// `[CDHZ25]` multi-round QROM soundness in bits at `t = 2^{log_t}` quantum queries for a protocol
/// whose exact Fiat-Shamir rounds have per-round RBR bits `round_rbr`.
fn qrom_bits_for_rounds_at(round_rbr: &[usize], log_t: f64) -> f64 {
    let k = round_rbr.len();
    let eff_rbr = round_rbr.iter().fold(f64::INFINITY, |acc, &b| sum_bits(acc, b as f64));
    let pair = 2.0 * log_t + (2.0 * k as f64 + 1.0) * (-log_t).exp2() * std::f64::consts::LOG2_E;
    let rbr_term = eff_rbr - QROM_RBR_CONST - pair;
    let collision_term = DIGEST_BITS - QROM_COLLISION_CONST - 3.0 * log_t;
    sum_bits(rbr_term, collision_term) - QROM_SLACK
}

/// `[CDHZ25]` multi-round QROM soundness in bits at `t = 2^64` quantum queries for a protocol
/// whose exact Fiat-Shamir rounds have per-round RBR bits `round_rbr`.
fn qrom_bits_for_rounds(round_rbr: &[usize]) -> f64 {
    qrom_bits_for_rounds_at(round_rbr, LOG_QUERY_BUDGET)
}

/// The largest grinding parameter [`Params`] accepts.
pub const MAX_GRIND: u32 = 16;
/// The most trees [`Params`] accepts: tree indices fit in the 8 low bits of the PRG tweak, so a
/// GGM node's tweak `tree ^ (node << 8)` (`node >= 1`) never equals a leaf expansion's `tree`.
pub const MAX_TREES: usize = 256;

/// The soundness level a parameter set is built for: every challenge round's error is at most
/// `2^-rbr_bits()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// FAEST-128's level: `2^-127` per round, 128-bit classical security.
    Classical,
    /// `2^-169` per round: `>= 80` bits against `2^40` quantum queries under the QROM envelope
    /// AND `>= 128` bits classical security (fast interactive/passkey profile).
    Everyday80,
    /// `2^-265` per round: 128 bits against `2^64` quantum queries under the QROM envelope,
    /// which charges `t^2 eps` per round.
    Qrom,
}

impl Level {
    pub const fn rbr_bits(self) -> usize {
        match self {
            Level::Classical => 127,
            Level::Everyday80 => 169,
            Level::Qrom => 265,
        }
    }
}

/// The VOLE parameters: tree `i` has depth `k[i]`, `n_Delta = sum k`, `w_grind` grinding bits,
/// GGM keys of `seed` bits, and a consistency hash of `hash_rows` field elements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub name: &'static str,
    pub k: Vec<usize>,
    pub w_grind: u32,
    pub seed: SeedLen,
    pub hash_rows: usize,
    pub level: Level,
}

/// `n` trees whose depths sum to `total`, as even as possible, deepest first.
fn split(total: usize, n: usize) -> Vec<usize> {
    (0..n).map(|i| total / n + usize::from(i < total % n)).collect()
}

/// The fewest hash rows that meet the consistency round at `level`: `320 r >= 3 n_Delta + B`.
const fn rows_for(n_delta: usize, level: Level) -> usize {
    (3 * n_delta + level.rbr_bits()).div_ceil(FIELD_BITS)
}

impl Params {
    /// FAEST-128s (v3, Table 3.2): `tau = 11`, `w_grind = 7`, so `n_Delta = 121`, eleven trees
    /// of depth 11; AES-128; classical.
    pub fn faest_128s() -> Self {
        Self { name: "faest-128s", k: vec![11; 11], w_grind: 7, seed: SeedLen::L128, hash_rows: rows_for(121, Level::Classical), level: Level::Classical }
    }

    /// FAEST-128f (v3, Table 3.2): `tau = 17`, `w_grind = 8`, so `n_Delta = 120 = 8 + 16 * 7`
    /// (`tau_1 = 120 mod 17 = 1` tree of depth 8, sixteen of depth 7, v3 Table 5.1).
    pub fn faest_128f() -> Self {
        Self { name: "faest-128f", k: split(120, 17), w_grind: 8, seed: SeedLen::L128, hash_rows: rows_for(120, Level::Classical), level: Level::Classical }
    }

    /// The Everyday80 profile: `tau = 16`, `n_Delta = 160` (sixteen trees of depth 10, `16,384`
    /// GGM leaves), `w_grind = 12` (`n_Delta + w_grind - 1 = 171 >= 169`), AES-256, three hash
    /// rows (`960 >= 3 * 160 + 169 = 649`): `>= 80` bits QROM at `t = 2^40` and `>= 128` bits
    /// classical.
    pub fn everyday_80() -> Self {
        Self {
            name: "everyday-80",
            k: split(160, 16),
            w_grind: 12,
            seed: SeedLen::L256,
            hash_rows: rows_for(160, Level::Everyday80),
            level: Level::Everyday80,
        }
    }

    /// The QROM set with `tau = 22`: `n_Delta = 250` (eight trees of depth 12, fourteen of 11;
    /// `61,440` GGM leaves), `w_grind = 16`, so `n_Delta + w_grind = 266`; AES-256; four hash rows.
    pub fn qrom_s() -> Self {
        Self { name: "qrom-s", k: split(250, 22), w_grind: 16, seed: SeedLen::L256, hash_rows: rows_for(250, Level::Qrom), level: Level::Qrom }
    }

    /// The QROM set with FAEST-256f's `tau` rounded to 33: `n_Delta = 250` (nineteen trees of
    /// depth 8, fourteen of 7), `w_grind = 16`.
    pub fn qrom_f() -> Self {
        Self { name: "qrom-f", k: split(250, 33), w_grind: 16, seed: SeedLen::L256, hash_rows: rows_for(250, Level::Qrom), level: Level::Qrom }
    }

    pub fn tau(&self) -> usize {
        self.k.len()
    }

    /// Bits of `Delta`.
    pub fn n_delta(&self) -> usize {
        self.k.iter().sum()
    }

    /// Bits of the consistency hash.
    pub fn hash_bits(&self) -> usize {
        FIELD_BITS * self.hash_rows
    }

    /// `-log2` of each challenge round's round-by-round error for [`prove`] (`PROVE_ROUNDS = 3`):
    /// `(chall1, chall2, chall3)`. `chall1`'s counts ordered triples of openings, `N^3` of them,
    /// as the Lean bound does (`VoleQsRbr.kos_round`).
    pub fn rbr_bits(&self) -> [usize; PROVE_ROUNDS] {
        let n = self.n_delta();
        [self.hash_bits().saturating_sub(3 * n), FIELD_BITS, (n + self.w_grind as usize).saturating_sub(1)]
    }

    /// `-log2` of each challenge round's round-by-round error for [`prove_linked`]
    /// (`LINKED_ROUNDS = 4`): `(chall1, chall_link, chall2_linked, chall3)`, where the caller
    /// supplies the link round's RBR error `link_rbr_bits` (e.g. `384` for a 3-rep `GF(2^128)` MAC).
    pub fn rbr_bits_linked(&self, link_rbr_bits: usize) -> [usize; LINKED_ROUNDS] {
        let [c1, c2, c3] = self.rbr_bits();
        [c1, link_rbr_bits, c2, c3]
    }

    /// QROM soundness in bits of [`prove`] (3 Fiat-Shamir rounds) at `2^64` quantum queries.
    pub fn qrom_bits(&self) -> f64 {
        qrom_bits_for_rounds(&self.rbr_bits())
    }

    /// QROM soundness in bits of [`prove`] (3 Fiat-Shamir rounds) at `2^{log_t}` quantum queries.
    pub fn qrom_bits_at_log_t(&self, log_t: f64) -> f64 {
        qrom_bits_for_rounds_at(&self.rbr_bits(), log_t)
    }

    /// QROM soundness in bits of [`prove_linked`] (4 Fiat-Shamir rounds) at `2^64` quantum queries.
    pub fn qrom_bits_linked(&self, link_rbr_bits: usize) -> f64 {
        qrom_bits_for_rounds(&self.rbr_bits_linked(link_rbr_bits))
    }

    /// QROM soundness in bits of [`prove_linked`] (4 Fiat-Shamir rounds) at `2^{log_t}` quantum queries.
    pub fn qrom_bits_linked_at_log_t(&self, link_rbr_bits: usize, log_t: f64) -> f64 {
        qrom_bits_for_rounds_at(&self.rbr_bits_linked(link_rbr_bits), log_t)
    }

    fn check_rounds(&self, round_rbr: &[usize]) -> Result<(), VoleError> {
        let b = self.level.rbr_bits();
        let level_ok = match self.level {
            Level::Classical => true,
            Level::Everyday80 => {
                self.seed == SeedLen::L256
                    && qrom_bits_for_rounds_at(round_rbr, 40.0) >= 80.0
                    && round_rbr.iter().all(|&r| r >= 128)
            }
            Level::Qrom => self.seed == SeedLen::L256 && qrom_bits_for_rounds(round_rbr) >= 128.0,
        };
        let structural = !self.k.is_empty()
            && self.tau() <= MAX_TREES
            && self.k.iter().all(|&k| (1..=18).contains(&k))
            && self.n_delta() <= FIELD_BITS
            && self.w_grind <= MAX_GRIND
            && self.hash_rows >= 1
            && round_rbr.iter().all(|&r| r >= b)
            && level_ok;
        structural.then_some(()).ok_or(VoleError::Params)
    }

    /// The structural bounds (trees of depth 1 to 18, `n_Delta <= 320`, `w_grind <= 16`, so
    /// the honest prover grinds `2^16` hashes at most) and the exact 3-round Fiat-Shamir bounds
    /// of [`prove`]. At [`Level::Qrom`], enforces 256-bit keys and `>= 128` bits under the
    /// multi-round `[CDHZ25]` QROM envelope across all 3 rounds.
    pub fn check(&self) -> Result<(), VoleError> {
        self.check_rounds(&self.rbr_bits())
    }

    /// [`Params::check`] for [`prove_linked`] (4 Fiat-Shamir rounds), counting `chall_link`'s
    /// round-by-round error `link_rbr_bits` in both the per-round check and the multi-round QROM
    /// envelope.
    pub fn check_linked(&self, link_rbr_bits: usize) -> Result<(), VoleError> {
        self.check_rounds(&self.rbr_bits_linked(link_rbr_bits))
    }

    fn offsets(&self) -> Vec<usize> {
        self.k.iter().scan(0, |acc, &k| {
            let o = *acc;
            *acc += k;
            Some(o)
        }).collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VoleError {
    /// The parameters fail [`Params::check`].
    Params,
    /// A fixed wire is not an input, or is fixed twice.
    Fixed,
    /// A claim names a wire outside the circuit.
    Claim,
    /// The witness has the wrong length, disagrees with a fixed wire, or fails a row or claim.
    Witness,
    /// A message has the wrong length or nonzero padding.
    Shape(&'static str),
    /// The recomputed leaf commitments do not hash to `h_com`.
    Commitment,
    /// The VOLE consistency check fails.
    Consistency,
    /// The grinding bits of `chall3` are not zero.
    Grinding,
    /// The Quicksilver check fails.
    Quicksilver,
}

/// A statement: the circuit, input wires fixed to public bits, and public values of forms.
#[derive(Clone, Debug)]
pub struct Instance<'a> {
    pub circuit: &'a Circuit,
    pub fixed: Vec<(u32, bool)>,
    pub claims: Vec<(Lin, bool)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    Fixed(bool),
    Committed(u32),
    Derived,
}

/// The wire classification and the VOLE layout of an instance.
#[derive(Clone, Debug)]
pub struct Shape {
    pub(crate) slots: Vec<Slot>,
    /// Rows checked by Quicksilver.
    pub(crate) nonlinear: Vec<usize>,
    /// Committed wires.
    pub ell: usize,
    /// `ell` rounded up to 320: the Quicksilver mask starts here.
    pub(crate) ell1: usize,
    /// VOLE length: `ell1 + 320 + 320 hash_rows`.
    pub lhat: usize,
    pub(crate) digest: Digest,
}

impl Shape {
    pub fn new(inst: &Instance<'_>, params: &Params) -> Result<Self, VoleError> {
        params.check()?;
        let c = inst.circuit;
        let mut slots = vec![Slot::Derived; c.wires()];
        let mut fixed = vec![None; c.inputs()];
        for &(i, b) in &inst.fixed {
            let f = fixed.get_mut(i as usize).ok_or(VoleError::Fixed)?;
            if f.replace(b).is_some() {
                return Err(VoleError::Fixed);
            }
        }
        if inst.claims.iter().any(|(l, _)| l.ws.iter().any(|&i| i as usize >= c.wires())) {
            return Err(VoleError::Claim);
        }
        let mut ell = 0u32;
        for (i, f) in fixed.iter().enumerate() {
            slots[i] = match f {
                Some(b) => Slot::Fixed(*b),
                None => {
                    ell += 1;
                    Slot::Committed(ell - 1)
                }
            };
        }
        let mut nonlinear = Vec::new();
        for (k, r) in c.rows().iter().enumerate() {
            if !r.a.ws.is_empty() && !r.b.ws.is_empty() {
                slots[r.out as usize] = Slot::Committed(ell);
                ell += 1;
                nonlinear.push(k);
            }
        }
        let ell = ell as usize;
        let ell1 = ell.next_multiple_of(FIELD_BITS);
        let lhat = ell1 + FIELD_BITS + params.hash_bits();
        let digest = statement_digest(inst, params);
        Ok(Self { slots, nonlinear, ell, ell1, lhat, digest })
    }

    /// Quicksilver constraints: the nonlinear rows and the claims.
    pub fn constraints(&self, inst: &Instance<'_>) -> usize {
        self.nonlinear.len() + inst.claims.len()
    }
}

fn statement_digest(inst: &Instance<'_>, params: &Params) -> Digest {
    let mut buf = Vec::new();
    let mut put = |x: u32| buf.extend_from_slice(&x.to_le_bytes());
    put(params.k.len() as u32);
    params.k.iter().for_each(|&k| put(k as u32));
    put(params.w_grind);
    put(params.seed.bits() as u32);
    put(params.hash_rows as u32);
    put(params.level.rbr_bits() as u32);
    let c = inst.circuit;
    put(c.inputs() as u32);
    put(c.rows().len() as u32);
    let lin = |l: &Lin, put: &mut dyn FnMut(u32)| {
        put(l.c as u32);
        put(l.ws.len() as u32);
        l.ws.iter().for_each(|&w| put(w));
    };
    for r in c.rows() {
        put(r.out);
        lin(&r.a, &mut put);
        lin(&r.b, &mut put);
        lin(&r.c, &mut put);
    }
    put(inst.fixed.len() as u32);
    for &(i, b) in &inst.fixed {
        put(i);
        put(b as u32);
    }
    put(inst.claims.len() as u32);
    for (l, b) in &inst.claims {
        lin(l, &mut put);
        put(*b as u32);
    }
    let mut ro = Ro::new(b"panzk-voleith/statement");
    ro.absorb(&buf);
    ro.digest()
}

/// The commitment message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Msg1 {
    pub iv: [u8; 16],
    pub h_com: Digest,
    /// `c_i = u_0 + u_i` for trees `1 .. tau`, `lhat` bits each.
    pub corrections: Vec<Vec<u64>>,
}

/// The consistency hash and the masked witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Msg2 {
    /// `H(u_0)`, `5 hash_rows` words.
    pub u_hash: Vec<u64>,
    pub h_v: Digest,
    /// `d = w + u_0` on the committed wires, `ell` bits.
    pub d: Vec<u64>,
}

/// The Quicksilver response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Msg3 {
    pub a_tilde: Gf,
    pub b_tilde: Gf,
}

/// One tree's opening: the path siblings and the hidden leaf's commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub siblings: Vec<Seed>,
    pub com: Com,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub msg1: Msg1,
    pub msg2: Msg2,
    pub msg3: Msg3,
    pub ctr: u32,
    pub openings: Vec<Opening>,
}

impl Proof {
    /// Encoded size: bit vectors in whole bytes, field elements in 40 bytes, keys in
    /// `lambda / 8`.
    pub fn byte_len(&self, shape: &Shape, params: &Params) -> usize {
        let corr = self.msg1.corrections.len() * shape.lhat.div_ceil(8);
        let open: usize = self.openings.iter().map(|o| params.seed.bytes() * o.siblings.len() + DIGEST_BYTES).sum();
        16 + DIGEST_BYTES + corr + 8 * self.msg2.u_hash.len() + DIGEST_BYTES + shape.ell.div_ceil(8) + 2 * 40 + 4 + open
    }

    /// Canonical byte serialization matching [`Proof::byte_len`] for `(shape, params)`.
    pub fn to_bytes(&self, shape: &Shape, params: &Params) -> Result<Vec<u8>, VoleError> {
        check_shapes(shape, params, &self.msg1, &self.msg2, &self.openings)?;
        let put_bits = |out: &mut Vec<u8>, words_slice: &[u64], bits: usize| {
            let nbytes = bits.div_ceil(8);
            for i in 0..nbytes {
                out.push(((words_slice[i / 8] >> (8 * (i % 8))) & 0xff) as u8);
            }
        };
        let mut out = Vec::with_capacity(self.byte_len(shape, params));
        out.extend_from_slice(&self.msg1.iv);
        out.extend_from_slice(&self.msg1.h_com);
        for c in &self.msg1.corrections {
            put_bits(&mut out, c, shape.lhat);
        }
        for &w in &self.msg2.u_hash {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&self.msg2.h_v);
        put_bits(&mut out, &self.msg2.d, shape.ell);
        out.extend_from_slice(&self.msg3.a_tilde.to_bytes());
        out.extend_from_slice(&self.msg3.b_tilde.to_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        let sb = params.seed.bytes();
        for o in &self.openings {
            for s in &o.siblings {
                out.extend_from_slice(&s[..sb]);
            }
            out.extend_from_slice(&o.com);
        }
        debug_assert_eq!(out.len(), self.byte_len(shape, params));
        Ok(out)
    }

    /// Strict canonical deserialization inverse to [`Proof::to_bytes`]: rejects truncation,
    /// trailing bytes, and non-zero padding bits above `shape.lhat` or `shape.ell`.
    pub fn from_bytes(bytes: &[u8], shape: &Shape, params: &Params) -> Result<Self, VoleError> {
        params.check()?;
        let corr_bytes = shape.lhat.div_ceil(8);
        let u_bytes = 8 * FIELD_WORDS * params.hash_rows;
        let d_bytes = shape.ell.div_ceil(8);
        let sb = params.seed.bytes();
        let open_bytes: usize = params.k.iter().map(|&k| sb * k + DIGEST_BYTES).sum();
        let want_len = 16
            + DIGEST_BYTES
            + (params.tau() - 1) * corr_bytes
            + u_bytes
            + DIGEST_BYTES
            + d_bytes
            + 80
            + 4
            + open_bytes;
        if bytes.len() != want_len {
            return Err(VoleError::Shape("proof byte length"));
        }
        let mut off = 0usize;
        let mut take = |n: usize| -> &[u8] {
            let s = &bytes[off..off + n];
            off += n;
            s
        };
        let unpack_bits = |raw: &[u8], bits: usize, label: &'static str| -> Result<Vec<u64>, VoleError> {
            if bits % 8 != 0 && let Some(&last) = raw.last() && (last >> (bits % 8)) != 0 {
                return Err(VoleError::Shape(label));
            }
            let mut ws = vec![0u64; words(bits)];
            for (i, &b) in raw.iter().enumerate() {
                ws[i / 8] |= (b as u64) << (8 * (i % 8));
            }
            Ok(ws)
        };
        let iv: [u8; 16] = take(16).try_into().unwrap();
        let h_com: Digest = take(DIGEST_BYTES).try_into().unwrap();
        let mut corrections = Vec::with_capacity(params.tau() - 1);
        for _ in 1..params.tau() {
            corrections.push(unpack_bits(take(corr_bytes), shape.lhat, "corrections")?);
        }
        let u_raw = take(u_bytes);
        let u_hash: Vec<u64> = u_raw.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let h_v: Digest = take(DIGEST_BYTES).try_into().unwrap();
        let d = unpack_bits(take(d_bytes), shape.ell, "d or u_hash")?;
        let a_tilde = Gf::from_bytes(take(40).try_into().unwrap());
        let b_tilde = Gf::from_bytes(take(40).try_into().unwrap());
        let ctr = u32::from_le_bytes(take(4).try_into().unwrap());
        let mut openings = Vec::with_capacity(params.tau());
        for &k in &params.k {
            let mut siblings = Vec::with_capacity(k);
            for _ in 0..k {
                let mut sd = [0u8; 32];
                sd[..sb].copy_from_slice(take(sb));
                siblings.push(sd);
            }
            let com: Com = take(DIGEST_BYTES).try_into().unwrap();
            openings.push(Opening { siblings, com });
        }
        debug_assert_eq!(off, bytes.len());
        let proof = Self {
            msg1: Msg1 { iv, h_com, corrections },
            msg2: Msg2 { u_hash, h_v, d },
            msg3: Msg3 { a_tilde, b_tilde },
            ctr,
            openings,
        };
        check_shapes(shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
        Ok(proof)
    }
}

/// Whether the Quicksilver response carries the `(u*, v*)` mask. Only the zero-knowledge
/// test uses anything but `Full`: `NoQsMask` is a protocol, prover and verifier alike, that is
/// sound and complete but sends `sum chi a1` in the clear.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Masking {
    Full,
    NoQsMask,
}

pub(crate) fn get_bit(x: &[u64], i: usize) -> bool {
    (x[i / 64] >> (i % 64)) & 1 == 1
}

pub(crate) fn chis(chall2: &Digest, n: usize) -> Vec<Gf> {
    let mut ro = Ro::new(b"panzk-voleith/chi");
    ro.absorb(chall2);
    let mut buf = vec![0u8; 40 * n];
    ro.squeeze(&mut buf);
    field::from_bytes_many(&buf)
}

/// The values the prover keeps between messages. Secret witness, GGM tree keys, VOLE masks and
/// tags are zeroized on drop.
pub struct ProverState<'a> {
    inst: Instance<'a>,
    shape: Shape,
    params: Params,
    w: Vec<bool>,
    heaps: Vec<Vec<Seed>>,
    coms: Vec<Vec<Com>>,
    u0: Vec<u64>,
    cols: Vec<Vec<u64>>,
    tags: Vec<Gf>,
    masking: Masking,
}

impl ProverState<'_> {
    fn zeroize_secrets(&mut self) {
        for b in &mut self.w {
            b.zeroize();
        }
        for heap in &mut self.heaps {
            for seed in heap {
                seed.zeroize();
            }
        }
        self.u0.zeroize();
        for col in &mut self.cols {
            col.zeroize();
        }
        for tag in &mut self.tags {
            for limb in &mut tag.0 {
                limb.0.zeroize();
            }
        }
    }
}

impl Drop for ProverState<'_> {
    fn drop(&mut self) {
        self.zeroize_secrets();
    }
}

/// Round 1: build the trees, the small VOLEs and the corrections. `w` is every wire (the
/// circuit's `eval`); it must satisfy the instance.
pub fn commit<'a>(inst: Instance<'a>, params: &Params, w: Vec<bool>, seed: [u8; 32], masking: Masking) -> Result<(Msg1, ProverState<'a>), VoleError> {
    Shape::new(&inst, params)?;
    let c = inst.circuit;
    let ok = w.len() == c.wires()
        && inst.fixed.iter().all(|&(i, b)| w[i as usize] == b)
        && c.sat(&w)
        && inst.claims.iter().all(|(l, b)| l.eval(&w) == *b);
    if !ok {
        return Err(VoleError::Witness);
    }
    commit_unchecked(inst, params, w, seed, masking)
}

/// [`commit`] without the check that `w` satisfies the instance: a prover that lies. Only the
/// soundness tests call it; `w` must still have one bit per wire.
#[doc(hidden)]
pub fn commit_unchecked<'a>(inst: Instance<'a>, params: &Params, w: Vec<bool>, seed: [u8; 32], masking: Masking) -> Result<(Msg1, ProverState<'a>), VoleError> {
    let shape = Shape::new(&inst, params)?;
    if w.len() != inst.circuit.wires() {
        return Err(VoleError::Witness);
    }
    let mut ro = Ro::new(b"panzk-voleith/prover");
    ro.absorb(&seed);
    let mut iv = [0u8; 16];
    ro.clone().absorb(b"iv").squeeze(&mut iv);
    let mut hc = Ro::new(b"panzk-voleith/h_com");
    hc.absorb(&iv);
    let len = params.seed;
    let tree_parts = dsig_field::par::map_range(params.k.len(), 1, |i| {
        let k = params.k[i];
        let mut root = [0u8; 32];
        ro.clone().absorb(b"root").absorb(&(i as u32).to_le_bytes()).squeeze(&mut root[..len.bytes()]);
        let heap = vole::expand_heap(&root, len, &iv, i as u32, k);
        root.zeroize();
        let leaves = &heap[1 << k..];
        let leaf_pairs = dsig_field::par::map_range(leaves.len(), 512, |j| {
            vole::leaf_commit(&leaves[j], len, &iv, i as u32, j as u32)
        });
        let (mut sds, cs): (Vec<Seed>, Vec<Com>) = leaf_pairs.into_iter().unzip();
        let (u, v) = vole::small_vole_prover(&sds, len, &iv, i as u32, shape.lhat, k);
        for sd in &mut sds {
            sd.zeroize();
        }
        (heap, cs, u, v)
    });
    let mut heaps = Vec::with_capacity(params.tau());
    let mut coms = Vec::with_capacity(params.tau());
    let mut us = Vec::with_capacity(params.tau());
    let mut cols = Vec::with_capacity(params.n_delta());
    for (heap, cs, u, v) in tree_parts {
        hc.absorb(cs.as_flattened());
        heaps.push(heap);
        coms.push(cs);
        us.push(u);
        cols.extend(v);
    }
    let u0 = us[0].clone();
    let corrections = us[1..].iter().map(|u| u.iter().zip(&u0).map(|(a, b)| a ^ b).collect()).collect();
    for u in &mut us {
        u.zeroize();
    }
    let tags = vole::transpose(&cols.iter().map(Vec::as_slice).collect::<Vec<_>>(), shape.lhat);
    let msg1 = Msg1 { iv, h_com: hc.digest(), corrections };
    Ok((msg1, ProverState { inst, shape, params: params.clone(), w, heaps, coms, u0, cols, tags, masking }))
}

impl ProverState<'_> {
    pub fn shape(&self) -> &Shape {
        &self.shape
    }

    /// Round 2: the consistency hash of `u_0` and of every column, and `d = w + u_0`.
    pub fn respond1(&self, chall1: &Digest) -> Msg2 {
        let h = VoleHash::new(chall1, self.shape.lhat, self.params.hash_rows);
        let u_hash = h.hash(&self.u0);
        let hw = FIELD_WORDS * h.rows();
        let mut vh_flat = vec![0u64; self.cols.len() * hw];
        dsig_field::par::for_each_aligned_chunk_mut(&mut vh_flat, hw, 8, |off, part| {
            let mut y_buf = vec![Gf::ZERO; h.blocks()];
            let c0 = off / hw;
            for (idx, dst) in part.chunks_exact_mut(hw).enumerate() {
                h.hash_into(&self.cols[c0 + idx], &mut y_buf, dst);
            }
        });
        let mut ro = Ro::new(b"panzk-voleith/h_v");
        for c in vh_flat.chunks_exact(hw) {
            ro.absorb_words(c);
        }
        Msg2 { u_hash, h_v: ro.digest(), d: self.masked_witness() }
    }

    /// `d = w + u_0` on the committed wires, `ell` bits.
    fn masked_witness(&self) -> Vec<u64> {
        let mut d = vec![0u64; words(self.shape.ell)];
        for (wire, s) in self.shape.slots.iter().enumerate() {
            if let Slot::Committed(t) = *s {
                let t = t as usize;
                if self.w[wire] ^ get_bit(&self.u0, t) {
                    d[t / 64] |= 1 << (t % 64);
                }
            }
        }
        d
    }

    /// Per wire, `(bit, tag)`.
    fn wire_tags(&self) -> Vec<Gf> {
        let c = self.inst.circuit;
        let mut tag = vec![Gf::ZERO; c.wires()];
        for (wire, s) in self.shape.slots.iter().enumerate().take(c.inputs()) {
            if let Slot::Committed(t) = *s {
                tag[wire] = self.tags[t as usize];
            }
        }
        let form = |l: &Lin, tag: &[Gf]| l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize]);
        for r in c.rows() {
            let o = r.out as usize;
            tag[o] = match self.shape.slots[o] {
                Slot::Committed(t) => self.tags[t as usize],
                _ if r.a.ws.is_empty() => and_bit(form(&r.b, &tag), r.a.c) + form(&r.c, &tag),
                _ => and_bit(form(&r.a, &tag), r.b.c) + form(&r.c, &tag),
            };
        }
        tag
    }

    /// Round 3: `A~, B~`.
    pub fn respond2(&self, chall2: &Digest) -> Msg3 {
        let c = self.inst.circuit;
        let tag = self.wire_tags();
        let w = &self.w;
        let chi = chis(chall2, self.shape.constraints(&self.inst));
        let form = |l: &Lin| (l.eval(w), l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize]));
        let (mut sa0, mut sa1) = (Gf::ZERO, Gf::ZERO);
        for (&k, &x) in self.shape.nonlinear.iter().zip(&chi) {
            let r = &c.rows()[k];
            let (a, va) = form(&r.a);
            let (b, vb) = form(&r.b);
            let (_, vc) = form(&r.c);
            let vc = vc + tag[r.out as usize];
            sa0 += x * (va * vb);
            sa1 += x * (and_bit(vb, a) + and_bit(va, b) + vc);
        }
        for ((l, _), &x) in self.inst.claims.iter().zip(&chi[self.shape.nonlinear.len()..]) {
            sa1 += x * form(l).1;
        }
        match self.masking {
            Masking::Full => {
                let u_star = at_bit(&self.u0, self.shape.ell1);
                let v_star = pack(&self.tags[self.shape.ell1..self.shape.ell1 + FIELD_BITS]);
                Msg3 { a_tilde: sa1 + u_star, b_tilde: sa0 + v_star }
            }
            Masking::NoQsMask => Msg3 { a_tilde: sa1, b_tilde: sa0 },
        }
    }

    /// Round 4: open every tree but its hidden leaf.
    pub fn open(&self, hidden: &[usize]) -> Vec<Opening> {
        self.params
            .k
            .iter()
            .enumerate()
            .map(|(i, &k)| Opening { siblings: vole::open(&self.heaps[i], k, hidden[i]), com: self.coms[i][hidden[i]] })
            .collect()
    }
}

/// The third challenge: `CHALL3_WORDS * 64` bits, of which `n_Delta + w_grind <= 336` are read.
pub type Chall3 = [u64; CHALL3_WORDS];
pub const CHALL3_WORDS: usize = 6;

/// Bits `[o, o + k)` of `x`, `k <= 18`.
pub(crate) fn bits_at(x: &[u64], o: usize, k: usize) -> usize {
    let lo = x[o / 64] >> (o % 64);
    let hi = if o % 64 + k > 64 { x[o / 64 + 1] << (64 - o % 64) } else { 0 };
    ((lo | hi) & ((1u64 << k) - 1)) as usize
}

/// The hidden leaf of every tree, and `Delta`, from the low `n_Delta` bits of `chall3`.
pub fn decode_delta(params: &Params, chall3: &Chall3) -> (Vec<usize>, Gf) {
    let hidden = params.offsets().iter().zip(&params.k).map(|(&o, &k)| bits_at(chall3, o, k)).collect();
    let mut d = [0u64; FIELD_WORDS];
    d.copy_from_slice(&chall3[..FIELD_WORDS]);
    vole::mask_tail(&mut d, params.n_delta());
    (hidden, field::from_words(&d))
}

/// What the verifier knows after the openings: the corrected columns and `Delta`.
pub(crate) struct View {
    pub(crate) cols: Vec<Vec<u64>>,
    pub(crate) delta: Gf,
    /// Column `col` belongs to a tree whose hidden index has bit `b` set.
    pub(crate) delta_bits: Vec<bool>,
}

pub(crate) fn check_shapes(shape: &Shape, params: &Params, msg1: &Msg1, msg2: &Msg2, openings: &[Opening]) -> Result<(), VoleError> {
    let nw = words(shape.lhat);
    let pad_ok = |x: &[u64], bits: usize| {
        let tail = if bits % 64 == 0 { 0 } else { x.get(bits / 64).map_or(0, |w| w >> (bits % 64)) };
        tail == 0 && x.iter().skip(bits.div_ceil(64)).all(|&w| w == 0)
    };
    if msg1.corrections.len() + 1 != params.tau() || msg1.corrections.iter().any(|c| c.len() != nw || !pad_ok(c, shape.lhat)) {
        return Err(VoleError::Shape("corrections"));
    }
    if msg2.d.len() != words(shape.ell) || !pad_ok(&msg2.d, shape.ell) || msg2.u_hash.len() != FIELD_WORDS * params.hash_rows {
        return Err(VoleError::Shape("d or u_hash"));
    }
    let b = params.seed.bytes();
    if openings.len() != params.tau()
        || openings.iter().zip(&params.k).any(|(o, &k)| o.siblings.len() != k || o.siblings.iter().any(|s| s[b..].iter().any(|&x| x != 0)))
    {
        return Err(VoleError::Shape("openings"));
    }
    Ok(())
}

fn view(shape: &Shape, params: &Params, msg1: &Msg1, openings: &[Opening], hidden: &[usize], delta: Gf) -> Result<View, VoleError> {
    let iv = &msg1.iv;
    let mut hc = Ro::new(b"panzk-voleith/h_com");
    hc.absorb(iv);
    let len = params.seed;
    let tree_views = dsig_field::par::map_range(params.k.len(), 1, |i| {
        let k = params.k[i];
        let o = &openings[i];
        let h = hidden[i];
        let keys = vole::reconstruct(&o.siblings, len, iv, i as u32, k, h);
        let pairs = dsig_field::par::map_range(keys.len(), 512, |j| match &keys[j] {
            Some(key) => {
                let (sd, com) = vole::leaf_commit(key, len, iv, i as u32, j as u32);
                (Some(sd), com)
            }
            None => (None, o.com),
        });
        let (sds, coms): (Vec<Option<Seed>>, Vec<Com>) = pairs.into_iter().unzip();
        let mut q = vole::small_vole_verifier(&sds, len, iv, i as u32, shape.lhat, k, h);
        let mut dbits = Vec::with_capacity(k);
        for (b, col) in q.iter_mut().enumerate() {
            let hb = (h >> b) & 1 == 1;
            if i > 0 && hb {
                for (x, y) in col.iter_mut().zip(&msg1.corrections[i - 1]) {
                    *x ^= y;
                }
            }
            dbits.push(hb);
        }
        (coms, q, dbits)
    });
    let mut cols = Vec::with_capacity(params.n_delta());
    let mut delta_bits = Vec::with_capacity(params.n_delta());
    for (coms, q, dbits) in tree_views {
        hc.absorb(coms.as_flattened());
        cols.extend(q);
        delta_bits.extend(dbits);
    }
    if hc.digest() != msg1.h_com {
        return Err(VoleError::Commitment);
    }
    Ok(View { cols, delta, delta_bits })
}

impl View {
    /// `h_V` digest over `H(Q_col) + Delta_col u~` for every column: the prover's `H(V_col)` when consistent.
    pub(crate) fn h_v(&self, h: &VoleHash, u_hash: &[u64]) -> Digest {
        let hw = FIELD_WORDS * h.rows();
        let mut flat = vec![0u64; self.cols.len() * hw];
        dsig_field::par::for_each_aligned_chunk_mut(&mut flat, hw, 8, |off, part| {
            let mut y_buf = vec![Gf::ZERO; h.blocks()];
            let c0 = off / hw;
            for (idx, dst) in part.chunks_exact_mut(hw).enumerate() {
                let col_idx = c0 + idx;
                h.hash_into(&self.cols[col_idx], &mut y_buf, dst);
                if self.delta_bits[col_idx] {
                    for (x, &m) in dst.iter_mut().zip(u_hash) {
                        *x ^= m;
                    }
                }
            }
        });
        let mut ro = Ro::new(b"panzk-voleith/h_v");
        for c in flat.chunks_exact(hw) {
            ro.absorb_words(c);
        }
        ro.digest()
    }

    /// Per wire, the key `q = v + w Delta`.
    pub(crate) fn wire_keys(&self, inst: &Instance<'_>, shape: &Shape, d: &[u64]) -> (Vec<Gf>, Vec<Gf>) {
        let raw = vole::transpose(&self.cols.iter().map(Vec::as_slice).collect::<Vec<_>>(), shape.lhat);
        let c = inst.circuit;
        let delta = self.delta;
        let mut key = vec![Gf::ZERO; c.wires()];
        let committed = |t: u32| raw[t as usize] + and_bit(delta, get_bit(d, t as usize));
        for (wire, s) in shape.slots.iter().enumerate().take(c.inputs()) {
            key[wire] = match *s {
                Slot::Fixed(b) => and_bit(delta, b),
                Slot::Committed(t) => committed(t),
                Slot::Derived => unreachable!("inputs are fixed or committed"),
            };
        }
        let form = |l: &Lin, key: &[Gf]| l.ws.iter().fold(and_bit(delta, l.c), |acc, &i| acc + key[i as usize]);
        for r in c.rows() {
            let o = r.out as usize;
            key[o] = match shape.slots[o] {
                Slot::Committed(t) => committed(t),
                _ if r.a.ws.is_empty() => and_bit(form(&r.b, &key), r.a.c) + form(&r.c, &key),
                _ => and_bit(form(&r.a, &key), r.b.c) + form(&r.c, &key),
            };
        }
        (key, raw)
    }

    /// `sum_k chi_k (q_A q_B + Delta q_C')_k`, and `q*`.
    pub(crate) fn qs_sum(&self, inst: &Instance<'_>, shape: &Shape, key: &[Gf], raw: &[Gf], chall2: &Digest) -> (Gf, Gf) {
        let c = inst.circuit;
        let delta = self.delta;
        let chi = chis(chall2, shape.constraints(inst));
        let form = |l: &Lin| l.ws.iter().fold(and_bit(delta, l.c), |acc, &i| acc + key[i as usize]);
        let mut s = Gf::ZERO;
        for (&k, &x) in shape.nonlinear.iter().zip(&chi) {
            let r = &c.rows()[k];
            let qc = form(&r.c) + key[r.out as usize];
            s += x * (form(&r.a) * form(&r.b) + delta * qc);
        }
        for ((l, b), &x) in inst.claims.iter().zip(&chi[shape.nonlinear.len()..]) {
            s += x * (delta * (form(l) + and_bit(delta, *b)));
        }
        (s, pack(&raw[shape.ell1..shape.ell1 + FIELD_BITS]))
    }
}

/// The verifier with the challenges given: the interactive protocol's decision.
#[doc(hidden)]
#[allow(clippy::too_many_arguments)]
pub fn verify_core(
    inst: &Instance<'_>,
    params: &Params,
    msg1: &Msg1,
    msg2: &Msg2,
    msg3: &Msg3,
    openings: &[Opening],
    chall1: &Digest,
    chall2: &Digest,
    chall3: &Chall3,
    masking: Masking,
) -> Result<(), VoleError> {
    let shape = Shape::new(inst, params)?;
    check_shapes(&shape, params, msg1, msg2, openings)?;
    let (hidden, delta) = decode_delta(params, chall3);
    let v = view(&shape, params, msg1, openings, &hidden, delta)?;
    let h = VoleHash::new(chall1, shape.lhat, params.hash_rows);
    if v.h_v(&h, &msg2.u_hash) != msg2.h_v {
        return Err(VoleError::Consistency);
    }
    let (key, raw) = v.wire_keys(inst, &shape, &msg2.d);
    let (s, q_star) = v.qs_sum(inst, &shape, &key, &raw, chall2);
    let lhs = match masking {
        Masking::Full => s + q_star,
        Masking::NoQsMask => s,
    };
    (lhs == msg3.b_tilde + msg3.a_tilde * delta).then_some(()).ok_or(VoleError::Quicksilver)
}

pub(crate) fn chall1(shape: &Shape, msg1: &Msg1) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/chall1");
    ro.absorb(&shape.digest).absorb(&msg1.iv).absorb(&msg1.h_com);
    for c in &msg1.corrections {
        ro.absorb_words(c);
    }
    ro.digest()
}

pub(crate) fn chall2(chall1: &Digest, msg2: &Msg2) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/chall2");
    ro.absorb(chall1).absorb_words(&msg2.u_hash).absorb(&msg2.h_v).absorb_words(&msg2.d);
    ro.digest()
}

/// The oracle state of `chall3` before the counter: the grinding loop clones it.
pub(crate) fn chall3_prefix(chall2: &Digest, msg3: &Msg3) -> Ro {
    let mut ro = Ro::new(b"panzk-voleith/chall3");
    ro.absorb(chall2).absorb(&msg3.a_tilde.to_bytes()).absorb(&msg3.b_tilde.to_bytes());
    ro
}

pub(crate) fn chall3_at(prefix: &Ro, ctr: u32) -> Chall3 {
    let mut ro = prefix.clone();
    ro.absorb(&ctr.to_le_bytes());
    let mut out = [0u8; 8 * CHALL3_WORDS];
    ro.squeeze(&mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

pub(crate) fn chall3(chall2: &Digest, msg3: &Msg3, ctr: u32) -> Chall3 {
    chall3_at(&chall3_prefix(chall2, msg3), ctr)
}

/// Bits `[n_Delta, n_Delta + w_grind)` of `chall3` are zero.
pub(crate) fn grinding_ok(params: &Params, c: &Chall3) -> bool {
    let (o, w) = (params.n_delta(), params.w_grind as usize);
    w == 0 || bits_at(c, o, w) == 0
}

/// Prove `inst` with the wires `w` (non-interactive, Fiat-Shamir).
pub fn prove(inst: Instance<'_>, params: &Params, w: Vec<bool>, seed: [u8; 32]) -> Result<Proof, VoleError> {
    prove_with(inst, params, w, seed, Masking::Full)
}

#[doc(hidden)]
pub fn prove_with(inst: Instance<'_>, params: &Params, w: Vec<bool>, seed: [u8; 32], masking: Masking) -> Result<Proof, VoleError> {
    let (msg1, st) = commit(inst, params, w, seed, masking)?;
    let (msg2, msg3, ctr, openings, _) = finish(&msg1, &st, params)?;
    Ok(Proof { msg1, msg2, msg3, ctr, openings })
}

/// [`prove`] with the wall time of its four phases: the commitment (trees, PRG, small VOLEs,
/// transpose), the consistency hash and `d`, the Quicksilver sums, and the grinding with the
/// openings.
pub fn prove_timed(inst: Instance<'_>, params: &Params, w: Vec<bool>, seed: [u8; 32]) -> Result<(Proof, [std::time::Duration; 4]), VoleError> {
    let t0 = std::time::Instant::now();
    let (msg1, st) = commit(inst, params, w, seed, Masking::Full)?;
    let t1 = t0.elapsed();
    let (msg2, msg3, ctr, openings, [t2, t3, t4]) = finish(&msg1, &st, params)?;
    Ok((Proof { msg1, msg2, msg3, ctr, openings }, [t1, t2, t3, t4]))
}

/// A Fiat-Shamir proof from a prover that skips the witness check (soundness tests only).
#[doc(hidden)]
pub fn prove_unchecked(inst: Instance<'_>, params: &Params, w: Vec<bool>, seed: [u8; 32]) -> Result<Proof, VoleError> {
    let (msg1, st) = commit_unchecked(inst, params, w, seed, Masking::Full)?;
    let (msg2, msg3, ctr, openings, _) = finish(&msg1, &st, params)?;
    Ok(Proof { msg1, msg2, msg3, ctr, openings })
}

/// Rounds 2 to 4 under Fiat-Shamir, and the wall time of each.
#[allow(clippy::type_complexity)]
fn finish(msg1: &Msg1, st: &ProverState<'_>, params: &Params) -> Result<(Msg2, Msg3, u32, Vec<Opening>, [std::time::Duration; 3]), VoleError> {
    let t = std::time::Instant::now();
    let c1 = chall1(&st.shape, msg1);
    let msg2 = st.respond1(&c1);
    let t2 = t.elapsed();
    let t = std::time::Instant::now();
    let c2 = chall2(&c1, &msg2);
    let msg3 = st.respond2(&c2);
    let t3 = t.elapsed();
    let t = std::time::Instant::now();
    let (ctr, openings) = grind_and_open(&c2, &msg3, st, params)?;
    Ok((msg2, msg3, ctr, openings, [t2, t3, t.elapsed()]))
}

/// Round 4 under Fiat-Shamir: the grinding counter and the openings.
fn grind_and_open(c2: &Digest, msg3: &Msg3, st: &ProverState<'_>, params: &Params) -> Result<(u32, Vec<Opening>), VoleError> {
    // With w_grind <= 16 a counter passes with probability 2^-16 per try, so 2^32 tries all
    // fail with probability below e^-65536; that event is reported, not a panic.
    let pre = chall3_prefix(c2, msg3);
    if params.w_grind == 0 {
        let (hidden, _) = decode_delta(params, &chall3_at(&pre, 0));
        return Ok((0, st.open(&hidden)));
    }
    let workers = dsig_field::par::threads();
    let per_worker = 256u64;
    let batch = (workers as u64) * per_worker;
    let mut base = 0u64;
    let mut found: Option<u32> = None;
    while base <= u32::MAX as u64 {
        let hits = dsig_field::par::map_range(workers, 1, |w| {
            let lo = base + (w as u64) * per_worker;
            let hi = (lo + per_worker).min(u32::MAX as u64 + 1);
            (lo..hi).find_map(|c| {
                let ctr = c as u32;
                grinding_ok(params, &chall3_at(&pre, ctr)).then_some(ctr)
            })
        });
        if let Some(ctr) = hits.into_iter().flatten().min() {
            found = Some(ctr);
            break;
        }
        base += batch;
    }
    let ctr = found.ok_or(VoleError::Grinding)?;
    let (hidden, _) = decode_delta(params, &chall3_at(&pre, ctr));
    Ok((ctr, st.open(&hidden)))
}

/// Claims whose forms or values depend on a challenge drawn after the witness is committed.
pub type LateClaims = Vec<(Lin, bool)>;

/// The link challenge: drawn after `Msg2` (whose `d` fixes the committed wires) and after an
/// external commitment `ext`, the other proof's, so that neither proof's witness can depend on it.
fn chall_link(chall1: &Digest, msg2: &Msg2, ext: &[u8]) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/link");
    ro.absorb(chall1).absorb_words(&msg2.u_hash).absorb(&msg2.h_v).absorb_words(&msg2.d);
    ro.absorb(&(ext.len() as u64).to_le_bytes()).absorb(ext);
    ro.digest()
}

/// `chall2` of a linked proof: the link challenge and the late claims it determined.
fn chall2_linked(link: &Digest, late: &[(Lin, bool)]) -> Digest {
    let mut buf = Vec::new();
    buf.extend_from_slice(&(late.len() as u32).to_le_bytes());
    for (l, b) in late {
        buf.extend_from_slice(&(l.c as u32).to_le_bytes());
        buf.extend_from_slice(&(l.ws.len() as u32).to_le_bytes());
        l.ws.iter().for_each(|w| buf.extend_from_slice(&w.to_le_bytes()));
        buf.extend_from_slice(&(*b as u32).to_le_bytes());
    }
    let mut ro = Ro::new(b"panzk-voleith/chall2-linked");
    ro.absorb(link).absorb(&buf);
    ro.digest()
}

/// The first half of a linked proof: committed, with `Msg2` (whose `d` fixes the committed
/// wires) sent. [`LinkedProver::commitment`] is what the other proof absorbs before drawing its
/// own challenge; [`LinkedProver::finish`] takes that proof's output as `ext`.
pub struct LinkedProver<'a> {
    st: ProverState<'a>,
    msg1: Msg1,
    msg2: Msg2,
    c1: Digest,
    params: Params,
}

/// Start a linked proof: commit and send `Msg2`. The wires `w` must satisfy the instance.
///
/// Uses [`Params::check_linked`] with a 400-bit oracle bound for the link round (`chall_link`);
/// callers whose link predicate has a larger per-round error (such as a MAC over a smaller field)
/// must additionally call [`Params::check_linked`] with their link's exact RBR bits.
pub fn commit_linked<'a>(inst: Instance<'a>, params: &Params, w: Vec<bool>, seed: [u8; 32]) -> Result<LinkedProver<'a>, VoleError> {
    params.check_linked(8 * DIGEST_BYTES)?;
    let (msg1, st) = commit(inst, params, w, seed, Masking::Full)?;
    let c1 = chall1(&st.shape, &msg1);
    let msg2 = st.respond1(&c1);
    Ok(LinkedProver { st, msg1, msg2, c1, params: params.clone() })
}

/// The digest of a linked proof's commitment (`chall1`, which covers the statement, the trees'
/// commitment and the corrections, and `Msg2`): what another proof absorbs to depend on it.
fn commitment_digest(c1: &Digest, msg2: &Msg2) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/linked-commitment");
    ro.absorb(c1).absorb_words(&msg2.u_hash).absorb(&msg2.h_v).absorb_words(&msg2.d);
    ro.digest()
}

impl LinkedProver<'_> {
    pub fn commitment(&self) -> Digest {
        commitment_digest(&self.c1, &self.msg2)
    }

    /// Finish: draw the link challenge from this proof's messages and `ext`, ask `late` for the
    /// late claims, refuse them if the wires do not satisfy them, batch them into the Quicksilver
    /// check and absorb them into `chall2`. Returns the proof and the late claims.
    pub fn finish(self, ext: &[u8], late: impl FnOnce(&Digest) -> LateClaims) -> Result<(Proof, LateClaims), VoleError> {
        let LinkedProver { mut st, msg1, msg2, c1, params } = self;
        let cl = chall_link(&c1, &msg2, ext);
        let extra = late(&cl);
        let wires = st.inst.circuit.wires();
        if extra.iter().any(|(l, _)| l.ws.iter().any(|&i| i as usize >= wires)) {
            return Err(VoleError::Claim);
        }
        if !extra.iter().all(|(l, b)| l.eval(&st.w) == *b) {
            return Err(VoleError::Witness);
        }
        st.inst.claims.extend(extra.iter().cloned());
        let c2 = chall2_linked(&cl, &extra);
        let msg3 = st.respond2(&c2);
        let (ctr, openings) = grind_and_open(&c2, &msg3, &st, &params)?;
        Ok((Proof { msg1, msg2, msg3, ctr, openings }, extra))
    }
}

/// A linked proof (the VOLE side of a MAC link between two proof systems) whose external input is
/// known up front: [`commit_linked`] then [`LinkedProver::finish`].
///
/// Soundness of a late claim rests on its challenge being drawn after the witness is fixed: `d`
/// binds the committed wires before `chall_link`, and `Delta` stays hidden until `chall3`.
pub fn prove_linked(
    inst: Instance<'_>,
    params: &Params,
    w: Vec<bool>,
    seed: [u8; 32],
    ext: &[u8],
    late: impl FnOnce(&Digest) -> LateClaims,
) -> Result<(Proof, LateClaims), VoleError> {
    commit_linked(inst, params, w, seed)?.finish(ext, late)
}

/// The commitment digest of a linked proof, as [`LinkedProver::commitment`] gave it to the
/// other proof: the verifier recomputes it to check that proof absorbed this one.
///
/// Validates `params` and the proof's vector shapes before hashing so malformed variable-length
/// fields cannot enter `chall1` or `commitment_digest` before downstream checks run.
pub fn linked_commitment(inst: &Instance<'_>, params: &Params, proof: &Proof) -> Result<Digest, VoleError> {
    params.check_linked(8 * DIGEST_BYTES)?;
    let shape = Shape::new(inst, params)?;
    check_shapes(&shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
    Ok(commitment_digest(&chall1(&shape, &proof.msg1), &proof.msg2))
}

/// The link challenge a linked proof was made under, from which the verifier computes the late
/// claims it expects.
pub fn link_challenge(inst: &Instance<'_>, params: &Params, proof: &Proof, ext: &[u8]) -> Result<Digest, VoleError> {
    params.check_linked(8 * DIGEST_BYTES)?;
    let shape = Shape::new(inst, params)?;
    check_shapes(&shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
    Ok(chall_link(&chall1(&shape, &proof.msg1), &proof.msg2, ext))
}

/// Verify a linked proof against `ext` and the late claims the caller computed from
/// [`link_challenge`]: a caller that takes the late claims from the prover instead has no link.
pub fn verify_linked(inst: &Instance<'_>, params: &Params, proof: &Proof, ext: &[u8], late: &[(Lin, bool)]) -> Result<(), VoleError> {
    params.check_linked(8 * DIGEST_BYTES)?;
    let shape = Shape::new(inst, params)?;
    check_shapes(&shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
    let c1 = chall1(&shape, &proof.msg1);
    let cl = chall_link(&c1, &proof.msg2, ext);
    let c2 = chall2_linked(&cl, late);
    let c3 = chall3(&c2, &proof.msg3, proof.ctr);
    if !grinding_ok(params, &c3) {
        return Err(VoleError::Grinding);
    }
    let mut all = inst.clone();
    all.claims.extend(late.iter().cloned());
    verify_core(&all, params, &proof.msg1, &proof.msg2, &proof.msg3, &proof.openings, &c1, &c2, &c3, Masking::Full)
}

pub fn verify(inst: &Instance<'_>, params: &Params, proof: &Proof) -> Result<(), VoleError> {
    verify_with(inst, params, proof, Masking::Full)
}

#[doc(hidden)]
pub fn verify_with(inst: &Instance<'_>, params: &Params, proof: &Proof, masking: Masking) -> Result<(), VoleError> {
    let shape = Shape::new(inst, params)?;
    check_shapes(&shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
    let c1 = chall1(&shape, &proof.msg1);
    let c2 = chall2(&c1, &proof.msg2);
    let c3 = chall3(&c2, &proof.msg3, proof.ctr);
    if !grinding_ok(params, &c3) {
        return Err(VoleError::Grinding);
    }
    verify_core(inst, params, &proof.msg1, &proof.msg2, &proof.msg3, &proof.openings, &c1, &c2, &c3, masking)
}

/// The challenges a Fiat-Shamir proof was made under: `(chall1, chall2, chall3)`.
pub fn challenges(inst: &Instance<'_>, params: &Params, proof: &Proof) -> Result<(Digest, Digest, Chall3), VoleError> {
    let shape = Shape::new(inst, params)?;
    let c1 = chall1(&shape, &proof.msg1);
    let c2 = chall2(&c1, &proof.msg2);
    Ok((c1, c2, chall3(&c2, &proof.msg3, proof.ctr)))
}

/// What a verifier knows after checking a Fiat-Shamir proof: the key of every wire, `Delta`
/// and the batching coefficients `chi`. For distinguishers in the zero-knowledge test.
#[doc(hidden)]
pub fn verifier_view(inst: &Instance<'_>, params: &Params, proof: &Proof) -> Result<(Vec<Gf>, Gf, Vec<Gf>), VoleError> {
    let shape = Shape::new(inst, params)?;
    check_shapes(&shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
    let (_, c2, c3) = challenges(inst, params, proof)?;
    if !grinding_ok(params, &c3) {
        return Err(VoleError::Grinding);
    }
    let (hidden, delta) = decode_delta(params, &c3);
    let v = view(&shape, params, &proof.msg1, &proof.openings, &hidden, delta)?;
    let (key, _) = v.wire_keys(inst, &shape, &proof.msg2.d);
    Ok((key, delta, chis(&c2, shape.constraints(inst))))
}

/// The honest-verifier simulator: a transcript for the challenges `(chall1, chall2, chall3)`
/// without a witness. The GGM trees are honest; the corrections, `d`, `u~` and `A~` are
/// uniform; `h_V` and `B~` are the values the verifier's two checks force.
pub fn simulate(
    inst: &Instance<'_>,
    params: &Params,
    chall1: &Digest,
    chall2: &Digest,
    chall3: &Chall3,
    seed: [u8; 32],
) -> Result<(Msg1, Msg2, Msg3, Vec<Opening>), VoleError> {
    let shape = Shape::new(inst, params)?;
    let mut ro = Ro::new(b"panzk-voleith/simulator");
    ro.absorb(&seed);
    let uniform = |label: &[u8], bits: usize| {
        let mut buf = vec![0u8; 8 * words(bits)];
        ro.clone().absorb(label).squeeze(&mut buf);
        let mut x: Vec<u64> = buf.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        vole::mask_tail(&mut x, bits);
        x
    };
    let mut iv = [0u8; 16];
    ro.clone().absorb(b"iv").squeeze(&mut iv);
    let (hidden, delta) = decode_delta(params, chall3);
    let mut hc = Ro::new(b"panzk-voleith/h_com");
    hc.absorb(&iv);
    let mut openings = Vec::new();
    let len = params.seed;
    for (i, &k) in params.k.iter().enumerate() {
        let mut root = [0u8; 32];
        ro.clone().absorb(b"root").absorb(&(i as u32).to_le_bytes()).squeeze(&mut root[..len.bytes()]);
        let heap = vole::expand_heap(&root, len, &iv, i as u32, k);
        let coms: Vec<Com> = heap[1 << k..].iter().enumerate().map(|(j, key)| vole::leaf_commit(key, len, &iv, i as u32, j as u32).1).collect();
        coms.iter().for_each(|x| {
            hc.absorb(x);
        });
        openings.push(Opening { siblings: vole::open(&heap, k, hidden[i]), com: coms[hidden[i]] });
    }
    let corrections = (1..params.tau()).map(|i| uniform(&[b'c', i as u8], shape.lhat)).collect();
    let msg1 = Msg1 { iv, h_com: hc.digest(), corrections };
    let u_hash = uniform(b"u_hash", params.hash_bits());
    let d = uniform(b"d", shape.ell);
    let v = view(&shape, params, &msg1, &openings, &hidden, delta)?;
    let h = VoleHash::new(chall1, shape.lhat, params.hash_rows);
    let h_v = v.h_v(&h, &u_hash);
    let msg2 = Msg2 { u_hash, h_v, d };
    let (key, raw) = v.wire_keys(inst, &shape, &msg2.d);
    let (s, q_star) = v.qs_sum(inst, &shape, &key, &raw, chall2);
    let a_tilde = field::from_words(&uniform(b"a_tilde", FIELD_BITS));
    let msg3 = Msg3 { a_tilde, b_tilde: s + q_star + a_tilde * delta };
    Ok((msg1, msg2, msg3, openings))
}

#[cfg(test)]
mod state_tests {
    use super::*;
    use panzk_xorand::Circuit;

    #[test]
    fn prover_state_zeroizes_all_secrets() {
        let c = Circuit::parse("xorand inputs 2 rows 1 outputs 1\n2 | 0 0 | 0 1 | 0\n0 2").unwrap();
        let w = c.eval(&[true, true]);
        let inst = Instance { circuit: &c, fixed: vec![], claims: vec![] };
        let (_, mut st) = commit(inst, &Params::faest_128f(), w, [0xA5; 32], Masking::Full).unwrap();
        assert!(st.w.iter().any(|&b| b));
        assert!(st.u0.iter().any(|&x| x != 0));
        assert!(st.heaps.iter().flatten().any(|s| s.iter().any(|&b| b != 0)));
        assert!(st.cols.iter().flatten().any(|&x| x != 0));
        assert!(st.tags.iter().any(|g| *g != Gf::ZERO));
        st.zeroize_secrets();
        assert!(st.w.iter().all(|&b| !b));
        assert!(st.u0.iter().all(|&x| x == 0));
        assert!(st.heaps.iter().flatten().all(|s| s.iter().all(|&b| b == 0)));
        assert!(st.cols.iter().flatten().all(|&x| x == 0));
        assert!(st.tags.iter().all(|g| *g == Gf::ZERO));
    }

    #[test]
    fn oversized_msg1_and_msg2_fail_shape_immediately_before_grinding() {
        let c = Circuit::parse("xorand inputs 2 rows 1 outputs 1\n2 | 0 0 | 0 1 | 0\n0 2").unwrap();
        let w = c.eval(&[true, true]);
        let inst = Instance { circuit: &c, fixed: vec![], claims: vec![] };
        let p = Params::faest_128f();
        let proof = prove(inst.clone(), &p, w.clone(), [0x11; 32]).unwrap();
        let shape = Shape::new(&inst, &p).unwrap();

        // Proof codec roundtrip and rejection checks.
        let bytes = proof.to_bytes(&shape, &p).unwrap();
        assert_eq!(bytes.len(), proof.byte_len(&shape, &p));
        assert_eq!(Proof::from_bytes(&bytes, &shape, &p).unwrap(), proof);
        assert!(matches!(Proof::from_bytes(&bytes[..bytes.len() - 1], &shape, &p), Err(VoleError::Shape(_))));
        let mut long = bytes.clone();
        long.push(0);
        assert!(matches!(Proof::from_bytes(&long, &shape, &p), Err(VoleError::Shape(_))));

        // Break ctr so grinding would fail if reached, and oversize Msg1 / Msg2 slices.
        let mut bad_corr = proof.clone();
        bad_corr.ctr = bad_corr.ctr.wrapping_add(1);
        bad_corr.msg1.corrections[0].extend_from_slice(&[0u64; 1024]);
        assert_eq!(verify(&inst, &p, &bad_corr), Err(VoleError::Shape("corrections")));
        assert_eq!(verify_with(&inst, &p, &bad_corr, Masking::NoQsMask), Err(VoleError::Shape("corrections")));
        assert_eq!(verify_linked(&inst, &p, &bad_corr, b"ext", &[]), Err(VoleError::Shape("corrections")));

        let mut bad_d = proof.clone();
        bad_d.ctr = bad_d.ctr.wrapping_add(1);
        bad_d.msg2.d.extend_from_slice(&[0u64; 1024]);
        assert_eq!(verify(&inst, &p, &bad_d), Err(VoleError::Shape("d or u_hash")));
        assert_eq!(verify_with(&inst, &p, &bad_d, Masking::NoQsMask), Err(VoleError::Shape("d or u_hash")));
        assert_eq!(verify_linked(&inst, &p, &bad_d, b"ext", &[]), Err(VoleError::Shape("d or u_hash")));

        let mut bad_u = proof;
        bad_u.ctr = bad_u.ctr.wrapping_add(1);
        bad_u.msg2.u_hash.extend_from_slice(&[0u64; 1024]);
        assert_eq!(verify(&inst, &p, &bad_u), Err(VoleError::Shape("d or u_hash")));
        assert_eq!(verify_linked(&inst, &p, &bad_u, b"ext", &[]), Err(VoleError::Shape("d or u_hash")));
    }
}
