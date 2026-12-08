//! Ergonomic Pancake app-glue (`pub`/`sec`, angelic `@witness`, typed coprocessor FFI) and
//! zero-copy dCBOR/COSE & JWT slice decoders over a shared binary VOLE-in-the-head witness table.
//!
//! Mirrors `lean/PanZk/Zkvm/AppGlue.lean` and `lean/PanZk/Zkvm/CodecGlue.lean`:
//!
//! * **`pub` / `sec` declarations ([`Qual`], [`VarDecl`], [`SliceDecl`]):** separate public
//!   statement inputs from secret memory slices and registers.
//! * **Angelic `@witness` blocks ([`GlueBuilder::witness_var`], [`GlueStmt::Witness`]):** allocate
//!   a prover-chosen secret register immediately guarded by a Pancake assertion constraint
//!   (`AppGlue.angelic_witness_sound`).
//! * **Typed coprocessor FFI ([`CoprocKind`]: `@sha256`, `@blake3`, `@chacha20_poly1305`,
//!   `@dfa`):** 1-line FFI calls over shared zero-copy memory slices lowered into a single unified
//!   [`panzk_xorand::Circuit`] with Lean-checked wire offsets (`sha256_msg_wire_offset`,
//!   `blake3_msg_wire_offset`, `chacha20_pt_wire_offset`) and proved in zero knowledge via
//!   [`panzk_voleith`] (e.g. `Params::qrom_s()` for 128-bit post-quantum QROM ZK).
//! * **Zero-copy codec glue ([`CoseKeyCommitmentGlue`], [`JwtClaimsSliceGlue`],
//!   [`ChaCha20Poly1305Glue`]):** reusable dCBOR/COSE_Key ES256 and JWT claims slice decoders
//!   composed with `@sha256`, `@blake3`, and `@chacha20_poly1305`.

use std::collections::HashMap;
use std::sync::Arc;

use dsig_realcrypto::sha256::{H0 as SHA256_H0, compress as sha256_compress, pad as sha256_pad};
use panzk_voleith::{Instance, Params, Proof as VoleProof, VoleError};
use panzk_xorand::blake3::{
    BLAKE3_INPUT_BITS, BLOCK_LEN as BLAKE3_BLOCK_LEN, CHUNK_END, CHUNK_LEN as BLAKE3_CHUNK_LEN,
    CHUNK_START, IV as BLAKE3_IV, ROOT, blake3_block_len_wire, blake3_compress,
    blake3_counter_wire, blake3_cv_wire, blake3_flags_wire, blake3_hash, blake3_hash_trace,
    blake3_inputs,
};
use panzk_xorand::chacha20::{
    CHACHA20_INPUT_BITS, POLY1305_ACC_IN_WIRE, POLY1305_BLOCK_WIRE, POLY1305_INPUT_BITS,
    POLY1305_R_WIRE, POLY1305_S_WIRE, aead_poly1305_data, chacha20_block_bytes,
    chacha20_counter_wire, chacha20_inputs, chacha20_key_wire, chacha20_nonce_wire,
    chacha20_plaintext_wire, chacha20_poly1305_encrypt, chacha20_xor_block, clamp_poly1305_r,
    poly1305_step, poly1305_step_inputs, poly1305_step_ref,
};
use panzk_xorand::{Circuit, Lin, Row, sha256, sha256_hin_wire, sha256_inputs_words};

// ---------------------------------------------------------------------------
// Lean-checked coprocessor wire-offset constants (`PanZk.Zkvm.AppGlue`)
// ---------------------------------------------------------------------------

/// Exact bit offset of byte `d`, bit `j < 8` in SHA-256's big-endian 32-bit word layout
/// (`PanZk.Zkvm.AppGlue.sha256MsgWireOffset`).
pub const fn sha256_msg_wire_offset(d: usize, j: usize) -> usize {
    let b = d % 64;
    let t = b / 4;
    let byte_in_word = 3 - (b % 4);
    256 + 32 * t + 8 * byte_in_word + j
}

/// Exact bit offset of byte `d`, bit `j < 8` in BLAKE3's little-endian 32-bit word layout
/// (`PanZk.Zkvm.AppGlue.blake3MsgWireOffset`).
pub const fn blake3_msg_wire_offset(d: usize, j: usize) -> usize {
    256 + 8 * (d % 64) + j
}

/// Exact bit offset of plaintext byte `d`, bit `j < 8` in ChaCha20's layout
/// (`PanZk.Zkvm.AppGlue.chacha20PtWireOffset`).
pub const fn chacha20_pt_wire_offset(d: usize, j: usize) -> usize {
    384 + 8 * (d % 64) + j
}

// ---------------------------------------------------------------------------
// Surface AST: `Qual`, `VarDecl`, `SliceDecl`, `CoprocKind`, `GlueStmt`
// ---------------------------------------------------------------------------

/// Visibility qualifier matching `PanZk.Zkvm.AppGlue.Qual`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Qual {
    Pub,
    Sec,
}

/// Identifier of a 64-bit register declared in a [`GlueProgram`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VarId(pub usize);

/// Identifier of a contiguous zero-copy memory slice declared in a [`GlueProgram`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SliceId(pub usize);

/// Register declaration (`pub` or `sec`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarDecl {
    pub id: VarId,
    pub qual: Qual,
    pub name: String,
    pub is_witness: bool,
}

/// Contiguous zero-copy memory slice declaration (`words` 64-bit words).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceDecl {
    pub id: SliceId,
    pub base_cell: usize,
    pub words: usize,
    pub qual: Qual,
    pub name: String,
}

/// Typed coprocessor FFI targets matching `PanZk.Zkvm.AppGlue.CoprocKind`.
#[derive(Clone, Debug)]
pub enum CoprocKind {
    /// `@sha256`: hashes `in_bytes` bytes -> `32`-byte digest (`4` words).
    Sha256 { in_bytes: usize },
    /// `@blake3`: hashes `in_bytes` bytes (`<= 1024` single chunk) -> `32`-byte digest (`4` words).
    Blake3 { in_bytes: usize },
    /// `@chacha20_poly1305`: RFC 8439 AEAD (`key || nonce || aad || pt -> ct || tag`).
    ChaCha20Poly1305 { aad_bytes: usize, pt_bytes: usize },
    /// `@dfa`: finite automaton XOR-AND circuit over `len` bytes (`pad` zero pad) -> `1`-word accept flag.
    Dfa { len: usize, pad: usize, circuit: Arc<Circuit> },
}

impl CoprocKind {
    /// Canonical call ID (`AppGlue.CoprocKind.callId`).
    pub fn call_id(&self) -> usize {
        match self {
            CoprocKind::Sha256 { .. } => 0,
            CoprocKind::Blake3 { .. } => 1,
            CoprocKind::ChaCha20Poly1305 { .. } => 2,
            CoprocKind::Dfa { .. } => 3,
        }
    }

    /// Number of 64-bit words read from `in_slice` (`AppGlue.CoprocKind.inWords`).
    pub fn in_words(&self) -> usize {
        match *self {
            CoprocKind::Sha256 { in_bytes } | CoprocKind::Blake3 { in_bytes } => in_bytes.div_ceil(8),
            CoprocKind::ChaCha20Poly1305 { aad_bytes, pt_bytes } => {
                4 + 2 + aad_bytes.div_ceil(8) + pt_bytes.div_ceil(8)
            }
            CoprocKind::Dfa { len, .. } => len.div_ceil(8),
        }
    }

    /// Number of 64-bit words written to `out_slice` (`AppGlue.CoprocKind.outWords`).
    pub fn out_words(&self) -> usize {
        match *self {
            CoprocKind::Sha256 { .. } | CoprocKind::Blake3 { .. } => 4,
            CoprocKind::ChaCha20Poly1305 { pt_bytes, .. } => pt_bytes.div_ceil(8) + 2,
            CoprocKind::Dfa { .. } => 1,
        }
    }

    /// Input bits per primary coprocessor block (`AppGlue.CoprocKind.inBitsPerBlock`).
    pub fn in_bits_per_block(&self) -> usize {
        match *self {
            CoprocKind::Sha256 { .. } => 768,
            CoprocKind::Blake3 { .. } => BLAKE3_INPUT_BITS,
            CoprocKind::ChaCha20Poly1305 { .. } => CHACHA20_INPUT_BITS,
            CoprocKind::Dfa { len, .. } => 8 * len,
        }
    }

    /// Primary block count (`AppGlue.CoprocKind.blocks`).
    pub fn blocks(&self) -> usize {
        match *self {
            CoprocKind::Sha256 { in_bytes } => (in_bytes + 9).div_ceil(64),
            CoprocKind::Blake3 { in_bytes } => if in_bytes == 0 { 1 } else { in_bytes.div_ceil(64) },
            CoprocKind::ChaCha20Poly1305 { pt_bytes, .. } => 1 + pt_bytes.div_ceil(64),
            CoprocKind::Dfa { .. } => 1,
        }
    }
}

/// Memory-free Pancake glue expressions over 64-bit words.
#[derive(Clone, Debug)]
pub enum GlueExp {
    Const(u64),
    Var(VarId),
    Add(Box<GlueExp>, Box<GlueExp>),
    Sub(Box<GlueExp>, Box<GlueExp>),
    Mul(Box<GlueExp>, Box<GlueExp>),
    Xor(Box<GlueExp>, Box<GlueExp>),
    And(Box<GlueExp>, Box<GlueExp>),
    Or(Box<GlueExp>, Box<GlueExp>),
    Shr(Box<GlueExp>, usize),
    Shl(Box<GlueExp>, usize),
    Eq(Box<GlueExp>, Box<GlueExp>),
    Lt(Box<GlueExp>, Box<GlueExp>),
    /// Signed 64-bit two's-complement less-than (`a <s b ? 1 : 0`).
    Slt(Box<GlueExp>, Box<GlueExp>),
}

impl GlueExp {
    pub fn konst(v: u64) -> Self {
        GlueExp::Const(v)
    }

    pub fn var(v: VarId) -> Self {
        GlueExp::Var(v)
    }

    pub fn add(a: Self, b: Self) -> Self {
        GlueExp::Add(Box::new(a), Box::new(b))
    }

    pub fn sub(a: Self, b: Self) -> Self {
        GlueExp::Sub(Box::new(a), Box::new(b))
    }

    pub fn mul(a: Self, b: Self) -> Self {
        GlueExp::Mul(Box::new(a), Box::new(b))
    }

    pub fn xor(a: Self, b: Self) -> Self {
        GlueExp::Xor(Box::new(a), Box::new(b))
    }

    pub fn and(a: Self, b: Self) -> Self {
        GlueExp::And(Box::new(a), Box::new(b))
    }

    pub fn or(a: Self, b: Self) -> Self {
        GlueExp::Or(Box::new(a), Box::new(b))
    }

    pub fn shr(a: Self, shift: usize) -> Self {
        assert!(shift < 64, "shift must be < 64");
        GlueExp::Shr(Box::new(a), shift)
    }

    pub fn shl(a: Self, shift: usize) -> Self {
        assert!(shift < 64, "shift must be < 64");
        GlueExp::Shl(Box::new(a), shift)
    }

    pub fn eq(a: Self, b: Self) -> Self {
        GlueExp::Eq(Box::new(a), Box::new(b))
    }

    pub fn lt(a: Self, b: Self) -> Self {
        GlueExp::Lt(Box::new(a), Box::new(b))
    }

    pub fn slt(a: Self, b: Self) -> Self {
        GlueExp::Slt(Box::new(a), Box::new(b))
    }
}

/// Surface statements of a [`GlueProgram`] (mirrors `PanZk.Zkvm.AppGlue.GlueStmt`).
#[derive(Clone, Debug)]
pub enum GlueStmt {
    Assign { dst: VarId, expr: GlueExp },
    Load { dst: VarId, slice: SliceId, word_offset: usize },
    Store { slice: SliceId, word_offset: usize, expr: GlueExp },
    AssertZero(GlueExp),
    AssertEq(GlueExp, GlueExp),
    AssertLt(GlueExp, GlueExp),
    /// Angelic `@witness`: constrains prover-chosen register `dst` with `guard == 0`.
    Witness { dst: VarId, guard: GlueExp },
    /// Constant-time zero-copy slice mux (`dst = src_vars[idx_var]` for `idx_var < count`).
    MuxSelect { dst: VarId, idx_var: VarId, src_vars: Vec<VarId>, count: usize },
    /// 1-line typed coprocessor FFI call on shared zero-copy slices (`in_slice -> out_slice`).
    Ffi { kind: CoprocKind, in_slice: SliceId, out_slice: SliceId },
}

/// A typed, Lean-aligned Pancake app-glue program with `pub`/`sec` inputs, angelic `@witness`
/// registers, and 1-line coprocessor FFI calls.
#[derive(Clone, Debug)]
pub struct GlueProgram {
    pub vars: Vec<VarDecl>,
    pub slices: Vec<SliceDecl>,
    pub body: Vec<GlueStmt>,
}

/// Ergonomic builder for constructing a [`GlueProgram`].
#[derive(Default)]
pub struct GlueBuilder {
    vars: Vec<VarDecl>,
    slices: Vec<SliceDecl>,
    next_cell: usize,
    body: Vec<GlueStmt>,
}

impl GlueBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    fn alloc_var(&mut self, qual: Qual, name: impl Into<String>, is_witness: bool) -> VarId {
        let id = VarId(self.vars.len());
        self.vars.push(VarDecl { id, qual, name: name.into(), is_witness });
        id
    }

    /// Declare a `pub` 64-bit input register.
    pub fn pub_var(&mut self, name: impl Into<String>) -> VarId {
        self.alloc_var(Qual::Pub, name, false)
    }

    /// Declare a `sec` 64-bit input or scratch register.
    pub fn sec_var(&mut self, name: impl Into<String>) -> VarId {
        self.alloc_var(Qual::Sec, name, false)
    }

    /// Declare an angelic `@witness` `sec` register immediately guarded by `guard(dst) == 0`.
    pub fn witness_var(&mut self, name: impl Into<String>, guard: impl FnOnce(VarId) -> GlueExp) -> VarId {
        let id = self.alloc_var(Qual::Sec, name, true);
        let g = guard(id);
        self.body.push(GlueStmt::Witness { dst: id, guard: g });
        id
    }

    /// Declare a `pub` zero-copy memory slice of `words` 64-bit words.
    pub fn pub_slice(&mut self, name: impl Into<String>, words: usize) -> SliceId {
        let id = SliceId(self.slices.len());
        let base_cell = self.next_cell;
        self.next_cell += words;
        self.slices.push(SliceDecl { id, base_cell, words, qual: Qual::Pub, name: name.into() });
        id
    }

    /// Declare a `sec` zero-copy memory slice of `words` 64-bit words.
    pub fn sec_slice(&mut self, name: impl Into<String>, words: usize) -> SliceId {
        let id = SliceId(self.slices.len());
        let base_cell = self.next_cell;
        self.next_cell += words;
        self.slices.push(SliceDecl { id, base_cell, words, qual: Qual::Sec, name: name.into() });
        id
    }

    /// Zero-copy load of word `word_offset` from `slice` into a fresh `sec` register.
    pub fn load_word(&mut self, slice: SliceId, word_offset: usize, name: impl Into<String>) -> VarId {
        assert!(word_offset < self.slices[slice.0].words, "word_offset out of slice bounds");
        let dst = self.sec_var(name);
        self.body.push(GlueStmt::Load { dst, slice, word_offset });
        dst
    }

    /// Zero-copy load of every word of `slice` into fresh registers.
    pub fn load_slice(&mut self, slice: SliceId, prefix: &str) -> Vec<VarId> {
        let n = self.slices[slice.0].words;
        (0..n).map(|i| self.load_word(slice, i, format!("{prefix}_{i}"))).collect()
    }

    pub fn store_word(&mut self, slice: SliceId, word_offset: usize, expr: GlueExp) {
        assert!(word_offset < self.slices[slice.0].words, "word_offset out of slice bounds");
        self.body.push(GlueStmt::Store { slice, word_offset, expr });
    }

    pub fn assign(&mut self, dst: VarId, expr: GlueExp) {
        self.body.push(GlueStmt::Assign { dst, expr });
    }

    pub fn assert_zero(&mut self, expr: GlueExp) {
        self.body.push(GlueStmt::AssertZero(expr));
    }

    pub fn assert_eq(&mut self, a: GlueExp, b: GlueExp) {
        self.body.push(GlueStmt::AssertEq(a, b));
    }

    pub fn assert_lt(&mut self, a: GlueExp, b: GlueExp) {
        self.body.push(GlueStmt::AssertLt(a, b));
    }

    /// Assert `((var >> shift) & mask) == expected`.
    pub fn assert_masked_eq(&mut self, v: VarId, shift: usize, mask: u64, expected: u64) {
        let shifted = if shift == 0 { GlueExp::var(v) } else { GlueExp::shr(GlueExp::var(v), shift) };
        let masked = if mask == u64::MAX { shifted } else { GlueExp::and(shifted, GlueExp::konst(mask)) };
        self.assert_eq(masked, GlueExp::konst(expected));
    }

    /// Constant-time branchless zero-copy mux selecting `src_vars[idx_var]` (`0 <= idx_var < count`).
    pub fn mux_select(&mut self, idx_var: VarId, src_vars: Vec<VarId>, name: impl Into<String>) -> VarId {
        let count = src_vars.len();
        assert!(count >= 1, "mux_select requires at least one candidate");
        let dst = self.sec_var(name);
        self.body.push(GlueStmt::MuxSelect { dst, idx_var, src_vars, count });
        dst
    }

    /// 1-line typed coprocessor FFI dispatch (`@sha256`, `@blake3`, `@chacha20_poly1305`, `@dfa`)
    /// over shared zero-copy memory slices!
    pub fn ffi(&mut self, kind: CoprocKind, in_slice: SliceId, out_slice: SliceId) {
        assert_eq!(
            self.slices[in_slice.0].words,
            kind.in_words(),
            "FFI input slice word count must match CoprocKind::in_words"
        );
        assert_eq!(
            self.slices[out_slice.0].words,
            kind.out_words(),
            "FFI output slice word count must match CoprocKind::out_words"
        );
        self.body.push(GlueStmt::Ffi { kind, in_slice, out_slice });
    }

    pub fn build(self) -> GlueProgram {
        GlueProgram { vars: self.vars, slices: self.slices, body: self.body }
    }
}

// ---------------------------------------------------------------------------
// Unified XOR-AND circuit compiler + VOLE-in-the-head ZK prover/verifier
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AppGlueError {
    InvalidProgram(String),
    Witness(String),
    Vole(VoleError),
}

impl From<VoleError> for AppGlueError {
    fn from(e: VoleError) -> Self {
        AppGlueError::Vole(e)
    }
}

/// Public statement inputs for a [`CompiledGlue`] program.
#[derive(Clone, Debug, Default)]
pub struct GluePublicInputs {
    pub vars: HashMap<VarId, u64>,
    pub slices: HashMap<SliceId, Vec<u64>>,
}

/// Secret witness inputs (secret vars, secret memory slices, and angelic `@witness` values).
#[derive(Clone, Debug, Default)]
pub struct GlueWitness {
    pub vars: HashMap<VarId, u64>,
    pub slices: HashMap<SliceId, Vec<u64>>,
}

/// Compiled statistics for a [`CompiledGlue`] circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GlueStats {
    pub input_wires: usize,
    pub total_rows: usize,
    pub glue_rows: usize,
    pub coproc_rows: usize,
    pub claims: usize,
    pub coprocessor_calls: usize,
}

type WordForm = [Lin; 64];

fn const_word64(v: u64) -> WordForm {
    core::array::from_fn(|k| Lin::constant(((v >> k) & 1) == 1))
}

fn eq_claim(a: &Lin, b: &Lin) -> (Lin, bool) {
    let diff = a.xor(b);
    (Lin { c: false, ws: diff.ws }, diff.c)
}

fn remap_lin(l: &Lin, f: impl Fn(usize) -> usize) -> Lin {
    Lin { c: l.c, ws: l.ws.iter().map(|&w| f(w as usize) as u32).collect() }
}

/// Internal builder that accumulates ordered XOR-AND rows (using temporary virtual indices `>= inputs`
/// during lowering and then remapping cleanly into a single canonical ordered `Circuit`).
struct XorAndAssembler {
    next_input: usize,
    /// Rows with `out = ROW_BASE + idx`, remapped after `next_input` is finalized.
    rows: Vec<(usize, Lin, Lin, Lin)>,
    fixed: Vec<(u32, bool)>,
    claims: Vec<(Lin, bool)>,
}

const ROW_TAG: u32 = 1 << 31;

fn is_row_wire(w: u32) -> bool {
    (w & ROW_TAG) != 0
}

fn row_wire(idx: usize) -> Lin {
    Lin::wire((idx as u32) | ROW_TAG)
}

impl XorAndAssembler {
    fn new() -> Self {
        Self { next_input: 0, rows: Vec::new(), fixed: Vec::new(), claims: Vec::new() }
    }

    fn alloc_inputs(&mut self, n: usize) -> usize {
        let start = self.next_input;
        self.next_input += n;
        start
    }

    fn alloc_word_input(&mut self) -> (usize, WordForm) {
        let base = self.alloc_inputs(64);
        let form = core::array::from_fn(|k| Lin::wire((base + k) as u32));
        (base, form)
    }

    fn emit(&mut self, a: Lin, b: Lin, c: Lin) -> Lin {
        if a.ws.is_empty() {
            return if a.c { b.xor(&c) } else { c };
        }
        if b.ws.is_empty() {
            return if b.c { a.xor(&c) } else { c };
        }
        let idx = self.rows.len();
        self.rows.push((idx, a, b, c));
        row_wire(idx)
    }

    fn and_bit(&mut self, a: &Lin, b: &Lin) -> Lin {
        self.emit(a.clone(), b.clone(), Lin::zero())
    }

    fn or_bit(&mut self, a: &Lin, b: &Lin) -> Lin {
        self.emit(a.clone(), b.clone(), a.xor(b))
    }

    fn and_word(&mut self, a: &WordForm, b: &WordForm) -> WordForm {
        core::array::from_fn(|k| self.and_bit(&a[k], &b[k]))
    }

    fn or_word(&mut self, a: &WordForm, b: &WordForm) -> WordForm {
        core::array::from_fn(|k| self.or_bit(&a[k], &b[k]))
    }

    fn xor_word(a: &WordForm, b: &WordForm) -> WordForm {
        core::array::from_fn(|k| a[k].xor(&b[k]))
    }

    fn add_word(&mut self, x: &WordForm, y: &WordForm) -> WordForm {
        let mut z: Vec<Lin> = Vec::with_capacity(64);
        z.push(x[0].xor(&y[0]));
        let mut cin = self.and_bit(&x[0], &y[0]);
        for i in 1..64 {
            let sum = x[i].xor(&y[i]).xor(&cin);
            if i + 1 < 64 {
                // `cin_{i+1} = maj(x_i, y_i, cin_i) = cin_i ^ ((x_i ^ cin_i) & (y_i ^ cin_i))`.
                cin = self.emit(x[i].xor(&cin), y[i].xor(&cin), cin);
            }
            z.push(sum);
        }
        z.try_into().expect("64 sum bits")
    }

    fn sub_word(&mut self, x: &WordForm, y: &WordForm) -> WordForm {
        let mut z: Vec<Lin> = Vec::with_capacity(64);
        z.push(x[0].xor(&y[0]));
        let mut borrow = self.and_bit(&x[0].xor(&Lin::one()), &y[0]);
        for i in 1..64 {
            let diff = x[i].xor(&y[i]).xor(&borrow);
            if i + 1 < 64 {
                let nx = x[i].xor(&Lin::one());
                borrow = self.emit(nx.xor(&borrow), y[i].xor(&borrow), borrow);
            }
            z.push(diff);
        }
        z.try_into().expect("64 diff bits")
    }

    fn as_const_word(w: &WordForm) -> Option<u64> {
        let mut val = 0u64;
        for (k, bit) in w.iter().enumerate() {
            if !bit.ws.is_empty() {
                return None;
            }
            if bit.c {
                val |= 1u64 << k;
            }
        }
        Some(val)
    }

    fn mul_const_word(&mut self, x: &WordForm, c: u64) -> WordForm {
        if c == 0 {
            return const_word64(0);
        }
        if c == 1 {
            return x.clone();
        }
        let neg = c.wrapping_neg();
        if neg.count_ones() + 1 < c.count_ones() {
            let pos = self.mul_const_word(x, neg);
            let zero = const_word64(0);
            return self.sub_word(&zero, &pos);
        }
        let mut acc: Option<WordForm> = None;
        for k in 0..64 {
            if ((c >> k) & 1) == 1 {
                let shifted: WordForm =
                    core::array::from_fn(|i| if i >= k { x[i - k].clone() } else { Lin::zero() });
                acc = Some(match acc {
                    None => shifted,
                    Some(prev) => self.add_word(&prev, &shifted),
                });
            }
        }
        acc.unwrap_or_else(|| const_word64(0))
    }

    fn mul_word(&mut self, x: &WordForm, y: &WordForm) -> WordForm {
        if let Some(c) = Self::as_const_word(y) {
            return self.mul_const_word(x, c);
        }
        if let Some(c) = Self::as_const_word(x) {
            return self.mul_const_word(y, c);
        }
        let mut acc = const_word64(0);
        for k in 0..64 {
            let partial: WordForm = core::array::from_fn(|i| {
                if i >= k {
                    self.and_bit(&x[i - k], &y[k])
                } else {
                    Lin::zero()
                }
            });
            acc = self.add_word(&acc, &partial);
        }
        acc
    }

    /// Returns a single bit `1` iff `a <s b` as signed two's-complement 64-bit integers.
    fn slt_bit(&mut self, a: &WordForm, b: &WordForm) -> Lin {
        if Self::as_const_word(b) == Some(0) {
            return a[63].clone();
        }
        let mut sa = a.clone();
        let mut sb = b.clone();
        sa[63] = sa[63].xor(&Lin::one());
        sb[63] = sb[63].xor(&Lin::one());
        self.lt_bit(&sa, &sb)
    }

    /// Returns a single bit `1` iff all 64 bits of `a` and `b` match.
    fn eq_bit(&mut self, a: &WordForm, b: &WordForm) -> Lin {
        let mut eqs: Vec<Lin> = (0..64).map(|k| a[k].xor(&b[k]).xor(&Lin::one())).collect();
        while eqs.len() > 1 {
            let mut next = Vec::with_capacity(eqs.len().div_ceil(2));
            let mut i = 0;
            while i + 1 < eqs.len() {
                next.push(self.and_bit(&eqs[i], &eqs[i + 1]));
                i += 2;
            }
            if i < eqs.len() {
                next.push(eqs[i].clone());
            }
            eqs = next;
        }
        eqs.pop().unwrap()
    }

    /// Returns a single bit `1` iff `a < b` as unsigned 64-bit integers (`64` rows).
    fn lt_bit(&mut self, a: &WordForm, b: &WordForm) -> Lin {
        let mut borrow = Lin::zero();
        for k in 0..64 {
            let na = a[k].xor(&Lin::one());
            borrow = self.emit(na.xor(&borrow), b[k].xor(&borrow), borrow);
        }
        borrow
    }

    /// Embed a subcircuit (`sha256`, `blake3_compress`, `chacha20_xor_block`, `poly1305_step`,
    /// or DFA) allocating fresh input wires for its inputs and appending its rows.
    /// Returns `(input_base, remapped_outputs)`.
    fn embed_subcircuit(&mut self, sub: &Circuit) -> (usize, Vec<Lin>) {
        let sub_in = sub.inputs();
        let in_base = self.alloc_inputs(sub_in);
        let row_base = self.rows.len();
        let map_wire = |w: usize| -> u32 {
            if w < sub_in {
                (in_base + w) as u32
            } else {
                ((row_base + (w - sub_in)) as u32) | ROW_TAG
            }
        };
        let remap = |l: &Lin| Lin {
            c: l.c,
            ws: l.ws.iter().map(|&w| map_wire(w as usize)).collect(),
        };
        for r in sub.rows() {
            let idx = self.rows.len();
            self.rows.push((idx, remap(&r.a), remap(&r.b), remap(&r.c)));
        }
        let outputs = sub.outputs().iter().map(remap).collect();
        (in_base, outputs)
    }

    fn fix_const_bits(&mut self, base: usize, val: u64, n_bits: usize) {
        for k in 0..n_bits {
            self.fixed.push(((base + k) as u32, ((val >> k) & 1) == 1));
        }
    }

    /// Finalize into an ordered [`Circuit`] + remapped static `fixed` and `claims`.
    fn finish(self) -> Result<(Circuit, Vec<(u32, bool)>, Vec<(Lin, bool)>), AppGlueError> {
        let inputs = self.next_input;
        let resolve_wire = |w: usize| -> usize {
            let wu = w as u32;
            if is_row_wire(wu) {
                inputs + ((wu & !ROW_TAG) as usize)
            } else {
                w
            }
        };
        let rows: Vec<Row> = self
            .rows
            .into_iter()
            .map(|(idx, a, b, c)| Row {
                out: (inputs + idx) as u32,
                a: remap_lin(&a, resolve_wire),
                b: remap_lin(&b, resolve_wire),
                c: remap_lin(&c, resolve_wire),
            })
            .collect();
        let circuit = Circuit::from_rows(inputs, rows, Vec::new())
            .map_err(|e| AppGlueError::InvalidProgram(format!("circuit construction error: {e:?}")))?;
        let claims = self
            .claims
            .into_iter()
            .map(|(l, v)| (remap_lin(&l, resolve_wire), v))
            .collect();
        Ok((circuit, self.fixed, claims))
    }
}

/// Recorded metadata for populating a coprocessor's input wires during witness generation.
#[derive(Clone, Debug)]
enum CompiledFfi {
    Sha256 {
        in_slice: SliceId,
        out_slice: SliceId,
        in_bytes: usize,
        block_in_bases: Vec<usize>,
    },
    Blake3 {
        in_slice: SliceId,
        out_slice: SliceId,
        in_bytes: usize,
        block_in_bases: Vec<usize>,
    },
    ChaCha20Poly1305 {
        in_slice: SliceId,
        out_slice: SliceId,
        aad_bytes: usize,
        pt_bytes: usize,
        chacha_in_bases: Vec<usize>,
        poly_in_bases: Vec<usize>,
    },
    Dfa {
        in_slice: SliceId,
        out_slice: SliceId,
        len: usize,
        in_base: usize,
        circuit: Arc<Circuit>,
    },
}

/// A compiled [`GlueProgram`] lowered to a single unified XOR-AND [`Circuit`] over the shared
/// binary VOLE-in-the-head witness table.
pub struct CompiledGlue {
    program: GlueProgram,
    circuit: Circuit,
    var_input_bases: HashMap<VarId, usize>,
    slice_input_bases: HashMap<SliceId, usize>,
    static_fixed: Vec<(u32, bool)>,
    static_claims: Vec<(Lin, bool)>,
    ffis: Vec<CompiledFfi>,
    stats: GlueStats,
}

fn slice_byte_bit(slice_words: &[WordForm], byte_idx: usize, bit: usize) -> &Lin {
    &slice_words[byte_idx / 8][8 * (byte_idx % 8) + bit]
}

fn words_to_bytes(words: &[u64], n_bytes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 8);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.truncate(n_bytes);
    out
}

fn bytes_to_words(bytes: &[u8], n_words: usize) -> Vec<u64> {
    let mut padded = bytes.to_vec();
    padded.resize(n_words * 8, 0);
    padded
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect()
}

fn lower_exp(asm: &mut XorAndAssembler, env: &[WordForm], expr: &GlueExp) -> WordForm {
    match expr {
        GlueExp::Const(v) => const_word64(*v),
        GlueExp::Var(id) => env[id.0].clone(),
        GlueExp::Add(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            asm.add_word(&fa, &fb)
        }
        GlueExp::Sub(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            asm.sub_word(&fa, &fb)
        }
        GlueExp::Mul(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            asm.mul_word(&fa, &fb)
        }
        GlueExp::Xor(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            XorAndAssembler::xor_word(&fa, &fb)
        }
        GlueExp::And(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            asm.and_word(&fa, &fb)
        }
        GlueExp::Or(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            asm.or_word(&fa, &fb)
        }
        GlueExp::Shr(a, shift) => {
            let fa = lower_exp(asm, env, a);
            core::array::from_fn(|k| if k + shift < 64 { fa[k + shift].clone() } else { Lin::zero() })
        }
        GlueExp::Shl(a, shift) => {
            let fa = lower_exp(asm, env, a);
            core::array::from_fn(|k| if k >= *shift { fa[k - shift].clone() } else { Lin::zero() })
        }
        GlueExp::Eq(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            let bit = asm.eq_bit(&fa, &fb);
            let mut out = const_word64(0);
            out[0] = bit;
            out
        }
        GlueExp::Lt(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            let bit = asm.lt_bit(&fa, &fb);
            let mut out = const_word64(0);
            out[0] = bit;
            out
        }
        GlueExp::Slt(a, b) => {
            let fa = lower_exp(asm, env, a);
            let fb = lower_exp(asm, env, b);
            let bit = asm.slt_bit(&fa, &fb);
            let mut out = const_word64(0);
            out[0] = bit;
            out
        }
    }
}

fn collect_exp_reads(expr: &GlueExp, num_vars: usize, out: &mut Vec<VarId>) -> Result<(), AppGlueError> {
    match expr {
        GlueExp::Const(_) => Ok(()),
        GlueExp::Var(id) => {
            if id.0 >= num_vars {
                return Err(AppGlueError::InvalidProgram(format!("VarId({}) out of bounds", id.0)));
            }
            out.push(*id);
            Ok(())
        }
        GlueExp::Add(a, b)
        | GlueExp::Sub(a, b)
        | GlueExp::Mul(a, b)
        | GlueExp::Xor(a, b)
        | GlueExp::And(a, b)
        | GlueExp::Or(a, b)
        | GlueExp::Eq(a, b)
        | GlueExp::Lt(a, b)
        | GlueExp::Slt(a, b) => {
            collect_exp_reads(a, num_vars, out)?;
            collect_exp_reads(b, num_vars, out)
        }
        GlueExp::Shr(a, shift) | GlueExp::Shl(a, shift) => {
            if *shift >= 64 {
                return Err(AppGlueError::InvalidProgram(format!("shift {shift} must be < 64")));
            }
            collect_exp_reads(a, num_vars, out)
        }
    }
}

fn eval_exp_u64(var_vals: &[u64], expr: &GlueExp) -> u64 {
    match expr {
        GlueExp::Const(v) => *v,
        GlueExp::Var(id) => var_vals[id.0],
        GlueExp::Add(a, b) => eval_exp_u64(var_vals, a).wrapping_add(eval_exp_u64(var_vals, b)),
        GlueExp::Sub(a, b) => eval_exp_u64(var_vals, a).wrapping_sub(eval_exp_u64(var_vals, b)),
        GlueExp::Mul(a, b) => eval_exp_u64(var_vals, a).wrapping_mul(eval_exp_u64(var_vals, b)),
        GlueExp::Xor(a, b) => eval_exp_u64(var_vals, a) ^ eval_exp_u64(var_vals, b),
        GlueExp::And(a, b) => eval_exp_u64(var_vals, a) & eval_exp_u64(var_vals, b),
        GlueExp::Or(a, b) => eval_exp_u64(var_vals, a) | eval_exp_u64(var_vals, b),
        GlueExp::Shr(a, shift) => eval_exp_u64(var_vals, a) >> shift,
        GlueExp::Shl(a, shift) => eval_exp_u64(var_vals, a) << shift,
        GlueExp::Eq(a, b) => u64::from(eval_exp_u64(var_vals, a) == eval_exp_u64(var_vals, b)),
        GlueExp::Lt(a, b) => u64::from(eval_exp_u64(var_vals, a) < eval_exp_u64(var_vals, b)),
        GlueExp::Slt(a, b) => {
            u64::from((eval_exp_u64(var_vals, a) as i64) < (eval_exp_u64(var_vals, b) as i64))
        }
    }
}

impl GlueProgram {
    /// Compile this [`GlueProgram`] and all invoked typed coprocessors into one unified binary
    /// XOR-AND circuit ready for zero-knowledge proving via [`panzk_voleith`].
    pub fn compile(&self) -> Result<CompiledGlue, AppGlueError> {
        let mut asm = XorAndAssembler::new();
        let mut var_input_bases = HashMap::new();
        let mut slice_input_bases = HashMap::new();
        let num_vars = self.vars.len();
        let num_slices = self.slices.len();

        for (idx, decl) in self.vars.iter().enumerate() {
            if decl.id.0 != idx {
                return Err(AppGlueError::InvalidProgram("non-contiguous VarDecl id".into()));
            }
        }
        for (idx, sdecl) in self.slices.iter().enumerate() {
            if sdecl.id.0 != idx {
                return Err(AppGlueError::InvalidProgram("non-contiguous SliceDecl id".into()));
            }
        }

        // Flow-sensitive program-order read-before-write analysis across variables and slice words.
        let mut var_written = vec![false; num_vars];
        let mut var_read_before_write = vec![false; num_vars];
        let mut slice_word_written: Vec<Vec<bool>> = self.slices.iter().map(|s| vec![false; s.words]).collect();
        let mut slice_word_read_before_write: Vec<Vec<bool>> =
            self.slices.iter().map(|s| vec![false; s.words]).collect();

        let check_var = |id: VarId| -> Result<(), AppGlueError> {
            if id.0 >= num_vars {
                Err(AppGlueError::InvalidProgram(format!("VarId({}) out of bounds", id.0)))
            } else {
                Ok(())
            }
        };
        let check_slice_word = |slice: SliceId, word_offset: usize| -> Result<(), AppGlueError> {
            if slice.0 >= num_slices {
                return Err(AppGlueError::InvalidProgram(format!("SliceId({}) out of bounds", slice.0)));
            }
            if word_offset >= self.slices[slice.0].words {
                return Err(AppGlueError::InvalidProgram(format!(
                    "word_offset {word_offset} out of bounds for slice {}",
                    self.slices[slice.0].name
                )));
            }
            Ok(())
        };

        let mut reads_buf = Vec::new();
        for stmt in &self.body {
            reads_buf.clear();
            match stmt {
                GlueStmt::Assign { dst, expr } => {
                    check_var(*dst)?;
                    collect_exp_reads(expr, num_vars, &mut reads_buf)?;
                    for &v in &reads_buf {
                        if !var_written[v.0] {
                            var_read_before_write[v.0] = true;
                        }
                    }
                    var_written[dst.0] = true;
                }
                GlueStmt::Load { dst, slice, word_offset } => {
                    check_var(*dst)?;
                    check_slice_word(*slice, *word_offset)?;
                    if !slice_word_written[slice.0][*word_offset] {
                        slice_word_read_before_write[slice.0][*word_offset] = true;
                    }
                    var_written[dst.0] = true;
                }
                GlueStmt::Store { slice, word_offset, expr } => {
                    check_slice_word(*slice, *word_offset)?;
                    collect_exp_reads(expr, num_vars, &mut reads_buf)?;
                    for &v in &reads_buf {
                        if !var_written[v.0] {
                            var_read_before_write[v.0] = true;
                        }
                    }
                    slice_word_written[slice.0][*word_offset] = true;
                }
                GlueStmt::AssertZero(expr) => {
                    collect_exp_reads(expr, num_vars, &mut reads_buf)?;
                    for &v in &reads_buf {
                        if !var_written[v.0] {
                            var_read_before_write[v.0] = true;
                        }
                    }
                }
                GlueStmt::AssertEq(a, b) | GlueStmt::AssertLt(a, b) => {
                    collect_exp_reads(a, num_vars, &mut reads_buf)?;
                    collect_exp_reads(b, num_vars, &mut reads_buf)?;
                    for &v in &reads_buf {
                        if !var_written[v.0] {
                            var_read_before_write[v.0] = true;
                        }
                    }
                }
                GlueStmt::Witness { dst, guard } => {
                    check_var(*dst)?;
                    collect_exp_reads(guard, num_vars, &mut reads_buf)?;
                    for &v in &reads_buf {
                        if v != *dst && !var_written[v.0] {
                            var_read_before_write[v.0] = true;
                        }
                    }
                    var_written[dst.0] = true;
                }
                GlueStmt::MuxSelect { dst, idx_var, src_vars, count } => {
                    check_var(*dst)?;
                    check_var(*idx_var)?;
                    if *count == 0 || *count > src_vars.len() {
                        return Err(AppGlueError::InvalidProgram(format!(
                            "MuxSelect count {} invalid for {} candidates",
                            count,
                            src_vars.len()
                        )));
                    }
                    if !var_written[idx_var.0] {
                        var_read_before_write[idx_var.0] = true;
                    }
                    for &src_v in src_vars.iter().take(*count) {
                        check_var(src_v)?;
                        if !var_written[src_v.0] {
                            var_read_before_write[src_v.0] = true;
                        }
                    }
                    var_written[dst.0] = true;
                }
                GlueStmt::Ffi { kind, in_slice, out_slice } => {
                    if in_slice.0 >= num_slices || out_slice.0 >= num_slices {
                        return Err(AppGlueError::InvalidProgram("FFI SliceId out of bounds".into()));
                    }
                    if self.slices[in_slice.0].words != kind.in_words() {
                        return Err(AppGlueError::InvalidProgram(format!(
                            "FFI input slice {} expects {} words, got {}",
                            self.slices[in_slice.0].name,
                            kind.in_words(),
                            self.slices[in_slice.0].words
                        )));
                    }
                    if self.slices[out_slice.0].words != kind.out_words() {
                        return Err(AppGlueError::InvalidProgram(format!(
                            "FFI output slice {} expects {} words, got {}",
                            self.slices[out_slice.0].name,
                            kind.out_words(),
                            self.slices[out_slice.0].words
                        )));
                    }
                    for w in 0..kind.in_words() {
                        if !slice_word_written[in_slice.0][w] {
                            slice_word_read_before_write[in_slice.0][w] = true;
                        }
                    }
                    for w in 0..kind.out_words() {
                        slice_word_written[out_slice.0][w] = true;
                    }
                }
            }
        }

        // Allocate input wires for registers that are `pub`, `@witness`, or read before first write.
        let mut env: Vec<WordForm> = Vec::with_capacity(num_vars);
        for decl in &self.vars {
            let needs_input =
                decl.qual == Qual::Pub || decl.is_witness || var_read_before_write[decl.id.0];
            if needs_input {
                let (base, wf) = asm.alloc_word_input();
                var_input_bases.insert(decl.id, base);
                env.push(wf);
            } else {
                env.push(const_word64(0));
            }
        }

        // Allocate input wires for slices that are `pub` or have at least one word read before
        // write; pure scratch / FFI-output slices allocate zero input wires.
        let mut mem_slices: Vec<Vec<WordForm>> = Vec::with_capacity(num_slices);
        for sdecl in &self.slices {
            let needs_input = sdecl.qual == Qual::Pub
                || slice_word_read_before_write[sdecl.id.0].iter().any(|&b| b);
            if needs_input {
                let base = asm.alloc_inputs(64 * sdecl.words);
                slice_input_bases.insert(sdecl.id, base);
                let words = (0..sdecl.words)
                    .map(|w| core::array::from_fn(|k| Lin::wire((base + 64 * w + k) as u32)))
                    .collect();
                mem_slices.push(words);
            } else {
                mem_slices.push(vec![const_word64(0); sdecl.words]);
            }
        }

        let is_bound_var = |id: VarId| self.vars[id.0].qual == Qual::Pub || self.vars[id.0].is_witness;

        let mut ffis = Vec::new();
        let mut coproc_rows = 0usize;

        for stmt in &self.body {
            match stmt {
                GlueStmt::Assign { dst, expr } => {
                    let rhs = lower_exp(&mut asm, &env, expr);
                    if is_bound_var(*dst) {
                        for k in 0..64 {
                            asm.claims.push(eq_claim(&env[dst.0][k], &rhs[k]));
                        }
                    } else {
                        env[dst.0] = rhs;
                    }
                }
                GlueStmt::Load { dst, slice, word_offset } => {
                    let rhs = mem_slices[slice.0][*word_offset].clone();
                    if is_bound_var(*dst) {
                        for k in 0..64 {
                            asm.claims.push(eq_claim(&env[dst.0][k], &rhs[k]));
                        }
                    } else {
                        env[dst.0] = rhs;
                    }
                }
                GlueStmt::Store { slice, word_offset, expr } => {
                    let rhs = lower_exp(&mut asm, &env, expr);
                    if self.slices[slice.0].qual == Qual::Pub {
                        for k in 0..64 {
                            asm.claims.push(eq_claim(&mem_slices[slice.0][*word_offset][k], &rhs[k]));
                        }
                    } else {
                        mem_slices[slice.0][*word_offset] = rhs;
                    }
                }
                GlueStmt::AssertZero(expr) => {
                    let fe = lower_exp(&mut asm, &env, expr);
                    for bit in &fe {
                        asm.claims.push((bit.clone(), false));
                    }
                }
                GlueStmt::AssertEq(a, b) => {
                    let fa = lower_exp(&mut asm, &env, a);
                    let fb = lower_exp(&mut asm, &env, b);
                    for k in 0..64 {
                        asm.claims.push(eq_claim(&fa[k], &fb[k]));
                    }
                }
                GlueStmt::AssertLt(a, b) => {
                    let fa = lower_exp(&mut asm, &env, a);
                    let fb = lower_exp(&mut asm, &env, b);
                    let lt = asm.lt_bit(&fa, &fb);
                    asm.claims.push((lt, true));
                }
                GlueStmt::Witness { guard, .. } => {
                    let fg = lower_exp(&mut asm, &env, guard);
                    for bit in &fg {
                        asm.claims.push((bit.clone(), false));
                    }
                }
                GlueStmt::MuxSelect { dst, idx_var, src_vars, count } => {
                    let idx_w = env[idx_var.0].clone();
                    let in_bounds = asm.lt_bit(&idx_w, &const_word64(*count as u64));
                    asm.claims.push((in_bounds, true));
                    let mut acc = const_word64(0);
                    for (i, &src_v) in src_vars.iter().take(*count).enumerate() {
                        let hit = asm.eq_bit(&idx_w, &const_word64(i as u64));
                        let src_w = env[src_v.0].clone();
                        for k in 0..64 {
                            let masked = asm.and_bit(&hit, &src_w[k]);
                            acc[k] = acc[k].xor(&masked);
                        }
                    }
                    if is_bound_var(*dst) {
                        for k in 0..64 {
                            asm.claims.push(eq_claim(&env[dst.0][k], &acc[k]));
                        }
                    } else {
                        env[dst.0] = acc;
                    }
                }
                GlueStmt::Ffi { kind, in_slice, out_slice } => {
                    let before_rows = asm.rows.len();
                    match kind {
                        CoprocKind::Sha256 { in_bytes } => {
                            let sha = sha256();
                            let padded: Vec<u8> = sha256_pad(&vec![0u8; *in_bytes]).concat();
                            let n_blocks = padded.len() / 64;
                            let mut block_in_bases = Vec::with_capacity(n_blocks);
                            let mut prev_out: Option<Vec<Lin>> = None;
                            for b in 0..n_blocks {
                                let (base, outs) = asm.embed_subcircuit(sha);
                                block_in_bases.push(base);
                                // Link or fix `H_in`.
                                if let Some(ref pout) = prev_out {
                                    for i in 0..8 {
                                        for j in 0..32 {
                                            let w = base + sha256_hin_wire(i, j);
                                            asm.claims.push(eq_claim(&Lin::wire(w as u32), &pout[32 * i + j]));
                                        }
                                    }
                                } else {
                                    for (i, &hw) in SHA256_H0.iter().enumerate() {
                                        asm.fix_const_bits(base + sha256_hin_wire(i, 0), hw as u64, 32);
                                    }
                                }
                                // Link message bytes via Lean-checked `sha256_msg_wire_offset`, fix padding bytes.
                                for pos in 0..64 {
                                    let d = 64 * b + pos;
                                    for bit in 0..8 {
                                        let w = base + sha256_msg_wire_offset(d, bit);
                                        if d < *in_bytes {
                                            let src = slice_byte_bit(&mem_slices[in_slice.0], d, bit);
                                            asm.claims.push(eq_claim(&Lin::wire(w as u32), src));
                                        } else {
                                            let pbit = ((padded[d] >> bit) & 1) == 1;
                                            asm.fixed.push((w as u32, pbit));
                                        }
                                    }
                                }
                                prev_out = Some(outs);
                            }
                            // Wire 32-byte big-endian digest into `out_slice` (4 LE u64 words).
                            let last_out = prev_out.expect("at least 1 SHA-256 block");
                            let digest_words: Vec<WordForm> = (0..4)
                                .map(|word| {
                                    core::array::from_fn(|bit| {
                                        let d = 8 * word + bit / 8;
                                        let (i, j) = (d / 4, 8 * (3 - d % 4) + (bit % 8));
                                        last_out[32 * i + j].clone()
                                    })
                                })
                                .collect();
                            if self.slices[out_slice.0].qual == Qual::Pub {
                                // `out_slice` is public: link via linear claims!
                                for w in 0..4 {
                                    for k in 0..64 {
                                        asm.claims.push(eq_claim(&mem_slices[out_slice.0][w][k], &digest_words[w][k]));
                                    }
                                }
                            } else {
                                mem_slices[out_slice.0] = digest_words;
                            }
                            ffis.push(CompiledFfi::Sha256 {
                                in_slice: *in_slice,
                                out_slice: *out_slice,
                                in_bytes: *in_bytes,
                                block_in_bases,
                            });
                        }
                        CoprocKind::Blake3 { in_bytes } => {
                            if *in_bytes > BLAKE3_CHUNK_LEN {
                                return Err(AppGlueError::InvalidProgram(
                                    "single-chunk BLAKE3 FFI supports <= 1024 bytes".into(),
                                ));
                            }
                            let b3 = blake3_compress();
                            let n_blocks = if *in_bytes == 0 { 1 } else { in_bytes.div_ceil(BLAKE3_BLOCK_LEN) };
                            let mut block_in_bases = Vec::with_capacity(n_blocks);
                            let mut prev_out: Option<Vec<Lin>> = None;
                            for b in 0..n_blocks {
                                let (base, outs) = asm.embed_subcircuit(b3);
                                block_in_bases.push(base);
                                if let Some(ref pout) = prev_out {
                                    for i in 0..8 {
                                        for j in 0..32 {
                                            let w = base + blake3_cv_wire(i, j);
                                            asm.claims.push(eq_claim(&Lin::wire(w as u32), &pout[32 * i + j]));
                                        }
                                    }
                                } else {
                                    for (i, &iv) in BLAKE3_IV.iter().enumerate() {
                                        asm.fix_const_bits(base + blake3_cv_wire(i, 0), iv as u64, 32);
                                    }
                                }
                                // Message bytes via Lean-checked `blake3_msg_wire_offset`, zero-pad tail.
                                for pos in 0..64 {
                                    let d = 64 * b + pos;
                                    for bit in 0..8 {
                                        let w = base + blake3_msg_wire_offset(d, bit);
                                        if d < *in_bytes {
                                            let src = slice_byte_bit(&mem_slices[in_slice.0], d, bit);
                                            asm.claims.push(eq_claim(&Lin::wire(w as u32), src));
                                        } else {
                                            asm.fixed.push((w as u32, false));
                                        }
                                    }
                                }
                                let blen = (*in_bytes).saturating_sub(64 * b).min(64) as u32;
                                let mut flags = 0u32;
                                if b == 0 {
                                    flags |= CHUNK_START;
                                }
                                if b + 1 == n_blocks {
                                    flags |= CHUNK_END | ROOT;
                                }
                                asm.fix_const_bits(base + blake3_counter_wire(0), 0, 64);
                                asm.fix_const_bits(base + blake3_block_len_wire(0), blen as u64, 32);
                                asm.fix_const_bits(base + blake3_flags_wire(0), flags as u64, 32);
                                prev_out = Some(outs);
                            }
                            let last_out = prev_out.expect("at least 1 BLAKE3 block");
                            let digest_words: Vec<WordForm> = (0..4)
                                .map(|w| core::array::from_fn(|k| last_out[64 * w + k].clone()))
                                .collect();
                            if self.slices[out_slice.0].qual == Qual::Pub {
                                for w in 0..4 {
                                    for k in 0..64 {
                                        asm.claims.push(eq_claim(&mem_slices[out_slice.0][w][k], &digest_words[w][k]));
                                    }
                                }
                            } else {
                                mem_slices[out_slice.0] = digest_words;
                            }
                            ffis.push(CompiledFfi::Blake3 {
                                in_slice: *in_slice,
                                out_slice: *out_slice,
                                in_bytes: *in_bytes,
                                block_in_bases,
                            });
                        }
                        CoprocKind::ChaCha20Poly1305 { aad_bytes, pt_bytes } => {
                            let chacha = chacha20_xor_block();
                            let poly = poly1305_step();
                            let aad_words = aad_bytes.div_ceil(8);
                            let pt_words = pt_bytes.div_ceil(8);
                            let n_enc = pt_bytes.div_ceil(64);
                            let n_aad_poly = aad_bytes.div_ceil(16);
                            let n_ct_poly = pt_bytes.div_ceil(16);
                            let n_poly = n_aad_poly + n_ct_poly + 1;

                            // 1. ChaCha20 block 0 (OTK) + encryption blocks `1..=n_enc`.
                            let mut chacha_in_bases = Vec::with_capacity(1 + n_enc);
                            let mut chacha_outs = Vec::with_capacity(1 + n_enc);
                            for b in 0..=n_enc {
                                let (base, outs) = asm.embed_subcircuit(chacha);
                                chacha_in_bases.push(base);
                                // Link 256-bit key (`in_slice[0..4]`) and 96-bit nonce (`in_slice[4..6]`).
                                for bit in 0..256 {
                                    let src = &mem_slices[in_slice.0][bit / 64][bit % 64];
                                    asm.claims.push(eq_claim(&Lin::wire((base + chacha20_key_wire(bit)) as u32), src));
                                }
                                asm.fix_const_bits(base + chacha20_counter_wire(0), b as u64, 32);
                                for bit in 0..96 {
                                    let src = &mem_slices[in_slice.0][4 + bit / 64][bit % 64];
                                    asm.claims.push(eq_claim(&Lin::wire((base + chacha20_nonce_wire(bit)) as u32), src));
                                }
                                if b == 0 {
                                    // OTK block: plaintext = 0.
                                    for bit in 0..512 {
                                        asm.fixed.push(((base + chacha20_plaintext_wire(bit)) as u32, false));
                                    }
                                } else {
                                    let pt_word_base = 6 + aad_words;
                                    for pos in 0..64 {
                                        let d = 64 * (b - 1) + pos;
                                        for bit in 0..8 {
                                            let w = base + chacha20_pt_wire_offset(d, bit);
                                            if d < *pt_bytes {
                                                let src = slice_byte_bit(
                                                    &mem_slices[in_slice.0][pt_word_base..],
                                                    d,
                                                    bit,
                                                );
                                                asm.claims.push(eq_claim(&Lin::wire(w as u32), src));
                                            } else {
                                                asm.fixed.push((w as u32, false));
                                            }
                                        }
                                    }
                                }
                                chacha_outs.push(outs);
                            }

                            // 2. Poly1305 steps over `aad || pad16 || ct || pad16 || le64(aad_len) || le64(ct_len)`.
                            let otk_out = &chacha_outs[0];
                            let mut poly_in_bases = Vec::with_capacity(n_poly);
                            let mut prev_poly_out: Option<Vec<Lin>> = None;
                            for step_idx in 0..n_poly {
                                let (base, outs) = asm.embed_subcircuit(poly);
                                poly_in_bases.push(base);
                                if let Some(ref prev) = prev_poly_out {
                                    for i in 0..130 {
                                        asm.claims.push(eq_claim(
                                            &Lin::wire((base + POLY1305_ACC_IN_WIRE + i) as u32),
                                            &prev[i],
                                        ));
                                    }
                                } else {
                                    for i in 0..130 {
                                        asm.fixed.push(((base + POLY1305_ACC_IN_WIRE + i) as u32, false));
                                    }
                                }
                                for i in 0..128 {
                                    asm.claims.push(eq_claim(
                                        &Lin::wire((base + POLY1305_R_WIRE + i) as u32),
                                        &otk_out[i],
                                    ));
                                    asm.claims.push(eq_claim(
                                        &Lin::wire((base + POLY1305_S_WIRE + i) as u32),
                                        &otk_out[128 + i],
                                    ));
                                }
                                // Message block (16 bytes) + high bit `1`.
                                if step_idx < n_aad_poly {
                                    for pos in 0..16 {
                                        let d = 16 * step_idx + pos;
                                        for bit in 0..8 {
                                            let w = base + POLY1305_BLOCK_WIRE + 8 * pos + bit;
                                            if d < *aad_bytes {
                                                let src = slice_byte_bit(&mem_slices[in_slice.0][6..], d, bit);
                                                asm.claims.push(eq_claim(&Lin::wire(w as u32), src));
                                            } else {
                                                asm.fixed.push((w as u32, false));
                                            }
                                        }
                                    }
                                } else if step_idx < n_aad_poly + n_ct_poly {
                                    let ct_blk = step_idx - n_aad_poly;
                                    for pos in 0..16 {
                                        let d = 16 * ct_blk + pos;
                                        for bit in 0..8 {
                                            let w = base + POLY1305_BLOCK_WIRE + 8 * pos + bit;
                                            if d < *pt_bytes {
                                                let cb = 1 + d / 64;
                                                let cbit = 8 * (d % 64) + bit;
                                                asm.claims.push(eq_claim(
                                                    &Lin::wire(w as u32),
                                                    &chacha_outs[cb][cbit],
                                                ));
                                            } else {
                                                asm.fixed.push((w as u32, false));
                                            }
                                        }
                                    }
                                } else {
                                    asm.fix_const_bits(base + POLY1305_BLOCK_WIRE, *aad_bytes as u64, 64);
                                    asm.fix_const_bits(base + POLY1305_BLOCK_WIRE + 64, *pt_bytes as u64, 64);
                                }
                                asm.fixed.push(((base + POLY1305_BLOCK_WIRE + 128) as u32, true));
                                prev_poly_out = Some(outs);
                            }

                            // 3. Build output slice words: `ct_words || tag (2 words)`.
                            let last_poly = prev_poly_out.expect("at least 1 Poly1305 step");
                            let mut out_words = Vec::with_capacity(pt_words + 2);
                            for w in 0..pt_words {
                                let wf: WordForm = core::array::from_fn(|bit| {
                                    let d = 8 * w + bit / 8;
                                    if d < *pt_bytes {
                                        chacha_outs[1 + d / 64][8 * (d % 64) + (bit % 8)].clone()
                                    } else {
                                        Lin::zero()
                                    }
                                });
                                out_words.push(wf);
                            }
                            for w in 0..2 {
                                out_words.push(core::array::from_fn(|k| last_poly[130 + 64 * w + k].clone()));
                            }
                            if self.slices[out_slice.0].qual == Qual::Pub {
                                for w in 0..out_words.len() {
                                    for k in 0..64 {
                                        asm.claims.push(eq_claim(&mem_slices[out_slice.0][w][k], &out_words[w][k]));
                                    }
                                }
                            } else {
                                mem_slices[out_slice.0] = out_words;
                            }
                            ffis.push(CompiledFfi::ChaCha20Poly1305 {
                                in_slice: *in_slice,
                                out_slice: *out_slice,
                                aad_bytes: *aad_bytes,
                                pt_bytes: *pt_bytes,
                                chacha_in_bases,
                                poly_in_bases,
                            });
                        }
                        CoprocKind::Dfa { len, circuit, .. } => {
                            let (base, outs) = asm.embed_subcircuit(circuit);
                            for d in 0..*len {
                                for bit in 0..8 {
                                    let src = slice_byte_bit(&mem_slices[in_slice.0], d, bit);
                                    asm.claims.push(eq_claim(&Lin::wire((base + 8 * d + bit) as u32), src));
                                }
                            }
                            let mut flag_w = const_word64(0);
                            flag_w[0] = outs[0].clone();
                            if self.slices[out_slice.0].qual == Qual::Pub {
                                for k in 0..64 {
                                    asm.claims.push(eq_claim(&mem_slices[out_slice.0][0][k], &flag_w[k]));
                                }
                            } else {
                                mem_slices[out_slice.0] = vec![flag_w];
                            }
                            ffis.push(CompiledFfi::Dfa {
                                in_slice: *in_slice,
                                out_slice: *out_slice,
                                len: *len,
                                in_base: base,
                                circuit: Arc::clone(circuit),
                            });
                        }
                    }
                    coproc_rows += asm.rows.len() - before_rows;
                }
            }
        }

        let total_rows = asm.rows.len();
        let glue_rows = total_rows - coproc_rows;
        let claims_count = asm.claims.len();
        let (circuit, static_fixed, static_claims) = asm.finish()?;
        let stats = GlueStats {
            input_wires: circuit.inputs(),
            total_rows,
            glue_rows,
            coproc_rows,
            claims: claims_count,
            coprocessor_calls: ffis.len(),
        };
        Ok(CompiledGlue {
            program: self.clone(),
            circuit,
            var_input_bases,
            slice_input_bases,
            static_fixed,
            static_claims,
            ffis,
            stats,
        })
    }
}

impl CompiledGlue {
    pub fn circuit(&self) -> &Circuit {
        &self.circuit
    }

    pub fn stats(&self) -> GlueStats {
        self.stats
    }

    /// Input wire offset of `id` in [`Self::circuit`], if allocated as an input register.
    pub fn var_input_base(&self, id: VarId) -> Option<usize> {
        self.var_input_bases.get(&id).copied()
    }

    /// Input wire offset of `id` in [`Self::circuit`], if allocated as an input memory slice.
    pub fn slice_input_base(&self, id: SliceId) -> Option<usize> {
        self.slice_input_bases.get(&id).copied()
    }

    /// Static assertion claims of the compiled program (independent of runtime public values).
    pub fn static_claims(&self) -> &[(Lin, bool)] {
        &self.static_claims
    }

    /// Build the [`panzk_voleith::Instance`] for `pub_inputs` (fixing all `pub` vars/slices and
    /// coprocessor constants).
    pub fn instance<'a>(&'a self, pub_inputs: &GluePublicInputs) -> Result<Instance<'a>, AppGlueError> {
        let mut fixed = self.static_fixed.clone();
        for decl in &self.program.vars {
            if decl.qual == Qual::Pub {
                let &val = pub_inputs
                    .vars
                    .get(&decl.id)
                    .ok_or_else(|| AppGlueError::Witness(format!("missing pub var {}", decl.name)))?;
                let base = self.var_input_bases[&decl.id];
                for k in 0..64 {
                    fixed.push(((base + k) as u32, ((val >> k) & 1) == 1));
                }
            }
        }
        for sdecl in &self.program.slices {
            if sdecl.qual == Qual::Pub {
                let words = pub_inputs
                    .slices
                    .get(&sdecl.id)
                    .ok_or_else(|| AppGlueError::Witness(format!("missing pub slice {}", sdecl.name)))?;
                if words.len() != sdecl.words {
                    return Err(AppGlueError::Witness(format!(
                        "pub slice {} expects {} words, got {}",
                        sdecl.name,
                        sdecl.words,
                        words.len()
                    )));
                }
                let base = self.slice_input_bases[&sdecl.id];
                for (w, &val) in words.iter().enumerate() {
                    for k in 0..64 {
                        fixed.push(((base + 64 * w + k) as u32, ((val >> k) & 1) == 1));
                    }
                }
            }
        }
        Ok(Instance { circuit: &self.circuit, fixed, claims: self.static_claims.clone() })
    }

    /// Compute the full binary wire assignment for `(pub_inputs, witness)`.
    pub fn witness_wires(&self, pub_inputs: &GluePublicInputs, witness: &GlueWitness) -> Result<Vec<bool>, AppGlueError> {
        let mut pin = vec![false; self.circuit.inputs()];
        let write_word = |pin: &mut [bool], base: usize, val: u64| {
            for k in 0..64 {
                pin[base + k] = ((val >> k) & 1) == 1;
            }
        };

        // Populate input registers and maintain live register values for program-order simulation.
        let mut var_vals: Vec<u64> = vec![0u64; self.program.vars.len()];
        for decl in &self.program.vars {
            if let Some(&base) = self.var_input_bases.get(&decl.id) {
                let val = match decl.qual {
                    Qual::Pub => *pub_inputs
                        .vars
                        .get(&decl.id)
                        .ok_or_else(|| AppGlueError::Witness(format!("missing pub var {}", decl.name)))?,
                    Qual::Sec => *witness
                        .vars
                        .get(&decl.id)
                        .ok_or_else(|| AppGlueError::Witness(format!("missing sec/@witness var {}", decl.name)))?,
                };
                write_word(&mut pin, base, val);
                var_vals[decl.id.0] = val;
            }
        }

        // Populate initial memory slices (and keep a live copy for program-order Store & FFI evaluation).
        let mut slice_vals: Vec<Vec<u64>> = vec![Vec::new(); self.program.slices.len()];
        for sdecl in &self.program.slices {
            if let Some(&base) = self.slice_input_bases.get(&sdecl.id) {
                let words = match sdecl.qual {
                    Qual::Pub => pub_inputs
                        .slices
                        .get(&sdecl.id)
                        .ok_or_else(|| AppGlueError::Witness(format!("missing pub slice {}", sdecl.name)))?,
                    Qual::Sec => witness
                        .slices
                        .get(&sdecl.id)
                        .ok_or_else(|| AppGlueError::Witness(format!("missing sec slice {}", sdecl.name)))?,
                };
                if words.len() != sdecl.words {
                    return Err(AppGlueError::Witness(format!(
                        "slice {} expects {} words, got {}",
                        sdecl.name,
                        sdecl.words,
                        words.len()
                    )));
                }
                for (w, &val) in words.iter().enumerate() {
                    write_word(&mut pin, base + 64 * w, val);
                }
                slice_vals[sdecl.id.0] = words.clone();
            } else {
                slice_vals[sdecl.id.0] = vec![0u64; sdecl.words];
            }
        }

        let is_bound_var = |id: VarId| {
            self.program.vars[id.0].qual == Qual::Pub || self.program.vars[id.0].is_witness
        };

        // Execute `self.program.body` in program order so `Assign`, `Load`, `Store`, `MuxSelect`,
        // and `Ffi` propagate computed slice/register witnesses accurately into coprocessors.
        let mut ffi_idx = 0usize;
        for stmt in &self.program.body {
            match stmt {
                GlueStmt::Assign { dst, expr } => {
                    let val = eval_exp_u64(&var_vals, expr);
                    if !is_bound_var(*dst) {
                        var_vals[dst.0] = val;
                    }
                }
                GlueStmt::Load { dst, slice, word_offset } => {
                    let val = slice_vals[slice.0][*word_offset];
                    if !is_bound_var(*dst) {
                        var_vals[dst.0] = val;
                    }
                }
                GlueStmt::Store { slice, word_offset, expr } => {
                    let val = eval_exp_u64(&var_vals, expr);
                    if self.program.slices[slice.0].qual != Qual::Pub {
                        slice_vals[slice.0][*word_offset] = val;
                    }
                }
                GlueStmt::AssertZero(_)
                | GlueStmt::AssertEq(_, _)
                | GlueStmt::AssertLt(_, _)
                | GlueStmt::Witness { .. } => {}
                GlueStmt::MuxSelect { dst, idx_var, src_vars, count } => {
                    let idx = var_vals[idx_var.0];
                    let val = if (idx as usize) < *count {
                        var_vals[src_vars[idx as usize].0]
                    } else {
                        0
                    };
                    if !is_bound_var(*dst) {
                        var_vals[dst.0] = val;
                    }
                }
                GlueStmt::Ffi { .. } => {
                    let ffi = &self.ffis[ffi_idx];
                    ffi_idx += 1;
                    match ffi {
                        CompiledFfi::Sha256 { in_slice, out_slice, in_bytes, block_in_bases } => {
                            let bytes = words_to_bytes(&slice_vals[in_slice.0], *in_bytes);
                            let mut h = SHA256_H0;
                            for (blk, &base) in sha256_pad(&bytes).iter().zip(block_in_bases) {
                                let m: [u32; 16] = core::array::from_fn(|t| {
                                    u32::from_be_bytes(blk[4 * t..4 * t + 4].try_into().unwrap())
                                });
                                let bits = sha256_inputs_words(&h, &m);
                                pin[base..base + 768].copy_from_slice(&bits);
                                sha256_compress(&mut h, blk);
                            }
                            let mut digest = [0u8; 32];
                            for (i, &w) in h.iter().enumerate() {
                                digest[4 * i..4 * i + 4].copy_from_slice(&w.to_be_bytes());
                            }
                            if self.program.slices[out_slice.0].qual != Qual::Pub {
                                slice_vals[out_slice.0] = bytes_to_words(&digest, 4);
                            }
                        }
                        CompiledFfi::Blake3 { in_slice, out_slice, in_bytes, block_in_bases } => {
                            let bytes = words_to_bytes(&slice_vals[in_slice.0], *in_bytes);
                            let (calls, digest) = blake3_hash_trace(&bytes);
                            debug_assert_eq!(calls.len(), block_in_bases.len());
                            for (call, &base) in calls.iter().zip(block_in_bases) {
                                let bits = blake3_inputs(
                                    &call.cv,
                                    &call.block_words,
                                    call.counter,
                                    call.block_len,
                                    call.flags,
                                );
                                pin[base..base + BLAKE3_INPUT_BITS].copy_from_slice(&bits);
                            }
                            if self.program.slices[out_slice.0].qual != Qual::Pub {
                                slice_vals[out_slice.0] = bytes_to_words(&digest, 4);
                            }
                        }
                        CompiledFfi::ChaCha20Poly1305 {
                            in_slice,
                            out_slice,
                            aad_bytes,
                            pt_bytes,
                            chacha_in_bases,
                            poly_in_bases,
                        } => {
                            let aad_words = aad_bytes.div_ceil(8);
                            let in_w = &slice_vals[in_slice.0];
                            let key: [u8; 32] = words_to_bytes(&in_w[0..4], 32).try_into().unwrap();
                            let nonce: [u8; 12] = words_to_bytes(&in_w[4..6], 12).try_into().unwrap();
                            let aad = words_to_bytes(&in_w[6..6 + aad_words], *aad_bytes);
                            let pt = words_to_bytes(&in_w[6 + aad_words..], *pt_bytes);

                            let otk_full = chacha20_block_bytes(&key, 0, &nonce);
                            let r_raw: [u8; 16] = otk_full[..16].try_into().unwrap();
                            let s_key: [u8; 16] = otk_full[16..32].try_into().unwrap();
                            let bits0 = chacha20_inputs(&key, 0, &nonce, &[0u8; 64]);
                            pin[chacha_in_bases[0]..chacha_in_bases[0] + CHACHA20_INPUT_BITS]
                                .copy_from_slice(&bits0);
                            for (idx, &base) in chacha_in_bases[1..].iter().enumerate() {
                                let mut blk = [0u8; 64];
                                let start = 64 * idx;
                                let end = (*pt_bytes).min(start + 64);
                                if start < end {
                                    blk[..end - start].copy_from_slice(&pt[start..end]);
                                }
                                let bits = chacha20_inputs(&key, (idx + 1) as u32, &nonce, &blk);
                                pin[base..base + CHACHA20_INPUT_BITS].copy_from_slice(&bits);
                            }

                            let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
                            let (mac_data, _) = aead_poly1305_data(&aad, &ct);
                            let r_clamped = clamp_poly1305_r(&r_raw);
                            let mut acc = [0u64; 3];
                            for (chunk, &base) in mac_data.chunks_exact(16).zip(poly_in_bases) {
                                let blk: [u8; 16] = chunk.try_into().unwrap();
                                let bits = poly1305_step_inputs(acc, &r_raw, &s_key, &blk, true);
                                pin[base..base + POLY1305_INPUT_BITS].copy_from_slice(&bits);
                                acc = poly1305_step_ref(acc, r_clamped, u128::from_le_bytes(blk), true);
                            }
                            if self.program.slices[out_slice.0].qual != Qual::Pub {
                                let mut out_w = bytes_to_words(&ct, pt_bytes.div_ceil(8));
                                out_w.extend(bytes_to_words(&tag, 2));
                                slice_vals[out_slice.0] = out_w;
                            }
                        }
                        CompiledFfi::Dfa { in_slice, out_slice, len, in_base, circuit } => {
                            let bytes = words_to_bytes(&slice_vals[in_slice.0], *len);
                            let mut dfa_in = Vec::with_capacity(8 * *len);
                            for &b in &bytes {
                                for k in 0..8 {
                                    dfa_in.push(((b >> k) & 1) == 1);
                                }
                            }
                            pin[*in_base..*in_base + 8 * *len].copy_from_slice(&dfa_in);
                            if self.program.slices[out_slice.0].qual != Qual::Pub {
                                let w = circuit.eval(&dfa_in);
                                let acc = circuit.output_bits(&w)[0] as u64;
                                slice_vals[out_slice.0] = vec![acc];
                            }
                        }
                    }
                }
            }
        }

        Ok(self.circuit.eval(&pin))
    }

    /// Check locally whether `(pub_inputs, witness)` satisfies every circuit row, fixed bit, and
    /// assertion claim (fast pre-check before proving).
    pub fn check_witness(&self, pub_inputs: &GluePublicInputs, witness: &GlueWitness) -> Result<bool, AppGlueError> {
        let inst = self.instance(pub_inputs)?;
        let w = self.witness_wires(pub_inputs, witness)?;
        let ok = self.circuit.sat(&w)
            && inst.fixed.iter().all(|&(i, b)| w[i as usize] == b)
            && inst.claims.iter().all(|(l, b)| l.eval(&w) == *b);
        Ok(ok)
    }

    /// Prove `(pub_inputs, witness)` in zero knowledge using [`panzk_voleith::prove`].
    pub fn prove(
        &self,
        params: &Params,
        pub_inputs: &GluePublicInputs,
        witness: &GlueWitness,
        seed: [u8; 32],
    ) -> Result<VoleProof, AppGlueError> {
        let inst = self.instance(pub_inputs)?;
        let w = self.witness_wires(pub_inputs, witness)?;
        if !inst.fixed.iter().all(|&(i, b)| w[i as usize] == b)
            || !inst.claims.iter().all(|(l, b)| l.eval(&w) == *b)
        {
            return Err(AppGlueError::Witness("witness does not satisfy app-glue assertions".into()));
        }
        Ok(panzk_voleith::prove(inst, params, w, seed)?)
    }

    /// Verify a zero-knowledge proof against `pub_inputs`.
    pub fn verify(
        &self,
        params: &Params,
        pub_inputs: &GluePublicInputs,
        proof: &VoleProof,
    ) -> Result<(), AppGlueError> {
        let inst = self.instance(pub_inputs)?;
        Ok(panzk_voleith::verify(&inst, params, proof)?)
    }

    /// Exact proof size in bytes for `pub_inputs` and `params`.
    pub fn proof_bytes(&self, params: &Params, pub_inputs: &GluePublicInputs, proof: &VoleProof) -> Result<usize, AppGlueError> {
        let inst = self.instance(pub_inputs)?;
        let shape = panzk_voleith::Shape::new(&inst, params)?;
        Ok(proof.byte_len(&shape, params))
    }
}

// ---------------------------------------------------------------------------
// Reusable Zero-Copy Decoders (mirroring `PanZk.Zkvm.CodecGlue`)
// ---------------------------------------------------------------------------

/// Hash coprocessor choice for the reusable COSE and JWT zero-copy decoders.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashCoproc {
    Sha256,
    Blake3,
}

impl HashCoproc {
    pub fn kind(self, in_bytes: usize) -> CoprocKind {
        match self {
            HashCoproc::Sha256 => CoprocKind::Sha256 { in_bytes },
            HashCoproc::Blake3 => CoprocKind::Blake3 { in_bytes },
        }
    }

    pub fn hash_bytes(self, input: &[u8]) -> [u8; 32] {
        match self {
            HashCoproc::Sha256 => dsig_realcrypto::sha256::sha256(input),
            HashCoproc::Blake3 => blake3_hash(input),
        }
    }
}

/// Exact ES256 `COSE_Key` header constants matching `PanZk.Zkvm.CodecGlue` and `Cose.es256Template`.
pub const COSE_WORD0: u64 = 0x2101_2026_0302_01A5;
pub const COSE_WORD1_LOW16: u64 = 0x2058;
pub const COSE_WORD5_MID24: u64 = 0x205822;

/// Construct a canonical 77-byte CTAP2/RFC 9052 ES256 `COSE_Key` (`es256Template x y`).
pub fn encode_es256_cose_key(qx: &[u8; 32], qy: &[u8; 32]) -> [u8; 77] {
    let mut out = [0u8; 77];
    out[0..10].copy_from_slice(&[0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20]);
    out[10..42].copy_from_slice(qx);
    out[42..45].copy_from_slice(&[0x22, 0x58, 0x20]);
    out[45..77].copy_from_slice(qy);
    out
}

/// Zero-copy dCBOR / COSE_Key ES256 slice decoder + 1-line `@sha256` or `@blake3` commitment glue
/// (`PanZk.Zkvm.CodecGlue.coseGlueProg`, proved sound by `cose_slice_glue_sound`).
pub struct CoseKeyCommitmentGlue {
    pub hash: HashCoproc,
    pub compiled: CompiledGlue,
    pub commit_vars: [VarId; 4],
    pub cose_and_blind_slice: SliceId,
}

impl CoseKeyCommitmentGlue {
    pub fn build(hash: HashCoproc) -> Result<Self, AppGlueError> {
        let mut b = GlueBuilder::new();
        let commit_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("commit_{i}")));
        let cose_and_blind_slice = b.sec_slice("cose_and_blind", 14);
        let digest_out = b.sec_slice("digest_out", 4);

        // Zero-copy ES256 dCBOR template check (all 13 constant bytes in 3 word loads).
        let w0 = b.load_word(cose_and_blind_slice, 0, "cose_w0");
        b.assert_eq(GlueExp::var(w0), GlueExp::konst(COSE_WORD0));
        let w1 = b.load_word(cose_and_blind_slice, 1, "cose_w1");
        b.assert_masked_eq(w1, 0, 0xFFFF, COSE_WORD1_LOW16);
        let w5 = b.load_word(cose_and_blind_slice, 5, "cose_w5");
        b.assert_masked_eq(w5, 16, 0xFF_FFFF, COSE_WORD5_MID24);

        // 1-line typed coprocessor FFI on the exact same zero-copy slice!
        b.ffi(hash.kind(109), cose_and_blind_slice, digest_out);

        for (i, &cv) in commit_vars.iter().enumerate() {
            let dw = b.load_word(digest_out, i, format!("dig_{i}"));
            b.assert_eq(GlueExp::var(dw), GlueExp::var(cv));
        }

        let compiled = b.build().compile()?;
        Ok(Self { hash, compiled, commit_vars, cose_and_blind_slice })
    }

    pub fn inputs_and_witness(
        &self,
        cose_key: &[u8; 77],
        blind: &[u8; 32],
        expected_commit: &[u8; 32],
    ) -> (GluePublicInputs, GlueWitness) {
        let mut raw = Vec::with_capacity(109);
        raw.extend_from_slice(cose_key);
        raw.extend_from_slice(blind);
        let commit_words = bytes_to_words(expected_commit, 4);
        let mut pub_inputs = GluePublicInputs::default();
        for (i, &v) in self.commit_vars.iter().enumerate() {
            pub_inputs.vars.insert(v, commit_words[i]);
        }
        let mut witness = GlueWitness::default();
        witness.slices.insert(self.cose_and_blind_slice, bytes_to_words(&raw, 14));
        (pub_inputs, witness)
    }
}

/// Zero-copy JWT claims slice decoder using an angelic `@witness` word offset + 1-line `@blake3`
/// or `@sha256` FFI (`PanZk.Zkvm.CodecGlue.jwtGlueProg`, proved sound by `jwt_claims_slice_glue_sound`).
pub struct JwtClaimsSliceGlue {
    pub hash: HashCoproc,
    pub payload_words: usize,
    pub claim_words: usize,
    pub compiled: CompiledGlue,
    pub digest_vars: [VarId; 4],
    pub claim_vars: Vec<VarId>,
    pub offset_witness: VarId,
    pub payload_slice: SliceId,
}

impl JwtClaimsSliceGlue {
    pub fn build(payload_words: usize, claim_words: usize, hash: HashCoproc) -> Result<Self, AppGlueError> {
        if claim_words == 0 || claim_words > payload_words {
            return Err(AppGlueError::InvalidProgram(
                "claim_words must satisfy 1 <= claim_words <= payload_words".into(),
            ));
        }
        let max_positions = payload_words - claim_words + 1;
        let mut b = GlueBuilder::new();
        let digest_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("digest_{i}")));
        let claim_vars: Vec<VarId> = (0..claim_words).map(|k| b.pub_var(format!("claim_{k}"))).collect();
        let payload_slice = b.sec_slice("jwt_payload", payload_words);
        let digest_out = b.sec_slice("digest_out", 4);

        // Angelic `@witness` word offset guarded by `w_idx < max_positions` (`0 <= w_idx <= N - M`).
        let offset_witness = b.witness_var("w_idx", |w| {
            GlueExp::xor(GlueExp::lt(GlueExp::var(w), GlueExp::konst(max_positions as u64)), GlueExp::konst(1))
        });

        // Zero-copy load of the payload slice + branchless mux check of the `claim_words` window.
        let pvars = b.load_slice(payload_slice, "pay");
        for (k, &cv) in claim_vars.iter().enumerate() {
            let candidates: Vec<VarId> = (0..max_positions).map(|i| pvars[i + k]).collect();
            let selected = b.mux_select(offset_witness, candidates, format!("sel_{k}"));
            b.assert_eq(GlueExp::var(selected), GlueExp::var(cv));
        }

        // 1-line typed coprocessor FFI (`@blake3` or `@sha256`) on the exact same zero-copy slice!
        b.ffi(hash.kind(8 * payload_words), payload_slice, digest_out);

        for (i, &dv) in digest_vars.iter().enumerate() {
            let w = b.load_word(digest_out, i, format!("dig_{i}"));
            b.assert_eq(GlueExp::var(w), GlueExp::var(dv));
        }

        let compiled = b.build().compile()?;
        Ok(Self {
            hash,
            payload_words,
            claim_words,
            compiled,
            digest_vars,
            claim_vars,
            offset_witness,
            payload_slice,
        })
    }

    /// Build public inputs + secret witness from a byte payload (`8 * payload_words` bytes),
    /// an `8 * claim_words`-byte expected claim substring, its secret word offset `word_offset`,
    /// and the public 32-byte digest.
    pub fn inputs_and_witness(
        &self,
        payload: &[u8],
        claim: &[u8],
        word_offset: u64,
        expected_digest: &[u8; 32],
    ) -> Result<(GluePublicInputs, GlueWitness), AppGlueError> {
        if payload.len() != 8 * self.payload_words {
            return Err(AppGlueError::Witness(format!(
                "JWT payload must be {} bytes, got {}",
                8 * self.payload_words,
                payload.len()
            )));
        }
        if claim.len() != 8 * self.claim_words {
            return Err(AppGlueError::Witness(format!(
                "JWT claim slice must be {} bytes, got {}",
                8 * self.claim_words,
                claim.len()
            )));
        }
        let dig_words = bytes_to_words(expected_digest, 4);
        let claim_w = bytes_to_words(claim, self.claim_words);
        let mut pub_inputs = GluePublicInputs::default();
        for (i, &v) in self.digest_vars.iter().enumerate() {
            pub_inputs.vars.insert(v, dig_words[i]);
        }
        for (k, &v) in self.claim_vars.iter().enumerate() {
            pub_inputs.vars.insert(v, claim_w[k]);
        }
        let mut witness = GlueWitness::default();
        witness.vars.insert(self.offset_witness, word_offset);
        witness.slices.insert(self.payload_slice, bytes_to_words(payload, self.payload_words));
        Ok((pub_inputs, witness))
    }
}

/// 1-line `@chacha20_poly1305` FFI glue proving knowledge of `(key, plaintext)` matching a public
/// `(nonce, aad, ciphertext, tag)` AND a Pancake plaintext header predicate!
pub struct ChaCha20Poly1305Glue {
    pub aad_bytes: usize,
    pub pt_bytes: usize,
    pub compiled: CompiledGlue,
    pub header_var: VarId,
    pub nonce_vars: [VarId; 2],
    pub aad_vars: Vec<VarId>,
    pub ct_vars: Vec<VarId>,
    pub tag_vars: [VarId; 2],
    pub aead_in_slice: SliceId,
}

impl ChaCha20Poly1305Glue {
    pub fn build(aad_bytes: usize, pt_bytes: usize) -> Result<Self, AppGlueError> {
        let aad_words = aad_bytes.div_ceil(8);
        let pt_words = pt_bytes.div_ceil(8);
        if pt_words == 0 {
            return Err(AppGlueError::InvalidProgram("pt_bytes must be >= 1".into()));
        }
        let mut b = GlueBuilder::new();
        let header_var = b.pub_var("pt_header_word0");
        let nonce_vars: [VarId; 2] = [b.pub_var("nonce_0"), b.pub_var("nonce_1")];
        let aad_vars: Vec<VarId> = (0..aad_words).map(|i| b.pub_var(format!("aad_{i}"))).collect();
        let ct_vars: Vec<VarId> = (0..pt_words).map(|i| b.pub_var(format!("ct_{i}"))).collect();
        let tag_vars: [VarId; 2] = [b.pub_var("tag_0"), b.pub_var("tag_1")];

        let aead_in_slice = b.sec_slice("aead_in", 4 + 2 + aad_words + pt_words);
        let aead_out_slice = b.sec_slice("aead_out", pt_words + 2);

        // Bind public nonce (96 bits, canonical zero upper 32 bits) and AAD bytes inside the
        // zero-copy AEAD input slice (canonical zero padding on trailing bytes when `aad_bytes % 8 != 0`).
        let n0 = b.load_word(aead_in_slice, 4, "n0");
        let n1 = b.load_word(aead_in_slice, 5, "n1");
        b.assert_eq(GlueExp::var(n0), GlueExp::var(nonce_vars[0]));
        b.assert_masked_eq(nonce_vars[1], 32, 0xFFFF_FFFF, 0);
        b.assert_masked_eq(n1, 32, 0xFFFF_FFFF, 0);
        b.assert_eq(GlueExp::var(n1), GlueExp::var(nonce_vars[1]));
        let aad_rem = aad_bytes % 8;
        for (i, &av) in aad_vars.iter().enumerate() {
            let aw = b.load_word(aead_in_slice, 6 + i, format!("in_aad_{i}"));
            if i + 1 == aad_words && aad_rem != 0 {
                let pad_mask = (1u64 << (64 - 8 * aad_rem)) - 1;
                b.assert_masked_eq(av, 8 * aad_rem, pad_mask, 0);
                b.assert_masked_eq(aw, 8 * aad_rem, pad_mask, 0);
            }
            b.assert_eq(GlueExp::var(aw), GlueExp::var(av));
        }

        // App-glue predicate directly on the secret plaintext before encryption!
        let pt0 = b.load_word(aead_in_slice, 6 + aad_words, "pt0");
        b.assert_eq(GlueExp::var(pt0), GlueExp::var(header_var));

        // 1-line typed `@chacha20_poly1305` FFI call!
        b.ffi(CoprocKind::ChaCha20Poly1305 { aad_bytes, pt_bytes }, aead_in_slice, aead_out_slice);

        // Bind ciphertext & Poly1305 tag outputs to public statement variables.
        for (i, &cv) in ct_vars.iter().enumerate() {
            let cw = b.load_word(aead_out_slice, i, format!("out_ct_{i}"));
            b.assert_eq(GlueExp::var(cw), GlueExp::var(cv));
        }
        for (i, &tv) in tag_vars.iter().enumerate() {
            let tw = b.load_word(aead_out_slice, pt_words + i, format!("out_tag_{i}"));
            b.assert_eq(GlueExp::var(tw), GlueExp::var(tv));
        }

        let compiled = b.build().compile()?;
        Ok(Self {
            aad_bytes,
            pt_bytes,
            compiled,
            header_var,
            nonce_vars,
            aad_vars,
            ct_vars,
            tag_vars,
            aead_in_slice,
        })
    }

    pub fn inputs_and_witness(
        &self,
        key: &[u8; 32],
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        ciphertext: &[u8],
        tag: &[u8; 16],
    ) -> Result<(GluePublicInputs, GlueWitness), AppGlueError> {
        if aad.len() != self.aad_bytes || plaintext.len() != self.pt_bytes || ciphertext.len() != self.pt_bytes {
            return Err(AppGlueError::Witness("AEAD input/output length mismatch".into()));
        }
        let aad_words = self.aad_bytes.div_ceil(8);
        let pt_words = self.pt_bytes.div_ceil(8);
        let nonce_w = bytes_to_words(nonce, 2);
        let aad_w = bytes_to_words(aad, aad_words);
        let pt_w = bytes_to_words(plaintext, pt_words);
        let ct_w = bytes_to_words(ciphertext, pt_words);
        let tag_w = bytes_to_words(tag, 2);

        let mut pub_inputs = GluePublicInputs::default();
        pub_inputs.vars.insert(self.header_var, pt_w[0]);
        pub_inputs.vars.insert(self.nonce_vars[0], nonce_w[0]);
        pub_inputs.vars.insert(self.nonce_vars[1], nonce_w[1]);
        for (i, &v) in self.aad_vars.iter().enumerate() {
            pub_inputs.vars.insert(v, aad_w[i]);
        }
        for (i, &v) in self.ct_vars.iter().enumerate() {
            pub_inputs.vars.insert(v, ct_w[i]);
        }
        pub_inputs.vars.insert(self.tag_vars[0], tag_w[0]);
        pub_inputs.vars.insert(self.tag_vars[1], tag_w[1]);

        let mut in_slice_words = bytes_to_words(key, 4);
        in_slice_words.extend_from_slice(&nonce_w);
        in_slice_words.extend_from_slice(&aad_w);
        in_slice_words.extend_from_slice(&pt_w);

        let mut witness = GlueWitness::default();
        witness.slices.insert(self.aead_in_slice, in_slice_words);
        Ok((pub_inputs, witness))
    }
}
