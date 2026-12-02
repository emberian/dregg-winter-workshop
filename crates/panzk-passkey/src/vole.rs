//! The passkey's binary half as one XOR-AND instance, for VOLE-in-the-head (`panzk-voleith`).
//!
//! Everything outside P-256 is compiled into one XOR-AND circuit over `GF(2)` (`panzk_xorand::Circuit`),
//! proved in zero knowledge by VOLE-in-the-head:
//!
//! * the glue program lowered to XOR-AND rows (`glue_gen::generate_lowered_glue`);
//! * SHA-256 compression circuits for the three hashed messages (skipping full public prefix blocks
//!   of `clientDataJSON` whose chaining state is fixed by the statement);
//! * the reachability-pruned `clientDataJSON` automaton suffix circuit after the public
//!   `stmt.prefix()` (`glue_gen::build_cdj_xorand_after_prefix`), with `GF(2)` constant propagation
//!   over unconditionally fixed public inputs (`glue_gen::simplify_circuit_with_fixed`).
//!
//! **Memory.** The glue is oblivious: the schedule fixes the cell of every event, and claims pin
//! each request's address to its cell. Replaying the schedule over XOR forms routes every load and
//! coprocessor byte statically with zero RAM overhead.
//!
//! **Interface to P-256.** The 13 constant bytes of the ES256 `COSE_Key` template are pinned, and
//! the 768 shared interface bits `(qx, qy, e)` are exposed as linear forms for the 3-repetition
//! `GF(2^128)` MAC link (`crate::mac`, `crate::zk_passkey`).

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use dsig_realcrypto::sha256::{H0, compress, pad, sha256 as native_sha256};
use panzk_xorand::{Circuit, Lin, sha256, sha256_block_wire, sha256_hin_wire, sha256_inputs_words};

use crate::cdj_xorand;
use crate::schedule::{Event, Schedule};
use crate::statement::{AUTH_DATA_LEN, Assertion, COSE_KEY_LEN, Statement, le_words};
use crate::system::{
    CALL_JSON, CALL_P256, CALL_SHA_CDJ, CALL_SHA_KEY, CALL_SHA_MSG, COSE_CONSTANTS, COSE_X, COSE_Y, KEY_LEN, MSG_LEN, PasskeyError,
    public_words,
};

/// Bits of each number P-256 shares with this half.
pub const SHARED_NUMBER_BITS: usize = 256;

/// Bits of the MAC masks: secret input wires no row reads, which only the MAC link uses.
pub const MASK_BITS: usize = crate::mac::MASK_BITS;

/// The compact lowered XOR-AND glue circuit for any valid `(cdj_len, prefix_len)` with
/// `1 <= prefix_len < cdj_len <= 256`.
pub fn lowered_glue(cdj_len: usize, prefix_len: usize) -> Option<&'static Circuit> {
    static CACHE: OnceLock<Mutex<HashMap<(usize, usize), &'static Circuit>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let mut guard = cache.lock().expect("lowered glue cache");
    if let Some(&c) = guard.get(&(cdj_len, prefix_len)) {
        return Some(c);
    }
    let built = crate::glue_gen::generate_lowered_glue(cdj_len, prefix_len).ok()?;
    let leaked: &'static Circuit = Box::leak(Box::new(built));
    guard.insert((cdj_len, prefix_len), leaked);
    Some(leaked)
}

fn wire(i: usize) -> Lin {
    Lin { c: false, ws: vec![i as u32] }
}

fn konst(b: bool) -> Lin {
    Lin { c: b, ws: vec![] }
}

/// The claim `a = b`.
fn eq(a: &Lin, b: &Lin) -> (Lin, bool) {
    (Lin { c: a.c ^ b.c, ws: a.ws.iter().chain(&b.ws).copied().collect() }, false)
}

fn remap(l: &Lin, f: impl Fn(usize) -> usize) -> Lin {
    Lin { c: l.c, ws: l.ws.iter().map(|&w| f(w as usize) as u32).collect() }
}

fn render(l: &Lin) -> String {
    let mut s = String::from(if l.c { "1" } else { "0" });
    for w in &l.ws {
        s.push(' ');
        s.push_str(&w.to_string());
    }
    s
}

/// A 64-bit word as forms, bit `i` first.
type Word = Vec<Lin>;

/// The three hashed messages: `(call, length)`.
const HASHED: [(usize, usize); 3] = [(CALL_SHA_CDJ, 0), (CALL_SHA_MSG, MSG_LEN), (CALL_SHA_KEY, KEY_LEN)];

/// The binary half for one statement shape, public prefix, and RP ID hash.
pub struct VoleSystem {
    sched: Schedule,
    prefix: Vec<u8>,
    rp_id_hash: [u8; 32],
    cdj_skip_blocks: usize,
    cdj_init_h: [u32; 8],
    prog: &'static Circuit,
    cdj: Circuit,
    circuit: Circuit,
    /// First wire of each part of the merged circuit's inputs.
    mem0: usize,
    s0: usize,
    d0: usize,
    /// The MAC mask's input wires.
    b0: usize,
    inputs: usize,
    /// First active block of each hashed message, and its active block count.
    blocks: [(usize, usize); 3],
}

impl VoleSystem {
    /// Build the compact zero-knowledge binary half for `stmt`.
    pub fn new(stmt: &Statement) -> Result<Self, PasskeyError> {
        let art = |s: &str| PasskeyError::Artifact(s.into());
        let prefix = stmt.prefix();
        let prefix_len = prefix.len();
        let rp_id_hash = native_sha256(&stmt.rp_id);
        let (schedule, _) = crate::artifacts::glue(stmt.cdj_len, prefix_len).ok_or_else(|| art("no glue program for this shape"))?;
        let sched = Schedule::parse(&schedule).map_err(PasskeyError::Artifact)?;
        let prog = lowered_glue(stmt.cdj_len, prefix_len).ok_or_else(|| art("no lowered glue for this shape"))?;
        let cdj = crate::glue_gen::build_cdj_xorand_after_prefix(crate::artifacts::cdj_dfa(), &prefix, stmt.cdj_len)
            .map_err(PasskeyError::Artifact)?;
        let sh = sched.shape;
        if prog.inputs() != 64 * (sh.nvars + 2) {
            return Err(art("the lowered glue's inputs are not the program's state"));
        }

        // Precompute full public prefix blocks of `SHA-256(clientDataJSON)`.
        let cdj_skip_blocks = prefix_len / 64;
        let mut cdj_init_h = H0;
        for blk_idx in 0..cdj_skip_blocks {
            let block: [u8; 64] = prefix[64 * blk_idx..64 * (blk_idx + 1)].try_into().unwrap();
            compress(&mut cdj_init_h, &block);
        }

        let sha = sha256();
        let lens = [sh.cdj_len, MSG_LEN, KEY_LEN];
        let mut blocks = [(0, 0); 3];
        let mut nb = 0;
        for (k, &len) in lens.iter().enumerate() {
            let total_n = pad(&vec![0u8; len]).len();
            let active_n = if k == 0 { total_n - cdj_skip_blocks } else { total_n };
            blocks[k] = (nb, active_n);
            nb += active_n;
        }

        let p_in = prog.inputs();
        let mem0 = p_in;
        let s0 = mem0 + 64 * sh.input_cells;
        let d0 = s0 + 768 * nb;
        let b0 = d0 + cdj.inputs();
        let inputs = b0 + MASK_BITS;
        let (p_rows, s_rows) = (prog.rows().len(), sha.rows().len());
        let pw = |w: usize| if w < p_in { w } else { inputs + (w - p_in) };
        let sw = |b: usize, w: usize| if w < 768 { s0 + 768 * b + w } else { inputs + p_rows + s_rows * b + (w - 768) };
        let dw = |w: usize| if w < cdj.inputs() { d0 + w } else { inputs + p_rows + s_rows * nb + (w - cdj.inputs()) };
        let rows = p_rows + s_rows * nb + cdj.rows().len();
        let mut text = format!("xorand inputs {inputs} rows {rows} outputs 0\n");
        let mut row = |out: usize, a: Lin, b: Lin, c: Lin| text.push_str(&format!("{out} | {} | {} | {}\n", render(&a), render(&b), render(&c)));
        for r in prog.rows() {
            row(pw(r.out as usize), remap(&r.a, pw), remap(&r.b, pw), remap(&r.c, pw));
        }
        for b in 0..nb {
            for r in sha.rows() {
                let f = |w| sw(b, w);
                row(f(r.out as usize), remap(&r.a, f), remap(&r.b, f), remap(&r.c, f));
            }
        }
        for r in cdj.rows() {
            row(dw(r.out as usize), remap(&r.a, dw), remap(&r.b, dw), remap(&r.c, dw));
        }
        let raw_circuit = Circuit::parse(text.trim_end()).map_err(|e| PasskeyError::Artifact(format!("{e:?}")))?;

        let mut sys = Self {
            sched,
            prefix,
            rp_id_hash,
            cdj_skip_blocks,
            cdj_init_h,
            prog,
            cdj,
            circuit: raw_circuit,
            mem0,
            s0,
            d0,
            b0,
            inputs,
            blocks,
        };
        let inv_fixed = sys.invariant_fixed();
        sys.circuit = crate::glue_gen::simplify_circuit_with_fixed(&sys.circuit, &inv_fixed);
        Ok(sys)
    }

    /// Input wires that are unconditionally fixed for every statement matching this system's
    /// `(shape, prefix, rp_id_hash)`: SHA-256 initial states, SHA-256 padding bytes, public
    /// `prefix` tail bytes, `rpIdHash` bytes in `msg` block 0, `COSE_CONSTANTS` in `key` block 0,
    /// and constant glue inputs (`v_r`, `v_p`, `ok_in = 1`, zero non-load variables).
    fn invariant_fixed(&self) -> Vec<(u32, bool)> {
        let sh = self.sched.shape;
        let mut fixed = Vec::new();
        let fix_word = |fixed: &mut Vec<(u32, bool)>, at: usize, v: u64| {
            (0..64).for_each(|i| fixed.push(((at + i) as u32, (v >> i) & 1 == 1)))
        };

        // Glue inputs independent of `(base, key_commitment, stored_sign_count, require_uv)`.
        let r_words = le_words(&self.rp_id_hash, 4);
        let p_words = le_words(&self.prefix, sh.pw);
        for (i, &val) in r_words.iter().enumerate() {
            fix_word(&mut fixed, 64 * (self.sched.vars.rp_id_hash + i), val);
        }
        for (i, &val) in p_words.iter().enumerate() {
            fix_word(&mut fixed, 64 * (self.sched.vars.prefix + i), val);
        }
        fix_word(&mut fixed, 64 * (sh.nvars + 1), 1);

        // Public bytes of `mem0`: `authData[0..32]` (`rpIdHash`), `clientDataJSON[0..prefix_len]`
        // (`self.prefix`), and the 13 ES256 `COSE_CONSTANTS` bytes in `cose_key`.
        for (d, &byte) in self.rp_id_hash.iter().enumerate() {
            for j in 0..8 {
                fixed.push(((self.mem0 + 8 * d + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        let cdj_mem_base = self.mem0 + 64 * 5;
        for (d, &byte) in self.prefix.iter().enumerate() {
            for j in 0..8 {
                fixed.push(((cdj_mem_base + 8 * d + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        let key_mem_base = self.mem0 + 64 * (5 + sh.cdj_cells);
        for &(off, byte) in &COSE_CONSTANTS {
            for j in 0..8 {
                fixed.push(((key_mem_base + 8 * off + j) as u32, (byte >> j) & 1 == 1));
            }
        }

        // SHA-256 fixed IVs, public bytes, and padding bytes.
        for (k, &(f, base_len)) in HASHED.iter().enumerate() {
            let len = if f == CALL_SHA_CDJ { sh.cdj_len } else { base_len };
            let padded: Vec<u8> = pad(&vec![0u8; len]).concat();
            let (b0, n) = self.blocks[k];
            let skip = if f == CALL_SHA_CDJ { self.cdj_skip_blocks } else { 0 };
            let init_h = if f == CALL_SHA_CDJ { self.cdj_init_h } else { H0 };
            for b in 0..n {
                for t in 0..16 {
                    for j in 0..32 {
                        let p = self.sw(b0 + b, sha256_block_wire(t, j));
                        let d = 64 * (skip + b) + 4 * t + 3 - j / 8;
                        if let Some(byte) = self.fixed_sha_byte(f, len, &padded, d) {
                            fixed.push((p as u32, (byte >> (j % 8)) & 1 == 1));
                        }
                    }
                }
                if b == 0 {
                    for i in 0..8 {
                        for j in 0..32 {
                            let hin = self.sw(b0, sha256_hin_wire(i, j));
                            fixed.push((hin as u32, (init_h[i] >> j) & 1 == 1));
                        }
                    }
                }
            }
        }
        fixed
    }

    /// Returns the public constant byte at message offset `d` of hash call `f`, if unconditionally
    /// fixed by `(shape, prefix, rp_id_hash)` or SHA-256 padding / ES256 COSE constants.
    fn fixed_sha_byte(&self, f: usize, len: usize, padded: &[u8], d: usize) -> Option<u8> {
        if d >= len {
            return Some(padded[d]);
        }
        match f {
            CALL_SHA_CDJ if d < self.prefix.len() => Some(self.prefix[d]),
            CALL_SHA_MSG if d < 32 => Some(self.rp_id_hash[d]),
            CALL_SHA_KEY => COSE_CONSTANTS.iter().find(|&&(off, _)| off == d).map(|&(_, b)| b),
            _ => None,
        }
    }

    pub fn circuit(&self) -> &Circuit {
        &self.circuit
    }

    fn io(&self) -> usize {
        self.sched.shape.nvars + 2
    }

    /// The memory's address bits, as the spine's Twist RAM has them (one spare cell).
    fn log_cells(&self) -> usize {
        (self.sched.shape.cells_used + 1).next_power_of_two().trailing_zeros() as usize
    }

    fn cells(&self) -> usize {
        1 << self.log_cells()
    }

    /// The statement checks the glue theorem's hypotheses need, plus consistency with this
    /// system's baked public prefix and RP ID hash.
    pub fn check_statement(&self, stmt: &Statement) -> Result<(), PasskeyError> {
        let sh = self.sched.shape;
        let bad = |s: &str| Err(PasskeyError::Rejected { coprocessor: "statement", reason: s.into() });
        if stmt.cdj_len != sh.cdj_len {
            return bad("the clientDataJSON length is not the program's");
        }
        let pfx = stmt.prefix();
        if pfx.len() != sh.prefix_len || pfx != self.prefix {
            return bad("the challenge and origin do not match this system's prefix");
        }
        if native_sha256(&stmt.rp_id) != self.rp_id_hash {
            return bad("the RP ID does not match this system's RP ID hash");
        }
        if sh.prefix_len >= sh.cdj_len {
            return bad("the clientDataJSON is not longer than the prefix");
        }
        if stmt.rp_id.len() as u128 >= 1 << 61 || sh.cdj_len as u128 >= 1 << 61 {
            return bad("the RP ID or the clientDataJSON is too long for SHA-256");
        }
        if !stmt.base.is_multiple_of(8 * self.cells() as u64) {
            return bad("base is not a multiple of the memory size");
        }
        Ok(())
    }

    /// Whether `w` satisfies every row, fixed wire and claim of `stmt`'s instance.
    pub fn holds(&self, stmt: &Statement, w: &[bool]) -> bool {
        let (fixed, claims, _) = self.instance(stmt);
        self.circuit.sat(w) && fixed.iter().all(|&(i, b)| w[i as usize] == b) && claims.iter().all(|(l, b)| l.eval(w) == *b)
    }

    fn pw(&self, w: usize) -> usize {
        let p_in = self.prog.inputs();
        if w < p_in { w } else { self.inputs + (w - p_in) }
    }

    fn sw(&self, b: usize, w: usize) -> usize {
        let p_rows = self.prog.rows().len();
        if w < 768 { self.s0 + 768 * b + w } else { self.inputs + p_rows + sha256().rows().len() * b + (w - 768) }
    }

    fn dw(&self, w: usize) -> usize {
        let nb: usize = self.blocks.iter().map(|b| b.1).sum();
        let base = self.inputs + self.prog.rows().len() + sha256().rows().len() * nb;
        if w < self.cdj.inputs() { self.d0 + w } else { base + (w - self.cdj.inputs()) }
    }

    /// Bit `bit` of the program's output word `word`.
    fn out_bit(&self, word: usize, bit: usize) -> Lin {
        let first = self.prog.wires() - 64 * self.io();
        wire(self.pw(first + 64 * word + bit))
    }

    /// The output of the last block of hashed message `k`, as the 4 words the call writes.
    fn digest_words(&self, k: usize) -> Vec<Word> {
        let sha = sha256();
        let (b0, n) = self.blocks[k];
        let last = b0 + n - 1;
        (0..4)
            .map(|word| {
                (0..64)
                    .map(|bit| {
                        let d = 8 * word + bit / 8;
                        let (i, j) = (d / 4, 8 * (3 - d % 4) + bit % 8);
                        remap(&sha.outputs()[32 * i + j], |w| self.sw(last, w))
                    })
                    .collect()
            })
            .collect()
    }

    /// Replay the schedule over forms: each load's response and each call's reads, in order.
    fn replay(&self) -> (Vec<Option<Word>>, [Vec<Word>; 5]) {
        let sh = self.sched.shape;
        let mut mem: Vec<Word> = vec![vec![konst(false); 64]; self.cells()];
        for (c, cell) in mem.iter_mut().enumerate().take(sh.input_cells) {
            *cell = (0..64).map(|b| wire(self.mem0 + 64 * c + b)).collect();
        }
        let mut loads = vec![None; self.sched.events.len()];
        let mut reads: [Vec<Word>; 5] = Default::default();
        for (i, e) in self.sched.events.iter().enumerate() {
            match *e {
                Event::Load { cell, .. } => loads[i] = Some(mem[cell].clone()),
                Event::Store { qv, cell, .. } => mem[cell] = (0..64).map(|b| self.out_bit(qv, b)).collect(),
                Event::Read { f, cell, .. } => reads[f].push(mem[cell].clone()),
                Event::Write { f, cell, word, .. } => {
                    mem[cell] = match f {
                        CALL_SHA_CDJ | CALL_SHA_MSG | CALL_SHA_KEY => self.digest_words(f)[word].clone(),
                        _ => (0..64).map(|b| konst(b == 0)).collect(),
                    }
                }
            }
        }
        (loads, reads)
    }

    /// Byte `d` bit `j` of what call `f` reads.
    fn read_bit(reads: &[Word], d: usize, j: usize) -> &Lin {
        &reads[d / 8][8 * (d % 8) + j]
    }

    /// The fixed wires and claims of `stmt`, and the forms of the bits shared with P-256:
    /// `x`, `y`, `e`, each [`SHARED_NUMBER_BITS`] bits, least significant first.
    pub fn instance(&self, stmt: &Statement) -> (Vec<(u32, bool)>, Vec<(Lin, bool)>, Vec<Lin>) {
        let sh = self.sched.shape;
        let mut fixed = Vec::new();
        let mut claims = Vec::new();
        let fix_word = |fixed: &mut Vec<(u32, bool)>, at: usize, v: u64| {
            (0..64).for_each(|i| fixed.push(((at + i) as u32, (v >> i) & 1 == 1)))
        };
        let (loads, reads) = self.replay();

        // The program's input state.
        let public = public_words(&self.sched, stmt);
        for word in 0..self.io() {
            if let Some(&(_, value)) = public.iter().find(|(v, _)| *v == word) {
                fix_word(&mut fixed, 64 * word, value);
            } else if word == sh.nvars + 1 {
                fix_word(&mut fixed, 64 * word, 1);
            } else if let Some(i) = self.sched.events.iter().position(|e| matches!(e, Event::Load { r, .. } if *r == word)) {
                let v = loads[i].as_ref().expect("a load reads");
                (0..64).for_each(|b| claims.push(eq(&wire(64 * word + b), &v[b])));
            } else {
                fix_word(&mut fixed, 64 * word, 0);
            }
        }

        // Public bytes of `mem0` (`rpIdHash`, `self.prefix`, ES256 `COSE_CONSTANTS`), matching
        // `invariant_fixed` so `VoleSystem::instance` strictly extends `invariant_fixed`.
        for (d, &byte) in self.rp_id_hash.iter().enumerate() {
            for j in 0..8 {
                fixed.push(((self.mem0 + 8 * d + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        let cdj_mem_base = self.mem0 + 64 * 5;
        for (d, &byte) in self.prefix.iter().enumerate() {
            for j in 0..8 {
                fixed.push(((cdj_mem_base + 8 * d + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        let key_mem_base = self.mem0 + 64 * (5 + sh.cdj_cells);
        for &(off, byte) in &COSE_CONSTANTS {
            for j in 0..8 {
                fixed.push(((key_mem_base + 8 * off + j) as u32, (byte >> j) & 1 == 1));
            }
        }

        // The program's output state: result 0, ok 1.
        for b in 0..64 {
            claims.push((self.out_bit(self.sched.vars.result, b), false));
            claims.push((self.out_bit(sh.nvars + 1, b), b == 0));
        }

        // Every request holds its event's address.
        let lc = self.log_cells();
        for e in &self.sched.events {
            let addr = (stmt.base & !((1u64 << (3 + lc)) - 1)) | ((e.cell() as u64) << 3);
            (0..64).for_each(|b| claims.push((self.out_bit(e.request(), b), (addr >> b) & 1 == 1)));
        }

        // Explicitly bind the skipped public prefix blocks of `CALL_SHA_CDJ` to `self.prefix`.
        for d in 0..(64 * self.cdj_skip_blocks) {
            let byte = self.prefix[d];
            for j in 0..8 {
                claims.push((Self::read_bit(&reads[CALL_SHA_CDJ], d, j).clone(), (byte >> j) & 1 == 1));
            }
        }

        // Active SHA-256 blocks.
        let sha = sha256();
        for (k, &(f, base_len)) in HASHED.iter().enumerate() {
            let len = if f == CALL_SHA_CDJ { sh.cdj_len } else { base_len };
            let padded: Vec<u8> = pad(&vec![0u8; len]).concat();
            let (b0, n) = self.blocks[k];
            let skip = if f == CALL_SHA_CDJ { self.cdj_skip_blocks } else { 0 };
            let init_h = if f == CALL_SHA_CDJ { self.cdj_init_h } else { H0 };
            for b in 0..n {
                for t in 0..16 {
                    for j in 0..32 {
                        let p = self.sw(b0 + b, sha256_block_wire(t, j));
                        let d = 64 * (skip + b) + 4 * t + 3 - j / 8;
                        if let Some(byte) = self.fixed_sha_byte(f, len, &padded, d) {
                            fixed.push((p as u32, (byte >> (j % 8)) & 1 == 1));
                            if d < len {
                                claims.push(eq(&wire(p), Self::read_bit(&reads[f], d, j % 8)));
                            }
                        } else {
                            claims.push(eq(&wire(p), Self::read_bit(&reads[f], d, j % 8)));
                        }
                    }
                }
                for i in 0..8 {
                    for j in 0..32 {
                        let hin = self.sw(b0 + b, sha256_hin_wire(i, j));
                        if b == 0 {
                            fixed.push((hin as u32, (init_h[i] >> j) & 1 == 1));
                        } else {
                            claims.push(eq(&wire(hin), &remap(&sha.outputs()[32 * i + j], |w| self.sw(b0 + b - 1, w))));
                        }
                    }
                }
            }
        }

        // The automaton reads `prefix || suffix` and accepts.
        for d in 0..sh.prefix_len {
            let byte = self.prefix[d];
            for j in 0..8 {
                claims.push((Self::read_bit(&reads[CALL_JSON], d, j).clone(), (byte >> j) & 1 == 1));
            }
        }
        for d in sh.prefix_len..sh.cdj_len {
            for j in 0..8 {
                claims.push(eq(
                    &wire(self.d0 + 8 * (d - sh.prefix_len) + j),
                    Self::read_bit(&reads[CALL_JSON], d, j),
                ));
            }
        }
        claims.push((remap(&self.cdj.outputs()[0], |w| self.dw(w)), true));

        // P-256 reads a COSE_Key that decodes as ES256 (`es256Key_iff`), then `e`.
        for (off, byte) in COSE_CONSTANTS {
            for j in 0..8 {
                claims.push((Self::read_bit(&reads[CALL_P256], off, j).clone(), (byte >> j) & 1 == 1));
            }
        }
        let number = |first: usize| -> Vec<Lin> {
            (0..SHARED_NUMBER_BITS).map(|k| Self::read_bit(&reads[CALL_P256], first + 31 - k / 8, k % 8).clone()).collect()
        };
        let mut shared = number(COSE_X);
        shared.extend(number(COSE_Y));
        shared.extend(number(80));
        (fixed, claims, shared)
    }

    /// The secret input words: authenticator data, clientDataJSON, COSE_Key and blinding bytes.
    fn input_words(&self, a: &Assertion) -> Vec<u64> {
        let mut key = a.cose_key.clone();
        key.extend_from_slice(&a.blind);
        let mut words = le_words(&a.auth_data, 5);
        words.extend(le_words(&a.client_data_json, self.sched.shape.cdj_cells));
        words.extend(le_words(&key, 14));
        words
    }

    /// The program's input state and the bytes each call reads, by running the memory on values.
    fn run_values(&self, stmt: &Statement, a: &Assertion, stores: &[u64]) -> (Vec<u64>, [Vec<u8>; 5]) {
        let sh = self.sched.shape;
        let mut mem = vec![0u64; self.cells()];
        for (c, v) in self.input_words(a).into_iter().enumerate() {
            mem[c] = v;
        }
        let mut state = vec![0u64; self.io()];
        for (v, value) in public_words(&self.sched, stmt) {
            state[v] = value;
        }
        state[sh.nvars + 1] = 1;
        let mut stores = stores.iter();
        let mut reads: [Vec<u8>; 5] = Default::default();
        let lens = [sh.cdj_len, MSG_LEN, KEY_LEN];
        for e in &self.sched.events {
            match *e {
                Event::Load { r, cell, .. } => state[r] = mem[cell],
                Event::Store { cell, .. } => mem[cell] = stores.next().copied().unwrap_or(0),
                Event::Read { f, cell, .. } => reads[f].extend(mem[cell].to_le_bytes()),
                Event::Write { f, cell, word, .. } => {
                    mem[cell] = match f {
                        CALL_SHA_CDJ | CALL_SHA_MSG | CALL_SHA_KEY => {
                            let bytes = &reads[f][..lens[f]];
                            le_words(&native_sha256(bytes), 4)[word]
                        }
                        _ => 1,
                    }
                }
            }
        }
        (state, reads)
    }

    /// The program's wires on an input state.
    fn prog_wires(&self, state: &[u64]) -> Vec<bool> {
        self.prog.eval(&(0..64 * state.len()).map(|i| (state[i / 64] >> (i % 64)) & 1 == 1).collect::<Vec<_>>())
    }

    /// The forms of the MAC mask's bits.
    pub fn mask(&self) -> Vec<Lin> {
        (0..MASK_BITS).map(|i| wire(self.b0 + i)).collect()
    }

    /// The honest assignment for `a` with a zero MAC mask.
    pub fn witness(&self, stmt: &Statement, a: &Assertion) -> Result<Vec<bool>, PasskeyError> {
        self.witness_masked(stmt, a, [0; crate::mac::REPS])
    }

    /// [`VoleSystem::witness`] with the MAC masks `b` (bit `i` of `b[r]` on mask wire `128 r + i`).
    pub fn witness_masked(&self, stmt: &Statement, a: &Assertion, b: [u128; crate::mac::REPS]) -> Result<Vec<bool>, PasskeyError> {
        let sh = self.sched.shape;
        if a.auth_data.len() != AUTH_DATA_LEN || a.cose_key.len() != COSE_KEY_LEN || a.client_data_json.len() != sh.cdj_len {
            return Err(PasskeyError::Witness("the assertion does not have the program's shape".into()));
        }
        let stores_of = |state: &[u64]| -> Vec<u64> {
            let w = self.prog_wires(state);
            let first = self.prog.wires() - 64 * self.io();
            let out = |v: usize| (0..64).fold(0u64, |acc, b| acc | ((w[first + 64 * v + b] as u64) << b));
            self.sched.events.iter().filter_map(|e| if let Event::Store { qv, .. } = *e { Some(out(qv)) } else { None }).collect()
        };
        let n_stores = self.sched.events.iter().filter(|e| matches!(e, Event::Store { .. })).count();
        let (state0, _) = self.run_values(stmt, a, &vec![0; n_stores]);
        let stores = stores_of(&state0);
        let (state, reads) = self.run_values(stmt, a, &stores);
        if stores_of(&state) != stores {
            return Err(PasskeyError::Witness("the program's stores depend on what it stores".into()));
        }
        let mut pin: Vec<bool> = (0..64 * state.len()).map(|i| (state[i / 64] >> (i % 64)) & 1 == 1).collect();
        let words = self.input_words(a);
        pin.extend((0..64 * sh.input_cells).map(|i| (words[i / 64] >> (i % 64)) & 1 == 1));
        let lens = [sh.cdj_len, MSG_LEN, KEY_LEN];
        for (k, &(f, _)) in HASHED.iter().enumerate() {
            let skip = if f == CALL_SHA_CDJ { self.cdj_skip_blocks } else { 0 };
            let mut h = if f == CALL_SHA_CDJ { self.cdj_init_h } else { H0 };
            for blk in pad(&reads[f][..lens[k]]).into_iter().skip(skip) {
                let m: [u32; 16] = core::array::from_fn(|t| u32::from_be_bytes(blk[4 * t..4 * t + 4].try_into().unwrap()));
                pin.extend(sha256_inputs_words(&h, &m));
                compress(&mut h, &blk);
            }
        }
        pin.extend(cdj_xorand::inputs(&reads[CALL_JSON][sh.prefix_len..sh.cdj_len]));
        pin.extend((0..MASK_BITS).map(|i| (b[i / 128] >> (i % 128)) & 1 == 1));
        debug_assert_eq!(pin.len(), self.inputs);
        Ok(self.circuit.eval(&pin))
    }

    /// Start the binary half's linked proof: commit the wires (with the MAC masks `mask`) and send
    /// `Msg2`. The P-256 proof absorbs [`VoleLinked::commitment`] before it draws its phase-2
    /// challenge, which [`VoleLinked::finish`] then takes as `ext`.
    pub fn commit_linked<'s>(
        &'s self,
        stmt: &Statement,
        a: &Assertion,
        params: &panzk_voleith::Params,
        seed: [u8; 32],
        mask: [u128; crate::mac::REPS],
    ) -> Result<VoleLinked<'s>, PasskeyError> {
        self.check_statement(stmt)?;
        params.check_linked(128 * crate::mac::REPS).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let (fixed, claims, shared) = self.instance(stmt);
        let w = self.witness_masked(stmt, a, mask)?;
        let inst = panzk_voleith::Instance { circuit: &self.circuit, fixed, claims };
        let prover = panzk_voleith::commit_linked(inst, params, w.clone(), seed).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        Ok(VoleLinked { prover, w: zeroize::Zeroizing::new(w), shared, mask: self.mask() })
    }

    /// The binary half proved by VOLE-in-the-head with its side of the MAC link, with the other
    /// proof's output `ext` known up front.
    pub fn prove_linked(
        &self,
        stmt: &Statement,
        a: &Assertion,
        params: &panzk_voleith::Params,
        seed: [u8; 32],
        ext: &[u8],
        mask: [u128; crate::mac::REPS],
    ) -> Result<(panzk_voleith::Proof, [u128; crate::mac::REPS]), PasskeyError> {
        self.commit_linked(stmt, a, params, seed, mask)?.finish(ext)
    }

    /// Verify [`VoleSystem::prove_linked`]: the MAC forms come from the link challenge, only `m`
    /// from the prover.
    pub fn verify_linked(
        &self,
        stmt: &Statement,
        params: &panzk_voleith::Params,
        proof: &panzk_voleith::Proof,
        ext: &[u8],
        m: &[u128; crate::mac::REPS],
    ) -> Result<(), PasskeyError> {
        self.check_statement(stmt)?;
        params.check_linked(128 * crate::mac::REPS).map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let (fixed, claims, shared) = self.instance(stmt);
        let inst = panzk_voleith::Instance { circuit: &self.circuit, fixed, claims };
        let ch = panzk_voleith::link_challenge(&inst, params, proof, ext).map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let a = crate::mac::challenges(&ch[..]);
        let late: Vec<(Lin, bool)> =
            crate::mac::all_forms(&a, &shared, &self.mask()).into_iter().enumerate().map(|(i, f)| (f, (m[i / 128] >> (i % 128)) & 1 == 1)).collect();
        panzk_voleith::verify_linked(&inst, params, proof, ext, &late).map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })
    }

    /// Recompute the 400-bit commitment digest of a linked VOLE proof (`panzk_voleith::linked_commitment`).
    pub fn linked_commitment(
        &self,
        stmt: &Statement,
        params: &panzk_voleith::Params,
        proof: &panzk_voleith::Proof,
    ) -> Result<panzk_voleith::ro::Digest, PasskeyError> {
        self.check_statement(stmt)?;
        params.check_linked(128 * crate::mac::REPS).map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let (fixed, claims, _) = self.instance(stmt);
        let inst = panzk_voleith::Instance { circuit: &self.circuit, fixed, claims };
        panzk_voleith::linked_commitment(&inst, params, proof)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })
    }

    /// Verify a linked VOLE proof whose MAC challenges were derived directly from the joint
    /// external challenge bytes `mac_link`.
    pub fn verify_linked_with_mac_link(
        &self,
        stmt: &Statement,
        params: &panzk_voleith::Params,
        proof: &panzk_voleith::Proof,
        mac_link: &[u8],
        m: &[u128; crate::mac::REPS],
    ) -> Result<(), PasskeyError> {
        self.check_statement(stmt)?;
        params.check_linked(128 * crate::mac::REPS).map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let (fixed, claims, shared) = self.instance(stmt);
        let inst = panzk_voleith::Instance { circuit: &self.circuit, fixed, claims };
        let a = crate::mac::challenges(mac_link);
        let late: Vec<(Lin, bool)> =
            crate::mac::all_forms(&a, &shared, &self.mask()).into_iter().enumerate().map(|(i, f)| (f, (m[i / 128] >> (i % 128)) & 1 == 1)).collect();
        panzk_voleith::verify_linked(&inst, params, proof, mac_link, &late)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })
    }

    /// The VOLE shape for `stmt` (for proof byte-length accounting).
    pub fn shape(&self, stmt: &Statement, params: &panzk_voleith::Params) -> Result<panzk_voleith::Shape, PasskeyError> {
        let (fixed, claims, _) = self.instance(stmt);
        let inst = panzk_voleith::Instance { circuit: &self.circuit, fixed, claims };
        panzk_voleith::Shape::new(&inst, params).map_err(|e| PasskeyError::Prove(format!("{e:?}")))
    }
}

/// A linked proof of the binary half between its two steps.
pub struct VoleLinked<'s> {
    prover: panzk_voleith::LinkedProver<'s>,
    w: zeroize::Zeroizing<Vec<bool>>,
    shared: Vec<Lin>,
    mask: Vec<Lin>,
}

impl VoleLinked<'_> {
    /// What the P-256 proof absorbs before drawing its phase-2 challenge.
    pub fn commitment(&self) -> panzk_voleith::ro::Digest {
        self.prover.commitment()
    }

    /// Finish with the P-256 proof's output `ext`.
    pub fn finish(self, ext: &[u8]) -> Result<(panzk_voleith::Proof, [u128; crate::mac::REPS]), PasskeyError> {
        let VoleLinked { prover, w, shared, mask } = self;
        let (proof, late) = prover
            .finish(ext, |ch| {
                let a = crate::mac::challenges(&ch[..]);
                crate::mac::all_forms(&a, &shared, &mask)
                    .into_iter()
                    .map(|f| {
                        let v = f.eval(&w);
                        (f, v)
                    })
                    .collect()
            })
            .map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let mut m = [0u128; crate::mac::REPS];
        for (i, (_, v)) in late.iter().enumerate() {
            m[i / 128] |= (*v as u128) << (i % 128);
        }
        Ok((proof, m))
    }

    /// Finish using the joint Phase-2 challenge bytes `mac_link` drawn by the P-256 hiding WHIR
    /// proof after absorbing [`VoleLinked::commitment`].
    pub fn finish_with_mac_link(self, mac_link: &[u8]) -> Result<(panzk_voleith::Proof, [u128; crate::mac::REPS]), PasskeyError> {
        let VoleLinked { prover, w, shared, mask } = self;
        let a = crate::mac::challenges(mac_link);
        let (proof, late) = prover
            .finish(mac_link, |_| {
                crate::mac::all_forms(&a, &shared, &mask)
                    .into_iter()
                    .map(|f| {
                        let v = f.eval(&w);
                        (f, v)
                    })
                    .collect()
            })
            .map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let mut m = [0u128; crate::mac::REPS];
        for (i, (_, v)) in late.iter().enumerate() {
            m[i / 128] |= (*v as u128) << (i % 128);
        }
        Ok((proof, m))
    }
}
