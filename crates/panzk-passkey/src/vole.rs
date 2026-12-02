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
use panzk_xorand::{Circuit, Lin, Row, sha256, sha256_block_wire, sha256_hin_wire};

use crate::schedule::{Event, Schedule};
use crate::statement::{AUTH_DATA_LEN, Assertion, COSE_KEY_LEN, Statement, le_words};
use crate::PasskeyError;
use crate::schedule::{CALL_JSON, CALL_P256, CALL_SHA_CDJ, CALL_SHA_KEY, CALL_SHA_MSG, public_words};
use crate::statement::{COSE_CONSTANTS, COSE_X, COSE_Y};

const MSG_LEN: usize = AUTH_DATA_LEN + 32;
const KEY_LEN: usize = COSE_KEY_LEN + 32;

/// Statement-dependent 64-bit glue input words (`base`, `key_commitment[0..4]`, `stored_sign_count`, `require_uv`).
const STMT_INPUT_WORDS: usize = 7;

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

fn dedup_lin(mut l: Lin) -> Lin {
    if l.ws.len() > 1 {
        l.ws.sort_unstable();
        let mut out = Vec::with_capacity(l.ws.len());
        let mut i = 0;
        while i < l.ws.len() {
            if i + 1 < l.ws.len() && l.ws[i] == l.ws[i + 1] {
                i += 2;
            } else {
                out.push(l.ws[i]);
                i += 1;
            }
        }
        l.ws = out;
    }
    l
}

fn subst_lin(l: &Lin, map_wire: impl Fn(usize) -> Lin) -> Lin {
    let mut c = l.c;
    let mut ws = Vec::with_capacity(l.ws.len());
    for &w in &l.ws {
        let rep = map_wire(w as usize);
        c ^= rep.c;
        ws.extend_from_slice(&rep.ws);
    }
    dedup_lin(Lin { c, ws })
}

/// A 64-bit word as forms, bit `i` first.
type Word = Vec<Lin>;

/// The binary half for one statement shape, public prefix, and RP ID hash.
pub struct VoleSystem {
    sched: Schedule,
    prefix: Vec<u8>,
    rp_id_hash: [u8; 32],
    prog: &'static Circuit,
    circuit: Circuit,
    /// First wire of `mem0` in the deduplicated circuit's inputs.
    mem0: usize,
    /// The MAC mask's input wires.
    b0: usize,
    inputs: usize,
    /// First row output wire of `prog` inside `self.circuit`.
    prog_row0: usize,
    /// Shared `(qx, qy, e)` forms (`768` bits, LSB-first per 32-byte big-endian number).
    shared: Vec<Lin>,
    /// Public prefix / constant memory reads checked in `claims`.
    const_claims: Vec<(Lin, bool)>,
}

impl VoleSystem {
    /// Build the compact zero-knowledge binary half for `stmt`, deduplicating redundant input wires
    /// (`s0` SHA-256 block/chaining wires, `d0` suffix DFA input wires, and `prog` load-response /
    /// constant input words) directly to `mem0` and upstream coprocessor outputs before constant
    /// propagation.
    pub fn new(stmt: &Statement) -> Result<Self, PasskeyError> {
        let art = |s: &str| PasskeyError::Artifact(s.into());
        let prefix = stmt.prefix();
        let prefix_len = prefix.len();
        let rp_id_hash = native_sha256(&stmt.rp_id);
        let schedule = crate::artifacts::schedule(stmt.cdj_len, prefix_len).ok_or_else(|| art("no glue program for this shape"))?;
        let sched = Schedule::parse(&schedule).map_err(PasskeyError::Artifact)?;
        let prog = lowered_glue(stmt.cdj_len, prefix_len).ok_or_else(|| art("no lowered glue for this shape"))?;
        let cdj = crate::glue_gen::build_cdj_xorand_after_prefix(crate::artifacts::cdj_dfa(), &prefix, stmt.cdj_len)
            .map_err(PasskeyError::Artifact)?;
        let sh = sched.shape;
        let io = sh.nvars + 2;
        if prog.inputs() != 64 * io {
            return Err(art("the lowered glue's inputs are not the program's state"));
        }

        // Precompute full public prefix blocks of `SHA-256(clientDataJSON)`.
        let cdj_skip_blocks = prefix_len / 64;
        let mut cdj_init_h = H0;
        for blk_idx in 0..cdj_skip_blocks {
            let block: [u8; 64] = prefix[64 * blk_idx..64 * (blk_idx + 1)].try_into().unwrap();
            compress(&mut cdj_init_h, &block);
        }

        let mem0 = 64 * STMT_INPUT_WORDS;
        let b0 = mem0 + 64 * sh.input_cells;
        let inputs = b0 + MASK_BITS;

        let log_cells = (sh.cells_used + 1).next_power_of_two().trailing_zeros() as usize;
        let n_cells = 1usize << log_cells;
        let mut mem: Vec<Word> = vec![vec![konst(false); 64]; n_cells];
        for (c, cell) in mem.iter_mut().enumerate().take(sh.input_cells) {
            *cell = (0..64).map(|b| wire(mem0 + 64 * c + b)).collect();
        }

        let sha = sha256();
        let s_rows = sha.rows().len();
        let mut combined: Vec<Row> = Vec::new();

        let emit_sha_call = |f: usize,
                             msg_len: usize,
                             reads_f: &[Word],
                             combined: &mut Vec<Row>|
         -> Vec<Word> {
            let skip = if f == CALL_SHA_CDJ { cdj_skip_blocks } else { 0 };
            let init_h = if f == CALL_SHA_CDJ { cdj_init_h } else { H0 };
            let padded_blocks = pad(&vec![0u8; msg_len]);
            let padded: Vec<u8> = padded_blocks.concat();
            let active_n = padded_blocks.len() - skip;
            let mut prev_out: Option<Vec<Lin>> = None;
            for b in 0..active_n {
                let mut in_forms = vec![konst(false); 768];
                for t in 0..16 {
                    for j in 0..32 {
                        let p = sha256_block_wire(t, j);
                        let d = 64 * (skip + b) + 4 * t + 3 - j / 8;
                        in_forms[p] = if d >= msg_len {
                            konst((padded[d] >> (j % 8)) & 1 == 1)
                        } else {
                            Self::read_bit(reads_f, d, j % 8).clone()
                        };
                    }
                }
                for i in 0..8 {
                    for j in 0..32 {
                        let hin = sha256_hin_wire(i, j);
                        in_forms[hin] = match &prev_out {
                            None => konst((init_h[i] >> j) & 1 == 1),
                            Some(out_bits) => out_bits[32 * i + j].clone(),
                        };
                    }
                }
                let blk_row0 = inputs + combined.len();
                let map_sw = |w: usize| -> Lin {
                    if w < 768 { in_forms[w].clone() } else { wire(blk_row0 + (w - 768)) }
                };
                for r in sha.rows() {
                    combined.push(Row {
                        out: (blk_row0 + (r.out as usize - 768)) as u32,
                        a: subst_lin(&r.a, &map_sw),
                        b: subst_lin(&r.b, &map_sw),
                        c: subst_lin(&r.c, &map_sw),
                    });
                }
                debug_assert_eq!(inputs + combined.len(), blk_row0 + s_rows);
                prev_out = Some(sha.outputs().iter().map(|o| subst_lin(o, &map_sw)).collect());
            }
            let final_bits = prev_out.expect("at least one active SHA-256 block");
            (0..4)
                .map(|word| {
                    (0..64)
                        .map(|bit| {
                            let d = 8 * word + bit / 8;
                            let (i, j) = (d / 4, 8 * (3 - d % 4) + bit % 8);
                            final_bits[32 * i + j].clone()
                        })
                        .collect()
                })
                .collect()
        };

        // Guard: verify no Load reads a cell written by Store or CALL_SHA_MSG, so DAG order
        // `(CALL_SHA_CDJ, CALL_SHA_KEY) -> prog -> CALL_SHA_MSG -> cdj` is exact.
        let mut late_cells = vec![false; n_cells];
        for e in &sched.events {
            match *e {
                Event::Store { cell, .. } => late_cells[cell] = true,
                Event::Write { f: CALL_SHA_MSG, cell, .. } => late_cells[cell] = true,
                Event::Load { cell, .. } if late_cells[cell] => {
                    return Err(art("schedule loads from a cell written by Store or CALL_SHA_MSG"));
                }
                _ => {}
            }
        }

        // 1. Emit `CALL_SHA_CDJ` and `CALL_SHA_KEY` directly from `mem0`, and write coprocessor
        //    constants `1` for `CALL_P256` and `CALL_JSON`.
        let reads_cdj: Vec<Word> = sched.reads(CALL_SHA_CDJ).into_iter().map(|(_, e)| mem[e.cell()].clone()).collect();
        let digest_cdj = emit_sha_call(CALL_SHA_CDJ, sh.cdj_len, &reads_cdj, &mut combined);
        for (_, e) in sched.writes(CALL_SHA_CDJ) {
            if let Event::Write { cell, word, .. } = e {
                mem[cell] = digest_cdj[word].clone();
            }
        }

        let reads_key: Vec<Word> = sched.reads(CALL_SHA_KEY).into_iter().map(|(_, e)| mem[e.cell()].clone()).collect();
        let digest_key = emit_sha_call(CALL_SHA_KEY, KEY_LEN, &reads_key, &mut combined);
        for (_, e) in sched.writes(CALL_SHA_KEY) {
            if let Event::Write { cell, word, .. } = e {
                mem[cell] = digest_key[word].clone();
            }
        }

        for f in [CALL_P256, CALL_JSON] {
            for (_, e) in sched.writes(f) {
                mem[e.cell()] = (0..64).map(|b| konst(b == 0)).collect();
            }
        }

        // 2. Build `prog`'s input forms (wiring loads directly to `mem[cell]` and constants directly)
        //    and emit `prog.rows()`.
        let p_in = prog.inputs();
        let mut prog_in = vec![konst(false); p_in];
        let mut set_word_wires = |word: usize, in_slot: usize| {
            for b in 0..64 {
                prog_in[64 * word + b] = wire(64 * in_slot + b);
            }
        };
        let v = sched.vars;
        set_word_wires(v.base, 0);
        for i in 0..4 {
            set_word_wires(v.key_commitment + i, 1 + i);
        }
        set_word_wires(v.stored, 5);
        set_word_wires(v.require_uv, 6);

        let set_word_const = |prog_in: &mut [Lin], word: usize, val: u64| {
            for b in 0..64 {
                prog_in[64 * word + b] = konst((val >> b) & 1 == 1);
            }
        };
        for (i, &val) in le_words(&rp_id_hash, 4).iter().enumerate() {
            set_word_const(&mut prog_in, v.rp_id_hash + i, val);
        }
        for (i, &val) in le_words(&prefix, sh.pw).iter().enumerate() {
            set_word_const(&mut prog_in, v.prefix + i, val);
        }
        set_word_const(&mut prog_in, sh.nvars + 1, 1);

        for e in &sched.events {
            if let Event::Load { r, cell, .. } = *e {
                for b in 0..64 {
                    prog_in[64 * r + b] = mem[cell][b].clone();
                }
            }
        }

        let prog_row0 = inputs + combined.len();
        let map_pw = |w: usize| -> Lin {
            if w < p_in { prog_in[w].clone() } else { wire(prog_row0 + (w - p_in)) }
        };
        for r in prog.rows() {
            combined.push(Row {
                out: (prog_row0 + (r.out as usize - p_in)) as u32,
                a: subst_lin(&r.a, &map_pw),
                b: subst_lin(&r.b, &map_pw),
                c: subst_lin(&r.c, &map_pw),
            });
        }
        let prog_out_first = prog.wires() - p_in - 64 * io;
        for e in &sched.events {
            if let Event::Store { qv, cell, .. } = *e {
                mem[cell] = (0..64).map(|b| wire(prog_row0 + prog_out_first + 64 * qv + b)).collect();
            }
        }

        // 3. Emit `CALL_SHA_MSG` (`authData || SHA-256(clientDataJSON)`).
        let reads_msg: Vec<Word> = sched.reads(CALL_SHA_MSG).into_iter().map(|(_, e)| mem[e.cell()].clone()).collect();
        let digest_msg = emit_sha_call(CALL_SHA_MSG, MSG_LEN, &reads_msg, &mut combined);
        for (_, e) in sched.writes(CALL_SHA_MSG) {
            if let Event::Write { cell, word, .. } = e {
                mem[cell] = digest_msg[word].clone();
            }
        }

        // 4. Emit `cdj` suffix automaton directly over `CALL_JSON` suffix bytes.
        let reads_json: Vec<Word> = sched.reads(CALL_JSON).into_iter().map(|(_, e)| mem[e.cell()].clone()).collect();
        let cdj_in_len = cdj.inputs();
        let mut cdj_in = Vec::with_capacity(cdj_in_len);
        for d in sh.prefix_len..sh.cdj_len {
            for j in 0..8 {
                cdj_in.push(Self::read_bit(&reads_json, d, j).clone());
            }
        }
        debug_assert_eq!(cdj_in.len(), cdj_in_len);
        let cdj_row0 = inputs + combined.len();
        let map_dw = |w: usize| -> Lin {
            if w < cdj_in_len { cdj_in[w].clone() } else { wire(cdj_row0 + (w - cdj_in_len)) }
        };
        for r in cdj.rows() {
            combined.push(Row {
                out: (cdj_row0 + (r.out as usize - cdj_in_len)) as u32,
                a: subst_lin(&r.a, &map_dw),
                b: subst_lin(&r.b, &map_dw),
                c: subst_lin(&r.c, &map_dw),
            });
        }
        let cdj_accept = subst_lin(&cdj.outputs()[0], &map_dw);

        // 5. Collect constant claims and P-256 shared `(qx, qy, e)` forms.
        let reads_p256: Vec<Word> = sched.reads(CALL_P256).into_iter().map(|(_, e)| mem[e.cell()].clone()).collect();
        let mut const_claims = Vec::new();
        for d in 0..(64 * cdj_skip_blocks) {
            let byte = prefix[d];
            for j in 0..8 {
                const_claims.push((Self::read_bit(&reads_cdj, d, j).clone(), (byte >> j) & 1 == 1));
            }
        }
        for d in 0..sh.prefix_len {
            let byte = prefix[d];
            for j in 0..8 {
                const_claims.push((Self::read_bit(&reads_json, d, j).clone(), (byte >> j) & 1 == 1));
            }
        }
        for (off, byte) in COSE_CONSTANTS {
            for j in 0..8 {
                const_claims.push((Self::read_bit(&reads_p256, off, j).clone(), (byte >> j) & 1 == 1));
            }
        }
        let number = |first: usize| -> Vec<Lin> {
            (0..SHARED_NUMBER_BITS).map(|k| Self::read_bit(&reads_p256, first + 31 - k / 8, k % 8).clone()).collect()
        };
        let mut shared = number(COSE_X);
        shared.extend(number(COSE_Y));
        shared.extend(number(80));

        let raw_circuit = Circuit::from_rows(inputs, combined, vec![cdj_accept])
            .map_err(|e| PasskeyError::Artifact(format!("{e:?}")))?;

        let mut sys = Self {
            sched,
            prefix,
            rp_id_hash,
            prog,
            circuit: raw_circuit,
            mem0,
            b0,
            inputs,
            prog_row0,
            shared,
            const_claims,
        };
        let mut simp_fixed = sys.invariant_fixed();
        for b in 0..(3 + sys.log_cells()) {
            simp_fixed.push((b as u32, false));
        }
        let mut live_roots = Vec::new();
        for b in 0..64 {
            live_roots.push(sys.out_bit(sys.sched.vars.result, b));
            live_roots.push(sys.out_bit(sh.nvars + 1, b));
        }
        for e in &sys.sched.events {
            for b in 0..64 {
                live_roots.push(sys.out_bit(e.request(), b));
            }
        }
        live_roots.extend(sys.const_claims.iter().map(|(l, _)| l.clone()));
        live_roots.extend(sys.shared.iter().cloned());
        sys.circuit = crate::glue_gen::simplify_circuit_with_fixed_and_roots(&sys.circuit, &simp_fixed, &live_roots);
        Ok(sys)
    }

    /// Input wires of `mem0` unconditionally fixed for every valid assertion matching this system's
    /// `(shape, prefix, rp_id_hash)`: `authData[0..32]` (`rpIdHash`), `clientDataJSON[0..prefix_len]`
    /// (`self.prefix`), `COSE_CONSTANTS`, and zero word-alignment padding bytes of `le_words`.
    fn invariant_fixed(&self) -> Vec<(u32, bool)> {
        let sh = self.sched.shape;
        let mut fixed = Vec::new();
        for (d, &byte) in self.rp_id_hash.iter().enumerate() {
            for j in 0..8 {
                fixed.push(((self.mem0 + 8 * d + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        for bit in (8 * AUTH_DATA_LEN)..(64 * 5) {
            fixed.push(((self.mem0 + bit) as u32, false));
        }
        let cdj_mem_base = self.mem0 + 64 * 5;
        for (d, &byte) in self.prefix.iter().enumerate() {
            for j in 0..8 {
                fixed.push(((cdj_mem_base + 8 * d + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        for bit in (8 * sh.cdj_len)..(64 * sh.cdj_cells) {
            fixed.push(((cdj_mem_base + bit) as u32, false));
        }
        let key_mem_base = self.mem0 + 64 * (5 + sh.cdj_cells);
        for &(off, byte) in &COSE_CONSTANTS {
            for j in 0..8 {
                fixed.push(((key_mem_base + 8 * off + j) as u32, (byte >> j) & 1 == 1));
            }
        }
        for bit in (8 * KEY_LEN)..(64 * 14) {
            fixed.push(((key_mem_base + bit) as u32, false));
        }
        fixed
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

    /// Bit `bit` of the program's output word `word`.
    fn out_bit(&self, word: usize, bit: usize) -> Lin {
        let p_in = self.prog.inputs();
        let first = self.prog.wires() - p_in - 64 * self.io();
        wire(self.prog_row0 + first + 64 * word + bit)
    }

    /// Byte `d` bit `j` of what call `f` reads.
    fn read_bit(reads: &[Word], d: usize, j: usize) -> &Lin {
        &reads[d / 8][8 * (d % 8) + j]
    }

    /// Statement-dependent input words in slot order `[base, kc0, kc1, kc2, kc3, stored, require_uv]`.
    fn stmt_input_words(&self, stmt: &Statement) -> [u64; STMT_INPUT_WORDS] {
        let pub_map = public_words(&self.sched, stmt);
        let lookup = |var: usize| -> u64 {
            pub_map.iter().find(|&&(v, _)| v == var).expect("public variable").1
        };
        let v = self.sched.vars;
        [
            lookup(v.base),
            lookup(v.key_commitment),
            lookup(v.key_commitment + 1),
            lookup(v.key_commitment + 2),
            lookup(v.key_commitment + 3),
            lookup(v.stored),
            lookup(v.require_uv),
        ]
    }

    /// The fixed wires and claims of `stmt`, and the forms of the bits shared with P-256:
    /// `x`, `y`, `e`, each [`SHARED_NUMBER_BITS`] bits, least significant first.
    pub fn instance(&self, stmt: &Statement) -> (Vec<(u32, bool)>, Vec<(Lin, bool)>, Vec<Lin>) {
        let sh = self.sched.shape;
        let mut fixed = Vec::with_capacity(64 * STMT_INPUT_WORDS + 2048);
        for (slot, val) in self.stmt_input_words(stmt).into_iter().enumerate() {
            for i in 0..64 {
                fixed.push(((64 * slot + i) as u32, (val >> i) & 1 == 1));
            }
        }
        fixed.extend(self.invariant_fixed());

        let mut claims = Vec::with_capacity(128 + 64 * self.sched.events.len() + self.const_claims.len() + 1);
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

        claims.extend(self.const_claims.iter().cloned());
        claims.push((self.circuit.outputs()[0].clone(), true));

        (fixed, claims, self.shared.clone())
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
        let stmt_words = self.stmt_input_words(stmt);
        let mut pin = Vec::with_capacity(self.inputs);
        pin.extend((0..64 * STMT_INPUT_WORDS).map(|i| (stmt_words[i / 64] >> (i % 64)) & 1 == 1));
        let mem_words = self.input_words(a);
        pin.extend((0..64 * sh.input_cells).map(|i| (mem_words[i / 64] >> (i % 64)) & 1 == 1));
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
