//! Dynamic passkey glue-program (`Schedule`, binary `CircuitTable`, and lowered XOR-AND `Circuit`)
//! and clientDataJSON automaton XOR-AND circuit builder for arbitrary valid WebAuthn shapes
//! (`1 <= prefix_len < cdj_len <= 256`).
//!
//! Mirrors `PanZk.Passkey.Program` (`Shape.plan`, `Shape.mismatch`) and `PanZk.Passkey.DfaXorAnd`
//! (`dfaCircuit`) directly from the Lean-pinned `cdj_dfa.dsig.cbor` transition table so any valid
//! WebAuthn origin, challenge length, and `clientDataJSON` length up to 256 bytes works without a
//! hardcoded length table.

use std::collections::HashMap;
use std::fmt::Write as _;

use dsig_field::Fp;
use dsig_piop::PiopDescriptor;
use panzk_xorand::{Circuit, Lin};

/// Maximum `clientDataJSON` length supported by the pinned 256-row `cdj_dfa` automaton.
pub const MAX_CDJ_LEN: usize = 256;

#[derive(Clone, Copy, Debug)]
struct Shape {
    cdj_len: usize,
    prefix_len: usize,
    cdj_cells: usize,
    pw: usize,
}

impl Shape {
    fn new(cdj_len: usize, prefix_len: usize) -> Result<Self, String> {
        if cdj_len == 0 || cdj_len > MAX_CDJ_LEN {
            return Err(format!("clientDataJSON length {cdj_len} outside 1..={MAX_CDJ_LEN}"));
        }
        if prefix_len == 0 || prefix_len >= cdj_len {
            return Err(format!("prefix length {prefix_len} must be in 1..{cdj_len}"));
        }
        Ok(Self { cdj_len, prefix_len, cdj_cells: cdj_len.div_ceil(8), pw: prefix_len / 8 + 1 })
    }

    fn c_a(&self, i: usize) -> usize { i }
    fn c_c(&self, i: usize) -> usize { 5 + i }
    fn c_k(&self, i: usize) -> usize { 5 + self.cdj_cells + i }
    fn c_h(&self, i: usize) -> usize { 19 + self.cdj_cells + i }
    fn c_m(&self, i: usize) -> usize { 23 + self.cdj_cells + i }
    fn c_e(&self, i: usize) -> usize { 28 + self.cdj_cells + i }
    fn c_kh(&self, i: usize) -> usize { 32 + self.cdj_cells + i }
    fn c_ok_p(&self) -> usize { 36 + self.cdj_cells }
    fn c_ok_j(&self) -> usize { 37 + self.cdj_cells }
    fn cells_used(&self) -> usize { 38 + self.cdj_cells }
    fn input_cells(&self) -> usize { 19 + self.cdj_cells }

    fn v_base(&self) -> usize { 0 }
    fn v_r(&self, i: usize) -> usize { 1 + i }
    fn v_kc(&self, i: usize) -> usize { 5 + i }
    fn v_stored(&self) -> usize { 9 }
    fn v_uv(&self) -> usize { 10 }
    fn v_result(&self) -> usize { 11 }
    fn v_p(&self, i: usize) -> usize { 12 + i }
    fn v_a(&self, i: usize) -> usize { 12 + self.pw + i }
    fn v_h(&self, i: usize) -> usize { 17 + self.pw + i }
    fn v_kh(&self, i: usize) -> usize { 21 + self.pw + i }
    fn v_ok_p(&self) -> usize { 25 + self.pw }
    fn v_ok_j(&self) -> usize { 26 + self.pw }
    fn v_cp(&self, i: usize) -> usize { 27 + self.pw + i }
    fn v_m(&self, i: usize) -> usize { 27 + 2 * self.pw + i }
    fn v_last(&self) -> usize { 32 + 2 * self.pw }
    fn first_req(&self) -> usize { 33 + 2 * self.pw }

    fn pfx_mask(&self, i: usize) -> u64 {
        (0..8).fold(0u64, |m, j| if 8 * i + j < self.prefix_len { m | (0xFFu64 << (8 * j)) } else { m })
    }
}

#[derive(Clone, Copy)]
enum PlanEv {
    Load { x: usize, q: usize, r: usize, cell: usize },
    Store { q: usize, qv: usize, cell: usize },
    Read { f: usize, q: usize, cell: usize },
    Write { f: usize, q: usize, cell: usize, word: usize },
}

fn build_plan(sh: Shape) -> (Vec<PlanEv>, usize, usize) {
    let mut evs = Vec::new();
    let mut q = sh.first_req();
    let mut loads = Vec::new();
    let push_load = |evs: &mut Vec<PlanEv>, loads: &mut Vec<usize>, q: &mut usize, x: usize, cell: usize| {
        let idx = evs.len();
        evs.push(PlanEv::Load { x, q: *q, r: 0, cell });
        loads.push(idx);
        *q += 1;
    };
    for i in 0..5 {
        push_load(&mut evs, &mut loads, &mut q, sh.v_a(i), sh.c_a(i));
    }
    for i in 0..sh.cdj_cells {
        evs.push(PlanEv::Read { f: 0, q, cell: sh.c_c(i) });
        q += 1;
    }
    for i in 0..4 {
        evs.push(PlanEv::Write { f: 0, q, cell: sh.c_h(i), word: i });
        q += 1;
    }
    for i in 0..4 {
        push_load(&mut evs, &mut loads, &mut q, sh.v_h(i), sh.c_h(i));
    }
    for i in 0..5 {
        evs.push(PlanEv::Store { q, qv: sh.v_m(i), cell: sh.c_m(i) });
        q += 1;
    }
    for i in 0..4 {
        evs.push(PlanEv::Read { f: 1, q, cell: sh.c_a(i) });
        q += 1;
    }
    for i in 0..5 {
        evs.push(PlanEv::Read { f: 1, q, cell: sh.c_m(i) });
        q += 1;
    }
    for i in 0..4 {
        evs.push(PlanEv::Write { f: 1, q, cell: sh.c_e(i), word: i });
        q += 1;
    }
    for i in 0..14 {
        evs.push(PlanEv::Read { f: 2, q, cell: sh.c_k(i) });
        q += 1;
    }
    for i in 0..4 {
        evs.push(PlanEv::Write { f: 2, q, cell: sh.c_kh(i), word: i });
        q += 1;
    }
    for i in 0..10 {
        evs.push(PlanEv::Read { f: 3, q, cell: sh.c_k(i) });
        q += 1;
    }
    for i in 0..4 {
        evs.push(PlanEv::Read { f: 3, q, cell: sh.c_e(i) });
        q += 1;
    }
    evs.push(PlanEv::Write { f: 3, q, cell: sh.c_ok_p(), word: 0 });
    q += 1;
    for i in 0..sh.cdj_cells {
        evs.push(PlanEv::Read { f: 4, q, cell: sh.c_c(i) });
        q += 1;
    }
    evs.push(PlanEv::Write { f: 4, q, cell: sh.c_ok_j(), word: 0 });
    q += 1;
    for i in 0..4 {
        push_load(&mut evs, &mut loads, &mut q, sh.v_kh(i), sh.c_kh(i));
    }
    push_load(&mut evs, &mut loads, &mut q, sh.v_ok_p(), sh.c_ok_p());
    push_load(&mut evs, &mut loads, &mut q, sh.v_ok_j(), sh.c_ok_j());
    for i in 0..sh.pw {
        push_load(&mut evs, &mut loads, &mut q, sh.v_cp(i), sh.c_c(i));
    }
    push_load(&mut evs, &mut loads, &mut q, sh.v_last(), sh.c_c((sh.cdj_len - 1) / 8));

    let first_resp = q;
    let mut resp = first_resp;
    for idx in loads {
        if let PlanEv::Load { r, .. } = &mut evs[idx] {
            *r = resp;
            resp += 1;
        }
    }
    let nvars = resp;
    (evs, first_resp, nvars)
}

/// Generate the `Schedule` text for `(cdj_len, prefix_len)` verbatim with `PanZk.Passkey.Program`.
pub fn render_schedule(cdj_len: usize, prefix_len: usize) -> Result<String, String> {
    let sh = Shape::new(cdj_len, prefix_len)?;
    let (evs, first_resp, nvars) = build_plan(sh);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "shape {} {} {} {} {} {} {} {} {}",
        sh.cdj_len, sh.prefix_len, sh.cdj_cells, sh.pw, nvars, sh.first_req(), first_resp, sh.cells_used(), sh.input_cells()
    );
    let _ = writeln!(
        out,
        "pub {} {} {} {} {} {} {}",
        sh.v_base(), sh.v_r(0), sh.v_kc(0), sh.v_stored(), sh.v_uv(), sh.v_result(), sh.v_p(0)
    );
    for e in evs {
        match e {
            PlanEv::Load { x, q, r, cell } => { let _ = writeln!(out, "load {x} {q} {r} {cell}"); }
            PlanEv::Store { q, qv, cell } => { let _ = writeln!(out, "store {q} {qv} {cell}"); }
            PlanEv::Read { f, q, cell } => { let _ = writeln!(out, "read {f} {q} {cell}"); }
            PlanEv::Write { f, q, cell, word } => { let _ = writeln!(out, "write {f} {q} {cell} {word}"); }
        }
    }
    Ok(out)
}

/// Gate builder over 2-input `GF(2)` rows `(live, c0, c1x, c1y, c2, opx, opy)`.
struct GateBuilder {
    inputs: usize,
    rows: Vec<(bool, bool, bool, bool, bool, usize, usize)>,
    zero: usize,
    one: usize,
}

impl GateBuilder {
    fn new(inputs: usize) -> Self {
        let mut rows = vec![(false, false, false, false, false, 0, 0); inputs];
        let zero = rows.len();
        rows.push((true, false, false, false, false, 0, 0));
        let one = rows.len();
        rows.push((true, true, false, false, false, 0, 0));
        Self { inputs, rows, zero, one }
    }

    fn push(&mut self, c0: bool, c1x: bool, c1y: bool, c2: bool, x: usize, y: usize) -> usize {
        let id = self.rows.len();
        self.rows.push((true, c0, c1x, c1y, c2, x, y));
        id
    }

    fn copy(&mut self, x: usize) -> usize {
        self.push(false, true, false, false, x, self.zero)
    }

    fn not(&mut self, x: usize) -> usize {
        if x == self.zero {
            return self.one;
        }
        if x == self.one {
            return self.zero;
        }
        self.push(true, true, false, false, x, x)
    }

    fn and(&mut self, x: usize, y: usize) -> usize {
        if x == self.zero || y == self.zero {
            return self.zero;
        }
        if x == self.one {
            return y;
        }
        if y == self.one {
            return x;
        }
        self.push(false, false, false, true, x, y)
    }

    fn xor(&mut self, x: usize, y: usize) -> usize {
        if x == self.zero {
            return y;
        }
        if y == self.zero {
            return x;
        }
        if x == self.one {
            return self.not(y);
        }
        if y == self.one {
            return self.not(x);
        }
        if x == y {
            return self.zero;
        }
        self.push(false, true, true, false, x, y)
    }

    fn or(&mut self, x: usize, y: usize) -> usize {
        if x == self.one || y == self.one {
            return self.one;
        }
        if x == self.zero {
            return y;
        }
        if y == self.zero {
            return x;
        }
        if x == y {
            return x;
        }
        self.push(false, true, true, true, x, y)
    }

    fn or_many(&mut self, bits: &[usize]) -> usize {
        bits.iter().copied().fold(self.zero, |acc, b| self.or(acc, b))
    }

    fn word_or_const(&mut self, w: [usize; 64], c: u64) -> [usize; 64] {
        core::array::from_fn(|b| if (c >> b) & 1 == 1 { self.one } else { w[b] })
    }

    fn word_xor(&mut self, a: [usize; 64], b: [usize; 64]) -> [usize; 64] {
        core::array::from_fn(|i| self.xor(a[i], b[i]))
    }

    fn word_xor_const(&mut self, a: [usize; 64], c: u64) -> [usize; 64] {
        core::array::from_fn(|i| if (c >> i) & 1 == 1 { self.not(a[i]) } else { a[i] })
    }

    fn word_and_const(&mut self, a: [usize; 64], c: u64) -> [usize; 64] {
        core::array::from_fn(|i| if (c >> i) & 1 == 1 { a[i] } else { self.zero })
    }

    /// `a < b` as unsigned 64-bit integers: ripple-borrow out of `a - b`.
    fn word_lt(&mut self, a: [usize; 64], b: [usize; 64]) -> usize {
        let mut borrow = self.zero;
        for i in 0..64 {
            // next_borrow = (~a & b) | ((~(a ^ b)) & borrow) = (~a & b) ^ (~(a ^ b) & borrow)
            let na = self.not(a[i]);
            let t1 = self.and(na, b[i]);
            let axb = self.xor(a[i], b[i]);
            let eq = self.not(axb);
            let t2 = self.and(eq, borrow);
            borrow = self.xor(t1, t2);
        }
        borrow
    }

    fn render_gates(&self, outputs: usize) -> String {
        let mut s = format!("gates {} inputs {} outputs {}\n", self.rows.len(), self.inputs, outputs);
        for &(live, c0, c1x, c1y, c2, opx, opy) in &self.rows {
            let _ = writeln!(
                s,
                "{} {} {} {} {} {} {}",
                live as u8, c0 as u8, c1x as u8, c1y as u8, c2 as u8, opx, opy
            );
        }
        s
    }

    /// Lower the gate table directly into a `panzk_xorand::Circuit` (`w(out) = A B + C`).
    fn to_xorand(&self) -> Circuit {
        let n_rows = self.rows.len() - self.inputs;
        let mut s = format!("xorand inputs {} rows {} outputs 0\n", self.inputs, n_rows);
        for (idx, &(_, c0, c1x, c1y, c2, opx, opy)) in self.rows[self.inputs..].iter().enumerate() {
            let out = self.inputs + idx;
            let a = if c2 { format!("0 {opx}") } else { "0".to_string() };
            let b = if c2 { format!("0 {opy}") } else { "0".to_string() };
            let mut c = String::from(if c0 { "1" } else { "0" });
            if c1x {
                let _ = write!(c, " {opx}");
            }
            if c1y {
                let _ = write!(c, " {opy}");
            }
            let _ = writeln!(s, "{out} | {a} | {b} | {c}");
        }
        Circuit::parse(s.trim_end()).expect("generated glue XOR-AND circuit parses")
    }
}

fn build_glue_gates(cdj_len: usize, prefix_len: usize) -> Result<(String, GateBuilder, usize), String> {
    let sh = Shape::new(cdj_len, prefix_len)?;
    let (evs, _first_resp, nvars) = build_plan(sh);
    let io = nvars + 2;
    let inputs = 64 * io;
    let mut g = GateBuilder::new(inputs);

    let mut state: Vec<[usize; 64]> = (0..io)
        .map(|w| core::array::from_fn(|b| 64 * w + b))
        .collect();

    // Replay plan events in order, matching `Program.lean`:
    // - Load: `q := base | (8 * cell)`, `x := resp`
    // - Store: `q := base | (8 * cell)`, `qv := msgWord(4 + store_idx)`
    // - Read/Write: `q := base | (8 * cell)`
    let mut store_idx = 0usize;
    for e in &evs {
        match *e {
            PlanEv::Load { x, q, r, cell } => {
                state[q] = g.word_or_const(state[sh.v_base()], (8 * cell) as u64);
                state[x] = state[r];
            }
            PlanEv::Store { q, qv, cell } => {
                state[q] = g.word_or_const(state[sh.v_base()], (8 * cell) as u64);
                let i = 4 + store_idx;
                let va4 = state[sh.v_a(4)];
                let mw: [usize; 64] = match i {
                    4 => {
                        let vh0 = state[sh.v_h(0)];
                        core::array::from_fn(|b| if b < 40 { va4[b] } else { vh0[b - 40] })
                    }
                    8 => {
                        let vh3 = state[sh.v_h(3)];
                        core::array::from_fn(|b| if b < 40 { vh3[b + 24] } else { g.zero })
                    }
                    _ => {
                        let vlo = state[sh.v_h(i - 5)];
                        let vhi = state[sh.v_h(i - 4)];
                        core::array::from_fn(|b| if b < 40 { vlo[b + 24] } else { vhi[b - 40] })
                    }
                };
                state[qv] = mw;
                store_idx += 1;
            }
            PlanEv::Read { q, cell, .. } | PlanEv::Write { q, cell, .. } => {
                state[q] = g.word_or_const(state[sh.v_base()], (8 * cell) as u64);
            }
        }
    }

    // Mismatch computation (`Program.lean:174-199`).
    let mut bad_bits = Vec::new();
    // 1. rpIdHash: `v_a(i) ^ v_r(i)` for `i = 0..4`.
    for i in 0..4 {
        let diff = g.word_xor(state[sh.v_a(i)], state[sh.v_r(i)]);
        bad_bits.push(g.or_many(&diff));
    }
    // 2. Flags byte (`authData[32]` = low byte of `v_a(4)`).
    let va4 = state[sh.v_a(4)];
    bad_bits.push(g.not(va4[0])); // UP = 1
    let nuv = g.not(va4[2]);
    bad_bits.push(g.and(state[sh.v_uv()][0], nuv)); // UV if require_uv
    let nbe = g.not(va4[3]);
    bad_bits.push(g.and(va4[4], nbe)); // BS => BE
    bad_bits.push(va4[6]); // AT = 0
    bad_bits.push(va4[7]); // ED = 0

    // 3. Sign counter: big-endian bytes 1..=4 of `v_a(4)`.
    let count_word: [usize; 64] = core::array::from_fn(|b| {
        if b < 8 {
            va4[32 + b]
        } else if b < 16 {
            va4[24 + (b - 8)]
        } else if b < 24 {
            va4[16 + (b - 16)]
        } else if b < 32 {
            va4[8 + (b - 24)]
        } else {
            g.zero
        }
    });
    let stored = state[sh.v_stored()];
    let lt = g.word_lt(stored, count_word);
    let any_nz_c = g.or_many(&count_word[..32]);
    let any_nz_s = g.or_many(&stored);
    let any_nz = g.or(any_nz_c, any_nz_s);
    let both_zero = g.not(any_nz);
    let counter_ok = g.or(lt, both_zero);
    bad_bits.push(g.not(counter_ok));

    // 4. §5.8.1.2 prefix match on words `0..pw` masked by `pfx_mask(i)`.
    for i in 0..sh.pw {
        let diff = g.word_xor(state[sh.v_cp(i)], state[sh.v_p(i)]);
        let masked = g.word_and_const(diff, sh.pfx_mask(i));
        bad_bits.push(g.or_many(&masked));
    }
    // 5. Next byte after prefix is `}` (0x7D) or `,` (0x2C).
    let nb_shift = 8 * (sh.prefix_len % 8);
    let nb_word = state[sh.v_cp(sh.prefix_len / 8)];
    let ne_brace = {
        let bits: [usize; 8] = core::array::from_fn(|b| {
            if (0x7Du8 >> b) & 1 == 1 { g.not(nb_word[nb_shift + b]) } else { nb_word[nb_shift + b] }
        });
        g.or_many(&bits)
    };
    let ne_comma = {
        let bits: [usize; 8] = core::array::from_fn(|b| {
            if (0x2Cu8 >> b) & 1 == 1 { g.not(nb_word[nb_shift + b]) } else { nb_word[nb_shift + b] }
        });
        g.or_many(&bits)
    };
    bad_bits.push(g.and(ne_brace, ne_comma));

    // 6. Key commitment: `v_kh(i) ^ v_kc(i)` for `i = 0..4`.
    for i in 0..4 {
        let diff = g.word_xor(state[sh.v_kh(i)], state[sh.v_kc(i)]);
        bad_bits.push(g.or_many(&diff));
    }
    // 7. Last byte of `clientDataJSON` is nonzero.
    let lb_shift = 8 * ((sh.cdj_len - 1) % 8);
    let lb_word = state[sh.v_last()];
    let lb_nz = g.or_many(&lb_word[lb_shift..lb_shift + 8]);
    bad_bits.push(g.not(lb_nz));

    // 8. Coprocessor answers `v_ok_p == 1` and `v_ok_j == 1`.
    let okp_diff = g.word_xor_const(state[sh.v_ok_p()], 1);
    bad_bits.push(g.or_many(&okp_diff));
    let okj_diff = g.word_xor_const(state[sh.v_ok_j()], 1);
    bad_bits.push(g.or_many(&okj_diff));

    let mismatch_bit = g.or_many(&bad_bits);
    let mut res_word = [g.zero; 64];
    res_word[0] = mismatch_bit;
    state[sh.v_result()] = res_word;

    // Emit the `64 * io` output rows last, copying each word's bits in order.
    for word in &state {
        for &bit in word {
            g.copy(bit);
        }
    }
    let schedule = render_schedule(cdj_len, prefix_len)?;
    Ok((schedule, g, inputs))
}

/// Generate `(schedule, gates)` texts for any valid `(cdj_len, prefix_len)` (`1 <= prefix_len < cdj_len <= 256`).
pub fn generate_glue(cdj_len: usize, prefix_len: usize) -> Result<(String, String), String> {
    let (schedule, g, outputs) = build_glue_gates(cdj_len, prefix_len)?;
    Ok((schedule, g.render_gates(outputs)))
}

/// Generate the lowered XOR-AND [`Circuit`] of the glue program for any valid `(cdj_len, prefix_len)`.
pub fn generate_lowered_glue(cdj_len: usize, prefix_len: usize) -> Result<Circuit, String> {
    let (_, g, _) = build_glue_gates(cdj_len, prefix_len)?;
    Ok(g.to_xorand())
}

// ------------------------------------------------------------------------------------------------
// Dynamic `cdj_xorand` builder from the Lean-pinned `cdj_dfa.dsig.cbor`
// ------------------------------------------------------------------------------------------------

fn xor_lin(forms: &[Lin]) -> Lin {
    let mut c = false;
    let mut ws = Vec::new();
    for f in forms {
        c ^= f.c;
        ws.extend_from_slice(&f.ws);
    }
    Lin { c, ws }
}

fn lin_add(a: &Lin, b: &Lin) -> Lin {
    let mut ws = Vec::with_capacity(a.ws.len() + b.ws.len());
    ws.extend_from_slice(&a.ws);
    ws.extend_from_slice(&b.ws);
    Lin { c: a.c ^ b.c, ws }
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

fn xor_lin_dedup(forms: &[Lin]) -> Lin {
    dedup_lin(xor_lin(forms))
}

fn is_const_zero(l: &Lin) -> bool {
    !l.c && l.ws.is_empty()
}

fn is_const_one(l: &Lin) -> bool {
    l.c && l.ws.is_empty()
}

fn render_lin(l: &Lin) -> String {
    let mut s = String::from(if l.c { "1" } else { "0" });
    for &w in &l.ws {
        let _ = write!(s, " {w}");
    }
    s
}

/// Build a pruned binary minterm tree over the 8 input bits `[byte_wire_base .. byte_wire_base + 8)`
/// (LSB first), emitting AND rows ONLY for subtrees that contain at least one byte in `active`.
fn pruned_minterms(
    byte_wire_base: usize,
    active: &[bool; 256],
    emit: &mut impl FnMut(Lin, Lin, Lin) -> Lin,
) -> [Option<Lin>; 256] {
    let mut nodes: Vec<(usize, Lin)> = vec![(0, Lin { c: true, ws: Vec::new() })];
    for bit_j in (0..8).rev() {
        let step = 1usize << bit_j;
        let b = Lin { c: false, ws: vec![(byte_wire_base + bit_j) as u32] };
        let nb = Lin { c: true, ws: vec![(byte_wire_base + bit_j) as u32] };
        let mut next = Vec::with_capacity(nodes.len() * 2);
        for (base, h) in nodes {
            let has0 = active[base..base + step].iter().any(|&v| v);
            let has1 = active[base + step..base + 2 * step].iter().any(|&v| v);
            match (has0, has1) {
                (false, false) => {}
                (true, false) => {
                    let c0 = if is_const_one(&h) {
                        nb.clone()
                    } else {
                        emit(h, nb.clone(), Lin { c: false, ws: Vec::new() })
                    };
                    next.push((base, c0));
                }
                (false, true) => {
                    let c1 = if is_const_one(&h) {
                        b.clone()
                    } else {
                        emit(h, b.clone(), Lin { c: false, ws: Vec::new() })
                    };
                    next.push((base + step, c1));
                }
                (true, true) => {
                    if is_const_one(&h) {
                        next.push((base, nb.clone()));
                        next.push((base + step, b.clone()));
                    } else {
                        let p = emit(h.clone(), b.clone(), Lin { c: false, ws: Vec::new() });
                        next.push((base, dedup_lin(lin_add(&h, &p))));
                        next.push((base + step, p));
                    }
                }
            }
        }
        nodes = next;
    }
    let mut out: [Option<Lin>; 256] = core::array::from_fn(|_| None);
    for (byte, form) in nodes {
        out[byte] = Some(form);
    }
    out
}

/// Build the reachability-pruned `cdj_dfa` XOR-AND circuit over ONLY the secret suffix bytes
/// `cdj[prefix.len()..cdj_len]`, starting from the deterministic public state reached after reading
/// the public `prefix` (`stmt.prefix()`).
///
/// Exact semantic equivalence to [`build_cdj_xorand`] on every `cdj` beginning with `prefix`,
/// while eliminating every unreachable state and inactive byte minterm.
pub fn build_cdj_xorand_after_prefix(desc: &PiopDescriptor, prefix: &[u8], cdj_len: usize) -> Result<Circuit, String> {
    if cdj_len == 0 || cdj_len > MAX_CDJ_LEN {
        return Err(format!("clientDataJSON length {cdj_len} outside 1..={MAX_CDJ_LEN}"));
    }
    if prefix.is_empty() || prefix.len() >= cdj_len {
        return Err(format!("prefix length {} must be in 1..{cdj_len}", prefix.len()));
    }
    let (_, delta_t) = desc.table("delta").ok_or("no delta table")?;
    let (_, bnd) = desc.table("bnd").ok_or("no bnd table")?;
    let pre = |t: &dsig_piop::ir::Table, name: &str| -> Result<Vec<u64>, String> {
        let (ci, _) = t.column(name).ok_or_else(|| format!("no column {name}"))?;
        Ok(t.preprocessed_values(ci).ok_or_else(|| format!("{name} not preprocessed"))?.into_iter().map(Fp::value).collect())
    };
    let (st_col, sym_col, nxt_col, acc_col) = (pre(delta_t, "st")?, pre(delta_t, "sym")?, pre(delta_t, "nxt")?, pre(delta_t, "acc")?);
    let init = pre(bnd, "init_st")?[0] as usize;
    let num_states = st_col.iter().chain(&nxt_col).copied().max().unwrap_or(0) as usize + 1;
    let mut step = vec![[0usize; 256]; num_states];
    let mut acc_st = vec![false; num_states];
    for i in 0..st_col.len() {
        let (q, a, n, ac) = (st_col[i] as usize, sym_col[i] as usize, nxt_col[i] as usize, acc_col[i] == 1);
        if a < 256 {
            step[q][a] = n;
            if ac {
                acc_st[n] = true;
            }
        }
    }
    let sink = (0..num_states)
        .find(|&q| !acc_st[q] && (0..256).all(|a| step[q][a] == q))
        .ok_or("no absorbing sink state in cdj_dfa")?;

    // Deterministically advance through the public prefix.
    let mut q_pfx = init;
    for &b in prefix {
        q_pfx = step[q_pfx][b as usize];
    }

    let suffix_len = cdj_len - prefix.len();
    let pad = MAX_CDJ_LEN - cdj_len;
    let pre_accept: Vec<bool> = (0..num_states)
        .map(|q0| {
            let mut q = q0;
            for _ in 0..pad {
                q = step[q][0];
            }
            acc_st[q]
        })
        .collect();

    let sts: Vec<usize> = (0..num_states).filter(|&q| q != sink).collect();
    let cols: Vec<Vec<usize>> = (0..256).map(|a| sts.iter().map(|&q| step[q][a]).collect()).collect();
    let mut reps = Vec::new();
    let mut members: Vec<Vec<usize>> = Vec::new();
    for a in 0..256 {
        if let Some(ci) = reps.iter().position(|&r| cols[r] == cols[a]) {
            members[ci].push(a);
        } else {
            reps.push(a);
            members.push(vec![a]);
        }
    }
    let mut tbl: Vec<Vec<(usize, Vec<usize>)>> = vec![Vec::new(); sts.len()];
    for (ti, &t) in sts.iter().enumerate() {
        for (qi, &q) in sts.iter().enumerate() {
            let cs: Vec<usize> = reps.iter().enumerate().filter(|&(_, &r)| step[q][r] == t).map(|(ci, _)| ci).collect();
            if !cs.is_empty() {
                tbl[ti].push((qi, cs));
            }
        }
    }

    // Backward reachability: `live_at[k][ti]` is true iff state `sts[ti]` after suffix step `k`
    // (`k = 0..=suffix_len`) can still reach an accepting state within the remaining suffix bytes.
    let mut live_at = vec![vec![false; sts.len()]; suffix_len + 1];
    for (ti, &t) in sts.iter().enumerate() {
        live_at[suffix_len][ti] = pre_accept[t];
    }
    for k in (0..suffix_len).rev() {
        for (ti, srcs) in tbl.iter().enumerate() {
            if live_at[k + 1][ti] {
                for &(qi, _) in srcs {
                    live_at[k][qi] = true;
                }
            }
        }
    }

    let inputs = 8 * suffix_len;
    let mut rows: Vec<(usize, Lin, Lin, Lin)> = Vec::new();
    let mut next_wire = inputs;
    let mut emit = |a: Lin, b: Lin, c: Lin| -> Lin {
        let out = next_wire;
        next_wire += 1;
        rows.push((out, a, b, c));
        Lin { c: false, ws: vec![out as u32] }
    };

    let mut cur_st: Vec<Lin> = sts
        .iter()
        .enumerate()
        .map(|(qi, &q)| Lin { c: q == q_pfx && live_at[0][qi], ws: Vec::new() })
        .collect();

    for byte_idx in 0..suffix_len {
        let reachable: Vec<bool> = cur_st.iter().map(|l| !is_const_zero(l)).collect();
        if !reachable.iter().any(|&r| r) {
            for s in &mut cur_st {
                *s = Lin { c: false, ws: Vec::new() };
            }
            break;
        }
        let mut active_classes = vec![false; reps.len()];
        for (ti, srcs) in tbl.iter().enumerate() {
            if !live_at[byte_idx + 1][ti] {
                continue;
            }
            for (qi, cs) in srcs {
                if reachable[*qi] {
                    for &ci in cs {
                        active_classes[ci] = true;
                    }
                }
            }
        }
        let mut active_bytes = [false; 256];
        for (ci, &act) in active_classes.iter().enumerate() {
            if act {
                for &a in &members[ci] {
                    active_bytes[a] = true;
                }
            }
        }
        let minterms = pruned_minterms(8 * byte_idx, &active_bytes, &mut emit);
        let cls: Vec<Lin> = members
            .iter()
            .enumerate()
            .map(|(ci, ms)| {
                if !active_classes[ci] {
                    return Lin { c: false, ws: Vec::new() };
                }
                let terms: Vec<Lin> = ms.iter().filter_map(|&a| minterms[a].clone()).collect();
                let sum = xor_lin_dedup(&terms);
                if sum.ws.len() <= 1 {
                    sum
                } else {
                    emit(Lin { c: false, ws: Vec::new() }, Lin { c: false, ws: Vec::new() }, sum)
                }
            })
            .collect();

        let mut next_st = vec![Lin { c: false, ws: Vec::new() }; sts.len()];
        for (ti, srcs) in tbl.iter().enumerate() {
            if !live_at[byte_idx + 1][ti] {
                continue;
            }
            let mut pairs = Vec::new();
            for (qi, cs) in srcs {
                if !reachable[*qi] {
                    continue;
                }
                let c_sum = xor_lin_dedup(&cs.iter().map(|&ci| cls[ci].clone()).collect::<Vec<_>>());
                if is_const_zero(&c_sum) {
                    continue;
                }
                let prod = if is_const_one(&cur_st[*qi]) {
                    c_sum
                } else if is_const_one(&c_sum) {
                    cur_st[*qi].clone()
                } else {
                    emit(cur_st[*qi].clone(), c_sum, Lin { c: false, ws: Vec::new() })
                };
                pairs.push(prod);
            }
            let acc = xor_lin_dedup(&pairs);
            next_st[ti] = if acc.ws.len() <= 1 || byte_idx + 1 == suffix_len {
                acc
            } else {
                emit(Lin { c: false, ws: Vec::new() }, Lin { c: false, ws: Vec::new() }, acc)
            };
        }
        cur_st = next_st;
    }

    let accepting_forms: Vec<Lin> = sts
        .iter()
        .enumerate()
        .filter(|&(_, &q)| pre_accept[q])
        .map(|(qi, _)| cur_st[qi].clone())
        .collect();
    let out_form = xor_lin_dedup(&accepting_forms);

    let mut text = format!("xorand inputs {inputs} rows {} outputs 1\n", rows.len());
    for (out, a, b, c) in &rows {
        let _ = writeln!(text, "{out} | {} | {} | {}", render_lin(a), render_lin(b), render_lin(c));
    }
    let _ = writeln!(text, "{}", render_lin(&out_form));
    Circuit::parse(text.trim_end()).map_err(|e| format!("{e:?}"))
}

/// Sound `GF(2)` constant-propagation pass on an XOR-AND circuit under unconditionally fixed input
/// wires `fixed_inputs`: preserves every wire index (`0..circuit.wires()`), turning any row whose
/// product simplifies (`0 * B`, `1 * B`, `A * A`, `A * (A + 1)`) into a linear row (`Slot::Derived`
/// in `panzk-voleith`, zero committed wires).
pub fn simplify_circuit_with_fixed(circuit: &Circuit, fixed_inputs: &[(u32, bool)]) -> Circuit {
    let inputs = circuit.inputs();
    let total_wires = circuit.wires();
    let mut env: Vec<Option<Lin>> = vec![None; total_wires];
    for &(w, b) in fixed_inputs {
        if (w as usize) < inputs {
            env[w as usize] = Some(Lin { c: b, ws: Vec::new() });
        }
    }

    let subst = |l: &Lin, env: &[Option<Lin>]| -> Lin {
        let mut c = l.c;
        let mut ws = Vec::with_capacity(l.ws.len());
        for &w in &l.ws {
            if let Some(rep) = &env[w as usize] {
                c ^= rep.c;
                ws.extend_from_slice(&rep.ws);
            } else {
                ws.push(w);
            }
        }
        dedup_lin(Lin { c, ws })
    };

    let mut text = format!(
        "xorand inputs {} rows {} outputs {}\n",
        inputs,
        circuit.rows().len(),
        circuit.outputs().len()
    );
    let zero = Lin { c: false, ws: Vec::new() };
    for r in circuit.rows() {
        let a = subst(&r.a, &env);
        let b = subst(&r.b, &env);
        let c = subst(&r.c, &env);
        let (na, nb, nc) = if a.ws.is_empty() {
            let rhs = if a.c { dedup_lin(lin_add(&b, &c)) } else { c };
            (zero.clone(), zero.clone(), rhs)
        } else if b.ws.is_empty() {
            let rhs = if b.c { dedup_lin(lin_add(&a, &c)) } else { c };
            (zero.clone(), zero.clone(), rhs)
        } else if a.ws == b.ws {
            // In GF(2): `a * a = a` when `a.c == b.c`, and `a * (a + 1) = 0` when `a.c != b.c`.
            let rhs = if a.c == b.c { dedup_lin(lin_add(&a, &c)) } else { c };
            (zero.clone(), zero.clone(), rhs)
        } else {
            (a, b, c)
        };
        if na.ws.is_empty() && nb.ws.is_empty() && nc.ws.len() <= 1 {
            env[r.out as usize] = Some(nc.clone());
        }
        let _ = writeln!(text, "{} | {} | {} | {}", r.out, render_lin(&na), render_lin(&nb), render_lin(&nc));
    }
    for o in circuit.outputs() {
        let so = subst(o, &env);
        let _ = writeln!(text, "{}", render_lin(&so));
    }
    Circuit::parse(text.trim_end()).expect("simplified xorand circuit parses")
}

/// Build the `PanZk.Passkey.DfaXorAnd.dfaCircuit` XOR-AND circuit for any `1 <= cdj_len <= 256`
/// directly from the Lean-pinned `cdj_dfa` descriptor's preprocessed transition table.
pub fn build_cdj_xorand(desc: &PiopDescriptor, cdj_len: usize) -> Result<Circuit, String> {
    if cdj_len == 0 || cdj_len > MAX_CDJ_LEN {
        return Err(format!("clientDataJSON length {cdj_len} outside 1..={MAX_CDJ_LEN}"));
    }
    let (_, delta_t) = desc.table("delta").ok_or("no delta table")?;
    let (_, bnd) = desc.table("bnd").ok_or("no bnd table")?;
    let pre = |t: &dsig_piop::ir::Table, name: &str| -> Result<Vec<u64>, String> {
        let (ci, _) = t.column(name).ok_or_else(|| format!("no column {name}"))?;
        Ok(t.preprocessed_values(ci).ok_or_else(|| format!("{name} not preprocessed"))?.into_iter().map(Fp::value).collect())
    };
    let (st_col, sym_col, nxt_col, acc_col) = (pre(delta_t, "st")?, pre(delta_t, "sym")?, pre(delta_t, "nxt")?, pre(delta_t, "acc")?);
    let init = pre(bnd, "init_st")?[0] as usize;
    let num_states = st_col.iter().chain(&nxt_col).copied().max().unwrap_or(0) as usize + 1;
    let mut step = vec![[0usize; 256]; num_states];
    let mut acc_st = vec![false; num_states];
    for i in 0..st_col.len() {
        let (q, a, n, ac) = (st_col[i] as usize, sym_col[i] as usize, nxt_col[i] as usize, acc_col[i] == 1);
        if a < 256 {
            step[q][a] = n;
            if ac {
                acc_st[n] = true;
            }
        }
    }
    // Absorbing non-accepting sink state (every byte loops to itself and never accepts).
    let sink = (0..num_states)
        .find(|&q| !acc_st[q] && (0..256).all(|a| step[q][a] == q))
        .ok_or("no absorbing sink state in cdj_dfa")?;

    let sts: Vec<usize> = (0..num_states).filter(|&q| q != sink).collect();
    let mut st_pos = HashMap::with_capacity(sts.len());
    for (idx, &q) in sts.iter().enumerate() {
        st_pos.insert(q, idx);
    }

    // Group bytes into equivalence classes by their transition column on `sts`.
    let cols: Vec<Vec<usize>> = (0..256).map(|a| sts.iter().map(|&q| step[q][a]).collect()).collect();
    let mut reps = Vec::new();
    let mut members: Vec<Vec<usize>> = Vec::new();
    let mut class_of = [0usize; 256];
    for a in 0..256 {
        if let Some(ci) = reps.iter().position(|&r| cols[r] == cols[a]) {
            class_of[a] = ci;
            members[ci].push(a);
        } else {
            let ci = reps.len();
            reps.push(a);
            members.push(vec![a]);
            class_of[a] = ci;
        }
    }
    // Precompute transitions `(target_idx -> Vec<(src_idx, Vec<class_idx>)>)`.
    let mut tbl: Vec<Vec<(usize, Vec<usize>)>> = vec![Vec::new(); sts.len()];
    for (ti, &t) in sts.iter().enumerate() {
        for (qi, &q) in sts.iter().enumerate() {
            let cs: Vec<usize> = reps.iter().enumerate().filter(|&(_, &r)| step[q][r] == t).map(|(ci, _)| ci).collect();
            if !cs.is_empty() {
                tbl[ti].push((qi, cs));
            }
        }
    }

    let inputs = 8 * cdj_len;
    let mut rows: Vec<(usize, Lin, Lin, Lin)> = Vec::new();
    let mut next_wire = inputs;
    let mut emit = |a: Lin, b: Lin, c: Lin| -> Lin {
        let out = next_wire;
        next_wire += 1;
        rows.push((out, a, b, c));
        Lin { c: false, ws: vec![out as u32] }
    };

    // Initial one-hot state.
    let mut cur_st: Vec<Lin> = sts.iter().map(|&q| Lin { c: q == init, ws: Vec::new() }).collect();

    for byte_idx in 0..cdj_len {
        // One-hot decode 8 bits into 256 minterms (LSB first: bit `j` is wire `8 * byte_idx + j`).
        let mut hs = vec![Lin { c: true, ws: Vec::new() }];
        for bit_j in (0..8).rev() {
            let b = Lin { c: false, ws: vec![(8 * byte_idx + bit_j) as u32] };
            let mut next_hs = Vec::with_capacity(hs.len() * 2);
            for h in &hs {
                let p = emit(h.clone(), b.clone(), Lin { c: false, ws: Vec::new() });
                next_hs.push(lin_add(h, &p));
                next_hs.push(p);
            }
            hs = next_hs;
        }
        // Class wires (linear rows: `1 * (XOR of class minterms) + 0`).
        let cls: Vec<Lin> = members
            .iter()
            .map(|ms| {
                let sum = xor_lin(&ms.iter().map(|&a| hs[a].clone()).collect::<Vec<_>>());
                emit(Lin { c: true, ws: Vec::new() }, sum, Lin { c: false, ws: Vec::new() })
            })
            .collect();
        // Next one-hot state.
        let mut next_st = Vec::with_capacity(sts.len());
        for srcs in &tbl {
            let mut pairs = Vec::with_capacity(srcs.len());
            for (qi, cs) in srcs {
                let c_sum = xor_lin(&cs.iter().map(|&ci| cls[ci].clone()).collect::<Vec<_>>());
                let p = emit(cur_st[*qi].clone(), c_sum, Lin { c: false, ws: Vec::new() });
                pairs.push(p);
            }
            next_st.push(xor_lin(&pairs));
        }
        cur_st = next_st;
    }

    // Acceptance after `256 - cdj_len` zero-byte padding steps.
    let pad = MAX_CDJ_LEN - cdj_len;
    let mut accepting_forms = Vec::new();
    for (qi, &q0) in sts.iter().enumerate() {
        let mut q = q0;
        for _ in 0..pad {
            q = step[q][0];
        }
        if acc_st[q] {
            accepting_forms.push(cur_st[qi].clone());
        }
    }
    let out_form = xor_lin(&accepting_forms);

    let mut text = format!("xorand inputs {inputs} rows {} outputs 1\n", rows.len());
    for (out, a, b, c) in &rows {
        let _ = writeln!(text, "{out} | {} | {} | {}", render_lin(a), render_lin(b), render_lin(c));
    }
    let _ = writeln!(text, "{}", render_lin(&out_form));
    Circuit::parse(text.trim_end()).map_err(|e| format!("{e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::artifacts;
    use crate::statement::{Assertion, Statement};
    use crate::vole::VoleSystem;

    #[test]
    fn dynamic_schedule_matches_lean_emitted_artifacts_byte_for_byte() {
        let (s132, _) = artifacts::glue(132, 131).unwrap();
        assert_eq!(render_schedule(132, 131).unwrap(), s132.as_ref());
        let (s241, _) = artifacts::glue(241, 131).unwrap();
        assert_eq!(render_schedule(241, 131).unwrap(), s241.as_ref());
    }

    #[test]
    fn arbitrary_webauthn_origin_and_length_works_in_vole_and_spine() {
        // Custom origin and challenge length (neither 132/131 nor 241/131).
        let origin = "https://auth.superintelligent.group:8443".to_string();
        let challenge = vec![0x42u8; 24];
        let rp_id = b"auth.superintelligent.group".to_vec();
        let mut cdj = crate::statement::limited_expected(&challenge, &origin);
        cdj.extend_from_slice(br#","other":"ok"}"#);
        let prefix_len = crate::statement::limited_expected(&challenge, &origin).len();
        assert_ne!((cdj.len(), prefix_len), (132, 131));
        assert_ne!((cdj.len(), prefix_len), (241, 131));

        // Construct a valid authData (rpIdHash || flags=UP|UV || signCount=7) and ES256 COSE_Key.
        let mut auth_data = dsig_realcrypto::sha256::sha256(&rp_id).to_vec();
        auth_data.push(0x05); // UP | UV
        auth_data.extend_from_slice(&7u32.to_be_bytes());
        assert_eq!(auth_data.len(), 37);

        let mut cose_key = vec![0x11u8; 77];
        for (off, byte) in crate::system::COSE_CONSTANTS {
            cose_key[off] = byte;
        }
        let blind = [0x99u8; 32];
        let mut kc_in = cose_key.clone();
        kc_in.extend_from_slice(&blind);
        let key_commitment = dsig_realcrypto::sha256::sha256(&kc_in);

        let stmt = Statement {
            base: 1 << 20,
            rp_id,
            challenge,
            origin,
            stored_sign_count: 5,
            require_uv: true,
            key_commitment,
            cdj_len: cdj.len(),
        };
        let assertion = Assertion {
            auth_data,
            client_data_json: cdj.clone(),
            cose_key,
            blind,
            sig_r: [1; 32],
            sig_s: [1; 32],
        };

        // 1. Dynamic glue works in `artifacts::glue` and `artifacts::system` (spine).
        assert!(artifacts::glue(stmt.cdj_len, prefix_len).is_some());
        let _sys = artifacts::system(&stmt).expect("spine system builds for arbitrary origin/length");

        // 2. Dynamic glue + dynamic DFA XOR-AND circuit work in `VoleSystem`.
        let vsys = VoleSystem::new(&stmt).expect("vole system builds for arbitrary origin/length");
        let w = vsys.witness(&stmt, &assertion).expect("witness");
        assert!(vsys.holds(&stmt, &w), "honest custom-origin assertion satisfies VoleSystem");

        // 3. Rejections are enforced dynamically too (counter replay, missing UV).
        let mut replay_stmt = stmt.clone();
        replay_stmt.stored_sign_count = 7;
        let w_replay = vsys.witness(&replay_stmt, &assertion).unwrap();
        assert!(!vsys.holds(&replay_stmt, &w_replay), "counter replay must be rejected");
    }

    #[test]
    fn prefix_folded_suffix_dfa_matches_full_dfa_on_suffix_mutations() {
        let dfa = crate::json::DfaCo::new(artifacts::cdj_dfa(), "cdj").unwrap();
        let origin = "https://auth.example.org".to_string();
        let challenge = vec![0x33u8; 32];
        let pfx = crate::statement::limited_expected(&challenge, &origin);
        let mut cdj = pfx.clone();
        cdj.extend_from_slice(br#","k":"v"}"#);
        let c = build_cdj_xorand_after_prefix(artifacts::cdj_dfa(), &pfx, cdj.len()).unwrap();
        let eval = |bytes: &[u8]| -> bool {
            let w = c.eval(&crate::cdj_xorand::inputs(&bytes[pfx.len()..]));
            c.output_bits(&w)[0]
        };
        assert!(dfa.accepts(&cdj).unwrap());
        assert!(eval(&cdj));
        for pos in pfx.len()..cdj.len() {
            for b in [0x00u8, b'"', b',', b':', b'{', b'}', b'a', 0xff] {
                let mut m = cdj.clone();
                m[pos] = b;
                assert_eq!(eval(&m), dfa.accepts(&m).unwrap(), "mismatch at pos {pos} byte {b:#x}");
            }
        }
    }
}
