//! [`ArxCo`]'s receiver compiled from Lean: `dsig-v2/lean/Dsig/Verifier/ArxC.lean`, linked by
//! `build.rs` as `slab_arx`. This module writes the statement's words (`ArxC`'s module doc, "The
//! statement's words") and supplies the operations the compiled code calls (`ax_mul`, ...,
//! `ax_assert_zero`) over the multiplier's [`Arena`] in the mode of an [`Algebra`], so one
//! compiled receiver serves the transparent and the hiding mode. Every verifier runs
//! [`crate::native::arx`]; the compiled code is what `crate::flat_lean::Receivers::Lean` runs and the
//! tests hold that equal to.
//!
//! The kernel contract is `crate::intmul_lean`'s for the operations the two share (`mul`, `add`,
//! `sub`, `zero`, `one`, `eq_idx`, `word`, `push`, `get`, `recv`, `draw`, `assert_zero`), and:
//!
//! * `ax_inv(h)`: the inverse of a public `h` (`BinExt::inverse`); a carried `h` fails the
//!   evaluation.
//! * `ax_node(i)`: `Field::domain_node(i)`, the nodes of `poly::interpolate_at`.
//! * `ax_skip_pt(j)`: [`skip::SkipDomain::point`] `j` for `j < 256` (Lean `skipPoint`);
//!   `ax_pin_pt(i)`: `pin_point[i]` for `i < 8` (Lean `pinPoint`). Past them the evaluation
//!   fails.
//! * `ax_eq_push(tk, b, n)`: pushes `eq(x_b .. x_{b+n-1}, i)` for `i < 2^n`, the low variable
//!   first (`poly::eq_table`), `x` the public scratch entries `b .. b + n` below the token `tk`,
//!   which is the list's length; the token after them. `n <= 24`.
//! * `ax_dot(tk, xb, yb, n)`: `sum_{i < n} x_{xb+i} y_{yb+i}` over scratch entries below `tk`.
//! * `ax_vadd(tk, xb, yb, zb, n)`: pushes `x_{xb+i} + y_{yb+i} + z_{zb+i}` for `i < n`, entries
//!   below `tk`, which is the list's length; the token after them.
//! * `ax_msum(tk, xb, x, n)`: `sum_{b < n, bit b of x} e_{xb+b}` over entries below `tk`,
//!   `n <= 64`.
//!
//!   A run at or past the token, a token that is not the list's length where these push, or a
//!   bound exceeded fails the evaluation ([`Arena::eq_push`], [`Arena::dot`], [`Arena::vadd`],
//!   [`Arena::msum`]).
//!
//! What a hiding run ([`crate::hidden::Recorder`]) carries, in order: the skip message (128
//! values), the row rounds (three values each), every part's finals `A~ B~ C~` (three per part),
//! the positions rounds (two each) and the values (one or two per part). Products: `A~ B~` of
//! each part, in part order, formed in the outer check (`ArxC.outer`). Checks: the outer one, then
//! the positions one; the product check ([`crate::hidden`]) then adds the products, the cross
//! terms and the opened values to the hidden proof and two checks per product.
//! A hiding run's values take the next pad slots in the order received, and the checks become
//! linear queries in the order stated; the Lean reader of hiding slab proofs
//! (`Dsig.Spine.UniformZkByteVerify`, word, wiring and claim batch) replays these orders, and the
//! pinned hiding proof bytes
//! (`tests/uniform_zk_byte_verify_kat.rs`) change when they change.
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::field::Field as _;

use super::{
    ArxCo, ArxError, ArxOp, ArxProof, LABEL_FINALS, LABEL_POSITIONS, LABEL_ROWS, LABEL_SKIP, LABEL_VALUE, Sh, mask,
};
use crate::flat_lean::{ClaimAt, FlatRun, HidRun, Kind, Receivers};
use crate::hidden::{Algebra, PublicHeader};
use crate::intmul_lean::{Arena, Labels, ONE_H, ZERO_H};
use crate::layout::Layout;
use crate::skip;

unsafe extern "C" {
    fn ax_words_ok(cx: u64) -> u8;
    fn ax_receive(cx: u64, t: u64) -> u64;
}

/// The messages by tag (`ArxC`'s `recv` tags), all carried by the mode.
pub(crate) const LABELS: Labels = &[
    Some((LABEL_SKIP, false)),
    Some((LABEL_ROWS, false)),
    Some((LABEL_FINALS, false)),
    Some((LABEL_POSITIONS, false)),
    Some((LABEL_VALUE, false)),
];

/// A lin term's shift as `ArxC` reads it: tag `256 + k`.
fn shift_code(s: Sh) -> u64 {
    match s {
        Sh::Id => 0,
        Sh::Rotr(k) => 256 + u64::from(k),
        Sh::Shr(k) => 512 + u64::from(k),
        Sh::Shl(k) => 768 + u64::from(k),
    }
}

impl ArxCo<'_> {
    /// The statement's words of `ArxC`'s module doc: the counts, `A`, `sa`, `sb`, `kv`, the
    /// parts' sizes, the ops, the outputs, every register's word on a zero slot, the lin terms.
    pub(crate) fn statement_words(&self) -> Vec<u64> {
        let p = self.program;
        let (sa, sb) = p.sub;
        let mut terms: Vec<u64> = Vec::new();
        let mut ops: Vec<u64> = Vec::with_capacity(4 * p.ops.len());
        let mut c0: Vec<u64> = vec![0; p.inputs];
        for op in &p.ops {
            let (rec, c) = match op {
                ArxOp::Add(i, j) => ([0, *i as u64, *j as u64, 0], c0[*i] ^ c0[*j]),
                ArxOp::AddC(i, c) => ([1, *i as u64, *c, 0], c0[*i] ^ c),
                ArxOp::Lin(c, ts) => {
                    let first = terms.len() as u64 / 2;
                    for &(r, s) in ts {
                        terms.extend([r as u64, shift_code(s)]);
                    }
                    ([2, *c, first, ts.len() as u64], ts.iter().fold(*c, |acc, &(r, s)| acc ^ s.apply(c0[r], p.width)))
                }
                ArxOp::AndX(i, j, k) => ([3, *i as u64, *j as u64, *k as u64], c0[*k]),
                ArxOp::Mul(i, j) => ([4, *i as u64, *j as u64, 0], 0),
                ArxOp::MulHi(i, j) => ([5, *i as u64, *j as u64, 0], 0),
                ArxOp::Copy(i) => ([6, *i as u64, 0, 0], 0),
                ArxOp::Sub(i, j) => ([7, *i as u64, *j as u64, 0], c0[*i] ^ (!c0[*j] & mask(p.width)) ^ 1),
                ArxOp::Ltu(i, j) => ([8, *i as u64, *j as u64, 0], 1),
                ArxOp::AndC(i, c) => ([9, *i as u64, *c, 0], c0[*i] & c),
                ArxOp::Sar(i, k) => ([10, *i as u64, u64::from(*k), 0], Sh::sar(c0[*i], *k, p.width)),
            };
            ops.extend(rec);
            c0.push(c);
        }
        let mut out = vec![
            p.width as u64,
            p.inputs as u64,
            p.ops.len() as u64,
            p.outputs.len() as u64,
            self.parts.len() as u64,
            p.advice as u64,
            sa as u64,
            sb.unwrap_or(0) as u64,
            p.k_vars() as u64,
            terms.len() as u64 / 2,
        ];
        out.extend(self.parts.iter().map(|part| u64::from(part.instances.trailing_zeros())));
        out.extend(ops);
        out.extend(p.outputs.iter().map(|&o| o as u64));
        out.extend(c0);
        out.extend(terms);
        out
    }

    /// `ArxC.receive` by `receivers`, run after the public header on the statement's words and the
    /// proof's values in the order it receives them: the claims of the positions step
    /// ([`ArxCo::claims`]) at the point and values it leaves. Statement words `ArxC.wordsOk` does
    /// not accept, or an evaluation it marks failed, are [`ArxError::Refused`].
    pub(super) fn receive<A: Algebra>(
        &self,
        receivers: Receivers,
        layout: &Layout,
        proof: &ArxProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, ArxError> {
        let p = self.program;
        let parts = self.parts.len();
        let vars = self.row_vars();
        let positions = p.sub.0 + p.half_vars();
        let per = self.values_per_part();
        let sent = self.sent(proof)?;
        let words = self.statement_words();
        let mut arena = match receivers {
            Receivers::Rust => Arena::new_native(a, t, LABELS, &sent),
            Receivers::Lean => Arena::new(a, t, LABELS, &sent, &words),
        };
        let tk = receive_raw(&mut arena, &words, 0, 0);
        let tail = vars + positions + per * parts;
        if arena.failed() || !arena.all_received() || tk != arena.scratch().len() as u64 || arena.scratch().len() < tail {
            return Err(ArxError::Refused);
        }
        let hs: Vec<u64> = arena.scratch()[arena.scratch().len() - tail..].to_vec();
        let point: Vec<BinExt> = hs[..vars].iter().map(|&h| arena.public(h)).collect();
        let rho: Vec<BinExt> = hs[vars..vars + positions].iter().map(|&h| arena.public(h)).collect();
        let values: Vec<A::V> = hs[vars + positions..].iter().map(|&h| arena.carried(h)).collect();
        if arena.failed() {
            return Err(ArxError::Refused);
        }
        Ok(self.claims(layout, &rho, &point[p.k_vars() - 1..], &values))
    }
}

/// `ArxC.receive` for the statement `words` on `arena`, compiled (`ax_receive`) or, on a native
/// arena, in Rust ([`crate::native::arx::receive`]): the token after it; words `ArxC.wordsOk` does
/// not accept fail the evaluation. The flat verifier's run of an `ArxCo`
/// (`crate::flat_lean::Receive`).
pub(crate) fn receive_raw<A: Algebra>(arena: &mut Arena<'_, A>, words: &[u64], _a: u64, _b: u64) -> u64 {
    if arena.is_native() {
        return crate::native::arx::receive(words, arena);
    }
    // SAFETY: the compiled code reaches the arena only through the operations below, each given
    // `cx`; the arena is not otherwise used until the call returns.
    if call(arena, words, |cx| u64::from(unsafe { ax_words_ok(cx) })) != 1 {
        return arena.fail();
    }
    // SAFETY: as above.
    call(arena, words, |cx| unsafe { ax_receive(cx, 0) })
}

/// `ArxC.wordsOk` of `words`, compiled: the oracle of [`crate::native::arx::words_ok`].
#[cfg(test)]
pub(crate) fn words_ok(words: &[u64]) -> bool {
    let mut alg = crate::hidden::Plain;
    let mut tx = BinTranscript::new(b"dsig-slab/arx-lean/words");
    let mut arena = Arena::new(&mut alg, &mut tx, LABELS, &[], words);
    // SAFETY: as in `receive_raw`.
    call(&mut arena, words, |cx| u64::from(unsafe { ax_words_ok(cx) })) == 1 && !arena.failed()
}

impl ArxCo<'_> {
    /// The proof's values in the order `ArxC.receive` takes them: the skip message, the row
    /// rounds, the parts' finals, the positions rounds, the values.
    fn sent(&self, proof: &ArxProof) -> Result<Vec<BinExt>, ArxError> {
        let p = self.program;
        let parts = self.parts.len();
        let shaped = proof.skip.skip.len() == skip::BITS
            && proof.skip.rows.len() == self.row_vars()
            && proof.skip.rows.iter().all(|m| m.len() == 3)
            && proof.finals.len() == parts
            && proof.positions.len() == p.sub.0 + p.half_vars()
            && proof.positions.iter().all(|m| m.len() == 2)
            && proof.values.len() == self.values_per_part() * parts;
        if !shaped {
            return Err(ArxError::ProofShape);
        }
        let mut sent = proof.skip.skip.clone();
        sent.extend(proof.skip.rows.iter().flatten());
        sent.extend(proof.finals.iter().flatten());
        sent.extend(proof.positions.iter().flatten());
        sent.extend(&proof.values);
        Ok(sent)
    }

    /// This program's run of the flat verifier (`crate::flat_lean`): the header's words, and the
    /// claims of [`ArxCo::claims`] described from the end of the receiver's draws, which are the
    /// skip zerocheck's `V` row rounds (`s`), `gamma`, then the `P` positions rounds (`rho`): part
    /// `p`'s claims are its values at `rho ‖ s_g[..group vars]` (sub-slot B's at the first
    /// `sb + hv` of `rho`), `s_g` being `s` from its coordinate `k_vars - 1` on.
    pub(crate) fn flat_run<'p, A: Algebra>(&self, layout: &Layout, proof: &ArxProof) -> Result<FlatRun<'p, A>, ArxError> {
        let mut header = Vec::new();
        let mut h = PublicHeader::recording(&mut header);
        self.absorb_header(layout, &mut h)?;
        if h.drew() {
            return Err(ArxError::Refused);
        }
        let sent = self.sent(proof)?;
        let words = self.statement_words();
        let p = self.program;
        let (v, rho) = (self.row_vars(), p.sub.0 + p.half_vars());
        let per = self.values_per_part();
        let total = per * self.parts.len();
        let s_g = rho + 1 + v - (p.k_vars() - 1);
        let mut claims = Vec::with_capacity(total);
        for (k, part) in self.parts.iter().enumerate() {
            let gl = self.group_vars(part);
            claims.push(ClaimAt::lifted(layout, part.seg, total - 1 - per * k, (rho, rho), (s_g, gl)));
            if let (Some(seg_b), Some(sb)) = (part.seg_b, p.sub.1) {
                claims.push(ClaimAt::lifted(layout, seg_b, total - 2 - per * k, (rho, sb + p.half_vars()), (s_g, gl)));
            }
        }
        Ok(FlatRun {
            kind: Kind::Arx,
            receive: receive_raw::<A>,
            a: 0,
            b: 0,
            header,
            claims,
            statement: crate::flat_lean::Statement::Words(words),
            labels: LABELS,
            sent,
            hid: HidRun::default(),
        })
    }
}

/// What the address `cx` the operations below take names: the statement's words, which
/// `ax_word` reads in place (the compiled code reads a word for every field it decodes), and the
/// evaluation's other operations.
#[repr(C)]
struct Cx<'a> {
    words: *const u64,
    len: u64,
    ops: &'a mut dyn AxOps,
}

/// Run `f` with the address the operations below take as `cx`; `words` are the statement's
/// words the arena was made with.
fn call<A: Algebra>(arena: &mut Arena<'_, A>, words: &[u64], f: impl FnOnce(u64) -> u64) -> u64 {
    let mut cx = Cx { words: words.as_ptr(), len: words.len() as u64, ops: arena };
    f(&mut cx as *mut Cx<'_> as usize as u64)
}

/// The operations of one evaluation, behind the address the compiled code carries.
trait AxOps {
    fn op_mul(&mut self, a: u64, b: u64) -> u64;
    fn op_add(&mut self, a: u64, b: u64) -> u64;
    fn op_inv(&mut self, h: u64) -> u64;
    fn op_node(&mut self, i: u64) -> u64;
    fn op_skip_pt(&mut self, j: u64) -> u64;
    fn op_pin_pt(&mut self, i: u64) -> u64;
    fn op_eq_idx(&mut self, tk: u64, b: u64, n: u64, i: u64) -> u64;
    fn op_push(&mut self, tk: u64, h: u64) -> u64;
    fn op_get(&mut self, tk: u64, i: u64) -> u64;
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64;
    fn op_draw(&mut self, tk: u64) -> u64;
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64;
    fn op_eq_push(&mut self, tk: u64, b: u64, n: u64) -> u64;
    fn op_dot(&mut self, tk: u64, xb: u64, yb: u64, n: u64) -> u64;
    fn op_vadd(&mut self, tk: u64, xb: u64, yb: u64, zb: u64, n: u64) -> u64;
    fn op_msum(&mut self, tk: u64, xb: u64, x: u64, n: u64) -> u64;
}

impl<A: Algebra> AxOps for Arena<'_, A> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        self.mul(a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        self.add(a, b)
    }
    fn op_inv(&mut self, h: u64) -> u64 {
        let x = self.public(h);
        self.pubv(x.inverse())
    }
    fn op_node(&mut self, i: u64) -> u64 {
        self.pubv(BinExt::domain_node(i))
    }
    fn op_skip_pt(&mut self, j: u64) -> u64 {
        if j >= 2 * skip::BITS as u64 {
            return self.fail();
        }
        self.pubv(skip::domain().point(j as usize))
    }
    fn op_pin_pt(&mut self, i: u64) -> u64 {
        if i >= skip::PINNED as u64 {
            return self.fail();
        }
        self.pubv(skip::domain().pin_point[i as usize])
    }
    fn op_eq_idx(&mut self, tk: u64, b: u64, n: u64, i: u64) -> u64 {
        self.eq_idx(tk, b, n, i)
    }
    fn op_push(&mut self, tk: u64, h: u64) -> u64 {
        self.push(tk, h)
    }
    fn op_get(&mut self, tk: u64, i: u64) -> u64 {
        self.entry(tk, i)
    }
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64 {
        self.recv(tk, tag, k)
    }
    fn op_draw(&mut self, tk: u64) -> u64 {
        self.draw(tk)
    }
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64 {
        self.assert_zero(tk, h)
    }
    fn op_eq_push(&mut self, tk: u64, b: u64, n: u64) -> u64 {
        self.eq_push(tk, b, n)
    }
    fn op_dot(&mut self, tk: u64, xb: u64, yb: u64, n: u64) -> u64 {
        self.dot(tk, xb, yb, n)
    }
    fn op_vadd(&mut self, tk: u64, xb: u64, yb: u64, zb: u64, n: u64) -> u64 {
        self.vadd(tk, xb, yb, zb, n)
    }
    fn op_msum(&mut self, tk: u64, xb: u64, x: u64, n: u64) -> u64 {
        self.msum(tk, xb, x, n)
    }
}

/// The operations an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`call`] passed for the duration of its call into the compiled code, and
/// nothing else borrows the arena meanwhile.
unsafe fn ops<'b>(cx: u64) -> &'b mut dyn AxOps {
    unsafe { &mut *(*(cx as usize as *mut Cx<'b>)).ops }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_mul(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}

/// `a - b`, which is `a + b` in characteristic two.
#[unsafe(no_mangle)]
unsafe extern "C" fn ax_sub(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_zero(_cx: u64) -> u64 {
    ZERO_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_one(_cx: u64) -> u64 {
    ONE_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_inv(cx: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_inv(h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_node(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_node(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_skip_pt(cx: u64, j: u64) -> u64 {
    unsafe { ops(cx) }.op_skip_pt(j)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_pin_pt(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_pin_pt(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_eq_idx(cx: u64, tk: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_eq_idx(tk, b, n, i)
}

/// Word `i` of the statement, zero past it.
#[unsafe(no_mangle)]
unsafe extern "C" fn ax_word(cx: u64, i: u64) -> u64 {
    // SAFETY: `cx` is [`call`]'s `Cx`, whose `words` are `len` words alive for the call.
    let cx = unsafe { &*(cx as usize as *const Cx<'_>) };
    if i < cx.len { unsafe { *cx.words.add(i as usize) } } else { 0 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_push(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_push(tk, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_get(cx: u64, tk: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_get(tk, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_recv(cx: u64, tk: u64, tag: u64, k: u64) -> u64 {
    unsafe { ops(cx) }.op_recv(tk, tag, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_draw(cx: u64, tk: u64) -> u64 {
    unsafe { ops(cx) }.op_draw(tk)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_assert_zero(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_assert_zero(tk, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_eq_push(cx: u64, tk: u64, b: u64, n: u64) -> u64 {
    unsafe { ops(cx) }.op_eq_push(tk, b, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_dot(cx: u64, tk: u64, xb: u64, yb: u64, n: u64) -> u64 {
    unsafe { ops(cx) }.op_dot(tk, xb, yb, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_vadd(cx: u64, tk: u64, xb: u64, yb: u64, zb: u64, n: u64) -> u64 {
    unsafe { ops(cx) }.op_vadd(tk, xb, yb, zb, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ax_msum(cx: u64, tk: u64, xb: u64, x: u64, n: u64) -> u64 {
    unsafe { ops(cx) }.op_msum(tk, xb, x, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hidden::{Coprocessor, Plain, Tx};
    use crate::slab::Bits;
    use dsig_field::rng::XofRng;

    const PROGRAMS: [&[u8]; 3] = [
        include_bytes!("../../descriptors/blake3_compress.arxp"),
        include_bytes!("../../descriptors/sha256_compress.arxp"),
        include_bytes!("../../descriptors/sha512_compress.arxp"),
    ];

    /// The compiled receiver takes the prover's proofs to the prover's claims and leaves the
    /// transcript where the prover left it, on the three hash programs at one part and at three
    /// parts; with one sent value changed (the skip message, a part's finals, a value) it refuses.
    #[test]
    fn the_compiled_receiver_returns_the_prover_s_claims() {
        for bytes in PROGRAMS {
            let p = super::super::ArxProgram::from_bytes(bytes).unwrap();
            for n in [p.per_word() * 4, p.per_word() * 7] {
                let segments = ArxCo::segments(&p, "arx", n);
                let named: Vec<(&str, usize)> = segments.iter().map(|(s, v)| (s.as_str(), *v)).collect();
                let layout = Layout::new(&named).unwrap();
                let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
                let mut rng = dsig_field::rng::SplitMix64::new(n as u64);
                let ins: Vec<Vec<u64>> =
                    (0..n).map(|_| (0..p.inputs).map(|_| rng.next_u64() & super::super::mask(p.width)).collect()).collect();
                let mut words = vec![0u64; layout.words()];
                co.fill(&layout, &ins, &mut words);
                let bits = Bits { layout: &layout, words: &words };
                let mut tp = BinTranscript::new(b"arx-lean");
                let (proof, claims) = co.prove_in(&bits, &mut XofRng::from_seed([3; 32]), &mut Tx::plain(&mut tp)).unwrap();
                let mut tv = BinTranscript::new(b"arx-lean");
                let got = co.verify_in(&layout, &proof, &mut Plain, &mut tv).unwrap();
                assert_eq!(got, claims, "{} bits x{n}", p.width);
                assert_eq!(tp.challenge_ext(), tv.challenge_ext());
                for at in [0, 200, proof.values.len() - 1] {
                    let mut changed = proof.clone();
                    match at {
                        0 => changed.skip.skip[5] += BinExt::ONE,
                        200 => changed.finals[0][1] += BinExt::ONE,
                        _ => changed.values[at] += BinExt::ONE,
                    }
                    let mut tv = BinTranscript::new(b"arx-lean");
                    assert_eq!(co.verify_in(&layout, &changed, &mut Plain, &mut tv), Err(ArxError::Refused));
                }
            }
        }
    }

    /// The constants behind `ax_skip_pt`, `ax_pin_pt` and `ax_node` are the ones the Lean
    /// soundness statement names (the hypotheses `hs`, `hp`, `hn0`, `hn1`, `hnd` of
    /// `Dsig.Verifier.ArxCModel.outer_model`): the skip points are `cst (iota j)`, through the
    /// checksum `ArxCModel` guards over `iota`; the pinned coordinates are the words of `pinPoint`;
    /// the nodes are `0`, `1` and distinct below four.
    #[test]
    fn the_kernels_return_the_lean_constants() {
        let d = skip::domain();
        let mut sum = 0u64;
        for j in 0..2 * skip::BITS {
            let p = d.point(j);
            assert!(p.0[1..].iter().all(|w| w.raw() == 0), "point {j} is one word");
            sum = sum.wrapping_mul(1_099_511_628_211).wrapping_add(p.0[0].raw());
        }
        assert_eq!(sum, 5_993_747_330_935_371_520);
        const PIN: [[u64; 5]; skip::PINNED] = [
            [5_772_811_086_190_238_293, 0, 0, 0, 0],
            [18_376_177_690_117_868_746, 0, 0, 0, 0],
            [1_537_792_354_547_671_042, 0, 0, 0, 0],
            [18_446_744_073_709_551_607, 0, 0, 0, 0],
            [6_148_914_691_236_517_203, 0, 0, 0, 0],
            [13_527_612_320_720_337_845, 0, 0, 0, 0],
            [1, 0, 1, 1, 1],
            [0, 1, 1, 0, 1],
        ];
        for (t, words) in PIN.iter().enumerate() {
            assert_eq!(&d.pin_point[t].0.map(|w| w.raw()), words, "pinned coordinate {t}");
        }
        let nodes: Vec<BinExt> = (0..4).map(BinExt::domain_node).collect();
        assert_eq!(nodes[0], BinExt::ZERO);
        assert_eq!(nodes[1], BinExt::ONE);
        for i in 0..4 {
            for j in 0..i {
                assert_ne!(nodes[i], nodes[j], "nodes {j} and {i}");
            }
        }
    }
}
