//! The hiding product check compiled from Lean: `dsig-v2/lean/Dsig/Verifier/SealC.lean`, linked
//! by `build.rs` as `slab_seal`. After a compiled receiver ran on a verifier's
//! [`crate::hidden::Recorder`], [`check`] runs `SealC.check` (`se_seal`) over one
//! [`crate::intmul_lean::Arena`] in that mode, on the run's words `[base, sends, p]` and the
//! proof's `p` products, `p` cross terms and `p` opened values in that order. This module supplies
//! its operations:
//!
//! * `se_mul`, `se_add`, `se_word`, `se_get`, `se_draw`, `se_assert_zero`: the arena's (a check of
//!   a carried value is the recorder's bank query, [`crate::hidden::Algebra::zero`]);
//! * `se_recv(tk, tag, k)`: the next `k` values of message `tag` (`0` products, `1` cross terms,
//!   `2` opened values), absorbed in the clear under the product check's labels and pushed;
//! * `se_factor(j, i)`: a handle of factor `i` of the run's product `j` (a `j` past the run's
//!   products or an `i` past `1` fails the evaluation);
//! * `se_slot(s)`: a handle of bank slot `s` alone, `Hid::slot(s)`;
//! * `se_query(i)`: a handle of the bank query `i` (`c + Σ coeff bank[slot]` as a [`Hid`]) in the
//!   bank fold ([`fold`]); the product check has none and fails the evaluation.
//!
//! `crate::flat_lean::Receivers::Lean` runs these; every verifier runs
//! [`crate::hidden::Recorder::seal_verifier`]'s check and [`crate::native::flat::fold`], which the tests
//! hold equal to them.
//!
//! A failed evaluation, a proof value left unread or a token that is not the scratch list's
//! length is a refusal.
//!
//! [`fold`] runs `SealC.fold` (`se_fold`) on the words `[n]` over an arena in the mode of the
//! claim batch's [`Padded`] (a product of two carried values fails it): its one fact
//! `Σ_{i < n} λ^i q_i = 0`, carried, is the one bank query the opening proves as a word claim.
//!
//! That the run received exactly its `sends` values and made exactly its `p` products is checked by the caller (`Recorder::seal_verifier`) before the check runs.
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::BinTranscript;

use crate::claim_batch_lean::Padded;
use crate::hidden::{Hid, LABEL_OPENED, LABEL_PRODUCTS, Recorder};
use crate::intmul::MulField;
use crate::intmul_lean::{Arena, Labels};

unsafe extern "C" {
    fn se_seal(cx: u64, t: u64) -> u64;
    fn se_fold(cx: u64, t: u64) -> u64;
}

/// The product check's messages: the products and the cross terms under one label, the opened
/// values under another, each absorbed in the clear.
const LABELS: Labels = &[Some((LABEL_PRODUCTS, true)), Some((LABEL_PRODUCTS, true)), Some((LABEL_OPENED, true))];

/// Run the compiled product check of the run `rec` recorded, on its words `[base, sends, p]` and
/// `sent` (products, cross terms, opened values); its queries are appended to `rec`'s. Whether the
/// evaluation accepted.
pub(crate) fn check<E: MulField>(rec: &mut Recorder<'_, E>, t: &mut BinTranscript, words: &[u64; 3], sent: &[E]) -> bool {
    let mut arena = Arena::new(rec, t, LABELS, sent, words);
    let tk = {
        let mut ops: &mut dyn SealOps = &mut arena;
        let cx = &mut ops as *mut &mut dyn SealOps as usize as u64;
        // SAFETY: the compiled code reaches the arena only through the operations below, each
        // given `cx`; the arena is not otherwise used until the call returns.
        unsafe { se_seal(cx, 0) }
    };
    !arena.failed() && arena.all_received() && tk == arena.scratch().len() as u64
}

/// Run the compiled bank fold (`SealC.fold`) on the bank queries `queries`, in order, drawing `λ`
/// on `t` when there is one: `None` when the evaluation failed (the fold a public value that is
/// not zero), else its one bank query, `None` inside when there was no query or the fold is a
/// public zero.
pub(crate) fn fold<E: MulField>(t: &mut BinTranscript, queries: &[SparseQuery<E>]) -> Option<Option<SparseQuery<E>>> {
    let words = [queries.len() as u64];
    let mut alg = Padded::<E>::new(0);
    let mut arena = Arena::new(&mut alg, t, &[], &[], &words);
    let tk = {
        let mut cx = Fold { arena: &mut arena, queries };
        let mut ops: &mut dyn SealOps = &mut cx;
        let cx = &mut ops as *mut &mut dyn SealOps as usize as u64;
        // SAFETY: the compiled code reaches the arena only through the operations below, each
        // given `cx`; the arena is not otherwise used until the call returns.
        unsafe { se_fold(cx, 0) }
    };
    let held = !arena.failed() && tk == arena.scratch().len() as u64;
    drop(arena);
    if !held || alg.bad() || alg.queries.len() > 1 {
        return None;
    }
    Some(alg.queries.pop())
}

/// The bank fold's evaluation: an arena in the claim batch's hiding mode and the queries `se_query`
/// reads.
struct Fold<'x, 'a, E: MulField> {
    arena: &'x mut Arena<'a, Padded<E>, E>,
    queries: &'x [SparseQuery<E>],
}

/// The operations of one evaluation, behind the address the compiled code carries.
trait SealOps {
    fn op_mul(&mut self, a: u64, b: u64) -> u64;
    fn op_add(&mut self, a: u64, b: u64) -> u64;
    fn op_word(&mut self, i: u64) -> u64;
    fn op_get(&mut self, tk: u64, i: u64) -> u64;
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64;
    fn op_draw(&mut self, tk: u64) -> u64;
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64;
    fn op_factor(&mut self, j: u64, i: u64) -> u64;
    fn op_slot(&mut self, s: u64) -> u64;
    fn op_query(&mut self, i: u64) -> u64;
}

impl<E: MulField> SealOps for Arena<'_, Recorder<'_, E>, E> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        self.mul(a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        self.add(a, b)
    }
    fn op_word(&mut self, i: u64) -> u64 {
        self.word(i)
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
    fn op_factor(&mut self, j: u64, i: u64) -> u64 {
        match usize::try_from(j).ok().and_then(|j| self.alg().factor(j, i)) {
            Some(v) => self.carry(v),
            None => self.fail(),
        }
    }
    fn op_slot(&mut self, s: u64) -> u64 {
        match usize::try_from(s) {
            Ok(s) => self.carry(Hid::slot(s)),
            Err(_) => self.fail(),
        }
    }
    fn op_query(&mut self, _: u64) -> u64 {
        self.fail()
    }
}

impl<E: MulField> SealOps for Fold<'_, '_, E> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        self.arena.mul(a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        self.arena.add(a, b)
    }
    fn op_word(&mut self, i: u64) -> u64 {
        self.arena.word(i)
    }
    fn op_get(&mut self, tk: u64, i: u64) -> u64 {
        self.arena.entry(tk, i)
    }
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64 {
        self.arena.recv(tk, tag, k)
    }
    fn op_draw(&mut self, tk: u64) -> u64 {
        self.arena.draw(tk)
    }
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64 {
        self.arena.assert_zero(tk, h)
    }
    fn op_factor(&mut self, _: u64, _: u64) -> u64 {
        self.arena.fail()
    }
    fn op_slot(&mut self, s: u64) -> u64 {
        match usize::try_from(s) {
            Ok(s) => self.arena.carry(Hid::slot(s)),
            Err(_) => self.arena.fail(),
        }
    }
    fn op_query(&mut self, i: u64) -> u64 {
        match usize::try_from(i).ok().and_then(|i| self.queries.get(i)) {
            Some(q) => self.arena.carry(Hid { c: q.value, terms: q.terms.clone() }),
            None => self.arena.fail(),
        }
    }
}

/// The operations the compiled code was given.
///
/// # Safety
/// `cx` is the address [`check`] passed for the duration of its call into the compiled code, and
/// nothing else borrows the arena meanwhile.
unsafe fn ops<'b>(cx: u64) -> &'b mut dyn SealOps {
    unsafe { &mut **(cx as usize as *mut &mut dyn SealOps) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_mul(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_word(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_word(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_get(cx: u64, tk: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_get(tk, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_recv(cx: u64, tk: u64, tag: u64, k: u64) -> u64 {
    unsafe { ops(cx) }.op_recv(tk, tag, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_draw(cx: u64, tk: u64) -> u64 {
    unsafe { ops(cx) }.op_draw(tk)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_assert_zero(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_assert_zero(tk, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_factor(cx: u64, j: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_factor(j, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_slot(cx: u64, s: u64) -> u64 {
    unsafe { ops(cx) }.op_slot(s)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn se_query(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_query(i)
}
