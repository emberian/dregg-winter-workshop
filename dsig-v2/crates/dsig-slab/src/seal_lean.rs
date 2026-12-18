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
//! * `se_slot(s)`: a handle of bank slot `s` alone, `Hid::slot(s)`.
//!
//! A failed evaluation, a proof value left unread or a token that is not the scratch list's
//! length is a refusal.
//!
//! That the run received exactly its `sends` values and made exactly its `p` products is checked by the caller (`Recorder::seal_verifier`) before the check runs.
use dsig_binfield::{BinExt, BinTranscript};

use crate::hidden::{Hid, LABEL_OPENED, LABEL_PRODUCTS, Recorder};
use crate::intmul_lean::{Arena, Labels};

unsafe extern "C" {
    fn se_seal(cx: u64, t: u64) -> u64;
}

/// The product check's messages: the products and the cross terms under one label, the opened
/// values under another, each absorbed in the clear.
const LABELS: Labels = &[Some((LABEL_PRODUCTS, true)), Some((LABEL_PRODUCTS, true)), Some((LABEL_OPENED, true))];

/// Run the compiled product check of the run `rec` recorded, on its words `[base, sends, p]` and
/// `sent` (products, cross terms, opened values); its queries are appended to `rec`'s. Whether the
/// evaluation accepted.
pub(crate) fn check(rec: &mut Recorder<'_>, t: &mut BinTranscript, words: &[u64; 3], sent: &[BinExt]) -> bool {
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
}

impl SealOps for Arena<'_, Recorder<'_>> {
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
