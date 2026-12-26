// SPDX-License-Identifier: AGPL-3.0-or-later
//! One evaluation of the compiled WHIR opening verifier, `Dsig.Verifier.WhirC`
//! (dsig-v2/lean/Dsig/Verifier/WhirC.lean, compiled and linked by `build.rs`): the state its
//! operations `wh_*` act on, reached through the address every call carries as its first
//! argument, so the compiled code keeps no global state.
//!
//! The verifier's control flow, counts, index arithmetic and the order of its transcript
//! operations are the Lean code's. What the operations here do:
//!
//! * element handles name `Ext5` values that never change: `zero`, `one`, and every value an
//!   operation makes; digest handles name digests the same way; a handle that names nothing fails
//!   the evaluation;
//! * `word(i)`: word `i` of the statement ([`statement_words`]), zero past them;
//! * `claim(0, _)` the number of claims, `claim(1, i)` the coordinates of claim `i`'s point;
//!   `cpt(i, j)`, `cval(i)` claim `i`'s coordinate `j` and value; zero past them;
//! * `pext(k, r, i)`, `pword(k, r, i)`: the proof's values and words by kind (the table of
//!   `WhirC.lean`), zero past what it holds;
//! * the token is `len + 2^32 lenW` of the two scratch lists, which only grow, and all ones once
//!   the evaluation is refused: `push(t, h)`, `push_w(t, w)` and `push_d(t, w, d)` (the word `w`
//!   with the digest `d` beside it) append when `t` is the current token, `get(t, i)`,
//!   `get_w(t, i)` and `get_d(t, i)` read an entry below the token's length, and a transcript
//!   operation takes the current token and returns it; a list reaching `2^32 - 1` entries refuses
//!   the evaluation;
//! * `msg_word(t, w)` and `msg_ext(t, h)` (the element's five limbs) append to the pending
//!   message, `absorb(t, l)` is `absorb_words` of it under label `l` ([`LABELS`]) and empties it,
//!   `absorb_root(t, r)` is `absorb_bytes(b"whir/root", ..)` of round `r`'s next root,
//!   `draw_ext(t)` pushes `challenge::<Ext5>()`, `draw_word(t)` pushes `draw_word()` on the word
//!   list;
//! * `add`, `sub`, `mul`, `inv` (`Ext5::inverse`, zero at zero), `mul_f(h, a)`
//!   (`Ext5::mul_base` by `Fp::new(a)`) make the handle of the value they compute; `is_zero(h)` is
//!   `1` for the zero element; `fmul(a, b)` and `finv(a)` are the base field's product and
//!   inverse (zero at zero) of `Fp::new` of their words, as canonical words;
//! * `fail(t, c)` refuses the evaluation with the class `c` (the first one stays; `0` as `1`);
//! * `leaf0(k, b, n)` is [`WhirHash::leaf0`] of round `0`'s base values `b .. b + n` (with the
//!   commitment's nonce, salt `k` and mask value `k` when statement word 1 is `1`),
//!   `leaf_ext(t, b, n)` [`WhirHash::leaf_ext`] of the values of scratch entries `b .. b + n`,
//!   `node(a, b)` [`WhirHash::node`], `sib(r, j)` sibling `j` of round `r`'s opening, `root(r)`
//!   the commitment's root at `0` and round `r - 1`'s next root after, `dig_eq(a, b)` `1` for
//!   equal digests;
//! * `round0(t, qb, nq, cb)` runs the caller's check of round `0`'s opening ([`Round0`], when
//!   statement word 8 has bit 2) on the fiber indices at words `qb .. qb + nq`, the round's
//!   challenges at scratch entries from `cb` and `β` after them in zero-knowledge mode: it pushes
//!   the `nq` values the check returns, or refuses the evaluation with the check's error (another
//!   number of values is [`WhirError::Shape`]).
//!
//! An operation used outside these terms fails the evaluation, which is then refused.
//!
//! The statement's checks stay in Rust, before the compiled code runs:
//! [`crate::verifier::bind_statement`] absorbs the parameters, the commitment and the claims as
//! the prover does, and [`crate::verifier::check_canonical`] recomputes the schedule from its plan
//! (the security calculator of [`crate::schedule`]), so the statement words are a canonical
//! schedule's.

use dsig_field::{Ext5, Fp, FromXof, WordChannel};

use crate::merkle::WhirHash;
use crate::proof::{WhirError, WhirProof};
use crate::schedule::Schedule;

unsafe extern "C" {
    fn wh_verify(cx: u64, t: u64) -> u64;
}

const ZERO_H: u64 = 0;
const ONE_H: u64 = 1;
const LOW: u64 = 0xffff_ffff;
const DEAD: u64 = u64::MAX;

/// The labels `absorb(t, l)` names by number.
const LABELS: [&[u8]; 8] = [
    b"whir/claims",
    b"whir/claim-point",
    b"whir/claim-value",
    b"whir/ood",
    b"whir/sumcheck",
    b"whir/mask",
    b"whir/final",
    b"whir/pow",
];

/// A refusal no check of the verifier names: a scratch list is full.
const CLASS_CAPACITY: u64 = 7;

/// A caller's check of round `0`'s opening: from the round's sorted fiber indices, its sum-check
/// challenges and `β` (with a mask claim), the folded value of every fiber.
pub(crate) type Round0<'a> = &'a mut dyn FnMut(&[usize], &[Ext5], Option<Ext5>) -> Result<Vec<Ext5>, WhirError>;

/// The place `i` names in a list: past every list when it does not fit an address (`wasm32`'s are 32
/// bits), so a word the compiled code computes never names the entry its low bits do.
fn at(i: u64) -> usize {
    usize::try_from(i).unwrap_or(usize::MAX)
}

/// What of an evaluation depends on the hash mode: the proof, the roots and the digests made.
trait Opened {
    fn pext(&self, k: u64, r: u64, i: u64) -> Option<Ext5>;
    fn pword(&self, k: u64, r: u64, i: u64) -> u64;
    fn leaf0(&mut self, zk: bool, k: u64, b: u64, n: u64) -> Option<u64>;
    fn leaf_ext(&mut self, values: &[Ext5]) -> u64;
    fn node(&mut self, a: u64, b: u64) -> Option<u64>;
    fn sib(&mut self, r: u64, j: u64) -> Option<u64>;
    fn root(&mut self, r: u64) -> Option<u64>;
    fn dig_eq(&self, a: u64, b: u64) -> Option<bool>;
    fn next_root_bytes(&self, r: u64) -> Option<&[u8]>;
}

/// An opening in hash mode `H`: digest handle `0` is the all-zero digest beside a plain word.
struct OpenedIn<'a, H: WhirHash> {
    proof: &'a WhirProof<H>,
    root0: H::Digest,
    nonce: Option<&'a [u8; 32]>,
    digs: Vec<H::Digest>,
}

impl<H: WhirHash> OpenedIn<'_, H> {
    fn make(&mut self, d: H::Digest) -> u64 {
        self.digs.push(d);
        (self.digs.len() - 1) as u64
    }
}

impl<H: WhirHash> Opened for OpenedIn<'_, H> {
    fn pext(&self, k: u64, r: u64, i: u64) -> Option<Ext5> {
        let p = self.proof;
        let i = usize::try_from(i).ok()?;
        let round = || p.rounds.get(usize::try_from(r).ok()?);
        match k {
            0 => p.ood.get(i).copied(),
            1 => p.final_poly.get(i).copied(),
            2 => round()?.sumcheck.get(i / 2).map(|m| m[i % 2]),
            3 => round()?.mask_claim.filter(|_| i == 0),
            4 => round()?.next_ood.get(i).copied(),
            5 => round()?.opening.ext.get(i).copied(),
            6 => round()?.opening.base.get(i).map(|&x| Ext5::from_base(x)),
            _ => None,
        }
    }

    fn pword(&self, k: u64, r: u64, i: u64) -> u64 {
        let p = self.proof;
        let round = p.rounds.get(at(r));
        match (k, i) {
            (0, 0) => p.ood.len() as u64,
            (0, 1) => p.rounds.len() as u64,
            (0, 2) => p.final_poly.len() as u64,
            (0, 3) => p.pow_nonces.len() as u64,
            (1, _) => p.pow_nonces.get(at(r)).copied().unwrap_or(0),
            (2, _) => round.map_or(0, |rp| match i {
                0 => rp.sumcheck.len() as u64,
                1 => rp.mask_claim.is_some() as u64,
                2 => rp.next_root.is_some() as u64,
                3 => rp.next_ood.len() as u64,
                4 => rp.opening.base.len() as u64,
                5 => rp.opening.ext.len() as u64,
                6 => rp.opening.salts.len() as u64,
                7 => rp.opening.siblings.len() as u64,
                _ => 0,
            }),
            _ => 0,
        }
    }

    fn leaf0(&mut self, zk: bool, k: u64, b: u64, n: u64) -> Option<u64> {
        let proof = self.proof;
        let o = &proof.rounds.first()?.opening;
        let b = usize::try_from(b).ok()?;
        let values = o.base.get(b..b.checked_add(usize::try_from(n).ok()?)?)?;
        let d = if zk {
            let k = usize::try_from(k).ok()?;
            H::leaf0(self.nonce, Some(o.salts.get(k)?), values, Some(*o.ext.get(k)?))
        } else {
            H::leaf0(None, None, values, None)
        };
        Some(self.make(d))
    }

    fn leaf_ext(&mut self, values: &[Ext5]) -> u64 {
        let d = H::leaf_ext(values);
        self.make(d)
    }

    fn node(&mut self, a: u64, b: u64) -> Option<u64> {
        let d = H::node(self.digs.get(at(a))?, self.digs.get(at(b))?);
        Some(self.make(d))
    }

    fn sib(&mut self, r: u64, j: u64) -> Option<u64> {
        let d = *self.proof.rounds.get(at(r))?.opening.siblings.get(at(j))?;
        Some(self.make(d))
    }

    fn root(&mut self, r: u64) -> Option<u64> {
        let d = match r {
            0 => self.root0,
            _ => self.proof.rounds.get(at(r - 1))?.next_root?,
        };
        Some(self.make(d))
    }

    fn dig_eq(&self, a: u64, b: u64) -> Option<bool> {
        Some(self.digs.get(at(a))? == self.digs.get(at(b))?)
    }

    fn next_root_bytes(&self, r: u64) -> Option<&[u8]> {
        Some(self.proof.rounds.get(at(r))?.next_root.as_ref()?.as_ref())
    }
}

/// The state of one evaluation.
pub(crate) struct Arena<'a> {
    vals: Vec<Ext5>,
    scratch: Vec<u64>,
    scratch_w: Vec<u64>,
    scratch_d: Vec<u64>,
    words: &'a [u64],
    claims: &'a [(Vec<Ext5>, Ext5)],
    opened: &'a mut dyn Opened,
    t: &'a mut dyn WordChannel,
    msg: Vec<u64>,
    round0: Option<Round0<'a>>,
    /// The class of the first refusal, `0` while there is none.
    class: u64,
    /// An operation was used outside its terms.
    failed: bool,
}

impl<'a> Arena<'a> {
    fn new(
        words: &'a [u64],
        claims: &'a [(Vec<Ext5>, Ext5)],
        opened: &'a mut dyn Opened,
        t: &'a mut dyn WordChannel,
        round0: Option<Round0<'a>>,
    ) -> Self {
        Self {
            vals: vec![Ext5::ZERO, Ext5::ONE],
            scratch: Vec::new(),
            scratch_w: Vec::new(),
            scratch_d: Vec::new(),
            words,
            claims,
            opened,
            t,
            msg: Vec::new(),
            round0,
            class: 0,
            failed: false,
        }
    }

    fn token(&self) -> u64 {
        if self.class != 0 { DEAD } else { self.scratch.len() as u64 | (self.scratch_w.len() as u64) << 32 }
    }

    /// Refuse the evaluation with `class`, the first one staying; `0` is no class and refuses as
    /// `1` (`WhirCModel.failM`).
    fn refuse(&mut self, class: u64) -> u64 {
        if self.class == 0 {
            self.class = class.max(1);
        }
        DEAD
    }

    fn make(&mut self, v: Ext5) -> u64 {
        if v == Ext5::ZERO {
            return ZERO_H;
        }
        self.vals.push(v);
        (self.vals.len() - 1) as u64
    }

    fn opt(&mut self, v: Option<Ext5>) -> u64 {
        self.make(v.unwrap_or(Ext5::ZERO))
    }

    fn value(&mut self, h: u64) -> Ext5 {
        match self.vals.get(at(h)) {
            Some(&v) => v,
            None => {
                self.failed = true;
                Ext5::ZERO
            }
        }
    }

    /// A digest handle an operation made, `0` (and the evaluation failed) when it made none.
    fn dig(&mut self, d: Option<u64>) -> u64 {
        self.failed |= d.is_none();
        d.unwrap_or(0)
    }

    /// An effect's token: the current one. A refused evaluation stays refused; any other token
    /// fails the evaluation.
    fn current(&mut self, t: u64) -> bool {
        let ok = self.class == 0 && t == self.token();
        self.failed |= self.class == 0 && !ok;
        ok
    }

    fn push(&mut self, t: u64, h: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        if at(h) >= self.vals.len() {
            self.failed = true;
            return DEAD;
        }
        if self.scratch.len() as u64 + 1 >= LOW {
            return self.refuse(CLASS_CAPACITY);
        }
        self.scratch.push(h);
        self.token()
    }

    fn push_d(&mut self, t: u64, w: u64, d: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        if self.scratch_w.len() as u64 + 1 >= LOW {
            return self.refuse(CLASS_CAPACITY);
        }
        self.scratch_w.push(w);
        self.scratch_d.push(d);
        self.token()
    }

    fn get(&mut self, t: u64, i: u64) -> u64 {
        if t == DEAD {
            return ZERO_H;
        }
        if i >= t & LOW || (t & LOW) as usize > self.scratch.len() {
            self.failed = true;
            return ZERO_H;
        }
        self.scratch[i as usize]
    }

    /// Word-list entry `i` as `get_w(t, i)` and `get_d(t, i)` read it.
    fn entry_w(&mut self, t: u64, i: u64) -> Option<usize> {
        if t == DEAD {
            return None;
        }
        if i >= t >> 32 || (t >> 32) as usize > self.scratch_w.len() {
            self.failed = true;
            return None;
        }
        Some(i as usize)
    }

    fn msg_ext(&mut self, t: u64, h: u64) -> u64 {
        let v = self.value(h);
        if !self.current(t) {
            return DEAD;
        }
        self.msg.extend(v.0.iter().map(|c| c.value()));
        t
    }

    fn absorb(&mut self, t: u64, l: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        match LABELS.get(at(l)) {
            Some(label) => self.t.absorb_words(label, &self.msg),
            None => self.failed = true,
        }
        self.msg.clear();
        t
    }

    fn absorb_root(&mut self, t: u64, r: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        match self.opened.next_root_bytes(r) {
            Some(bytes) => self.t.absorb_bytes(b"whir/root", bytes),
            None => self.failed = true,
        }
        t
    }

    fn draw_ext(&mut self, t: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        let v = Ext5::from_channel(&mut *self.t);
        let h = self.make(v);
        self.push(t, h)
    }

    fn draw_word(&mut self, t: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        let w = self.t.draw_word();
        self.push_d(t, w, 0)
    }

    fn leaf_ext(&mut self, t: u64, b: u64, n: u64) -> u64 {
        let len = if t == DEAD { 0 } else { t & LOW };
        let Some(end) = b.checked_add(n).filter(|&e| e <= len && len as usize <= self.scratch.len()) else {
            self.failed |= t != DEAD;
            return 0;
        };
        let handles: Vec<u64> = self.scratch[b as usize..end as usize].to_vec();
        let values: Vec<Ext5> = handles.into_iter().map(|h| self.value(h)).collect();
        self.opened.leaf_ext(&values)
    }

    fn round0(&mut self, t: u64, qb: u64, nq: u64, cb: u64) -> u64 {
        if !self.current(t) {
            return DEAD;
        }
        let k = self.words.get(9).copied().unwrap_or(0);
        let zk = self.words.get(1) == Some(&1);
        let ends = (
            qb.checked_add(nq).filter(|&e| e <= self.scratch_w.len() as u64),
            k.checked_add(zk as u64).and_then(|c| cb.checked_add(c)).filter(|&e| e <= self.scratch.len() as u64),
        );
        let (Some(qe), Some(ce)) = ends else {
            self.failed = true;
            return DEAD;
        };
        let queries: Result<Vec<usize>, _> = self.scratch_w[qb as usize..qe as usize].iter().map(|&q| usize::try_from(q)).collect();
        let Ok(queries) = queries else {
            self.failed = true;
            return DEAD;
        };
        let handles: Vec<u64> = self.scratch[cb as usize..ce as usize].to_vec();
        let coins: Vec<Ext5> = handles.into_iter().map(|h| self.value(h)).collect();
        let (r, beta) = if zk { (&coins[..k as usize], Some(coins[k as usize])) } else { (&coins[..], None) };
        let Some(check) = self.round0.as_mut() else {
            self.failed = true;
            return DEAD;
        };
        match check(&queries, r, beta) {
            Ok(folded) if folded.len() as u64 == nq => {
                let mut tk = t;
                for v in folded {
                    let h = self.make(v);
                    tk = self.push(tk, h);
                }
                tk
            }
            Ok(_) => self.refuse(2),
            Err(e) => self.refuse(class_of(e)),
        }
    }

    /// Run `f` with the address the compiled code passes back to every operation.
    fn call(&mut self, f: impl FnOnce(u64) -> u64) -> u64 {
        let cx = self as *mut Self as usize as u64;
        f(cx)
    }
}

/// The arena an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`Arena::call`] passed for the duration of its call into the compiled
/// code, and nothing else borrows the arena meanwhile.
unsafe fn arena<'b>(cx: u64) -> &'b mut Arena<'b> {
    unsafe { &mut *(cx as usize as *mut Arena<'b>) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_zero(_cx: u64) -> u64 {
    ZERO_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_one(_cx: u64) -> u64 {
    ONE_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_word(cx: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    a.words.get(at(i)).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_claim(cx: u64, k: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    match k {
        0 => a.claims.len() as u64,
        1 => a.claims.get(at(i)).map_or(0, |(z, _)| z.len() as u64),
        _ => 0,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_cpt(cx: u64, i: u64, j: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.claims.get(at(i)).and_then(|(z, _)| z.get(at(j))).copied();
    a.opt(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_cval(cx: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.claims.get(at(i)).map(|(_, v)| *v);
    a.opt(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_pext(cx: u64, k: u64, r: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.opened.pext(k, r, i);
    a.opt(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_pword(cx: u64, k: u64, r: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.opened.pword(k, r, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_push(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.push(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_get(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.get(t, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_push_w(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { arena(cx) }.push_d(t, w, 0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_push_d(cx: u64, t: u64, w: u64, d: u64) -> u64 {
    unsafe { arena(cx) }.push_d(t, w, d)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_get_w(cx: u64, t: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    a.entry_w(t, i).map_or(0, |i| a.scratch_w[i])
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_get_d(cx: u64, t: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    a.entry_w(t, i).map_or(0, |i| a.scratch_d[i])
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_msg_word(cx: u64, t: u64, w: u64) -> u64 {
    let a = unsafe { arena(cx) };
    if !a.current(t) {
        return DEAD;
    }
    a.msg.push(w);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_msg_ext(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.msg_ext(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_absorb(cx: u64, t: u64, l: u64) -> u64 {
    unsafe { arena(cx) }.absorb(t, l)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_absorb_root(cx: u64, t: u64, r: u64) -> u64 {
    unsafe { arena(cx) }.absorb_root(t, r)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_draw_ext(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.draw_ext(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_draw_word(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.draw_word(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_add(cx: u64, x: u64, y: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.value(x) + a.value(y);
    a.make(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_sub(cx: u64, x: u64, y: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.value(x) - a.value(y);
    a.make(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_mul(cx: u64, x: u64, y: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.value(x) * a.value(y);
    a.make(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_inv(cx: u64, x: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.value(x).inverse();
    a.make(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_mul_f(cx: u64, x: u64, w: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let v = a.value(x).mul_base(Fp::new(w));
    a.make(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_is_zero(cx: u64, x: u64) -> u64 {
    let a = unsafe { arena(cx) };
    (a.value(x) == Ext5::ZERO) as u64
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_fmul(_cx: u64, x: u64, y: u64) -> u64 {
    (Fp::new(x) * Fp::new(y)).value()
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_finv(_cx: u64, x: u64) -> u64 {
    Fp::new(x).inverse().value()
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_fail(cx: u64, _t: u64, c: u64) -> u64 {
    unsafe { arena(cx) }.refuse(c)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_leaf0(cx: u64, k: u64, b: u64, n: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let zk = a.words.get(1) == Some(&1);
    let d = a.opened.leaf0(zk, k, b, n);
    a.dig(d)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_leaf_ext(cx: u64, t: u64, b: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.leaf_ext(t, b, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_node(cx: u64, x: u64, y: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let d = a.opened.node(x, y);
    a.dig(d)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_sib(cx: u64, r: u64, j: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let d = a.opened.sib(r, j);
    a.dig(d)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_root(cx: u64, r: u64) -> u64 {
    let a = unsafe { arena(cx) };
    let d = a.opened.root(r);
    a.dig(d)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_dig_eq(cx: u64, x: u64, y: u64) -> u64 {
    let a = unsafe { arena(cx) };
    match a.opened.dig_eq(x, y) {
        Some(eq) => eq as u64,
        None => {
            a.failed = true;
            0
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wh_round0(cx: u64, t: u64, qb: u64, nq: u64, cb: u64) -> u64 {
    unsafe { arena(cx) }.round0(t, qb, nq, cb)
}

/// The compiled entry's statement (the table of `WhirC.lean`): the schedule's counts the verifier
/// reads, the mode word (bit 0 `absorb_claims`, bit 1 the hash mode's
/// [`WhirHash::COMPRESSED_FINAL_LEAVES`], bit 2 `custom_round0`: round `0`'s opening is the
/// caller's to check), then per round its `fold_vars`, `log_domain`, `queries` and `ood_next`.
pub(crate) fn statement_words<H: WhirHash>(s: &Schedule, zk: bool, absorb_claims: bool, custom_round0: bool) -> Vec<u64> {
    let mut out = vec![
        s.config.num_vars as u64,
        zk as u64,
        s.vars as u64,
        s.ood0 as u64,
        s.rounds.len() as u64,
        s.final_vars as u64,
        s.final_dim as u64,
        s.rounds.first().map_or(0, |r| r.grind_bits as u64),
        absorb_claims as u64 | (H::COMPRESSED_FINAL_LEAVES as u64) << 1 | (custom_round0 as u64) << 2,
    ];
    for r in &s.rounds {
        out.extend([r.fold_vars as u64, r.log_domain as u64, r.queries as u64, r.ood_next as u64]);
    }
    out
}

/// The class of a refusal (`WhirC.lean`) as the verifier's error.
fn error_of(class: u64) -> WhirError {
    let round = (class >> 8) as usize;
    match class & 0xff {
        1 => WhirError::Claims,
        3 => WhirError::Merkle { round },
        4 => WhirError::FinalFold,
        5 => WhirError::FinalClaim,
        6 => WhirError::ProofOfWork { round },
        8 => WhirError::Encoding,
        9 => WhirError::RowClaim,
        _ => WhirError::Shape,
    }
}

/// The class of an error a caller's check of round `0` returns.
fn class_of(e: WhirError) -> u64 {
    match e {
        WhirError::Claims => 1,
        WhirError::Shape => 2,
        WhirError::Merkle { round } => 3 | (round as u64) << 8,
        WhirError::FinalFold => 4,
        WhirError::FinalClaim => 5,
        WhirError::ProofOfWork { round } => 6 | (round as u64) << 8,
        WhirError::Encoding => 8,
        WhirError::RowClaim => 9,
    }
}

/// Run the compiled verifier of an opening (`WhirC.verifyC`, the export `wh_verify`) on `proof`
/// for `claims` against the root `root0` (round-`0` leaves under `nonce` in zero-knowledge mode)
/// at the schedule `s`, on a transcript that holds the statement; with `absorb_claims` the
/// compiled code absorbs the claims first, and with `round0` round `0`'s opening is that check's
/// instead of the compiled code's. `s` has passed [`crate::verifier::check_canonical`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_rounds<H: WhirHash>(
    s: &Schedule,
    zk: bool,
    root0: H::Digest,
    nonce: Option<&[u8; 32]>,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof<H>,
    t: &mut dyn WordChannel,
    absorb_claims: bool,
    mut round0: Option<Round0<'_>>,
) -> Result<(), WhirError> {
    let words = statement_words::<H>(s, zk, absorb_claims, round0.is_some());
    let mut opened = OpenedIn { proof, root0, nonce, digs: vec![H::zero()] };
    // The check, reborrowed for this evaluation.
    let hook: Option<Round0<'_>> = match round0.as_mut() {
        Some(f) => Some(&mut **f),
        None => None,
    };
    let mut a = Arena::new(&words, claims, &mut opened, t, hook);
    // SAFETY: the compiled code calls back only the `wh_*` operations above, each with the address
    // `call` passes, and returns before `call` does.
    let tk = a.call(|cx| unsafe { wh_verify(cx, 0) });
    if a.class != 0 {
        return Err(error_of(a.class));
    }
    if a.failed || tk != a.token() {
        return Err(WhirError::Shape);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evm::KeccakChannel;
    use crate::merkle::{Keccak256, TurboShake400};
    use crate::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, Regime};
    use crate::verifier::{bind_statement, folded_values, verify_by_round_loop};
    use crate::{Commitment, WhirParams, commit_with, open, verify, verify_rounds_with_round0};
    use dsig_field::Transcript;
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::XofRng;
    use std::collections::BTreeSet;

    type Claims = Vec<(Vec<Ext5>, Ext5)>;

    /// An opening: what a verifier is given.
    #[derive(Clone)]
    struct Case<H: WhirHash> {
        params: WhirParams,
        commitment: Commitment<H>,
        claims: Claims,
        proof: WhirProof<H>,
    }

    /// The shipped plan of `2^n` values with `grind` bits on every query challenge.
    fn planned(n: usize, zk: bool, grind: usize) -> WhirParams {
        let p = crate::plans::plan(n, zk).unwrap();
        let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime: p.regime, target_bits: DEFAULT_TARGET_BITS, zk };
        WhirParams::with_plan_domains_grinding(cfg, p.log_domains.to_vec(), p.folds.to_vec(), grind).unwrap()
    }

    /// The opening the prover makes of `count` claims, the last `wrong` of them on a value the
    /// polynomial does not take.
    fn case<H: WhirHash, T: WordChannel>(params: WhirParams, count: usize, wrong: usize, seed: u8, channel: &dyn Fn() -> T) -> Case<H> {
        let n = params.num_vars();
        let mut rng = XofRng::from_seed([seed; 32]);
        let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
        let (commitment, state) = commit_with::<H>(&params, &evals, &mut rng);
        let mut claims: Claims = (0..count)
            .map(|_| {
                let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
                let v = mle_eval_base(&evals, &z);
                (z, v)
            })
            .collect();
        for c in claims.iter_mut().rev().take(wrong) {
            c.1 += Ext5::ONE;
        }
        let proof = open(&params, state, &claims, &mut channel()).unwrap();
        Case { params, commitment, claims, proof }
    }

    /// The verdict on `c` of the handwritten round loop ([`verify_by_round_loop`]) and of the
    /// crate's verifier, each from a fresh transcript.
    fn both<H: WhirHash, T: WordChannel>(c: &Case<H>, channel: &dyn Fn() -> T) -> (Result<(), WhirError>, Result<(), WhirError>) {
        (
            verify_by_round_loop(&c.params, &c.commitment, &c.claims, &c.proof, &mut channel()),
            verify(&c.params, &c.commitment, &c.claims, &c.proof, &mut channel()),
        )
    }

    fn transcript() -> Transcript {
        Transcript::new(b"dsig-whir/compiled")
    }

    /// The class of a verdict, without its round.
    fn class(r: &Result<(), WhirError>) -> &'static str {
        match r {
            Ok(()) => "ok",
            Err(WhirError::Encoding) => "encoding",
            Err(WhirError::Claims) => "claims",
            Err(WhirError::Shape) => "shape",
            Err(WhirError::Merkle { .. }) => "merkle",
            Err(WhirError::FinalFold) => "final-fold",
            Err(WhirError::FinalClaim) => "final-claim",
            Err(WhirError::ProofOfWork { .. }) => "pow",
            Err(WhirError::RowClaim) => "row-claim",
        }
    }

    /// One changed value or count of an opening; `false` when the opening has no such place.
    type Change<H> = (&'static str, Box<dyn Fn(&mut Case<H>) -> bool>);

    fn flip<D: AsRef<[u8]> + Copy, H: WhirHash<Digest = D>>(d: &mut D) {
        let mut bytes = d.as_ref().to_vec();
        bytes[3] ^= 0x10;
        *d = H::digest_from(&bytes);
    }

    /// Every single change the tests make, for each round `r` it applies to.
    fn changes<H: WhirHash>(rounds: usize) -> Vec<Change<H>> {
        let mut out: Vec<Change<H>> = vec![
            ("ood value", Box::new(|c| c.proof.ood.first_mut().map(|v| *v += Ext5::ONE).is_some())),
            ("ood count -", Box::new(|c| c.proof.ood.pop().is_some())),
            ("ood count +", Box::new(|c| { c.proof.ood.push(Ext5::ONE); true })),
            ("final coefficient", Box::new(|c| c.proof.final_poly.last_mut().map(|v| *v += Ext5::ONE).is_some())),
            ("final coefficient 0", Box::new(|c| c.proof.final_poly.first_mut().map(|v| *v += Ext5::ONE).is_some())),
            ("final count -", Box::new(|c| c.proof.final_poly.pop().is_some())),
            ("final count +", Box::new(|c| { c.proof.final_poly.push(Ext5::ZERO); true })),
            ("round count -", Box::new(|c| c.proof.rounds.pop().is_some())),
            ("round count +", Box::new(|c| { let r = c.proof.rounds[0].clone(); c.proof.rounds.push(r); true })),
            ("nonce count -", Box::new(|c| c.proof.pow_nonces.pop().is_some())),
            ("nonce count +", Box::new(|c| { c.proof.pow_nonces.push(0); true })),
            ("claim value", Box::new(|c| { c.claims[0].1 += Ext5::ONE; true })),
            ("claim coordinate", Box::new(|c| { c.claims[0].0[1] += Ext5::ONE; true })),
            ("claim point length", Box::new(|c| c.claims[0].0.pop().is_some())),
            ("claim count -", Box::new(|c| c.claims.pop().is_some())),
            ("claim count +", Box::new(|c| { let x = c.claims[0].clone(); c.claims.push(x); true })),
            ("no claims", Box::new(|c| { c.claims.clear(); true })),
            ("commitment root", Box::new(|c| { flip::<_, H>(&mut c.commitment.root); true })),
            ("commitment nonce", Box::new(|c| c.commitment.tree_nonce.as_mut().map(|n| n[0] ^= 1).is_some())),
            ("commitment nonce dropped", Box::new(|c| c.commitment.tree_nonce.take().is_some())),
        ];
        for r in 0..rounds {
            out.extend::<Vec<Change<H>>>(vec![
                ("sum-check c0", Box::new(move |c| c.proof.rounds[r].sumcheck.first_mut().map(|m| m[0] += Ext5::ONE).is_some())),
                ("sum-check c2", Box::new(move |c| c.proof.rounds[r].sumcheck.last_mut().map(|m| m[1] += Ext5::ONE).is_some())),
                ("sum-check count -", Box::new(move |c| c.proof.rounds[r].sumcheck.pop().is_some())),
                ("sum-check count +", Box::new(move |c| { c.proof.rounds[r].sumcheck.push([Ext5::ZERO; 2]); true })),
                ("mask claim", Box::new(move |c| c.proof.rounds[r].mask_claim.as_mut().map(|m| *m += Ext5::ONE).is_some())),
                ("mask claim dropped", Box::new(move |c| c.proof.rounds[r].mask_claim.take().is_some())),
                ("mask claim added", Box::new(move |c| c.proof.rounds[r].mask_claim.replace(Ext5::ONE).is_none())),
                ("next root", Box::new(move |c| c.proof.rounds[r].next_root.as_mut().map(flip::<_, H>).is_some())),
                ("next root dropped", Box::new(move |c| c.proof.rounds[r].next_root.take().is_some())),
                ("next root added", Box::new(move |c| c.proof.rounds[r].next_root.replace(H::zero()).is_none())),
                ("next ood value", Box::new(move |c| c.proof.rounds[r].next_ood.first_mut().map(|v| *v += Ext5::ONE).is_some())),
                ("next ood count -", Box::new(move |c| c.proof.rounds[r].next_ood.pop().is_some())),
                ("next ood count +", Box::new(move |c| { c.proof.rounds[r].next_ood.push(Ext5::ZERO); true })),
                ("leaf base value", Box::new(move |c| c.proof.rounds[r].opening.base.first_mut().map(|v| *v += Fp::ONE).is_some())),
                ("leaf base value last", Box::new(move |c| c.proof.rounds[r].opening.base.last_mut().map(|v| *v += Fp::ONE).is_some())),
                ("leaf base count -", Box::new(move |c| c.proof.rounds[r].opening.base.pop().is_some())),
                ("leaf base count +", Box::new(move |c| { c.proof.rounds[r].opening.base.push(Fp::ZERO); true })),
                ("leaf ext value", Box::new(move |c| c.proof.rounds[r].opening.ext.first_mut().map(|v| *v += Ext5::ONE).is_some())),
                ("leaf ext value last", Box::new(move |c| c.proof.rounds[r].opening.ext.last_mut().map(|v| *v += Ext5::ONE).is_some())),
                ("leaf ext count -", Box::new(move |c| c.proof.rounds[r].opening.ext.pop().is_some())),
                ("leaf ext count +", Box::new(move |c| { c.proof.rounds[r].opening.ext.push(Ext5::ZERO); true })),
                ("salt", Box::new(move |c| c.proof.rounds[r].opening.salts.first_mut().map(|s| s[5] ^= 1).is_some())),
                ("salt count -", Box::new(move |c| c.proof.rounds[r].opening.salts.pop().is_some())),
                ("salt count +", Box::new(move |c| { c.proof.rounds[r].opening.salts.push([0; 32]); true })),
                ("sibling", Box::new(move |c| c.proof.rounds[r].opening.siblings.first_mut().map(flip::<_, H>).is_some())),
                ("sibling last", Box::new(move |c| c.proof.rounds[r].opening.siblings.last_mut().map(flip::<_, H>).is_some())),
                ("sibling count -", Box::new(move |c| c.proof.rounds[r].opening.siblings.pop().is_some())),
                ("sibling count +", Box::new(move |c| { c.proof.rounds[r].opening.siblings.push(H::zero()); true })),
                ("nonce", Box::new(move |c| c.proof.pow_nonces.get_mut(r).map(|n| *n ^= 1).is_some())),
            ]);
        }
        out
    }

    /// Both verifiers accept `c`, and return the same verdict on `c` with each single change;
    /// the classes of those verdicts.
    fn agree<H: WhirHash, T: WordChannel>(label: &str, c: &Case<H>, channel: &dyn Fn() -> T) -> BTreeSet<&'static str> {
        assert_eq!(both(c, channel), (Ok(()), Ok(())), "{label}");
        let mut classes = BTreeSet::new();
        for (name, change) in changes::<H>(c.proof.rounds.len()) {
            let mut changed = c.clone();
            if !change(&mut changed) {
                continue;
            }
            let (rust, lean) = both(&changed, channel);
            assert_eq!(rust, lean, "{label}: {name}");
            assert!(rust.is_err(), "{label}: {name} is accepted");
            classes.insert(class(&rust));
        }
        classes
    }

    /// Each operation, called as the compiled code calls it but outside its terms, marks the
    /// evaluation failed or reads the zero `WhirCModel` reads there; none panics, which across
    /// `extern "C"` would abort the process.
    #[test]
    fn operations_outside_their_terms_fail_the_evaluation() {
        const M: u64 = u64::MAX;
        let c = case::<TurboShake400, _>(planned(8, false, 0), 1, 0, 3, &transcript);
        let words = statement_words::<TurboShake400>(&c.params.schedule, false, false, false);
        // `f` on a fresh evaluation whose lists hold one entry each: its value, and the arena's class and failure.
        let run = |words: &[u64], f: &dyn Fn(u64, u64) -> u64| {
            let mut opened = OpenedIn { proof: &c.proof, root0: c.commitment.root, nonce: None, digs: vec![TurboShake400::zero()] };
            let mut t = transcript();
            let mut a = Arena::new(words, &c.claims, &mut opened, &mut t, None);
            let tk = a.push(0, ONE_H);
            let tk = a.push_d(tk, 5, 0);
            let v = a.call(|cx| f(cx, tk));
            (v, a.class, a.failed, a.token())
        };
        // A refusal with class 0 refuses, as `WhirCModel.failM` has it, with class 1.
        assert_eq!(run(&words, &|cx, t| unsafe { wh_fail(cx, t, 0) }), (DEAD, 1, false, DEAD));
        assert_eq!(run(&words, &|cx, t| unsafe { wh_fail(cx, wh_fail(cx, t, 4), 0) }), (DEAD, 4, false, DEAD));

        let zero: [(&str, &dyn Fn(u64, u64) -> u64); 7] = [
            ("word", &|cx, _| unsafe { wh_word(cx, M) }),
            ("claim", &|cx, _| unsafe { wh_claim(cx, 1, M) | wh_claim(cx, M, 0) }),
            ("cpt", &|cx, _| unsafe { wh_cpt(cx, M, 0) | wh_cpt(cx, 0, M) }),
            ("cval", &|cx, _| unsafe { wh_cval(cx, M) }),
            ("pext", &|cx, _| (0..8).fold(0, |acc, k| acc | unsafe { wh_pext(cx, k, 0, M) | wh_pext(cx, k.max(2), M, 0) })),
            ("pword", &|cx, _| (0..4).fold(0, |acc, k| acc | unsafe { wh_pword(cx, k.max(1), M, 0) | wh_pword(cx, 2, 0, M) })),
            ("finv", &|cx, _| unsafe { wh_finv(cx, 0) | wh_finv(cx, dsig_field::fp::P) }),
        ];
        for (name, f) in zero {
            let (v, class, failed, _) = run(&words, f);
            assert_eq!((v, class, failed), (0, 0, false), "{name}");
        }

        let mut zk = words.clone();
        (zk[1], zk[9]) = (1, M);
        let fails: [(&str, &[u64], &dyn Fn(u64, u64) -> u64); 20] = [
            ("push, stale token", &words, &|cx, _| unsafe { wh_push(cx, 0, ONE_H) }),
            ("push, no value", &words, &|cx, t| unsafe { wh_push(cx, t, M) }),
            ("push_w, stale token", &words, &|cx, _| unsafe { wh_push_w(cx, 0, 1) }),
            ("get, at the token", &words, &|cx, t| unsafe { wh_get(cx, t, 1) }),
            ("get, a token past the list", &words, &|cx, t| unsafe { wh_get(cx, t + 1, 0) }),
            ("get_w, at the token", &words, &|cx, t| unsafe { wh_get_w(cx, t, 1) }),
            ("get_d, a token past the list", &words, &|cx, t| unsafe { wh_get_d(cx, t + (1 << 32), 0) }),
            ("mul, no value", &words, &|cx, _| unsafe { wh_mul(cx, M, ONE_H) }),
            ("absorb, no label", &words, &|cx, t| unsafe { wh_absorb(cx, t, LABELS.len() as u64) }),
            ("absorb_root, no round", &words, &|cx, t| unsafe { wh_absorb_root(cx, t, M) }),
            ("draw_ext, stale token", &words, &|cx, _| unsafe { wh_draw_ext(cx, 0) }),
            ("leaf0, values past the opening", &words, &|cx, _| unsafe { wh_leaf0(cx, 0, M, 2) }),
            ("leaf0, count past the opening", &words, &|cx, _| unsafe { wh_leaf0(cx, 0, 0, M) }),
            ("leaf_ext, past the token", &words, &|cx, t| unsafe { wh_leaf_ext(cx, t, 1, M) }),
            ("node, no digest", &words, &|cx, _| unsafe { wh_node(cx, 0, M) }),
            ("sib, none", &words, &|cx, _| unsafe { wh_sib(cx, 0, M) }),
            ("root, no round", &words, &|cx, _| unsafe { wh_root(cx, M) }),
            ("dig_eq, no digest", &words, &|cx, _| unsafe { wh_dig_eq(cx, M, 0) }),
            ("round0, no check", &words, &|cx, t| unsafe { wh_round0(cx, t, 0, 1, 0) }),
            ("round0, challenges past the list", &zk, &|cx, t| unsafe { wh_round0(cx, t, 0, 1, 0) }),
        ];
        for (name, words, f) in fails {
            let (_, class, failed, _) = run(words, f);
            assert!(failed && class == 0, "{name}");
        }
    }

    #[test]
    fn compiled_verifier_decides_as_the_rust_verifier_without_zero_knowledge() {
        let mut classes = BTreeSet::new();
        for (n, grind, count) in [(8, 0, 1), (8, 5, 3), (12, 0, 2), (12, 6, 1), (16, 0, 1), (18, 4, 3)] {
            let c = case::<TurboShake400, _>(planned(n, false, grind), count, 0, n as u8, &transcript);
            classes.extend(agree(&format!("n={n} grind={grind} claims={count}"), &c, &transcript));
        }
        for want in ["claims", "shape", "merkle", "pow"] {
            assert!(classes.contains(want), "no change gave {want}: {classes:?}");
        }
    }

    #[test]
    fn compiled_verifier_decides_as_the_rust_verifier_in_zero_knowledge() {
        let mut classes = BTreeSet::new();
        for (n, grind, count) in [(8, 0, 1), (10, 5, 3), (12, 0, 2), (14, 6, 1), (17, 3, 2)] {
            let c = case::<TurboShake400, _>(planned(n, true, grind), count, 0, 40 + n as u8, &transcript);
            classes.extend(agree(&format!("zk n={n} grind={grind} claims={count}"), &c, &transcript));
        }
        for want in ["claims", "shape", "merkle", "pow"] {
            assert!(classes.contains(want), "no change gave {want}: {classes:?}");
        }
    }

    /// An opening of a claim the polynomial does not satisfy has every opening consistent and
    /// fails only the last check, in both verifiers.
    #[test]
    fn compiled_verifier_refuses_a_false_claim_at_the_final_claim() {
        for (n, zk, count) in [(8, false, 1), (12, false, 2), (16, false, 3), (10, true, 1), (14, true, 2)] {
            let c = case::<TurboShake400, _>(planned(n, zk, 4), count, 1, 80 + n as u8, &transcript);
            assert_eq!(both(&c, &transcript), (Err(WhirError::FinalClaim), Err(WhirError::FinalClaim)), "n={n} zk={zk}");
        }
    }

    /// With round `0`'s opening left to a caller's check, the verifier decides as with its own
    /// when the check is the same one, and returns the check's error or `Shape` for a wrong count.
    #[test]
    fn compiled_verifier_with_a_callers_round_zero_decides_as_its_own() {
        for (n, zk, grind) in [(8, false, 0), (12, false, 5), (9, true, 0), (14, true, 4)] {
            let c = case::<TurboShake400, _>(planned(n, zk, grind), 2, 0, 60 + n as u8, &transcript);
            let nonce = c.commitment.tree_nonce.as_ref();
            let run = |c: &Case<TurboShake400>, tweak: &dyn Fn(Vec<Ext5>) -> Result<Vec<Ext5>, WhirError>| {
                let mut t = transcript();
                bind_statement(&c.params, &c.commitment, &c.claims, &mut t)?;
                verify_rounds_with_round0(&c.params.schedule, c.params.zk(), c.commitment.root, &c.claims, &c.proof, &mut t,
                    |_, opening, queries, r, beta, root| tweak(folded_values(&c.params, 0, root, nonce, opening, queries, r, beta)?))
            };
            assert_eq!(run(&c, &|v| Ok(v)), Ok(()), "n={n} zk={zk}");
            assert_eq!(run(&c, &|mut v| { v.pop(); Ok(v) }), Err(WhirError::Shape), "n={n} zk={zk}");
            assert_eq!(run(&c, &|_| Err(WhirError::RowClaim)), Err(WhirError::RowClaim), "n={n} zk={zk}");
            for (name, change) in changes::<TurboShake400>(c.proof.rounds.len()) {
                let mut changed = c.clone();
                if !change(&mut changed) || changed.commitment.tree_nonce != c.commitment.tree_nonce {
                    continue;
                }
                let own = verify(&changed.params, &changed.commitment, &changed.claims, &changed.proof, &mut transcript());
                assert_eq!(run(&changed, &|v| Ok(v)), own, "n={n} zk={zk}: {name}");
            }
        }
    }

    /// The shipped schedules (16 bits of grinding), as `WhirParams::new` gives them.
    #[test]
    fn compiled_verifier_accepts_shipped_openings() {
        for (n, zk) in [(7, false), (9, true), (13, false), (15, true), (20, false), (20, true)] {
            let c = case::<TurboShake400, _>(WhirParams::new(n, zk).unwrap(), 2, 0, n as u8, &transcript);
            assert_eq!(both(&c, &transcript), (Ok(()), Ok(())), "n={n} zk={zk}");
        }
    }

    /// The `KECCAK256` hash mode on its channel: whole leaves in every round.
    #[test]
    fn compiled_verifier_decides_as_the_rust_verifier_in_the_keccak_mode() {
        let cfg = Config {
            num_vars: 10,
            fold: DEFAULT_FOLD,
            regime: Regime::JohnsonLinear,
            target_bits: crate::evm::EvmTier::Johnson106.config_target_bits(),
            zk: false,
        };
        let params = WhirParams::with_plan_domains_grinding(cfg, vec![16, 15], vec![4, 3], 8).unwrap();
        let c = case::<Keccak256, _>(params, 2, 0, 9, &KeccakChannel::evm);
        let classes = agree("keccak", &c, &KeccakChannel::evm);
        for want in ["claims", "shape", "merkle", "pow"] {
            assert!(classes.contains(want), "no change gave {want}: {classes:?}");
        }
    }
}
