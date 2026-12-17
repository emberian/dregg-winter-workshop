//! Transcript and gate helpers of the in-circuit lookup verifier
//! ([`super::tuple_lookup`]): slot reads and writes of extension values, a
//! recording tape that absorbs messages and binds squeezed challenges, and
//! fixed-slot scalar gates.

use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use dsig_binfield::BinExt as E;
use dsig_slab::SegId;

pub(super) fn read(w: &[u64], slot: usize) -> E {
    Region::read_slot(w, 0, slot, 0)
}
pub(super) fn put(w: &mut [u64], slot: usize, value: E) {
    Region::write_slot(w, 0, slot, 0, value)
}
pub(super) fn at(id: usize) -> L {
    L::zero().with_term(T::fixed((id % 64) as u32, 0, (id / 64) as u32))
}
pub(super) fn one() -> L {
    L::constant(E::ONE)
}

pub(super) struct Tape<'a> {
    pub(super) seg: SegId,
    pub(super) rec: &'a mut TranscriptRecorder,
    pub(super) dst: &'a mut Vec<SqueezeDstSpan>,
    pub(super) w: &'a mut [u64],
}
impl Tape<'_> {
    pub(super) fn send(&mut self, id: usize, vs: &[E]) {
        self.rec.absorb_witness_exts(self.seg, id * 8, vs);
        for (j, &x) in vs.iter().enumerate() {
            put(self.w, id + j, x);
        }
    }
    pub(super) fn draw(&mut self, id: usize) -> E {
        self.dst.push(SqueezeDstSpan {
            sqz_word_offset: self.rec.squeezed_words(),
            sqz_word_stride: 0,
            seg: self.seg,
            base_word: id * 8,
            stride_words: 0,
            count: 1,
            elem_words: 5,
        });
        let v = self.rec.challenge_ext().0;
        put(self.w, id, v);
        v
    }
    pub(super) fn rounds(&mut self, msgs: &[Vec<E>], slot: impl Fn(usize) -> usize) -> Vec<E> {
        msgs.iter()
            .enumerate()
            .map(|(i, msg)| {
                let r = slot(i);
                self.send(r - msg.len(), msg);
                self.draw(r)
            })
            .collect()
    }
}

pub(super) fn execute(reg: &Region, w: &mut [u64], lane: usize) {
    for row in &reg.rows {
        if row.c.terms.is_empty() {
            continue;
        }
        let [to] = row.c.terms.as_slice() else {
            unreachable!()
        };
        let dst = to.lane_ref.resolve(lane);
        let eval = |v: &L| Region::eval_lin_words(v, w, 6, lane);
        let value = eval(&row.a) * eval(&row.b);
        put(w, dst * 64 + to.slot as usize, value);
    }
}

// Fixed-slot scalar gates for the four end checks.
pub(super) struct Gates<'a> {
    pub(super) reg: &'a mut Region,
    pub(super) next: usize,
}
impl Gates<'_> {
    pub(super) fn mul(&mut self, a: L, b: L) -> L {
        let out = at(self.next);
        self.next += 1;
        self.reg.push_mul(0, 1, a, b, out.clone());
        out
    }
    pub(super) fn check(&mut self, id: usize, rhs: L) {
        self.reg
            .push_mul(0, 1, at(id).xor_with(&rhs), one(), L::zero());
    }
    pub(super) fn eq(
        &mut self,
        n: usize,
        a: impl Fn(usize) -> usize,
        b: impl Fn(usize) -> usize,
    ) -> L {
        (0..n).fold(one(), |p, i| {
            self.mul(p, at(a(i)).xor_with(&at(b(i))).with_const(E::ONE))
        })
    }
    pub(super) fn table(&mut self, n: usize, id: impl Fn(usize) -> usize) -> Vec<L> {
        let mut eq = vec![one()];
        for j in 0..n {
            for i in 0..eq.len() {
                let hi = self.mul(eq[i].clone(), at(id(j)));
                eq[i] = eq[i].xor_with(&hi);
                eq.push(hi);
            }
        }
        eq
    }
}
