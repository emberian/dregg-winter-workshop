//! The weight and correction of one recursion key at a lifted point, computed by the Lean
//! definition compiled to C (`dsig-v2/lean/Dsig/Sheetpan/KeyWeightC.lean`, linked by `build.rs`).
//!
//! The compiled code works on `u64` handles. This module supplies the operations it calls
//! (`sp_mul`, `sp_add`, constants, coordinate and equality-table reads, words of the encoded
//! key) over a per-thread arena of `BinExt` values that lives for one evaluation, and the
//! encoding of a registered key ([`encode`]) in the layout the Lean module's docstring fixes.
//! `PanZk.Zkvm.KeyWeightCSound` relates the compiled functions to `PanZk.Zkvm.KeyWeight`.
use crate::{structured::LaneRef, unified::UnifiedStepSpec};
use crate::fft_gkr::CodewordOrder;
use crate::transcript_tape::WitnessElemKind;
use dsig_binfield::{BinExt as E, GF2_64};
use dsig_slab::Layout;
use std::{cell::RefCell, collections::HashMap, sync::OnceLock};

unsafe extern "C" {
    fn sp_draws(nq: u64) -> u64;
    fn sp_weight(nq: u64) -> u64;
    fn sp_correction(nq: u64) -> u64;
}

/// Tables of `eq` up to this many variables; longer reads multiply two.
const EQ_BITS: u64 = 12;
/// Tables of ladder monomials over this many bits; wider reads multiply several.
const MONO_BITS: u64 = 8;

#[derive(Default)]
struct Arena {
    vals: Vec<E>,
    /// The point occupies handles `0 .. coords`.
    coords: usize,
    words: Vec<u64>,
    eq: HashMap<(u64, u64), u64>,
    mono: HashMap<(u64, u64), u64>,
}

thread_local! {
    static ARENA: RefCell<Arena> = RefCell::new(Arena::default());
}

impl Arena {
    fn push(&mut self, e: E) -> u64 {
        self.vals.push(e);
        (self.vals.len() - 1) as u64
    }
    fn coord(&self, i: u64) -> E {
        if (i as usize) < self.coords { self.vals[i as usize] } else { E::ZERO }
    }
    fn get(&self, h: u64) -> E {
        self.vals[h as usize]
    }
    /// `eq(x[b .. b + n], i)` on the low `n` bits of `i`.
    fn eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > EQ_BITS {
            let lo = self.eq(b, EQ_BITS, i);
            let hi = self.eq(b + EQ_BITS, n - EQ_BITS, i >> EQ_BITS);
            let v = self.get(lo) * self.get(hi);
            return self.push(v);
        }
        let start = match self.eq.get(&(b, n)) {
            Some(&t) => t,
            None => {
                let point: Vec<E> = (b..b + n).map(|u| self.coord(u)).collect();
                let t = self.vals.len() as u64;
                self.vals.extend(dsig_field::poly::eq_table(&point));
                self.eq.insert((b, n), t);
                t
            }
        };
        start + (i & ((1 << n) - 1))
    }
    /// The product of `x[b + u]` over the set bits `u < n` of `i`.
    fn mono(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > MONO_BITS {
            let lo = self.mono(b, MONO_BITS, i);
            let hi = self.mono(b + MONO_BITS, n - MONO_BITS, i >> MONO_BITS);
            let v = self.get(lo) * self.get(hi);
            return self.push(v);
        }
        let start = match self.mono.get(&(b, n)) {
            Some(&t) => t,
            None => {
                let mut table = vec![E::ONE; 1 << n];
                for u in 0..n as usize {
                    let x = self.coord(b + u as u64);
                    for j in 0..1usize << u {
                        table[j | 1 << u] = table[j] * x;
                    }
                }
                let t = self.vals.len() as u64;
                self.vals.extend(table);
                self.mono.insert((b, n), t);
                t
            }
        };
        start + (i & ((1 << n) - 1))
    }
}

fn with<R>(f: impl FnOnce(&mut Arena) -> R) -> R {
    ARENA.with(|a| f(&mut a.borrow_mut()))
}

/// `X^(2^t)` in `GF(2^64)`, `t < 64`.
fn x_frob(t: usize) -> GF2_64 {
    static TAB: OnceLock<[GF2_64; 64]> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = [GF2_64::ZERO; 64];
        let mut x = GF2_64(2);
        for v in &mut out {
            *v = x;
            x = x.square();
        }
        out
    })[t % 64]
}

/// `(Y^(2^f))^k`, `f < 320`, `k < 5`.
fn y_pow(f: usize, k: usize) -> E {
    static TAB: OnceLock<Vec<[E; 5]>> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut y = E::Y;
        (0..320)
            .map(|_| {
                let mut row = [E::ONE; 5];
                for k in 1..5 {
                    row[k] = row[k - 1] * y;
                }
                y = y.square();
                row
            })
            .collect()
    })[f % 320][k % 5]
}

#[unsafe(no_mangle)]
extern "C" fn sp_mul(a: u64, b: u64) -> u64 {
    with(|r| {
        let v = r.get(a) * r.get(b);
        r.push(v)
    })
}
#[unsafe(no_mangle)]
extern "C" fn sp_add(a: u64, b: u64) -> u64 {
    with(|r| {
        let v = r.get(a) ^ r.get(b);
        r.push(v)
    })
}
#[unsafe(no_mangle)]
extern "C" fn sp_gf(w: u64) -> u64 {
    with(|r| r.push(E::from_gf64(GF2_64(w))))
}
#[unsafe(no_mangle)]
extern "C" fn sp_ext(o: u64) -> u64 {
    with(|r| {
        let o = o as usize;
        let limb = |j: usize| GF2_64(r.words.get(o + j).copied().unwrap_or(0));
        let v = E(core::array::from_fn(limb));
        r.push(v)
    })
}
#[unsafe(no_mangle)]
extern "C" fn sp_xfrob(t: u64) -> u64 {
    with(|r| r.push(E::from_gf64(x_frob(t as usize))))
}
#[unsafe(no_mangle)]
extern "C" fn sp_ypow(f: u64, k: u64) -> u64 {
    with(|r| r.push(y_pow(f as usize, k as usize)))
}
#[unsafe(no_mangle)]
extern "C" fn sp_coord(i: u64) -> u64 {
    with(|r| if (i as usize) < r.coords { i } else { r.push(E::ZERO) })
}
#[unsafe(no_mangle)]
extern "C" fn sp_eq(b: u64, n: u64, i: u64) -> u64 {
    with(|r| r.eq(b, n, i))
}
#[unsafe(no_mangle)]
extern "C" fn sp_mono(b: u64, n: u64, i: u64) -> u64 {
    with(|r| r.mono(b, n, i))
}
#[unsafe(no_mangle)]
extern "C" fn sp_word(i: u64) -> u64 {
    with(|r| r.words.get(i as usize).copied().unwrap_or(0))
}

/// The ladders after the query coordinates: alpha (8), transcript (16), squeeze (16).
pub(crate) struct Ladders<'a> {
    pub alpha: &'a [E; 8],
    pub zeta: &'a [E; 16],
    pub squeeze: &'a [E; 16],
}

/// `[correction, weight]` of the encoded key at the query coordinates `coords` and the
/// ladders: `KeyWeight.Key.correction` and `Key.weight` at `Key.point`.
pub(crate) fn evaluate(key: &[u64], coords: &[E], ladders: Ladders<'_>) -> Result<[E; 2], String> {
    with(|r| {
        r.vals.clear();
        r.eq.clear();
        r.mono.clear();
        r.vals.extend_from_slice(coords);
        r.vals.extend_from_slice(ladders.alpha);
        r.vals.extend_from_slice(ladders.zeta);
        r.vals.extend_from_slice(ladders.squeeze);
        r.coords = r.vals.len();
        r.words.clear();
        r.words.extend_from_slice(key);
    });
    let nq = coords.len() as u64;
    // SAFETY: the exports read and write only the arena through the operations above; the
    // arena is not borrowed across the calls.
    let (ok, c, w) = unsafe { (sp_draws(nq), sp_correction(nq), sp_weight(nq)) };
    if ok != 1 {
        return Err("the query draws a different number of coordinates".into());
    }
    Ok(with(|r| [r.get(c), r.get(w)]))
}

/// A lane reference as tag, sign, magnitude.
fn lane(out: &mut Vec<u64>, l: LaneRef) {
    let signed = |tag: u64, d: i32| [tag, (d < 0) as u64, d.unsigned_abs() as u64];
    out.extend(match l {
        LaneRef::Same => [0, 0, 0],
        LaneRef::Shift(d) => signed(1, d),
        LaneRef::Child(d) => signed(2, d),
        LaneRef::Stride4(d) => signed(3, d),
        LaneRef::Fixed(f) => [4, 0, f as u64],
    });
}

/// Records of fixed size, appended after the header; each returns its own words, and
/// `lists` the variable parts it points to.
struct Enc {
    out: Vec<u64>,
}

impl Enc {
    /// Reserve `n` words and return their offset.
    fn alloc(&mut self, n: usize) -> usize {
        let at = self.out.len();
        self.out.resize(at + n, 0);
        at
    }
    /// Write `count, offset` at `at` for `n` records of `size` words filled by `fill`.
    fn list<T>(&mut self, at: usize, items: &[T], size: usize, mut fill: impl FnMut(&mut Self, usize, &T)) {
        let base = self.alloc(items.len() * size);
        self.out[at] = items.len() as u64;
        self.out[at + 1] = base as u64;
        for (i, item) in items.iter().enumerate() {
            fill(self, base + size * i, item);
        }
    }
    fn set(&mut self, at: usize, ws: &[u64]) {
        self.out[at..at + ws.len()].copy_from_slice(ws);
    }
}

/// The encoding `KeyWeightC` reads of a registered key: the layout and the spec, with the FFT,
/// transcript and squeeze schedules present and no lookup or ring Frobenius schedule.
pub(crate) fn encode(layout: &Layout, spec: &UnifiedStepSpec) -> Result<Vec<u64>, String> {
    if spec.bshout.is_some() || spec.ring_frob.is_some() {
        return Err("a lifted key has no lookup or ring Frobenius schedule".into());
    }
    let (Some(fft), Some(tr), Some(sq)) = (&spec.fft_gkr, &spec.transcript, &spec.squeeze) else {
        return Err("a lifted key has FFT, transcript and squeeze schedules".into());
    };
    let mut e = Enc { out: vec![0; 43] };
    e.out[0] = layout.bit_vars() as u64;
    e.list(1, layout.segments(), 2, |e, at, s| e.set(at, &[s.vars as u64, s.offset as u64]));
    e.list(3, &spec.word_regions, 6, |e, at, r| {
        e.set(at, &[r.seg.0 as u64, r.lane_vars as u64, r.word_vars as u64, r.min_row_vars as u64]);
        e.list(at + 4, &r.rows, 18, |e, at, row| {
            e.set(at, &[row.active_start as u64, row.active_count as u64]);
            for (k, side) in [&row.a, &row.b, &row.c].into_iter().enumerate() {
                let s = at + 2 + 3 * k;
                e.out[s + 2] = side.constant;
                e.list(s, &side.terms, 5, |e, at, t| {
                    let mut w = vec![t.word_idx as u64, t.op.pack() as u64];
                    lane(&mut w, t.lane_ref);
                    e.set(at, &w);
                });
            }
            if let Some(bc) = row.b_cross {
                e.set(at + 11, &[
                    1,
                    bc.seg.0 as u64,
                    bc.word_idx as u64,
                    bc.word_vars as u64,
                    bc.lane_vars as u64,
                    bc.lane_base as u64,
                    bc.op.pack() as u64,
                ]);
            }
        });
    });
    e.list(5, &spec.binext_regions, 10, |e, at, r| {
        let end = (r.tail_lane_end != usize::MAX) as u64;
        e.set(at, &[
            r.seg.0 as u64,
            r.lane_vars as u64,
            r.slot_vars as u64,
            r.packed_gf64_slots,
            r.min_row_vars as u64,
            r.tail_lane_start as u64,
            end,
            if end == 1 { r.tail_lane_end as u64 } else { 0 },
        ]);
        e.list(at + 8, &r.rows, 23, |e, at, row| {
            e.set(at, &[row.active_start as u64, row.active_count as u64]);
            for (k, side) in [&row.a, &row.b, &row.c].into_iter().enumerate() {
                let s = at + 2 + 7 * k;
                e.set(s + 2, &side.constant.0.map(|g| g.0));
                e.list(s, &side.terms, 7, |e, at, t| {
                    let mut w = vec![t.slot as u64, t.frob as u64];
                    lane(&mut w, t.lane_ref);
                    w.extend([t.gf64_word.is_some() as u64, t.gf64_word.unwrap_or(0) as u64]);
                    e.set(at, &w);
                });
            }
        });
    });
    e.list(7, &spec.link_ranges, 9, |e, at, r| {
        e.set(at, &[
            r.src_seg.0 as u64,
            r.src_word_base as u64,
            r.src_stride_log as u64,
            r.dst_seg.0 as u64,
            r.dst_word_base as u64,
            r.dst_stride_log as u64,
            r.count as u64,
        ]);
        e.list(at + 7, &r.word_pairs, 2, |e, at, &(s, d)| e.set(at, &[s as u64, d as u64]));
    });
    e.list(9, &spec.link_triples, 12, |e, at, r| {
        e.set(at, &[
            r.a_seg.0 as u64,
            r.a_word_base as u64,
            r.a_stride_log as u64,
            r.b_seg.0 as u64,
            r.b_word_base as u64,
            r.b_stride_log as u64,
            r.c_seg.0 as u64,
            r.c_word_base as u64,
            r.c_stride_log as u64,
            r.count as u64,
        ]);
        e.list(at + 10, &r.word_triples, 3, |e, at, &(a, b, c)| e.set(at, &[a as u64, b as u64, c as u64]));
    });
    e.list(11, &spec.dynamic_positions, 1, |e, at, &p| e.out[at] = p as u64);
    e.set(13, &spec.min_link_dims.map(|m| m as u64));
    e.set(16, &[
        (fft.order == CodewordOrder::Tuple) as u64,
        fft.final_vars as u64,
        fft.log_inv_rate as u64,
        fft.batch_vars as u64,
        fft.cw_seg.0 as u64,
        fft.coeffs_seg.0 as u64,
        fft.coeffs_sub as u64,
    ]);
    e.set(23, &[tr.keccak_seg.0 as u64, tr.t_calls as u64]);
    e.list(25, &tr.pad_runs, 4, |e, at, r| {
        e.set(at, &[r.p_start as u64, r.p_stride as u64, r.count as u64, r.k_words as u64]);
    });
    e.list(27, &tr.const_runs, 3, |e, at, (base, ws)| {
        e.out[at] = *base as u64;
        e.list(at + 1, ws, 1, |e, at, &w| e.out[at] = w);
    });
    if let Some(t) = &tr.const_words_table {
        e.set(29, &[1, t.seg.0 as u64, t.base_word as u64]);
        e.list(32, &t.entries, 4, |e, at, en| {
            e.set(at, &[en.word_offset as u64, en.word_len as u64]);
            e.list(at + 2, &en.occurrences, 3, |e, at, &(s, st, c)| e.set(at, &[s as u64, st as u64, c as u64]));
        });
    }
    e.list(34, &tr.witness_spans, 8, |e, at, s| {
        let (slots, elems) = match s.elem_kind {
            WitnessElemKind::RawWords { num_words } => (0, num_words),
            WitnessElemKind::BinExtSlots { num_exts } => (1, num_exts),
        };
        e.set(at, &[
            s.stream_word_offset as u64,
            s.seg.0 as u64,
            s.base_word as u64,
            s.stride_words as u64,
            s.count as u64,
            s.stream_word_stride as u64,
            slots,
            elems as u64,
        ]);
    });
    e.list(36, &tr.restarts, 1, |e, at, &p| e.out[at] = p as u64);
    e.out[38] = sq.keccak_seg.0 as u64;
    e.list(39, &sq.call_runs, 5, |e, at, r| {
        e.set(at, &[
            r.p_start as u64,
            r.p_stride as u64,
            r.count as u64,
            r.used_words as u64,
            r.sqz_word_offset as u64,
        ]);
    });
    e.list(41, &sq.dst_spans, 7, |e, at, d| {
        e.set(at, &[
            d.sqz_word_offset as u64,
            d.sqz_word_stride as u64,
            d.seg.0 as u64,
            d.base_word as u64,
            d.stride_words as u64,
            d.count as u64,
            d.elem_words as u64,
        ]);
    });
    Ok(e.out)
}
