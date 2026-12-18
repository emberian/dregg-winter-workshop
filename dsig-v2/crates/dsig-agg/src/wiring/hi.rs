//! The prover's `hi` rounds: the sumcheck of `sum_hi sum_g X_g(hi) U_g(hi)` over the
//! `(instance, side)` coordinates, without the `2^(n+1) x G` tables of `X` and `U`.
//!
//! Round `j + 1` reads the level-`j` rows: row `h` of a side is `sum_b eq(r_1..r_j, b) V(h 2^j + b)`
//! for `V` in `X, U` (the tables folded at the first `j` challenges, `b < 2^j`). The levels up to
//! [`STORED_LEVEL`] are formed from the committed table itself. `U_g(hi) = <Y_g, T(hi, .)>` is a
//! sum of nibble lookups over the bytes of family `g`, so a folded row is the same sum over the
//! block's rows in lookup tables scaled by `eq(r, b)`. `X` is `eq(s_hi, .)` on the lane families
//! of a permutation (on its input row, and on the previous output row when it continues a
//! sponge), plus the digest weights on output rows. Level [`STORED_LEVEL`] is kept, and each
//! later level is its fold.
//!
//! The first `n` rounds pair rows of one side, so a side's rows carry only the families with
//! `X` on that side: every lane family on the input side; on the output side the digest families
//! and the lane families of continued sponges. The last round pairs the two sides and needs every
//! family's `U` on both, which is `<Y_g, A_s>` for `A_s = sum_p eq(r_1..r_n, p) T(s, p, .)`; the
//! same `A_s` give `T~(r_hi, .)` for the `lo` rounds.
//!
//! `X` is zero past the statement's permutations, so a round sums only the pairs below them.
//! From some row `tail` on, each side of the table repeats one state (the zero padding of a
//! batch), and a fold of copies of one row is that row (`sum_b eq(r, b) = 1`): those rows are
//! never formed; a pair that reaches them reads the tail state's `U` and a zero `X`.

use super::*;
use crate::stages::Stages;
use dsig_binfield::ext::{fold_pair_slice, pair_dot_diff};
use std::ops::Range;
use std::sync::Mutex;

/// The first level whose rows are stored; the levels below it are formed from the table.
const STORED_LEVEL: usize = 1;

/// Pairs per task when forming rows from the table, and when reading or folding stored rows.
const MIN_FORMED_PAIRS: usize = 16;
const MIN_STORED_PAIRS: usize = 256;

/// No local index: the family has no `X` on the side.
const ABSENT: u32 = u32::MAX;

/// The rows of one side at one level, each `[x | u]` over the side's families; rows past `rows`
/// are the side's tail row.
struct Level {
    rows: usize,
    data: Vec<BinExt>,
}

/// The lookup tables of one level formed from the table: for each `b < 2^j`, the nibble tables of
/// the lane families' bytes and of a digest lane's bytes, scaled by `e[b] = eq(r_1..r_j, b)`.
struct LevelTables {
    span: usize,
    e: Vec<BinExt>,
    /// `lane[b 2 STATE_BYTES + 2c + h]`: byte `c`, nibble `h` (the layout of `Tables::nibble_lut`).
    lane: Vec<[BinExt; 16]>,
    /// `digest[16 b + 2k + h]`: byte `k` of a digest lane, nibble `h`.
    digest: Vec<[BinExt; 16]>,
}

/// The families with `X` on one side: lane families first, then digest lanes, each ascending.
struct Side {
    /// The local index of each family, or [`ABSENT`].
    local: Vec<u32>,
    /// Local lane families, and all local families.
    lanes: usize,
    g: usize,
    /// The digest lanes of the local digest families.
    digests: Vec<usize>,
    /// The bytes some local lane family reads, per lane (bit `k`: byte `k` of the lane).
    need: [u8; LANES],
    /// The state bytes of local lane family `f`: `bytes[first[f]..first[f + 1]]`.
    bytes: Vec<u8>,
    first: Vec<u32>,
    /// The tail row as a level row: `X = 0`, `U` of the side's last state.
    pad: Vec<BinExt>,
}

pub(super) struct HiProver<'a> {
    layout: &'a Layout,
    tab: &'a Tables,
    words: &'a [u64],
    instances: usize,
    perms: usize,
    /// Rows `tail..instances` of each side repeat the side's last row; `tail >= perms`.
    tail: usize,
    sides: [Side; 2],
    /// `X` of the digest families on output rows `0..perms`, `perms x D`.
    xd: Vec<BinExt>,
    /// The digest lanes' nibble tables (`eq_lo6` weights): `digest_nib[2k + h]`.
    digest_nib: Vec<[BinExt; 16]>,
}

#[inline]
fn xor2(a: [BinExt; 2], b: [BinExt; 2]) -> [BinExt; 2] {
    [a[0] ^ b[0], a[1] ^ b[1]]
}

/// `f` over contiguous ranges tiling `0..n` (at least `min` each, in parallel), XORed.
fn par_xor(n: usize, min: usize, f: impl Fn(Range<usize>) -> [BinExt; 2] + Sync) -> [BinExt; 2] {
    let chunk = n.div_ceil(4 * par::threads()).max(min).max(1);
    par::fold_range(n.div_ceil(chunk), 1, || [BinExt::ZERO; 2], |acc, k| xor2(acc, f(k * chunk..((k + 1) * chunk).min(n))), xor2)
}

/// The first row of side `s` from which every row equals the side's last.
fn tail_start(words: &[u64], instances: usize, s: usize) -> usize {
    let row = |p: usize| &words[(s * instances + p) * WORDS_PER_STATE..][..WORDS_PER_STATE];
    let last = row(instances - 1);
    const CHUNK: usize = 4096;
    par::map_range(instances.div_ceil(CHUNK), 1, |k| {
        let lo = k * CHUNK;
        (lo..(lo + CHUNK).min(instances)).rev().find(|&p| row(p) != last).map_or(0, |p| p + 1)
    })
    .into_iter()
    .max()
    .unwrap_or(0)
}

/// The bytes of each lane family, `bytes[first[f]..first[f + 1]]`, for the families `fams`.
fn family_bytes(layout: &Layout, fams: &[usize]) -> (Vec<u8>, Vec<u32>, [u8; LANES]) {
    let mut need = [0u8; LANES];
    let mut bytes = Vec::new();
    let mut first = vec![0u32];
    for &f in fams {
        for &(lane, m) in &layout.lane_families[f].lanes {
            need[lane as usize] |= m;
            bytes.extend((0..8).filter(|k| m >> k & 1 == 1).map(|k| (8 * lane as usize + k) as u8));
        }
        first.push(bytes.len() as u32);
    }
    (bytes, first, need)
}

impl Side {
    fn new(layout: &Layout, lane_fams: Vec<usize>, digests: Vec<usize>) -> Self {
        let lanes = layout.lane_families.len();
        let mut local = vec![ABSENT; layout.families()];
        let order: Vec<usize> = lane_fams.iter().copied().chain(digests.iter().map(|&l| lanes + l)).collect();
        for (i, &f) in order.iter().enumerate() {
            local[f] = i as u32;
        }
        let (bytes, first, need) = family_bytes(layout, &lane_fams);
        Side { local, lanes: lane_fams.len(), g: lane_fams.len() + digests.len(), digests, need, bytes, first, pad: Vec::new() }
    }
}

impl<'a> HiProver<'a> {
    pub(super) fn new(layout: &'a Layout, tab: &'a Tables, words: &'a [u64], instances: usize) -> Self {
        let d = layout.digest.len();
        let perms = layout.perms();
        let tm = &layout.templates;
        let mut xd = par::fill_vec(perms * d, BinExt::ZERO, 1 << 14, |_, _| {});
        for (l, fam) in layout.digest.iter().enumerate() {
            let weights = par::map_range(fam.copies.len(), 4096, |i| {
                let (dp, dl, _) = fam.copies[i];
                tab.eq_hi[dp as usize] * tab.eq_lane[dl as usize]
            });
            for (&(_, _, sp), w) in fam.copies.iter().zip(weights) {
                xd[sp as usize * d + l] ^= w;
            }
            for &p in &fam.expects {
                let hi = instances + p as usize;
                xd[p as usize * d + l] ^= tab.eq_hi[hi] * tab.eq_lane[l];
            }
        }
        // Input rows: every lane family. Output rows: the lane families of continued sponges and
        // the digest lanes that are copied or expected.
        let mut chained = vec![false; layout.lane_families.len()];
        for t in 0..tm.count() {
            if tm.chain[t] {
                tm.families(t as u32).iter().for_each(|&f| chained[f as usize] = true);
            }
        }
        let sides = [
            Side::new(layout, (0..layout.lane_families.len()).collect(), Vec::new()),
            Side::new(
                layout,
                (0..chained.len()).filter(|&f| chained[f]).collect(),
                (0..d).filter(|&l| !layout.digest[l].copies.is_empty() || !layout.digest[l].expects.is_empty()).collect(),
            ),
        ];
        let tail = tail_start(words, instances, 0).max(tail_start(words, instances, 1)).max(perms).max(1);
        let digest_nib = (0..16).map(|i| subset_lut(&tab.eq_lo6[4 * i..4 * i + 4])).collect();
        let mut me = HiProver { layout, tab, words, instances, perms, tail, sides, xd, digest_nib };
        let lt = me.level_tables(&[]);
        let mut scratch = me.scratch();
        let pads = [0, 1].map(|s| {
            let g = me.sides[s].g;
            let mut row = vec![BinExt::ZERO; 2 * g];
            me.form_row(&lt, s, instances - 1, &mut row, &mut scratch);
            row[..g].fill(BinExt::ZERO);
            row
        });
        for (side, pad) in me.sides.iter_mut().zip(pads) {
            side.pad = pad;
        }
        me
    }

    /// The per-byte accumulators of [`Self::form_row`]: the lane families' state bytes, then the
    /// digest lanes' bytes.
    fn scratch(&self) -> Vec<BinExt> {
        vec![BinExt::ZERO; STATE_BYTES + DIGEST_BYTES]
    }

    fn level_tables(&self, r: &[BinExt]) -> LevelTables {
        let e = eq_table(r);
        let scaled = |base: &[[BinExt; 16]]| -> Vec<[BinExt; 16]> {
            if r.is_empty() {
                return base.to_vec();
            }
            e.iter().flat_map(|&eb| base.iter().map(move |t| t.map(|v| eb * v))).collect()
        };
        LevelTables { span: e.len(), lane: scaled(&self.tab.nibble_lut), digest: scaled(&self.digest_nib), e }
    }

    /// Row `h` of side `s` at the level of `lt`, as `[x | u]` over the side's families, formed
    /// from the table.
    fn form_row(&self, lt: &LevelTables, s: usize, h: usize, out: &mut [BinExt], scratch: &mut [BinExt]) {
        let side = &self.sides[s];
        let (x, u) = out.split_at_mut(side.g);
        let (v, vd) = scratch.split_at_mut(STATE_BYTES);
        x.fill(BinExt::ZERO);
        v.fill(BinExt::ZERO);
        vd.fill(BinExt::ZERO);
        let d = self.layout.digest.len();
        let tm = &self.layout.templates;
        let eq_hi = &self.tab.eq_hi;
        for b in 0..lt.span {
            let row = h * lt.span + b;
            let w = &self.words[(s * self.instances + row) * WORDS_PER_STATE..][..LANES];
            let nib = &lt.lane[b * 2 * STATE_BYTES..][..2 * STATE_BYTES];
            for (lane, (&need, &word)) in side.need.iter().zip(w).enumerate() {
                if need == 0 || word == 0 {
                    continue;
                }
                for k in 0..8 {
                    if need >> k & 1 == 1 {
                        let c = 8 * lane + k;
                        v[c] ^= nibble_at(nib, c, (word >> (8 * k)) as u8);
                    }
                }
            }
            let dnib = &lt.digest[16 * b..][..16];
            for &l in &side.digests {
                let word = w[l];
                if word != 0 {
                    for k in 0..8 {
                        vd[8 * l + k] ^= nibble_at(dnib, k, (word >> (8 * k)) as u8);
                    }
                }
            }
            if row >= self.perms {
                continue;
            }
            let scale = |c: BinExt| if lt.span == 1 { c } else { lt.e[b] * c };
            if s == 0 {
                let c = scale(eq_hi[row]);
                for &f in tm.of_perm(row).0 {
                    x[side.local[f as usize] as usize] ^= c;
                }
                continue;
            }
            if row + 1 < self.perms {
                let (fams, chain) = tm.of_perm(row + 1);
                if chain {
                    let c = scale(eq_hi[row + 1]);
                    for &f in fams {
                        x[side.local[f as usize] as usize] ^= c;
                    }
                }
            }
            for (i, &l) in side.digests.iter().enumerate() {
                let xv = self.xd[row * d + l];
                if xv != BinExt::ZERO {
                    x[side.lanes + i] ^= scale(xv);
                }
            }
        }
        for (f, uf) in u[..side.lanes].iter_mut().enumerate() {
            let bytes = &side.bytes[side.first[f] as usize..side.first[f + 1] as usize];
            *uf = bytes.iter().fold(BinExt::ZERO, |a, &c| a ^ v[c as usize]);
        }
        for (ul, &l) in u[side.lanes..].iter_mut().zip(&side.digests) {
            *ul = vd[8 * l..8 * l + 8].iter().fold(BinExt::ZERO, |a, &y| a ^ y);
        }
    }

    /// Rows kept of a side at level `j`: through the last pair that reaches below `tail`.
    fn stored_rows(&self, j: usize) -> usize {
        let logical = self.instances >> j;
        if logical == 1 { 1 } else { logical.min(2 * self.tail.div_ceil(2 << j)) }
    }

    /// Pairs of a side at level `j` with a nonzero `X`.
    fn active_pairs(&self, j: usize) -> usize {
        self.perms.div_ceil(2 << j)
    }

    #[inline]
    fn row<'b>(&'b self, lv: &'b Level, s: usize, i: usize) -> &'b [BinExt] {
        let w = 2 * self.sides[s].g;
        if i < lv.rows { &lv.data[i * w..(i + 1) * w] } else { &self.sides[s].pad }
    }

    /// `(<x_a, u_a>, <x_a + x_b, u_a + u_b>)` of two level rows of side `s`.
    #[inline]
    fn pair(&self, s: usize, a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        let g = self.sides[s].g;
        pair_dot_diff(&a[..g], &b[..g], &a[g..], &b[g..])
    }

    /// Round `j + 1`'s `(c0, c2)` from the level-`j` rows (`j = r.len() < n`) formed from the
    /// table; with `store`, the level's rows.
    fn formed(&self, r: &[BinExt], store: bool) -> ([BinExt; 2], Option<[Level; 2]>) {
        let j = r.len();
        let lt = self.level_tables(r);
        let active = self.active_pairs(j);
        if !store {
            let c = [0, 1].map(|s| {
                let w = 2 * self.sides[s].g;
                par_xor(active, MIN_FORMED_PAIRS, |range| {
                    let mut scratch = self.scratch();
                    let mut buf = vec![BinExt::ZERO; 2 * w];
                    let (a, b) = buf.split_at_mut(w);
                    range.fold([BinExt::ZERO; 2], |acc, h| {
                        self.form_row(&lt, s, 2 * h, a, &mut scratch);
                        self.form_row(&lt, s, 2 * h + 1, b, &mut scratch);
                        xor2(acc, self.pair(s, a, b))
                    })
                })
            });
            return (xor2(c[0], c[1]), None);
        }
        let sum = Mutex::new([BinExt::ZERO; 2]);
        let levels = [0, 1].map(|s| {
            let w = 2 * self.sides[s].g;
            let rows = self.stored_rows(j);
            let data = par::fill_vec_aligned(rows * w, BinExt::ZERO, 2 * w, MIN_FORMED_PAIRS, |off, chunk| {
                let mut scratch = self.scratch();
                let mut part = [BinExt::ZERO; 2];
                for (k, pr) in chunk.chunks_exact_mut(2 * w).enumerate() {
                    let h = off / (2 * w) + k;
                    let (a, b) = pr.split_at_mut(w);
                    self.form_row(&lt, s, 2 * h, a, &mut scratch);
                    self.form_row(&lt, s, 2 * h + 1, b, &mut scratch);
                    if h < active {
                        part = xor2(part, self.pair(s, a, b));
                    }
                }
                let mut sum = sum.lock().expect("one writer at a time");
                *sum = xor2(*sum, part);
            });
            Level { rows, data }
        });
        (sum.into_inner().expect("the workers are done"), Some(levels))
    }

    /// The level-`j` rows: the level-`(j - 1)` rows folded at `r`.
    fn folded(&self, old: &[Level; 2], j: usize, r: BinExt) -> [Level; 2] {
        [0, 1].map(|s| {
            let w = 2 * self.sides[s].g;
            let rows = self.stored_rows(j);
            let data = par::fill_vec_aligned(rows * w, BinExt::ZERO, w, MIN_STORED_PAIRS, |off, chunk| {
                for (k, out) in chunk.chunks_exact_mut(w).enumerate() {
                    let h = off / w + k;
                    fold_pair_slice(self.row(&old[s], s, 2 * h), self.row(&old[s], s, 2 * h + 1), r, out);
                }
            });
            Level { rows, data }
        })
    }

    /// Round `j + 1`'s `(c0, c2)` from stored level-`j` rows (`j < n`).
    fn evaluated(&self, lv: &[Level; 2], j: usize) -> [BinExt; 2] {
        let active = self.active_pairs(j);
        let c = [0, 1].map(|s| {
            par_xor(active, MIN_STORED_PAIRS, |range| {
                range.fold([BinExt::ZERO; 2], |acc, h| xor2(acc, self.pair(s, self.row(&lv[s], s, 2 * h), self.row(&lv[s], s, 2 * h + 1))))
            })
        });
        xor2(c[0], c[1])
    }

    /// `A_s = sum_p eq(r', p) T(s, p, .)` for both sides (`r'` the first `n` challenges): a
    /// side's rows below `tail` weigh `eq(r', p)`, its last row the rest of the side's weight,
    /// `1 + sum_{p < tail} eq(r', p)` (a side's weights sum to one).
    fn side_tables(&self, r: &[BinExt]) -> [Vec<BinExt>; 2] {
        let eq = eq_table(r);
        let tail = self.tail.min(self.instances);
        let rest = eq[..tail].iter().fold(BinExt::ONE, |a, &x| a ^ x);
        [0, 1].map(|s| {
            let base = s * self.instances;
            let mut a = weighted_rows(self.words, base..base + tail, &|hi| eq[hi - base]);
            if tail < self.instances && rest != BinExt::ZERO {
                let last = base + self.instances - 1;
                for (j, &word) in self.words[last * WORDS_PER_STATE..(last + 1) * WORDS_PER_STATE].iter().enumerate() {
                    let mut bits = word;
                    while bits != 0 {
                        a[64 * j + bits.trailing_zeros() as usize] ^= rest;
                        bits &= bits - 1;
                    }
                }
            }
            a
        })
    }

    /// `<Y_g, a>` for every family.
    fn family_sums(&self, a: &[BinExt]) -> Vec<BinExt> {
        let tab = self.tab;
        let byte: Vec<BinExt> = (0..STATE_BYTES).map(|c| (8 * c..8 * c + 8).fold(BinExt::ZERO, |s, q| s ^ (tab.eq_lo[q] * a[q]))).collect();
        let mut out: Vec<BinExt> = self
            .layout
            .lane_families
            .iter()
            .map(|fam| {
                fam.lanes.iter().fold(BinExt::ZERO, |s, &(lane, m)| {
                    (0..8).filter(|k| m >> k & 1 == 1).fold(s, |s, k| s ^ byte[8 * lane as usize + k])
                })
            })
            .collect();
        for l in 0..self.layout.digest.len() {
            out.push((0..64).fold(BinExt::ZERO, |s, i| s ^ (tab.eq_lo6[i] * a[64 * l + i])));
        }
        out
    }

    /// The `hi` rounds on `t`: each round's `(c0, c2)`, the challenges, `U_g~(r_hi)` for every
    /// family, and `T~(r_hi, lo)` for every row `lo`.
    #[allow(clippy::type_complexity)]
    pub(super) fn rounds(&self, t: &mut BinTranscript, st: &Stages) -> (Vec<[BinExt; 2]>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>) {
        let n_p = self.instances.trailing_zeros() as usize;
        let stored_at = STORED_LEVEL.min(n_p);
        let mut rounds = Vec::with_capacity(n_p + 1);
        let mut r: Vec<BinExt> = Vec::with_capacity(n_p + 1);
        let mut level: Option<[Level; 2]> = None;
        for j in 0..n_p {
            let c = if j <= stored_at {
                let (c, lv) = self.formed(&r, j == stored_at);
                if lv.is_some() {
                    level = lv;
                }
                c
            } else {
                let lv = self.folded(level.as_ref().expect("a stored level"), j, r[j - 1]);
                let c = self.evaluated(&lv, j);
                level = Some(lv);
                c
            };
            t.absorb_ext(b"wiring/hi-round", &c);
            r.push(t.challenge_ext());
            rounds.push(c);
            if j == stored_at {
                st.mark("w.hi_formed");
            }
        }
        // The last round pairs the sides: `X` from the level-`n` rows, `U` of every family from
        // `A_s`.
        let lv = match level {
            Some(old) if stored_at < n_p => self.folded(&old, n_p, r[n_p - 1]),
            _ => {
                let lt = self.level_tables(&r);
                let mut scratch = self.scratch();
                [0, 1].map(|s| {
                    let mut data = vec![BinExt::ZERO; 2 * self.sides[s].g];
                    self.form_row(&lt, s, 0, &mut data, &mut scratch);
                    Level { rows: 1, data }
                })
            }
        };
        let x = [0, 1].map(|s| {
            let row = self.row(&lv[s], s, 0);
            let mut x = vec![BinExt::ZERO; self.layout.families()];
            for (f, &i) in self.sides[s].local.iter().enumerate() {
                if i != ABSENT {
                    x[f] = row[i as usize];
                }
            }
            x
        });
        st.mark("w.hi_folded");
        let a = self.side_tables(&r);
        let u = [self.family_sums(&a[0]), self.family_sums(&a[1])];
        let c = [dot(&x[0], &u[0]), dot(&xor_vec(&x[0], &x[1]), &xor_vec(&u[0], &u[1]))];
        t.absorb_ext(b"wiring/hi-round", &c);
        let last = t.challenge_ext();
        r.push(last);
        rounds.push(c);
        let fold = |p: &[BinExt], q: &[BinExt]| -> Vec<BinExt> {
            let mut out = vec![BinExt::ZERO; p.len()];
            fold_pair_slice(p, q, last, &mut out);
            out
        };
        let (evals, tr) = (fold(&u[0], &u[1]), fold(&a[0], &a[1]));
        st.mark("w.table_at_hi");
        (rounds, r, evals, tr)
    }
}

fn xor_vec(a: &[BinExt], b: &[BinExt]) -> Vec<BinExt> {
    a.iter().zip(b).map(|(&x, &y)| x ^ y).collect()
}
