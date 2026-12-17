//! Rows authored in Lean, loaded as templates and evaluated at registration.
//!
//! `dsig-v2/lean/Dsig/Sheetpan` defines pieces of a key as Lean data: rows
//! `A * B + C = 0` over the lanes of a segment and word equalities between
//! segments, in registration order. A piece whose shape depends on values
//! fixed at registration (the child's number of public words, the slots its
//! recorder chose) is a template, `Dsig.Sheetpan.Gen.Tmpl`: every number in
//! it is an expression over parameter words and loop variables. `lake exe
//! sheetpan-pieces` writes the templates to `descriptors/*.spg` in the
//! `SPG1` encoding of `Dsig.Sheetpan.Gen`, and [`Template::piece`]
//! evaluates one by the equations of `Gen.Many.eval`, with natural numbers
//! held in `u64` (an evaluation that would leave `u64` is an error).
//!
//! A row that names one term of `C` as its destination defines that cell:
//! [`Piece::install`] writes `A * B + C'` there on each active lane, where
//! `C'` is `C` without the term. A link marked as a copy writes its destination words from its
//! source. So a piece has no witness code of its own. Everything else is an
//! input the caller writes before installing.
//!
//! A form is put in the order [`RowBinExtLin::canonicalize`] gives only
//! when its template asks for it (`TLin.sort`, modelled by `Lin.canon`, which
//! keeps its value); any other form not already in that order is rejected.
//! So the registered rows are term for term `Gen.Tmpl.piece` of the
//! template.
use crate::structured::{
    LaneRef, LinkRangeRule, RowBinExtLin, RowBinExtRegion, RowBinExtRow, RowBinExtTerm,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, GF2_64};
use dsig_slab::{Layout, SegId};

/// Layout constants of the pieces, emitted with them.
pub mod consts {
    include!("../descriptors/sheetpan_pieces.rs");
}

/// `Dsig.Sheetpan.PinGate.template`.
pub const PIN_GATE: &[u8] = include_bytes!("../descriptors/pin_gate.spg");
/// `Dsig.Sheetpan.Target.template`.
pub const TARGET: &[u8] = include_bytes!("../descriptors/target.spg");
/// `Dsig.Sheetpan.Fft.template`.
pub const FFT: &[u8] = include_bytes!("../descriptors/fft.spg");
/// `Dsig.Sheetpan.Bs.template`.
pub const BS: &[u8] = include_bytes!("../descriptors/bs.spg");

const MAGIC: u64 = 0x3147_5053;
const DEPTH: usize = 64;

#[derive(Clone, Debug)]
enum Ex {
    Lit(u64),
    Param(Box<Ex>),
    Var(usize),
    Bin(u64, Box<Ex>, Box<Ex>),
    Ite(Box<Ex>, Box<Ex>, Box<Ex>),
}

#[derive(Clone, Debug)]
enum Many<T> {
    Nil,
    One(T),
    App(Box<Many<T>>, Box<Many<T>>),
    Range(Ex, Box<Many<T>>),
    When(Ex, Box<Many<T>>),
    Bind(Ex, Box<Many<T>>),
    Iter(Ex, Vec<Ex>, Vec<Ex>, Box<Many<T>>, Box<Many<T>>),
}

#[derive(Clone, Debug)]
enum TLane {
    Same,
    Shift(Ex, Ex),
    Child(Ex, Ex),
    Stride4(Ex, Ex),
    Fixed(Ex),
}

#[derive(Clone, Debug)]
struct TTerm {
    slot: Ex,
    frob: Ex,
    lane: TLane,
    gf: Option<Ex>,
}

#[derive(Clone, Debug)]
struct TLin {
    constant: BinExt,
    sort: bool,
    terms: Vec<TTerm>,
}

#[derive(Clone, Debug)]
struct TRow {
    start: Ex,
    count: Ex,
    a: TLin,
    b: TLin,
    c: TLin,
    dst: Option<Ex>,
}

#[derive(Clone, Debug)]
enum TItem {
    Link {
        src: [Ex; 3],
        dst: [Ex; 3],
        count: Ex,
        copy: bool,
        pairs: Many<(Ex, Ex)>,
    },
    Region {
        seg: Ex,
        lane_vars: Ex,
        slot_vars: Ex,
        packed: u64,
        min_row_vars: Ex,
        tail_start: Ex,
        tail_end: Option<Ex>,
        rows: Many<TRow>,
    },
}

/// A decoded `SPG1` template.
#[derive(Clone, Debug)]
pub struct Template(Many<TItem>);

struct Reader<'a> {
    words: std::slice::Iter<'a, u64>,
    depth: usize,
}

type R<T> = Result<T, String>;

impl Reader<'_> {
    fn word(&mut self) -> R<u64> {
        self.words.next().copied().ok_or_else(|| "Lean template is short".into())
    }
    fn size(&mut self) -> R<usize> {
        usize::try_from(self.word()?).map_err(|_| "Lean template size".into())
    }
    fn nest<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth == DEPTH {
            return Err("Lean template nests too deeply".into());
        }
        self.depth += 1;
        let out = f(self);
        self.depth -= 1;
        out
    }
    fn ex(&mut self) -> R<Ex> {
        self.nest(|r| {
            Ok(match r.word()? {
                0 => Ex::Lit(r.word()?),
                1 => Ex::Param(Box::new(r.ex()?)),
                2 => Ex::Var(r.size()?),
                op @ 3..=10 => Ex::Bin(op, Box::new(r.ex()?), Box::new(r.ex()?)),
                11 => Ex::Ite(Box::new(r.ex()?), Box::new(r.ex()?), Box::new(r.ex()?)),
                _ => return Err("Lean template expression".into()),
            })
        })
    }
    fn opt(&mut self) -> R<Option<Ex>> {
        match self.word()? {
            0 => Ok(None),
            1 => Ok(Some(self.ex()?)),
            _ => Err("Lean template option".into()),
        }
    }
    fn list(&mut self) -> R<Vec<Ex>> {
        let n = self.size()?;
        (0..n).map(|_| self.ex()).collect()
    }
    fn many<T>(&mut self, item: &mut impl FnMut(&mut Self) -> R<T>) -> R<Many<T>> {
        self.nest(|r| {
            Ok(match r.word()? {
                0 => Many::Nil,
                1 => Many::One(item(r)?),
                2 => Many::App(Box::new(r.many(item)?), Box::new(r.many(item)?)),
                3 => Many::Range(r.ex()?, Box::new(r.many(item)?)),
                4 => Many::When(r.ex()?, Box::new(r.many(item)?)),
                5 => Many::Bind(r.ex()?, Box::new(r.many(item)?)),
                6 => {
                    let (n, init, next) = (r.ex()?, r.list()?, r.list()?);
                    Many::Iter(n, init, next, Box::new(r.many(item)?), Box::new(r.many(item)?))
                }
                _ => return Err("Lean template list".into()),
            })
        })
    }
    fn lane(&mut self) -> R<TLane> {
        Ok(match self.word()? {
            0 => TLane::Same,
            1 => TLane::Shift(self.ex()?, self.ex()?),
            2 => TLane::Child(self.ex()?, self.ex()?),
            3 => TLane::Stride4(self.ex()?, self.ex()?),
            4 => TLane::Fixed(self.ex()?),
            _ => return Err("Lean template lane".into()),
        })
    }
    fn lin(&mut self) -> R<TLin> {
        let mut limbs = [GF2_64(0); 5];
        for limb in &mut limbs {
            *limb = GF2_64(self.word()?);
        }
        let sort = match self.word()? {
            0 => false,
            1 => true,
            _ => return Err("Lean template order flag".into()),
        };
        let n = self.size()?;
        let mut terms = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            terms.push(TTerm {
                slot: self.ex()?,
                frob: self.ex()?,
                lane: self.lane()?,
                gf: self.opt()?,
            });
        }
        Ok(TLin {
            constant: BinExt(limbs),
            sort,
            terms,
        })
    }
    fn row(&mut self) -> R<TRow> {
        Ok(TRow {
            start: self.ex()?,
            count: self.ex()?,
            a: self.lin()?,
            b: self.lin()?,
            c: self.lin()?,
            dst: self.opt()?,
        })
    }
    fn item(&mut self) -> R<TItem> {
        Ok(match self.word()? {
            0 => {
                let src = [self.ex()?, self.ex()?, self.ex()?];
                let dst = [self.ex()?, self.ex()?, self.ex()?];
                let count = self.ex()?;
                let copy = match self.word()? {
                    0 => false,
                    1 => true,
                    _ => return Err("Lean template copy flag".into()),
                };
                let pairs = self.many(&mut |r: &mut Self| Ok((r.ex()?, r.ex()?)))?;
                TItem::Link {
                    src,
                    dst,
                    count,
                    copy,
                    pairs,
                }
            }
            1 => TItem::Region {
                seg: self.ex()?,
                lane_vars: self.ex()?,
                slot_vars: self.ex()?,
                packed: self.word()?,
                min_row_vars: self.ex()?,
                tail_start: self.ex()?,
                tail_end: self.opt()?,
                rows: self.many(&mut Self::row)?,
            },
            _ => return Err("Lean template item".into()),
        })
    }
}

/// Bound variables, innermost last.
struct Env<'a> {
    ps: &'a [u64],
    vars: Vec<u64>,
}

impl Env<'_> {
    fn eval(&self, e: &Ex) -> R<u64> {
        let over = || "Lean template arithmetic leaves u64".to_string();
        Ok(match e {
            Ex::Lit(n) => *n,
            Ex::Param(i) => usize::try_from(self.eval(i)?)
                .ok()
                .and_then(|i| self.ps.get(i).copied())
                .unwrap_or(0),
            Ex::Var(i) => self
                .vars
                .len()
                .checked_sub(i + 1)
                .map_or(0, |k| self.vars[k]),
            Ex::Bin(op, a, b) => {
                let (a, b) = (self.eval(a)?, self.eval(b)?);
                match op {
                    3 => a.checked_add(b).ok_or_else(over)?,
                    4 => a.saturating_sub(b),
                    5 => a.checked_mul(b).ok_or_else(over)?,
                    6 => a.checked_div(b).unwrap_or(0),
                    7 => a.checked_rem(b).unwrap_or(a),
                    8 => a.min(b),
                    9 => u64::from(a < b),
                    _ => u64::from(b < 64 && (a >> b) & 1 == 1),
                }
            }
            Ex::Ite(c, a, b) => {
                if self.eval(c)? == 0 {
                    self.eval(b)?
                } else {
                    self.eval(a)?
                }
            }
        })
    }

    fn size(&self, e: &Ex) -> R<usize> {
        usize::try_from(self.eval(e)?).map_err(|_| "Lean template value".into())
    }

    fn small<T: TryFrom<u64>>(&self, e: &Ex) -> R<T> {
        T::try_from(self.eval(e)?).map_err(|_| "Lean template field".into())
    }

    fn offset(&self, pos: &Ex, neg: &Ex) -> R<i32> {
        i32::try_from(i128::from(self.eval(pos)?) - i128::from(self.eval(neg)?))
            .map_err(|_| "Lean template lane offset".into())
    }

    /// Bind `head` (innermost first) for `f`, then unbind.
    fn with<T>(&mut self, head: &[u64], f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let depth = self.vars.len();
        self.vars.extend(head.iter().rev());
        let out = f(self);
        self.vars.truncate(depth);
        out
    }

    fn many<T, U>(
        &mut self,
        m: &Many<T>,
        inst: &mut impl FnMut(&Self, &T) -> R<U>,
        out: &mut Vec<U>,
    ) -> R<()> {
        match m {
            Many::Nil => {}
            Many::One(x) => out.push(inst(self, x)?),
            Many::App(a, b) => {
                self.many(a, inst, out)?;
                self.many(b, inst, out)?;
            }
            Many::Range(n, body) => {
                for j in 0..self.eval(n)? {
                    self.with(&[j], |e| e.many(body, inst, out))?;
                }
            }
            Many::When(c, body) => {
                if self.eval(c)? != 0 {
                    self.many(body, inst, out)?;
                }
            }
            Many::Bind(v, body) => {
                let v = self.eval(v)?;
                self.with(&[v], |e| e.many(body, inst, out))?;
            }
            Many::Iter(n, init, next, body, after) => {
                let mut state = init.iter().map(|x| self.eval(x)).collect::<R<Vec<_>>>()?;
                for j in 0..self.eval(n)? {
                    let mut head = vec![j];
                    head.extend(&state);
                    state = self.with(&head, |e| {
                        e.many(body, inst, out)?;
                        next.iter().map(|x| e.eval(x)).collect()
                    })?;
                }
                self.with(&state, |e| e.many(after, inst, out))?;
            }
        }
        Ok(())
    }

    /// The form as written, before any reordering.
    fn raw(&self, l: &TLin) -> R<RowBinExtLin> {
        let mut terms = Vec::with_capacity(l.terms.len());
        for t in &l.terms {
            terms.push(RowBinExtTerm {
                slot: self.small(&t.slot)?,
                frob: self.small(&t.frob)?,
                lane_ref: match &t.lane {
                    TLane::Same => LaneRef::Same,
                    TLane::Shift(a, b) => LaneRef::Shift(self.offset(a, b)?),
                    TLane::Child(a, b) => LaneRef::Child(self.offset(a, b)?),
                    TLane::Stride4(a, b) => LaneRef::Stride4(self.offset(a, b)?),
                    TLane::Fixed(l) => LaneRef::Fixed(self.small(l)?),
                },
                gf64_word: t.gf.as_ref().map(|w| self.small(w)).transpose()?,
            });
        }
        Ok(RowBinExtLin {
            terms,
            constant: l.constant,
        })
    }

    /// `TLin.inst`: a form marked for ordering is put in canonical order
    /// (`Lin.canon`); any other must already be in it.
    fn lin(&self, l: &TLin) -> R<RowBinExtLin> {
        let lin = self.raw(l)?;
        let mut canonical = lin.clone();
        canonical.canonicalize();
        if !l.sort && canonical != lin {
            return Err("Lean template form is not canonical".into());
        }
        Ok(canonical)
    }

    fn row(&self, r: &TRow) -> R<(RowBinExtRow, Option<RowBinExtTerm>)> {
        let row = RowBinExtRow {
            active_start: self.size(&r.start)?,
            active_count: self.size(&r.count)?,
            a: self.lin(&r.a)?,
            b: self.lin(&r.b)?,
            c: self.lin(&r.c)?,
        };
        let dst = r.dst.as_ref().map(|d| self.size(d)).transpose()?;
        let dst = match dst {
            None => None,
            Some(i) => {
                // Term i of C as written: a whole slot, left once in C after
                // ordering and read nowhere else in the row, so the
                // assignment satisfies the equation.
                let t = *self.raw(&r.c)?.terms.get(i).ok_or("Lean template destination")?;
                if t.frob != 0
                    || t.gf64_word.is_some()
                    || row.c.terms.iter().filter(|u| **u == t).count() != 1
                    || row.a.terms.iter().chain(&row.b.terms).any(|u| *u == t)
                {
                    return Err("Lean template destination term".into());
                }
                Some(t)
            }
        };
        Ok((row, dst))
    }

    fn item(&mut self, t: &TItem) -> R<Item> {
        Ok(match t {
            TItem::Link {
                src,
                dst,
                count,
                copy,
                pairs,
            } => {
                let mut word_pairs = vec![];
                self.many(
                    pairs,
                    &mut |e: &Self, (a, b): &(Ex, Ex)| Ok((e.size(a)?, e.size(b)?)),
                    &mut word_pairs,
                )?;
                Item::Link {
                    rule: LinkRangeRule {
                        src_seg: SegId(self.size(&src[0])?),
                        src_word_base: self.size(&src[1])?,
                        src_stride_log: self.size(&src[2])?,
                        dst_seg: SegId(self.size(&dst[0])?),
                        dst_word_base: self.size(&dst[1])?,
                        dst_stride_log: self.size(&dst[2])?,
                        count: self.size(count)?,
                        word_pairs,
                    },
                    copy: *copy,
                }
            }
            TItem::Region {
                seg,
                lane_vars,
                slot_vars,
                packed,
                min_row_vars,
                tail_start,
                tail_end,
                rows,
            } => {
                let mut region = RowBinExtRegion::new(
                    SegId(self.size(seg)?),
                    self.size(lane_vars)?,
                    self.size(slot_vars)?,
                );
                region.packed_gf64_slots = *packed;
                region.min_row_vars = self.size(min_row_vars)?;
                region.tail_lane_start = self.size(tail_start)?;
                region.tail_lane_end = match tail_end {
                    None => usize::MAX,
                    Some(e) => self.size(e)?,
                };
                let mut out = vec![];
                self.many(rows, &mut |e: &Self, r: &TRow| e.row(r), &mut out)?;
                let dst = out.iter().map(|(_, d)| *d).collect();
                region.rows = out.into_iter().map(|(r, _)| r).collect();
                Item::Region { region, dst }
            }
        })
    }
}

enum Item {
    Link {
        rule: LinkRangeRule,
        copy: bool,
    },
    Region {
        region: RowBinExtRegion,
        dst: Vec<Option<RowBinExtTerm>>,
    },
}

/// A piece at registration values. Its segment numbers are piece-local
/// until [`Piece::install`] maps them.
pub struct Piece {
    items: Vec<Item>,
}

impl Template {
    /// Decode `SPG1` bytes.
    pub fn decode(bytes: &[u8]) -> R<Self> {
        if bytes.len() % 8 != 0 {
            return Err("Lean template length".into());
        }
        let words: Vec<u64> = bytes
            .chunks_exact(8)
            .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
            .collect();
        let mut r = Reader {
            words: words.iter(),
            depth: 0,
        };
        if r.word()? != MAGIC {
            return Err("not an SPG1 template".into());
        }
        let t = r.many(&mut Reader::item)?;
        if r.words.next().is_some() {
            return Err("Lean template has trailing words".into());
        }
        Ok(Self(t))
    }

    /// The piece at parameter words `ps` (`Gen.Tmpl.piece`).
    pub fn piece(&self, ps: &[u64]) -> R<Piece> {
        let mut env = Env { ps, vars: vec![] };
        let mut items = vec![];
        env.many(&self.0, &mut |e: &Env<'_>, t: &TItem| {
            // Items bind nothing of their own beyond the loops around them.
            let mut inner = Env {
                ps: e.ps,
                vars: e.vars.clone(),
            };
            inner.item(t)
        }, &mut items)?;
        Ok(Piece { items })
    }
}

impl Piece {
    /// Register every row and link with piece-local segment `i` mapped to
    /// `segs[i]`, and fill what they define in `words`, in order.
    pub fn install(
        self,
        layout: &Layout,
        segs: &[SegId],
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        let seg = |local: SegId| {
            segs.get(local.0)
                .copied()
                .filter(|s| s.0 < layout.segments().len())
                .ok_or("Lean piece segment")
        };
        if words.len() != layout.words() {
            return Err("Lean piece table".into());
        }
        for item in self.items {
            match item {
                Item::Link { mut rule, copy } => {
                    rule.src_seg = seg(rule.src_seg)?;
                    rule.dst_seg = seg(rule.dst_seg)?;
                    if copy {
                        let (src, dst) = (
                            layout.word_range(rule.src_seg),
                            layout.word_range(rule.dst_seg),
                        );
                        for l in 0..rule.count {
                            for &(a, b) in &rule.word_pairs {
                                let from = src.start + rule.src_word_base + (l << rule.src_stride_log) + a;
                                let to = dst.start + rule.dst_word_base + (l << rule.dst_stride_log) + b;
                                if from >= src.end || to >= dst.end {
                                    return Err("Lean piece link range".into());
                                }
                                words[to] = words[from];
                            }
                        }
                    }
                    spec.link_ranges.push(rule);
                }
                Item::Region { mut region, dst } => {
                    region.seg = seg(region.seg)?;
                    region
                        .validate(layout)
                        .map_err(|e| format!("Lean piece region: {e:?}"))?;
                    let w = &mut words[layout.word_range(region.seg)];
                    for (row, dst) in region.rows.iter().zip(dst) {
                        let Some(t) = dst else { continue };
                        for lane in row.active_start..row.active_start + row.active_count {
                            let at = |v: &RowBinExtLin, w: &[u64]| {
                                RowBinExtRegion::eval_lin_words(v, w, region.slot_vars, lane)
                            };
                            let (cell, slot) = (t.lane_ref.resolve(lane), t.slot as usize);
                            RowBinExtRegion::write_slot(w, region.slot_vars, cell, slot, BinExt::ZERO);
                            let value = at(&row.a, w) * at(&row.b, w) ^ at(&row.c, w);
                            RowBinExtRegion::write_slot(w, region.slot_vars, cell, slot, value);
                        }
                    }
                    spec.binext_regions.push(region);
                }
            }
        }
        Ok(())
    }
}
