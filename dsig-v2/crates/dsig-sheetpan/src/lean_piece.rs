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
    CrossSegMask, LaneRef, LinkRangeRule, LinkTripleRule, RowBinExtLin, RowBinExtRegion, RowBinExtRow, RowBinExtTerm,
    StructWordLin, StructWordRegion, StructWordRow, StructWordTerm,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::keccak::keccak_p12;
use dsig_slab::word_ops::ShiftOp;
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
/// `Dsig.Sheetpan.Work.template`.
pub const WORK: &[u8] = include_bytes!("../descriptors/work.spg");
/// `Dsig.Sheetpan.Work.Base.template`.
pub const WORK_BASE: &[u8] = include_bytes!("../descriptors/work_base.spg");
/// `Dsig.Sheetpan.Blocks.template`: the uniform blocks of a cycle program.
pub const BLOCKS: &[u8] = include_bytes!("../descriptors/blocks.spg");
/// `Dsig.Sheetpan.Chain.deg4`: degree-four monomial round chains.
pub const CHAIN4: &[u8] = include_bytes!("../descriptors/chain4.spg");
/// `Dsig.Sheetpan.Chain.deg2`: degree-two `[c0, c2]` round chains.
pub const CHAIN2: &[u8] = include_bytes!("../descriptors/chain2.spg");
/// `Dsig.Sheetpan.Chain.deg3`: degree-three `[p0, p2, p3]` round chains.
pub const CHAIN3: &[u8] = include_bytes!("../descriptors/chain3.spg");
/// `Dsig.Sheetpan.Chain.deg2l`: degree-two Lagrange `[p0, p2]` round chains.
pub const CHAIN2L: &[u8] = include_bytes!("../descriptors/chain2l.spg");
/// `Dsig.Sheetpan.Chain.gruen`: Gruen `[c1, c2]` round chains.
pub const CHAIN_GRUEN: &[u8] = include_bytes!("../descriptors/chain_gruen.spg");
/// `Dsig.Sheetpan.Chain.deg3m`: degree-three monomial `[c0, c2, c3]` round chains.
pub const CHAIN3M: &[u8] = include_bytes!("../descriptors/chain3m.spg");
/// `Dsig.Sheetpan.HighDeg.deg8`: degree-8 Lagrange rounds in 32-lane blocks.
pub const CHAIN8: &[u8] = include_bytes!("../descriptors/chain8.spg");
/// `Dsig.Sheetpan.HighDeg.deg9`: degree-9 Lagrange rounds in 32-lane blocks.
pub const CHAIN9: &[u8] = include_bytes!("../descriptors/chain9.spg");
/// `Dsig.Sheetpan.HighDeg.deg10`: degree-10 Lagrange rounds in 32-lane blocks.
pub const CHAIN10: &[u8] = include_bytes!("../descriptors/chain10.spg");
/// `Dsig.Sheetpan.Leaf.template`: what a cycle's leaf key fixes besides its work.
pub const LEAF: &[u8] = include_bytes!("../descriptors/leaf.spg");
/// `Dsig.Sheetpan.Carry.template`: the carry a verified leaf publishes from its receivers' slots.
pub const CARRY: &[u8] = include_bytes!("../descriptors/carry.spg");
/// `Dsig.Sheetpan.Claims.head`: a cycle child's prior claims, ragged outer check, inner target and weight.
pub const CLAIMS_HEAD: &[u8] = include_bytes!("../descriptors/claims_head.spg");
/// `Dsig.Sheetpan.Claims.tail`: the child's inner final equation.
pub const CLAIMS_TAIL: &[u8] = include_bytes!("../descriptors/claims_tail.spg");
/// `Dsig.Sheetpan.Forest.head`: the claim, index rounds and weights of one opening of several tables.
pub const FOREST_HEAD: &[u8] = include_bytes!("../descriptors/forest_head.spg");
/// `Dsig.Sheetpan.Forest.fibers`: the tables' folded stage-0 fibers combined by the index weights.
pub const FOREST_FIBERS: &[u8] = include_bytes!("../descriptors/forest_fibers.spg");
/// `Dsig.Sheetpan.Opening.rounds`: a table's lane fold against its value and the rounds of its opening.
pub const OPENING_ROUNDS: &[u8] = include_bytes!("../descriptors/opening_rounds.spg");
/// `Dsig.Sheetpan.Successor.boundary` binds the opening to the child root, point and value.
pub const OPENING_BOUNDARY: &[u8] = include_bytes!("../descriptors/opening_boundary.spg");
/// `Dsig.Sheetpan.Successor.reads` binds final codeword addresses to the transcript.
pub const OPENING_READS: &[u8] = include_bytes!("../descriptors/opening_reads.spg");
/// `Dsig.Sheetpan.Successor.finish` enables the read ports and checks shared padding.
pub const OPENING_FINISH: &[u8] = include_bytes!("../descriptors/opening_finish.spg");
/// `Dsig.Sheetpan.Line.template`: the rows of one line fold.
pub const LINE: &[u8] = include_bytes!("../descriptors/line.spg");
/// `Dsig.Sheetpan.Line.Bind.template`: a verified child's head, carry, fresh point and selectors tied to the fold.
pub const LINE_BIND: &[u8] = include_bytes!("../descriptors/line_bind.spg");
/// `Dsig.Sheetpan.Line.Answers.template`: the fold's proposed answers tied to the child verifier's.
pub const LINE_ANSWERS: &[u8] = include_bytes!("../descriptors/line_answers.spg");
/// `Dsig.Sheetpan.Line.Publish.template`: the kind, size and carry of a Step or Join statement.
pub const LINE_PUBLISH: &[u8] = include_bytes!("../descriptors/line_publish.spg");
/// `Dsig.Sheetpan.Line.Merge.template`: a Join's merge fold reads the folded claims it merges.
pub const LINE_MERGE: &[u8] = include_bytes!("../descriptors/line_merge.spg");
/// `Dsig.Sheetpan.Line.Fixed.template`: the registered Base digest words of a gate, and zero words past it.
pub const LINE_FIXED: &[u8] = include_bytes!("../descriptors/line_fixed.spg");
/// `Dsig.Sheetpan.Tape.links`: the capacity words of a recorded transcript's duplex calls.
pub const TAPE_LINKS: &[u8] = include_bytes!("../descriptors/tape_links.spg");
/// `Dsig.Sheetpan.Tape.state`: the duplex state an opening continues from.
pub const TAPE_STATE: &[u8] = include_bytes!("../descriptors/tape_state.spg");
/// `Dsig.Sheetpan.Tape.work`: the low bits of the grinding draw are zero.
pub const TAPE_WORK: &[u8] = include_bytes!("../descriptors/tape_work.spg");
/// `Dsig.Sheetpan.Chain.zero`: a chain that starts at zero.
pub const CHAIN_ZERO: &[u8] = include_bytes!("../descriptors/chain_zero.spg");
/// `Dsig.Sheetpan.Header.template`: a child's statement header tied to the digest its gate selects and its pins.
pub const HEADER: &[u8] = include_bytes!("../descriptors/header.spg");
/// `Dsig.Sheetpan.KeccakRows.template`: the Keccak GKR segment of a cycle key, its three regions and
/// its links, at one parameter, the pack rounds of a layer (9 or 10).
pub const KECCAK: &[u8] = include_bytes!("../descriptors/keccak.spg");
/// `Dsig.Sheetpan.KeccakRows.layerRowsA`: the rows of the transposed linear layer, lanes 0 to 11.
pub const KECCAK_KA: &[u8] = include_bytes!("../descriptors/keccak_ka.spg");
/// `Dsig.Sheetpan.KeccakRows.layerRowsB`: the rest of a layer's rows, lanes 17 to 28.
pub const KECCAK_KB: &[u8] = include_bytes!("../descriptors/keccak_kb.spg");

/// The table available when installing emitted rows. Ordinary callers
/// provide the complete table. The Machine verifier builds its witness
/// segment by segment, so it supplies either one segment or no writes.
pub trait PieceTarget {
    fn install_piece(&mut self, piece: Piece, layout: &Layout, segs: &[SegId], spec: &mut UnifiedStepSpec) -> Result<(), String>;
}

// Whole tables include slices, vectors, arrays and boxed slices. Keep the
// same call form as the original slice parameter for each of them.
impl<W: AsMut<[u64]> + ?Sized> PieceTarget for W {
    fn install_piece(&mut self, piece: Piece, layout: &Layout, segs: &[SegId], spec: &mut UnifiedStepSpec) -> R<()> {
        piece.install(layout, segs, self.as_mut(), spec)
    }
}

impl PieceTarget for Table<'_> {
    fn install_piece(&mut self, piece: Piece, layout: &Layout, segs: &[SegId], spec: &mut UnifiedStepSpec) -> R<()> {
        match self {
            Table::Whole(words) => piece.install(layout, segs, words, spec),
            Table::Prefilled => piece.install_constraints(layout, segs, spec),
            Table::Local(words) => {
                let [seg] = segs else { return Err("expected one local Machine segment".into()) };
                piece.install_local(layout, *seg, words, spec)
            }
        }
    }
}

/// Install template `bytes` at parameter words `ps` with piece-local
/// segment `i` at `segs[i]`, decoding it once per `cache`.
pub fn install_with<W: PieceTarget + ?Sized>(
    cache: &'static std::sync::OnceLock<Result<Template, String>>,
    bytes: &[u8],
    ps: &[u64],
    layout: &Layout,
    segs: &[SegId],
    words: &mut W,
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let piece = cache
        .get_or_init(|| Template::decode(bytes))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(ps)?;
    words.install_piece(piece, layout, segs, spec)
}

/// One decoder cache for each emitted program, shared by all its uses.
/// A caller chooses a piece and supplies its lane parameters, never rows.
pub(crate) enum MachinePiece { Ring, Scalar, Mask, Paths, Pcs }

impl MachinePiece {
    pub(crate) fn install(
        self, ps: &[u64], layout: &Layout, segs: &[SegId], local: Option<&mut [u64]>, spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        use std::sync::OnceLock;
        static CACHE: [OnceLock<R<Template>>; 5] = [const { OnceLock::new() }; 5];
        let (index, bytes): (usize, &[u8]) = match self {
            Self::Ring => (0, include_bytes!("../descriptors/machine_ring.spg")),
            Self::Scalar => (1, include_bytes!("../descriptors/machine_scalar.spg")),
            Self::Mask => (2, include_bytes!("../descriptors/machine_mask.spg")),
            Self::Paths => (3, include_bytes!("../descriptors/machine_paths.spg")),
            Self::Pcs => (4, include_bytes!("../descriptors/machine_pcs.spg")),
        };
        let mut table = local.map_or(Table::Prefilled, Table::Local);
        install_with(&CACHE[index], bytes, ps, layout, segs, &mut table, spec)
    }
}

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
struct TWTerm {
    word: Ex,
    op: Ex,
    lane: TLane,
}

#[derive(Clone, Debug)]
struct TWLin {
    constant: Ex,
    terms: Many<TWTerm>,
}

#[derive(Clone, Debug)]
struct TWRow {
    start: Ex,
    count: Ex,
    a: TWLin,
    b: TWLin,
    c: TWLin,
    dst: Option<Ex>,
    /// Segment, word, word variables, lane variables, first lane, shift.
    cross: Option<[Ex; 6]>,
}

#[derive(Clone, Debug)]
struct TLink {
    src: [Ex; 3],
    dst: [Ex; 3],
    count: Ex,
    copy: bool,
    pairs: Many<(Ex, Ex)>,
}

#[derive(Clone, Debug)]
enum TItem {
    Link(TLink),
    Word {
        seg: Ex,
        lane_vars: Ex,
        word_vars: Ex,
        rows: Many<TWRow>,
    },
    /// Instances of the coprocessor named `tag` with parameter bytes
    /// `params` (`Dsig.Sheetpan.Call`): ranges `(base, len)` of input and
    /// output words, instance `i` at `i << stride`.
    Call {
        seg: Ex,
        tag: String,
        params: Vec<u8>,
        ins: Many<(Ex, Ex)>,
        outs: Many<(Ex, Ex)>,
        stride: Ex,
        count: Ex,
    },
    Publish {
        seg: Ex,
        pairs: Many<(Ex, Ex)>,
    },
    Fill(TLink),
    /// Words `a ^ b = c` of three segments, each side its segment, base and
    /// stride (`Dsig.Sheetpan.XorLink`).
    Triple {
        sides: [[Ex; 3]; 3],
        count: Ex,
        words: Many<(Ex, Ex, Ex)>,
    },
    /// Rows whose assignments run here, registered nowhere.
    Assign {
        seg: Ex,
        lane_vars: Ex,
        word_vars: Ex,
        rows: Many<TWRow>,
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
                op @ (3..=10 | 12) => Ex::Bin(op, Box::new(r.ex()?), Box::new(r.ex()?)),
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
    // A length, then one word per byte.
    fn bytes(&mut self) -> R<Vec<u8>> {
        (0..self.size()?)
            .map(|_| u8::try_from(self.word()?).map_err(|_| "Lean template byte".into()))
            .collect()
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
    fn pair(&mut self) -> R<(Ex, Ex)> {
        Ok((self.ex()?, self.ex()?))
    }
    fn link(&mut self) -> R<TLink> {
        let src = [self.ex()?, self.ex()?, self.ex()?];
        let dst = [self.ex()?, self.ex()?, self.ex()?];
        let count = self.ex()?;
        let copy = match self.word()? {
            0 => false,
            1 => true,
            _ => return Err("Lean template copy flag".into()),
        };
        let pairs = self.many(&mut Self::pair)?;
        Ok(TLink {
            src,
            dst,
            count,
            copy,
            pairs,
        })
    }
    fn wlin(&mut self) -> R<TWLin> {
        let constant = self.ex()?;
        let terms = self.many(&mut |r: &mut Self| {
            Ok(TWTerm {
                word: r.ex()?,
                op: r.ex()?,
                lane: r.lane()?,
            })
        })?;
        Ok(TWLin { constant, terms })
    }
    fn wrow(&mut self) -> R<TWRow> {
        Ok(TWRow {
            start: self.ex()?,
            count: self.ex()?,
            a: self.wlin()?,
            b: self.wlin()?,
            c: self.wlin()?,
            dst: self.opt()?,
            cross: match self.word()? {
                0 => None,
                1 => Some([self.ex()?, self.ex()?, self.ex()?, self.ex()?, self.ex()?, self.ex()?]),
                _ => return Err("Lean template cross word".into()),
            },
        })
    }
    fn item(&mut self) -> R<TItem> {
        Ok(match self.word()? {
            0 => TItem::Link(self.link()?),
            2 => TItem::Word {
                seg: self.ex()?,
                lane_vars: self.ex()?,
                word_vars: self.ex()?,
                rows: self.many(&mut Self::wrow)?,
            },
            3 => TItem::Call {
                seg: self.ex()?,
                tag: String::from_utf8(self.bytes()?).map_err(|_| "Lean template coprocessor name")?,
                params: self.bytes()?,
                ins: self.many(&mut Self::pair)?,
                outs: self.many(&mut Self::pair)?,
                stride: self.ex()?,
                count: self.ex()?,
            },
            4 => TItem::Publish {
                seg: self.ex()?,
                pairs: self.many(&mut Self::pair)?,
            },
            5 => TItem::Fill(self.link()?),
            6 => TItem::Assign {
                seg: self.ex()?,
                lane_vars: self.ex()?,
                word_vars: self.ex()?,
                rows: self.many(&mut Self::wrow)?,
            },
            7 => TItem::Triple {
                sides: [
                    [self.ex()?, self.ex()?, self.ex()?],
                    [self.ex()?, self.ex()?, self.ex()?],
                    [self.ex()?, self.ex()?, self.ex()?],
                ],
                count: self.ex()?,
                words: self.many(&mut |r: &mut Self| Ok((r.ex()?, r.ex()?, r.ex()?)))?,
            },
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
                    10 => u64::from(b < 64 && (a >> b) & 1 == 1),
                    _ if a == 0 => 0,
                    _ => u32::try_from(b)
                        .ok()
                        .filter(|&b| b < 64 && a.leading_zeros() >= b)
                        .map(|b| a << b)
                        .ok_or_else(over)?,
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

    fn lane(&self, lane: &TLane) -> R<LaneRef> {
        Ok(match lane {
            TLane::Same => LaneRef::Same,
            TLane::Shift(a, b) => LaneRef::Shift(self.offset(a, b)?),
            TLane::Child(a, b) => LaneRef::Child(self.offset(a, b)?),
            TLane::Stride4(a, b) => LaneRef::Stride4(self.offset(a, b)?),
            TLane::Fixed(l) => LaneRef::Fixed(self.small(l)?),
        })
    }

    /// The form as written, before any reordering.
    fn raw(&self, l: &TLin) -> R<RowBinExtLin> {
        let mut terms = Vec::with_capacity(l.terms.len());
        for t in &l.terms {
            terms.push(RowBinExtTerm {
                slot: self.small(&t.slot)?,
                frob: self.small(&t.frob)?,
                lane_ref: self.lane(&t.lane)?,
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

    fn pairs(&mut self, pairs: &Many<(Ex, Ex)>) -> R<Vec<(usize, usize)>> {
        let mut out = vec![];
        self.many(
            pairs,
            &mut |e: &Self, (a, b): &(Ex, Ex)| Ok((e.size(a)?, e.size(b)?)),
            &mut out,
        )?;
        Ok(out)
    }

    fn rule(&mut self, l: &TLink) -> R<LinkRangeRule> {
        Ok(LinkRangeRule {
            src_seg: SegId(self.size(&l.src[0])?),
            src_word_base: self.size(&l.src[1])?,
            src_stride_log: self.size(&l.src[2])?,
            dst_seg: SegId(self.size(&l.dst[0])?),
            dst_word_base: self.size(&l.dst[1])?,
            dst_stride_log: self.size(&l.dst[2])?,
            count: self.size(&l.count)?,
            word_pairs: self.pairs(&l.pairs)?,
        })
    }

    /// `TWLin.inst`: the terms as written, shifts decoded by `ShiftOp::unpack`.
    fn wlin(&mut self, l: &TWLin) -> R<StructWordLin> {
        let mut terms = vec![];
        self.many(
            &l.terms,
            &mut |e: &Self, t: &TWTerm| {
                Ok(StructWordTerm {
                    word_idx: e.small(&t.word)?,
                    op: ShiftOp::unpack(e.small(&t.op)?).ok_or("Lean template shift")?,
                    lane_ref: e.lane(&t.lane)?,
                })
            },
            &mut terms,
        )?;
        Ok(StructWordLin {
            terms,
            constant: self.eval(&l.constant)?,
        })
    }

    fn wrow(&mut self, r: &TWRow) -> R<(StructWordRow, Option<StructWordTerm>)> {
        let row = StructWordRow {
            active_start: self.size(&r.start)?,
            active_count: self.size(&r.count)?,
            a: self.wlin(&r.a)?,
            b: self.wlin(&r.b)?,
            b_cross: match &r.cross {
                None => None,
                Some([seg, word, word_vars, lane_vars, lane_base, op]) => Some(CrossSegMask {
                    seg: SegId(self.size(seg)?),
                    lane_vars: self.size(lane_vars)?,
                    word_vars: self.size(word_vars)?,
                    word_idx: self.small(word)?,
                    lane_base: self.size(lane_base)?,
                    op: ShiftOp::unpack(self.small(op)?).ok_or("Lean template shift")?,
                }),
            },
            c: self.wlin(&r.c)?,
        };
        let dst = match r.dst.as_ref().map(|d| self.size(d)).transpose()? {
            None => None,
            Some(i) => {
                // An unshifted word of the row's own lane that no other
                // term of the row reads (a term of another lane at a
                // nonzero shift reads another word), so the assignment
                // satisfies the row.
                let t = *row.c.terms.get(i).ok_or("Lean template destination")?;
                let terms = row.a.terms.iter().chain(&row.b.terms).chain(&row.c.terms);
                let reads = |u: &&StructWordTerm| {
                    u.word_idx == t.word_idx && !matches!(u.lane_ref, LaneRef::Shift(d) if d != 0)
                };
                if t.op != ShiftOp::Id || t.lane_ref != LaneRef::Same || terms.filter(reads).count() != 1 {
                    return Err("Lean template destination term".into());
                }
                Some(t)
            }
        };
        Ok((row, dst))
    }

    fn wregion(
        &mut self,
        seg: &Ex,
        lane_vars: &Ex,
        word_vars: &Ex,
        rows: &Many<TWRow>,
    ) -> R<(StructWordRegion, Vec<Option<StructWordTerm>>)> {
        let mut region = StructWordRegion::new(
            SegId(self.size(seg)?),
            self.size(lane_vars)?,
            self.size(word_vars)?,
        );
        let mut out = vec![];
        self.many(
            rows,
            &mut |e: &Self, r: &TWRow| {
                Env {
                    ps: e.ps,
                    vars: e.vars.clone(),
                }
                .wrow(r)
            },
            &mut out,
        )?;
        let dst = out.iter().map(|(_, d)| *d).collect();
        region.rows = out.into_iter().map(|(r, _)| r).collect();
        Ok((region, dst))
    }

    fn item(&mut self, t: &TItem) -> R<Item> {
        Ok(match t {
            TItem::Link(l) => Item::Link {
                rule: self.rule(l)?,
                copy: l.copy,
            },
            TItem::Fill(l) => Item::Fill(self.rule(l)?),
            TItem::Triple { sides: [a, b, c], count, words } => {
                let mut word_triples = vec![];
                self.many(
                    words,
                    &mut |e: &Self, (a, b, c): &(Ex, Ex, Ex)| Ok((e.size(a)?, e.size(b)?, e.size(c)?)),
                    &mut word_triples,
                )?;
                Item::Triple(LinkTripleRule {
                    a_seg: SegId(self.size(&a[0])?),
                    a_word_base: self.size(&a[1])?,
                    a_stride_log: self.size(&a[2])?,
                    b_seg: SegId(self.size(&b[0])?),
                    b_word_base: self.size(&b[1])?,
                    b_stride_log: self.size(&b[2])?,
                    c_seg: SegId(self.size(&c[0])?),
                    c_word_base: self.size(&c[1])?,
                    c_stride_log: self.size(&c[2])?,
                    count: self.size(count)?,
                    word_triples,
                })
            }
            TItem::Word {
                seg,
                lane_vars,
                word_vars,
                rows,
            } => {
                let (region, dst) = self.wregion(seg, lane_vars, word_vars, rows)?;
                Item::Word { region, dst }
            }
            TItem::Assign {
                seg,
                lane_vars,
                word_vars,
                rows,
            } => {
                let (region, dst) = self.wregion(seg, lane_vars, word_vars, rows)?;
                Item::Assign { region, dst }
            }
            TItem::Call {
                seg,
                tag,
                params,
                ins,
                outs,
                stride,
                count,
            } => Item::Call {
                seg: SegId(self.size(seg)?),
                tag: tag.clone(),
                params: params.clone(),
                ins: self.pairs(ins)?,
                outs: self.pairs(outs)?,
                stride: self.size(stride)?,
                count: self.size(count)?,
            },
            TItem::Publish { seg, pairs } => Item::Publish {
                seg: SegId(self.size(seg)?),
                pairs: self.pairs(pairs)?,
            },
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
    Fill(LinkRangeRule),
    Triple(LinkTripleRule),
    Word {
        region: StructWordRegion,
        dst: Vec<Option<StructWordTerm>>,
    },
    Assign {
        region: StructWordRegion,
        dst: Vec<Option<StructWordTerm>>,
    },
    Call {
        seg: SegId,
        tag: String,
        params: Vec<u8>,
        ins: Vec<(usize, usize)>,
        outs: Vec<(usize, usize)>,
        stride: usize,
        count: usize,
    },
    Publish {
        seg: SegId,
        pairs: Vec<(usize, usize)>,
    },
    Region {
        region: RowBinExtRegion,
        dst: Vec<Option<RowBinExtTerm>>,
    },
}

// Write each destination word of a validated region: `(A & (B ^ cross)) ^ C'`
// on every active lane, `C'` being `C` without the destination.
fn assign(layout: &Layout, region: &StructWordRegion, dst: &[Option<StructWordTerm>], words: &mut [u64]) {
    let base = layout.word_range(region.seg).start;
    for (row, dst) in region.rows.iter().zip(dst) {
        let Some(t) = dst else { continue };
        for lane in row.active_start..row.active_start + row.active_count {
            let at = base + ((lane << region.word_vars) | t.word_idx as usize);
            words[at] = 0;
            let cross = row.b_cross.map_or(0, |x| {
                let l = x.lane_base + (lane - row.active_start);
                x.op.apply(words[layout.word_range(x.seg).start + ((l << x.word_vars) | x.word_idx as usize)])
            });
            let w = &words[layout.word_range(region.seg)];
            let v = |l: &StructWordLin| StructWordRegion::eval_lin(l, w, region.word_vars, lane);
            let value = (v(&row.a) & (v(&row.b) ^ cross)) ^ v(&row.c);
            words[at] = value;
        }
    }
}

/// A piece at registration values. Its segment numbers are piece-local
/// until [`Piece::install`] maps them.
pub struct Piece {
    items: Vec<Item>,
}

enum Table<'a> {
    Whole(&'a mut [u64]),
    Local(&'a mut [u64]),
    Prefilled,
}

impl Table<'_> {
    fn whole(&mut self) -> R<&mut [u64]> {
        match self {
            Self::Whole(w) => Ok(w),
            _ => Err("Lean piece requires the whole table".into()),
        }
    }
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
    /// The variables of the segment a piece made of one row region is installed over
    /// (`RowBinExtRegion::segment_vars`); `None` for any other piece.
    pub fn region_segment_vars(&self) -> Option<usize> {
        match self.items.as_slice() {
            [Item::Region { region, .. }] => Some(region.segment_vars()),
            _ => None,
        }
    }

    /// Register every row and link with piece-local segment `i` mapped to
    /// `segs[i]`, and fill what they define in `words`, in order.
    pub fn install(
        self,
        layout: &Layout,
        segs: &[SegId],
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        self.install_inner(layout, segs, Table::Whole(words), spec)
    }

    /// Register the checks on prefilled segments. Reject any template that
    /// asks to assign values or change the public statement.
    pub(crate) fn install_constraints(
        self,
        layout: &Layout,
        segs: &[SegId],
        spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        self.install_inner(layout, segs, Table::Prefilled, spec)
    }

    /// A single segment borrowed from a split table. Only field rows can
    /// assign cells here. Word rows and links constrain existing words.
    pub(crate) fn install_local(
        self,
        layout: &Layout,
        seg: SegId,
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        if seg.0 >= layout.segments().len() || layout.word_range(seg).len() != words.len() {
            return Err("Lean piece segment length".into());
        }
        self.install_inner(layout, &[seg], Table::Local(words), spec)
    }

    fn install_inner(
        self,
        layout: &Layout,
        segs: &[SegId],
        mut table: Table<'_>,
        spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        if !matches!(table, Table::Whole(_)) {
            for item in &self.items {
                match item {
                    Item::Word { dst, .. } if dst.iter().all(Option::is_none) => {}
                    Item::Region { dst, .. } if matches!(table, Table::Local(_)) || dst.iter().all(Option::is_none) => {}
                    Item::Link { copy: false, .. } | Item::Triple(_) => {}
                    _ => return Err("Lean piece requires the whole table".into()),
                }
            }
        }
        let seg = |local: SegId| {
            segs.get(local.0)
                .copied()
                .filter(|s| s.0 < layout.segments().len())
                .ok_or("Lean piece segment")
        };
        if matches!(&table, Table::Whole(w) if w.len() != layout.words()) {
            return Err("Lean piece table".into());
        }
        let copy = |rule: &LinkRangeRule, words: &mut [u64]| -> R<()> {
            let (src, dst) = (layout.word_range(rule.src_seg), layout.word_range(rule.dst_seg));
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
            Ok(())
        };
        for item in self.items {
            match item {
                Item::Link { mut rule, copy: assign } => {
                    rule.src_seg = seg(rule.src_seg)?;
                    rule.dst_seg = seg(rule.dst_seg)?;
                    if assign {
                        copy(&rule, table.whole()?)?;
                    }
                    spec.link_ranges.push(rule);
                }
                Item::Fill(mut rule) => {
                    rule.src_seg = seg(rule.src_seg)?;
                    rule.dst_seg = seg(rule.dst_seg)?;
                    copy(&rule, table.whole()?)?;
                }
                Item::Triple(mut rule) => {
                    rule.a_seg = seg(rule.a_seg)?;
                    rule.b_seg = seg(rule.b_seg)?;
                    rule.c_seg = seg(rule.c_seg)?;
                    spec.link_triples.push(rule);
                }
                Item::Word { mut region, dst } => {
                    region.seg = seg(region.seg)?;
                    for row in &mut region.rows {
                        if let Some(x) = &mut row.b_cross {
                            x.seg = seg(x.seg)?;
                        }
                    }
                    region
                        .validate(layout)
                        .map_err(|e| format!("Lean piece word region: {e:?}"))?;
                    if let Table::Whole(w) = &mut table {
                        assign(layout, &region, &dst, w);
                    }
                    spec.word_regions.push(region);
                }
                Item::Assign { mut region, dst } => {
                    region.seg = seg(region.seg)?;
                    for row in &mut region.rows {
                        if let Some(x) = &mut row.b_cross {
                            x.seg = seg(x.seg)?;
                        }
                    }
                    region
                        .validate(layout)
                        .map_err(|e| format!("Lean piece word region: {e:?}"))?;
                    assign(layout, &region, &dst, table.whole()?);
                }
                Item::Call {
                    seg: local,
                    tag,
                    params,
                    ins,
                    outs,
                    stride,
                    count,
                } => {
                    // The coprocessors of a key, by name. `keccak-p12`
                    // (`Dsig.Sheetpan.Perm.call`) is the Keccak coprocessor
                    // of the tree segment: 25 words in, 25 words out.
                    let (src, dst) = match (tag.as_str(), &params[..], &ins[..], &outs[..]) {
                        ("keccak-p12", [], &[(src, 25)], &[(dst, 25)]) => (src, dst),
                        _ => return Err(format!("Lean piece calls {tag:?}, which this key does not run").into()),
                    };
                    let range = layout.word_range(seg(local)?);
                    let w = &mut table.whole()?[range];
                    let end = |base: usize| {
                        count
                            .checked_sub(1)
                            .and_then(|i| i.checked_shl(stride as u32))
                            .and_then(|o| base.checked_add(o)?.checked_add(32))
                            .is_some_and(|e| e <= w.len())
                    };
                    if count > 0 && !(end(src) && end(dst)) {
                        return Err("Lean piece Keccak range".into());
                    }
                    for i in 0..count {
                        let (from, to) = (src + (i << stride), dst + (i << stride));
                        let mut state: [u64; 25] = w[from..from + 25].try_into().unwrap();
                        keccak_p12(&mut state);
                        w[to..to + 25].copy_from_slice(&state);
                        w[to + 25..to + 32].fill(0);
                    }
                }
                Item::Publish { seg: local, pairs } => {
                    let range = layout.word_range(seg(local)?);
                    for (i, w) in pairs {
                        let at = range.start + w;
                        if at >= range.end {
                            return Err("Lean piece statement word".into());
                        }
                        let positions = &mut spec.dynamic_positions;
                        match i.cmp(&positions.len()) {
                            std::cmp::Ordering::Less => positions[i] = at,
                            std::cmp::Ordering::Equal => positions.push(at),
                            std::cmp::Ordering::Greater => {
                                return Err("Lean piece statement position".into());
                            }
                        }
                    }
                }
                Item::Region { mut region, dst } => {
                    region.seg = seg(region.seg)?;
                    region
                        .validate(layout)
                        .map_err(|e| format!("Lean piece region: {e:?}"))?;
                    let w: &mut [u64] = match &mut table {
                        Table::Whole(words) => &mut words[layout.word_range(region.seg)],
                        Table::Local(words) => words,
                        Table::Prefilled => {
                            spec.binext_regions.push(region);
                            continue;
                        }
                    };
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

impl Piece {
    /// Append the rows of a piece made of row regions to `reg`, the region
    /// the caller is building: piece-local segment 0 is `reg.seg`, and each
    /// region must have `reg`'s lane and slot variables and no region-level
    /// settings (packed slots, minimum row variables, tail lanes), which
    /// stay `reg`'s. A row that defines a cell needs the table, so such a
    /// piece is installed, not appended.
    pub fn extend(self, reg: &mut RowBinExtRegion) -> R<()> {
        for item in self.items {
            let Item::Region { region, dst } = item else {
                return Err("Lean piece appends only rows".into());
            };
            if region.seg != SegId(0)
                || region.lane_vars != reg.lane_vars
                || region.slot_vars != reg.slot_vars
                || region.packed_gf64_slots != 0
                || region.min_row_vars != 0
                || region.tail_lane_start != 0
                || region.tail_lane_end != usize::MAX
                || dst.iter().any(Option::is_some)
            {
                return Err("Lean piece rows do not fit the region".into());
            }
            reg.rows.extend(region.rows);
        }
        Ok(())
    }
}

/// Append template `bytes` at parameter words `ps` to `reg`.
fn extend_with(
    cache: &'static std::sync::OnceLock<R<Template>>,
    bytes: &[u8],
    ps: &[u64],
    reg: &mut RowBinExtRegion,
) -> R<()> {
    cache
        .get_or_init(|| Template::decode(bytes))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(ps)?
        .extend(reg)
}

/// The Keccak GKR segment at `rounds` pack rounds a layer (`KeccakRows.template`).
pub fn keccak_segment(rounds: usize) -> R<Piece> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    T.get_or_init(|| Template::decode(KECCAK)).as_ref().map_err(Clone::clone)?.piece(&[rounds as u64])
}

/// The rows of the two layer regions of a Keccak GKR segment that another circuit surrounds
/// (`KeccakRows.layerRowsA`, `layerRowsB`), appended to `ka` and `kb`.
pub fn keccak_layers(ka: &mut RowBinExtRegion, kb: &mut RowBinExtRegion) -> R<()> {
    static A: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    static B: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    extend_with(&A, KECCAK_KA, &[], ka)?;
    extend_with(&B, KECCAK_KB, &[], kb)
}

/// `count` degree-four monomial rounds `[c0, c2, c3, c4]` from lane `start`
/// of `reg` (`Dsig.Sheetpan.Chain.deg4`): lane `start + k` holds the claim,
/// the message, `r`, `t1`, `t2`, slot 7 of lane `t3 + k` holds `t3`, and the
/// next claim is slot 0 of the next lane. `ChainSound.deg4_chain` states that
/// the last claim is the first reduced by `Radix4FftGkrSpec::verify`'s rounds.
pub fn deg4_chain(reg: &mut RowBinExtRegion, start: usize, count: usize, t3: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    let ps = [reg.lane_vars, start, count, t3].map(|x| x as u64);
    extend_with(&T, CHAIN4, &ps, reg)
}

/// The claim of a chain at lane `start` of `reg` is zero (`Dsig.Sheetpan.Chain.zero`, `ChainSound.zero_claim`).
pub fn zero_claim(reg: &mut RowBinExtRegion, start: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    extend_with(&T, CHAIN_ZERO, &[reg.lane_vars, start].map(|x| x as u64), reg)
}

/// `count` degree-two rounds `[c0, c2]` from lane `start` of `reg`
/// (`Dsig.Sheetpan.Chain.deg2`): lane `start + k` holds the claim, the
/// message, `r` and `t = r c2`, and the next claim is slot 0 of the next
/// lane. `ChainSound.deg2_chain` states that the last claim is the first
/// reduced by `verify_quad_inner`'s rounds.
pub fn deg2_chain(reg: &mut RowBinExtRegion, start: usize, count: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    let ps = [reg.lane_vars, start, count].map(|x| x as u64);
    extend_with(&T, CHAIN2, &ps, reg)
}

/// `count` degree-three rounds `[p0, p2, p3]` from lane `start` of `reg`
/// (`Dsig.Sheetpan.Chain.deg3`): lane `start + k` holds the claim, the
/// message, `r`, `a = claim r`, `b = (p2 + p3)(r + x)` and
/// `c = (r + r^2)(p2 + p0 + a + b)` for `x = domain_node(2)`, and the next
/// claim is slot 0 of the next lane. `ChainSound.deg3_chain` states that
/// `dsig_field::sumcheck`'s degree-three rounds accept the lanes' messages
/// and reduce the first claim to the last.
pub fn deg3_chain(reg: &mut RowBinExtRegion, start: usize, count: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    let ps = [reg.lane_vars, start, count].map(|x| x as u64);
    extend_with(&T, CHAIN3, &ps, reg)
}

/// `count` degree-two Lagrange rounds `[p0, p2]` from lane `start` of `reg`
/// (`Dsig.Sheetpan.Chain.deg2l`): lane `start + k` holds the claim, the
/// message, `r`, `c2`, `claim x` and `(r^2 + r) c2` for `x = domain_node(2)`,
/// and the next claim is slot 0 of the next lane. `ChainSound.deg2l_chain`
/// states that `dsig_field::sumcheck`'s degree-two rounds accept the lanes'
/// messages and reduce the first claim to the last.
pub fn deg2l_chain(reg: &mut RowBinExtRegion, start: usize, count: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    let ps = [reg.lane_vars, start, count].map(|x| x as u64);
    extend_with(&T, CHAIN2L, &ps, reg)
}

/// `count` Gruen rounds `[c1, c2]` from lane `start` of `reg`
/// (`Dsig.Sheetpan.Chain.gruen`): lane `start + k` holds the claim, the
/// message, `tau`, `r`, `t0 = tau (c1 + c2)` and `t1 = r c2`, and the next
/// claim is slot 0 of the next lane. `ChainSound.gruen_chain` states that the
/// last claim is the first reduced round by round to `q(r)`, `q` the
/// quadratic whose `eq(tau, ·)`-weighted sum over `{0, 1}` is the claim.
pub fn gruen_chain(reg: &mut RowBinExtRegion, start: usize, count: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    let ps = [reg.lane_vars, start, count].map(|x| x as u64);
    extend_with(&T, CHAIN_GRUEN, &ps, reg)
}

/// `count` degree-three monomial rounds `[c0, c2, c3]` from lane `start` of
/// `reg` (`Dsig.Sheetpan.Chain.deg3m`): lane `start + k` holds the claim, the
/// message, `r`, `t = r c3` and `u = r (c2 + t)`, and the next claim is slot 0
/// of the next lane. `ChainSound.deg3m_chain` states that the last claim is
/// the first reduced round by round to `p(r)`, `p` the cubic with
/// `p(0) + p(1)` the claim.
pub fn deg3m_chain(reg: &mut RowBinExtRegion, start: usize, count: usize) -> R<()> {
    static T: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    let ps = [reg.lane_vars, start, count].map(|x| x as u64);
    extend_with(&T, CHAIN3M, &ps, reg)
}

/// `count < 32` Lagrange rounds of degree `deg` (8, 9 or 10) from lane `base`
/// of `reg`, a multiple of 32 (`Dsig.Sheetpan.HighDeg`): block 0 holds each
/// round's claim, `r` and `p0, p2, …, p6`, block 1 the rest of the message,
/// blocks 2.. the products ([`crate::gadgets::SumcheckHighDegLayout`]
/// places the cells). `HighDegSound.deg8_chain`, `deg9_chain` and
/// `deg10_chain` state that `dsig_field::sumcheck`'s rounds accept the lanes'
/// messages and reduce the first claim to the last.
pub fn high_deg_chain(reg: &mut RowBinExtRegion, deg: usize, base: usize, count: usize) -> R<()> {
    static T8: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    static T9: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    static T10: std::sync::OnceLock<R<Template>> = std::sync::OnceLock::new();
    if !base.is_multiple_of(32) || count == 0 || count >= 32 {
        return Err(format!("degree-{deg} rounds at lane {base}, count {count}"));
    }
    let ps = [reg.lane_vars, base, count].map(|x| x as u64);
    match deg {
        8 => extend_with(&T8, CHAIN8, &ps, reg),
        9 => extend_with(&T9, CHAIN9, &ps, reg),
        10 => extend_with(&T10, CHAIN10, &ps, reg),
        _ => Err(format!("no Lean template for degree-{deg} rounds")),
    }
}
