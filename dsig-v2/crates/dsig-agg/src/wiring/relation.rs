//! The wiring equations, read from the loaded `wots_merkle_wiring` descriptor.
//!
//! A statement fills the descriptor's public columns ([`WiringPub`]); this module turns the
//! descriptor's gates and LinMem buses into the `GF(2)` equations the wiring sumcheck proves,
//! one [`PermInfo`] per permutation. Nothing here knows what a sponge, a digest copy or an
//! expected digest is: those are the gates `first_block`, `sponge_xor`, `block_const`, `root_bit`
//! and the buses `digest_copy`, `sponge_copy` of the Lean emitter, and a different descriptor
//! gives different equations.
//!
//! # From the descriptor to equations
//!
//! The descriptor's two tables are the input (`kin`) and output (`kout`) sides of its one
//! `Keccak-f` call; that call's committed bit columns are the boundary table `T` the sumcheck
//! reads. Every other committed column is an auxiliary to eliminate. Its value is either fixed by
//! a bus or chosen freely per row:
//!
//! * a LinMem bus with one push and one pop term, whose pushed value is a `T` column and whose
//!   popped value is an auxiliary, binds that auxiliary on every active pop row to the `T` bit
//!   of the unique push row with the same key. Pushes and pops must match one to one; this is
//!   the destination uniqueness that `compileWotsMerkleWiringDescriptor_sound` assumes, and
//!   with it the multiset equality says exactly "bound auxiliary = pushed bit";
//! * an unbound auxiliary is existentially quantified on its row.
//!
//! Every committed column must carry a booleanity gate, so the gates of one row, with its public
//! values substituted, define a relation on `{0,1}^committed`. Its projection onto `T` and the
//! bound auxiliaries is computed by enumeration. It must be an affine subspace given by at most
//! one equation, and that equation must involve the row's own `T` bit: that is the shape
//! `T[x] + c_x + sum_{y in S_x} T[y] = 0` the sumcheck proves. Anything else is refused, never
//! dropped.
//!
//! # The statement encoding
//!
//! The descriptor's public columns are filled byte by byte (in runs, [`Run`]): the 8 rows of byte `c`
//! of permutation `p` share their flag columns, a bit column holds bit `k` of one byte, and key
//! columns hold the permutation, the row (`8 c + k`), or a link. The column names this encoding
//! fills are [`KIN_COLUMNS`] and [`KOUT_COLUMNS`]; a descriptor with any other public column is
//! refused. Rows outside the bytes `0..200` of a state, and permutations past the statement's,
//! have all public columns zero, and the descriptor must leave such rows unconstrained.


use dsig_field::{Fp, par};
use dsig_piop::PiopDescriptor;
use dsig_piop::ir::{BusKind, ColumnKind, Expr, KeccakVariant};

use super::{DIGEST_BYTES, LANES, ROW_VARS, STATE_BYTES, WiringError};

/// Equations of one permutation's states: for every anchored input bit `x` (lane `x / 64`, byte
/// `x / 8 mod 8` set in `masks`), `T_in[p, x] + c_x + [chain] T_out[p - 1, x] + [copy into x's
/// lane from (q, l)] T_out[q, 64 l + x mod 64] = 0`; and, with `expect`, `T_out[p, x] = e_x`
/// for the bits `x < 64 expect_lanes` (Lean `WiringPermInfo`, `PermInfoHolds`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct PermInfo {
    pub perm: u32,
    pub chain: bool,
    /// Anchored-byte mask of each lane (bit `k` = byte `k` of the lane).
    pub masks: [u8; LANES],
    /// Constant byte `c_x` of each anchored state byte (zero elsewhere).
    pub consts: [u8; STATE_BYTES],
    /// `(dest lane, src perm, src lane)` digest copies.
    pub copies: Vec<(u8, u32, u8)>,
    /// The expected digest's bytes, zero past its `8 expect_lanes`.
    pub expect: Option<[u8; DIGEST_BYTES]>,
    /// Output lanes the expected digest fixes, from lane 0.
    pub expect_lanes: u8,
}

/// One byte (8 rows) of the public columns of one table of one permutation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct PubByte {
    /// Bit `f` is flag column `f` of the table's encoding (on all 8 rows).
    pub flags: u8,
    /// Row `8 c + k` of the bit column holds bit `k` of this byte.
    pub bits: u8,
    /// The link column (on all 8 rows).
    pub link: u32,
    /// Row `8 c + k` of the link-row column holds `8 link_byte + k`.
    pub link_byte: u8,
}

/// No bit column on a run (it reads `0`).
pub(super) const NO_BITS: u32 = u32::MAX;

/// Bytes `start .. start + len` of one table of one permutation sharing their flags and link:
/// byte `start + i` has those flags and link, bit-column byte `pool[bits + i]` (`0` with
/// [`NO_BITS`]), and, on an input run with the copy flag, link byte `link_byte + i` (the
/// link-row column is `0` on every other byte; the encoder sets `link_byte: 0` there).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Run {
    pub start: u8,
    pub len: u8,
    pub flags: u8,
    pub link_byte: u8,
    pub link: u32,
    pub bits: u32,
}

/// The runs of one table, permutation by permutation.
#[derive(Default)]
pub(super) struct Runs {
    pub runs: Vec<Run>,
    /// Runs of permutation `p` are `runs[first[p]..first[p + 1]]`.
    pub first: Vec<u32>,
}

impl Runs {
    fn of(&self, p: usize) -> &[Run] {
        &self.runs[self.first[p] as usize..self.first[p + 1] as usize]
    }
}

/// The public columns of a statement: bytes `0..200` of both tables of every permutation, as
/// sorted disjoint runs; bytes outside every run have all public columns zero.
pub(super) struct WiringPub {
    pub perms: usize,
    pub kin: Runs,
    pub kout: Runs,
    /// The bit-column bytes of every run that has them.
    pub bits: Vec<u8>,
}

impl WiringPub {
    /// Byte `c` of table `side` (`0` input, `1` output) of permutation `p`.
    pub fn byte(&self, side: usize, p: usize, c: usize) -> PubByte {
        let runs = if side == IN { &self.kin } else { &self.kout };
        runs.of(p)
            .iter()
            .find(|r| (r.start as usize..r.start as usize + r.len as usize).contains(&c))
            .map_or(PubByte::default(), |r| {
                let i = c - r.start as usize;
                let copy = side == IN && (r.flags >> KIN_COPY) & 1 == 1;
                PubByte {
                    flags: r.flags,
                    bits: if r.bits == NO_BITS { 0 } else { self.bits[r.bits as usize + i] },
                    link: r.link,
                    link_byte: if copy { r.link_byte.wrapping_add(i as u8) } else { 0 },
                }
            })
    }
}

/// How the statement encoding fills a public column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fill {
    /// Flag `f` of the run's flags.
    Flag(u8),
    /// Bit `k` of the run's bit-column byte.
    Bits,
    /// The permutation index.
    Perm,
    /// The row within the state, `8 c + k`.
    Row,
    /// The run's link.
    Link,
    /// `8 link_byte + k`.
    LinkRow,
}

impl Fill {
    fn is_key(self) -> bool {
        matches!(self, Fill::Perm | Fill::Row | Fill::Link | Fill::LinkRow)
    }
}

/// Public columns of the input table the encoding fills: `is_const`/`const` (a constant byte),
/// `copy`/`copy_src`/`copy_slot` (a digest byte copied from output row `copy_slot` of
/// permutation `copy_src`), `sponge`/`id`/`slot` (a continuation block of permutation `id`).
const KIN_COLUMNS: [(&str, Fill); 8] = [
    ("is_const", Fill::Flag(KIN_IS_CONST)),
    ("const", Fill::Bits),
    ("copy", Fill::Flag(KIN_COPY)),
    ("copy_src", Fill::Link),
    ("copy_slot", Fill::LinkRow),
    ("sponge", Fill::Flag(KIN_SPONGE)),
    ("id", Fill::Perm),
    ("slot", Fill::Row),
];
pub(super) const KIN_IS_CONST: u8 = 0;
pub(super) const KIN_COPY: u8 = 1;
pub(super) const KIN_SPONGE: u8 = 2;

/// Public columns of the output table the encoding fills: `digest`/`id`/`slot` (a digest byte
/// some later input copies), `next`/`next_id` (the state continues into permutation
/// `next_id`), `is_root`/`root` (an expected digest byte).
const KOUT_COLUMNS: [(&str, Fill); 7] = [
    ("digest", Fill::Flag(KOUT_DIGEST)),
    ("id", Fill::Perm),
    ("slot", Fill::Row),
    ("next", Fill::Flag(KOUT_NEXT)),
    ("next_id", Fill::Link),
    ("is_root", Fill::Flag(KOUT_IS_ROOT)),
    ("root", Fill::Bits),
];
pub(super) const KOUT_DIGEST: u8 = 0;
pub(super) const KOUT_NEXT: u8 = 1;
pub(super) const KOUT_IS_ROOT: u8 = 2;

const FLAGS: usize = 3;
const BYTE_CLASSES: usize = 1 << (FLAGS + 8);
const IN: usize = 0;
const OUT: usize = 1;
const MAX_COMMITTED: usize = 6;
const MAX_BUSES: usize = 8;
/// Fewest permutations per worker of the equation pass.
const MIN_PAR_PERMS: usize = 512;

/// The equation of one row class over its `T` bit and its bound auxiliaries (in table order).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RowEq {
    Free,
    /// `T + konst + sum_{a in aux} bound_a = 0`.
    Eq { konst: bool, aux: u8 },
    /// No boolean assignment satisfies the row's gates.
    Unsat,
    /// The projection is not one equation through `T`.
    Unsupported,
}

/// [`RowEq`] of the 8 rows of a byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ByteEq {
    Free,
    Anchored { konst: u8, aux: u8 },
    Unsat,
    Unsupported,
}

#[derive(Debug)]
struct TableRel {
    /// By `flags << 8 | bits`.
    bytes: Vec<ByteEq>,
    /// By flags: the run class, and the bus popping each auxiliary.
    runs: [RunEq; 1 << FLAGS],
    pop_of: [[u8; 8]; 1 << FLAGS],
    /// By flags: the buses whose addressed side is this table and that are active.
    addressed: [u8; 1 << FLAGS],
    /// By flags: how a run is handled.
    action: [Action; 1 << FLAGS],
}

/// How [`Relation::for_each_perm`] handles a run, by its flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    /// No equation ([`RunEq::Free`]).
    Skip,
    /// Input bytes anchored to constants (bit column or zero) with no bound auxiliary.
    Const,
    /// Input bytes anchored the same way, every bound auxiliary popped through the run's link.
    Linked,
    /// Output bytes anchored to constants with no bound auxiliary (an expected digest).
    Expect,
    /// Byte by byte.
    Slow,
}

#[derive(Debug)]
struct CopyRel {
    /// Side (`IN`/`OUT`) and multiplicity flag value per flags of the push and pop terms.
    push_side: usize,
    pop_side: usize,
    push_active: [bool; 1 << FLAGS],
    pop_active: [bool; 1 << FLAGS],
    /// Auxiliary (index into the pop table's `aux`) the pop binds.
    pop_aux: usize,
    /// The key is the address `(perm, row)` of the push rows (else of the pop rows), and the
    /// other term points at it with `(link, row)` (`ptr_link_row`: `(link, link_row)`).
    addr_is_push: bool,
    ptr_link_row: bool,
}

/// How the equations of a run follow from its flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunEq {
    Free,
    /// Every byte anchored with its bit-column byte as constant and auxiliaries `aux`.
    Bits { aux: u8 },
    /// Every byte anchored with constant `0` and auxiliaries `aux`.
    Zero { aux: u8 },
    Unsat,
    Unsupported,
    /// Byte by byte through [`TableRel::bytes`].
    PerByte,
}

/// The wiring relation of a loaded descriptor.
#[derive(Debug)]
pub(super) struct Relation {
    pin: [u8; 32],
    tables: [TableRel; 2],
    buses: Vec<CopyRel>,
}

fn refuse<T>(msg: impl Into<String>) -> Result<T, WiringError> {
    Err(WiringError::Descriptor(msg.into()))
}

/// The value at `x in {0, 1, 2}` of an expression in one column `c` (others zero).
fn eval_at(e: &Expr, c: usize, x: u64) -> Fp {
    e.eval(|k| if k == c { Fp::new(x) } else { Fp::ZERO })
}

/// Whether `e` is exactly the column `c` (degree one, `e(0) = 0`, `e(1) = 1`, `e(2) = 2`).
fn is_column(e: &Expr) -> Option<usize> {
    let cols = e.columns();
    let [c] = cols.as_slice() else { return None };
    (e.degree() == 1 && (0..3).all(|x| eval_at(e, *c, x) == Fp::new(x))).then_some(*c)
}

/// Whether `e` is a booleanity gate of `c`: a degree-2 polynomial in `c` alone vanishing at
/// `0` and `1` and not at `2`, hence `k c (c - 1)` with `k != 0`.
fn is_booleanity(e: &Expr, c: usize) -> bool {
    e.columns() == [c] && e.degree() == 2 && eval_at(e, c, 0) == Fp::ZERO && eval_at(e, c, 1) == Fp::ZERO && eval_at(e, c, 2) != Fp::ZERO
}

impl Relation {
    pub fn pin(&self) -> &[u8; 32] {
        &self.pin
    }

    /// Read the wiring relation off `d`, refusing every shape it cannot express exactly.
    pub fn from_descriptor(d: &PiopDescriptor) -> Result<Self, WiringError> {
        let [call] = d.keccak_gkr_calls() else { return refuse("expected exactly one Keccak call") };
        if call.variant() != KeccakVariant::Keccak24 || call.midpoint().is_some() {
            return refuse("expected a 24-round Keccak call without midpoint");
        }
        let sides = [call.input(), call.output()];
        if sides[IN].0 == sides[OUT].0 || d.tables().len() != 2 {
            return refuse("expected exactly the Keccak input and output tables");
        }
        let names = ["kin", "kout"];
        let encodings: [&[(&str, Fill)]; 2] = [&KIN_COLUMNS, &KOUT_COLUMNS];
        let table_side = |t: usize| sides.iter().position(|s| s.0 == t);
        let mut fills: [Vec<Option<Fill>>; 2] = Default::default();
        let mut committed: [Vec<usize>; 2] = Default::default();
        for side in [IN, OUT] {
            let t = &d.tables()[sides[side].0];
            // `log_rows` sizes the pinned tables only: the gates and buses are row-uniform and do
            // not depend on it (`compileWotsMerkleWiringDescriptor_eq_resize`), so the statement's
            // instance count sizes the boundary table.
            if t.name() != names[side] || t.log_rows() < ROW_VARS {
                return refuse(format!("Keccak side {side} must be table {} with log_rows >= {ROW_VARS}", names[side]));
            }
            for (ci, col) in t.columns().iter().enumerate() {
                match col.kind() {
                    ColumnKind::Committed => {
                        fills[side].push(None);
                        committed[side].push(ci);
                    }
                    ColumnKind::Public => match encodings[side].iter().find(|(n, _)| *n == col.name()) {
                        Some(&(_, f)) => fills[side].push(Some(f)),
                        None => return refuse(format!("public column {}.{} is not filled by the encoding", t.name(), col.name())),
                    },
                    ColumnKind::Preprocessed => return refuse("preprocessed columns are not supported"),
                }
            }
            if committed[side].len() > MAX_COMMITTED {
                return refuse("too many committed columns");
            }
            // The `T` column first, then the auxiliaries.
            let tcol = sides[side].1;
            committed[side].retain(|&c| c != tcol);
            committed[side].insert(0, tcol);
            for &c in &committed[side] {
                if !d.poly_gates().iter().any(|g| g.table() == sides[side].0 && is_booleanity(g.expr(), c)) {
                    return refuse(format!("committed column {}.{} has no booleanity gate", t.name(), t.columns()[c].name()));
                }
            }
        }
        for g in d.poly_gates() {
            let Some(side) = table_side(g.table()) else { return refuse(format!("gate {} is on no Keccak side", g.name())) };
            for c in g.expr().columns() {
                if fills[side][c].is_some_and(Fill::is_key) {
                    return refuse(format!("gate {} reads a key column", g.name()));
                }
            }
        }

        // Buses.
        let mut buses = Vec::new();
        if d.buses().len() > MAX_BUSES {
            return refuse("too many buses");
        }
        for b in d.buses() {
            if b.kind() != BusKind::LinMem {
                return refuse(format!("bus {} is not a LinMem bus", b.name()));
            }
            let [t0, t1] = b.terms() else { return refuse(format!("bus {} needs one push and one pop term", b.name())) };
            // Push numerators are the multiplicity, pop numerators its negation.
            let flag_of = |term: &dsig_piop::ir::BusTerm, side: usize| -> Result<[Fp; 1 << FLAGS], WiringError> {
                let cols = term.numerator().columns();
                let [c] = cols.as_slice() else { return refuse(format!("bus {}: multiplicity must read one flag column", b.name())) };
                let Some(Fill::Flag(f)) = fills[side][*c] else { return refuse(format!("bus {}: multiplicity must read a flag column", b.name())) };
                let at = |flags: usize| term.numerator().eval(|k| if k == *c { Fp::new(((flags >> f) & 1) as u64) } else { Fp::ZERO });
                Ok(core::array::from_fn(at))
            };
            let (Some(s0), Some(s1)) = (table_side(t0.table()), table_side(t1.table())) else {
                return refuse(format!("bus {}: a term on no Keccak side", b.name()));
            };
            let v0 = flag_of(t0, s0)?;
            let v1 = flag_of(t1, s1)?;
            let activity = |v: &[Fp; 1 << FLAGS], sign: Fp| -> Option<[bool; 1 << FLAGS]> {
                let mut out = [false; 1 << FLAGS];
                for (o, &x) in out.iter_mut().zip(v) {
                    *o = x == sign;
                    if !*o && x != Fp::ZERO {
                        return None;
                    }
                }
                Some(out)
            };
            let neg_one = Fp::ZERO - Fp::ONE;
            let ((push, ps, pa), (pop, qs, qa)) = match (activity(&v0, Fp::ONE), activity(&v1, neg_one), activity(&v0, neg_one), activity(&v1, Fp::ONE)) {
                (Some(a0), Some(a1), _, _) => ((t0, s0, a0), (t1, s1, a1)),
                (_, _, Some(a0), Some(a1)) => ((t1, s1, a1), (t0, s0, a0)),
                _ => return refuse(format!("bus {}: expected a 0/1 push and a 0/1 pop multiplicity", b.name())),
            };
            if push.tuple().len() != 3 || pop.tuple().len() != 3 {
                return refuse(format!("bus {}: tuple shapes", b.name()));
            }
            let committed_entry = |term: &dsig_piop::ir::BusTerm, side: usize| -> Result<(usize, usize), WiringError> {
                let mut found = None;
                for (i, e) in term.tuple().iter().enumerate() {
                    if e.columns().iter().any(|&c| fills[side][c].is_none()) {
                        let c = is_column(e).ok_or_else(|| WiringError::Descriptor(format!("bus {}: committed tuple entry must be a column", b.name())))?;
                        if found.replace((i, c)).is_some() {
                            return refuse(format!("bus {}: more than one committed tuple entry", b.name()));
                        }
                    }
                }
                found.ok_or_else(|| WiringError::Descriptor(format!("bus {}: no committed tuple entry", b.name())))
            };
            let (pi, pc) = committed_entry(push, ps)?;
            let (qi, qc) = committed_entry(pop, qs)?;
            if pi != qi {
                return refuse(format!("bus {}: value entries at different positions", b.name()));
            }
            if pc != sides[ps].1 {
                return refuse(format!("bus {}: the pushed value must be a Keccak boundary column", b.name()));
            }
            let Some(pop_aux) = committed[qs].iter().position(|&c| c == qc).filter(|&a| a > 0) else {
                return refuse(format!("bus {}: the popped value must be an auxiliary column", b.name()));
            };
            let mut keys = Vec::new();
            for (i, (pe, qe)) in push.tuple().iter().zip(pop.tuple()).enumerate() {
                if i == pi {
                    continue;
                }
                let key = |e: &Expr, side: usize| is_column(e).and_then(|c| fills[side][c]).filter(|f| f.is_key());
                match (key(pe, ps), key(qe, qs)) {
                    (Some(a), Some(b2)) => keys.push((a, b2)),
                    _ => return refuse(format!("bus {}: key entry {i} must be a key column on both sides", b.name())),
                }
            }
            // One term's key must be its own row address `(perm, row)`; the other term points at
            // it with `(link, row)` or `(link, link_row)`. Row-level key equality is then byte
            // equality of the pointer, the bit `k` being the same on both sides.
            let address = |f: [Fill; 2]| match f {
                [Fill::Perm, Fill::Row] => Some(0),
                [Fill::Row, Fill::Perm] => Some(1),
                _ => None,
            };
            let pointer = |f: [Fill; 2], perm_at: usize| match (f[perm_at], f[1 - perm_at]) {
                (Fill::Link, Fill::Row) => Some(false),
                (Fill::Link, Fill::LinkRow) => Some(true),
                _ => None,
            };
            let [k0, k1] = keys.as_slice() else { return refuse(format!("bus {}: expected a two-entry key", b.name())) };
            let (push_f, pop_f) = ([k0.0, k1.0], [k0.1, k1.1]);
            let (addr_is_push, ptr_link_row) = match (address(push_f).and_then(|i| pointer(pop_f, i)), address(pop_f).and_then(|i| pointer(push_f, i))) {
                (Some(lr), _) => (true, lr),
                (None, Some(lr)) => (false, lr),
                _ => return refuse(format!("bus {}: the key must be one side's row address and the other's link to it", b.name())),
            };
            // The link-row column (`copy_slot`) is filled on input copy bytes only (a run's
            // `link_byte` counts up there and nowhere else): a pointer reading it must be active
            // on copy bytes only.
            let (ptr_side, ptr_active) = if addr_is_push { (qs, &qa) } else { (ps, &pa) };
            if ptr_link_row && (ptr_side != IN || (0..1 << FLAGS).any(|f| ptr_active[f] && (f >> KIN_COPY) & 1 == 0)) {
                return refuse(format!("bus {}: a link-row pointer must be active on input copy bytes only", b.name()));
            }
            if buses.iter().any(|x: &CopyRel| x.pop_side == qs && x.pop_aux == pop_aux) {
                return refuse(format!("bus {}: auxiliary popped by two buses", b.name()));
            }
            buses.push(CopyRel { push_side: ps, pop_side: qs, push_active: pa, pop_active: qa, pop_aux, addr_is_push, ptr_link_row });
        }

        // Row classes: the projection of each row's gates onto `T` and its bound auxiliaries.
        let tables = [IN, OUT].map(|side| {
            let tidx = sides[side].0;
            let gates: Vec<&Expr> = d.poly_gates().iter().filter(|g| g.table() == tidx).map(|g| g.expr()).collect();
            let cols = &committed[side];
            let row_eq = |flags: usize, bit: bool| -> RowEq {
                let bound: Vec<usize> = (1..cols.len())
                    .filter(|&a| buses.iter().any(|b| b.pop_side == side && b.pop_aux == a && b.pop_active[flags]))
                    .collect();
                let visible = 1 + bound.len();
                let mut proj = 0u64; // bit v set iff visible assignment v is in the projection
                for assign in 0..1usize << cols.len() {
                    let value = |c: usize| -> Fp {
                        if let Some(j) = cols.iter().position(|&x| x == c) {
                            return Fp::new(((assign >> j) & 1) as u64);
                        }
                        match fills[side][c] {
                            Some(Fill::Flag(f)) => Fp::new(((flags >> f) & 1) as u64),
                            Some(Fill::Bits) => Fp::new(bit as u64),
                            _ => Fp::ZERO,
                        }
                    };
                    if gates.iter().all(|g| g.eval(value) == Fp::ZERO) {
                        let mut v = assign & 1;
                        for (j, &a) in bound.iter().enumerate() {
                            v |= ((assign >> a) & 1) << (j + 1);
                        }
                        proj |= 1 << v;
                    }
                }
                project(proj, visible).map_or(RowEq::Unsupported, |eq| match eq {
                    None if proj == 0 => RowEq::Unsat,
                    None => RowEq::Free,
                    Some((konst, aux_visible)) => {
                        let mut aux = 0u8;
                        for (j, &a) in bound.iter().enumerate() {
                            if (aux_visible >> j) & 1 == 1 {
                                aux |= 1 << a;
                            }
                        }
                        RowEq::Eq { konst, aux }
                    }
                })
            };
            let rows: Vec<[RowEq; 2]> = (0..1 << FLAGS).map(|f| [row_eq(f, false), row_eq(f, true)]).collect();
            let bytes: Vec<ByteEq> = (0..BYTE_CLASSES)
                .map(|class| {
                    let (flags, bits) = (class >> 8, class & 0xFF);
                    let eqs: [RowEq; 8] = core::array::from_fn(|k| rows[flags][(bits >> k) & 1]);
                    if eqs.contains(&RowEq::Unsat) {
                        return ByteEq::Unsat;
                    }
                    if eqs.iter().all(|e| *e == RowEq::Free) {
                        return ByteEq::Free;
                    }
                    let RowEq::Eq { aux, .. } = eqs[0] else { return ByteEq::Unsupported };
                    let mut konst = 0u8;
                    for (k, e) in eqs.iter().enumerate() {
                        match *e {
                            RowEq::Eq { konst: c, aux: a } if a == aux => konst |= (c as u8) << k,
                            _ => return ByteEq::Unsupported,
                        }
                    }
                    ByteEq::Anchored { konst, aux }
                })
                .collect();
            let runs: [RunEq; 1 << FLAGS] = core::array::from_fn(|f| {
                let all = |e: &dyn Fn(usize, ByteEq) -> bool| (0..256).all(|v| e(v, bytes[f << 8 | v]));
                let ByteEq::Anchored { aux, .. } = bytes[f << 8] else {
                    return match bytes[f << 8] {
                        e @ (ByteEq::Free | ByteEq::Unsat | ByteEq::Unsupported) if all(&|_, x| x == e) => match e {
                            ByteEq::Free => RunEq::Free,
                            ByteEq::Unsat => RunEq::Unsat,
                            _ => RunEq::Unsupported,
                        },
                        _ => RunEq::PerByte,
                    };
                };
                if all(&|v, x| x == ByteEq::Anchored { konst: v as u8, aux }) {
                    RunEq::Bits { aux }
                } else if all(&|_, x| x == ByteEq::Anchored { konst: 0, aux }) {
                    RunEq::Zero { aux }
                } else {
                    RunEq::PerByte
                }
            });
            let pop_of: [[u8; 8]; 1 << FLAGS] = core::array::from_fn(|f| {
                core::array::from_fn(|a| {
                    buses.iter().position(|b| b.pop_side == side && b.pop_aux == a && b.pop_active[f]).map_or(u8::MAX, |i| i as u8)
                })
            });
            let addressed: [u8; 1 << FLAGS] = core::array::from_fn(|f| {
                buses.iter().enumerate().fold(0u8, |m, (i, b)| {
                    let on = if b.addr_is_push { b.push_side == side && b.push_active[f] } else { b.pop_side == side && b.pop_active[f] };
                    m | ((on as u8) << i)
                })
            });
            let action: [Action; 1 << FLAGS] = core::array::from_fn(|f| match runs[f] {
                RunEq::Free => Action::Skip,
                RunEq::Bits { aux: 0 } | RunEq::Zero { aux: 0 } => if side == IN { Action::Const } else { Action::Expect },
                RunEq::Bits { aux } | RunEq::Zero { aux }
                    if side == IN && (0..8).filter(|a| (aux >> a) & 1 == 1).all(|a| buses[pop_of[f][a] as usize].addr_is_push) =>
                {
                    Action::Linked
                }
                _ => Action::Slow,
            });
            TableRel { bytes, runs, pop_of, addressed, action }
        });
        let rel = Relation { pin: *d.pin(), tables, buses };
        for side in [IN, OUT] {
            if rel.tables[side].bytes[0] != ByteEq::Free || rel.buses.iter().any(|b| (b.push_side == side && b.push_active[0]) || (b.pop_side == side && b.pop_active[0])) {
                return refuse("the descriptor constrains rows whose public columns are all zero");
            }
        }
        Ok(rel)
    }

    /// The equations of `pub_` (permutations in order), each handed to `f`.
    ///
    /// Bus matching is pointer resolution: an active pointer run at bytes `c..c + n` of
    /// permutation `p` with link `t` names the addressed rows `(t, r..r + n)` (`r = c`, or the
    /// run's link row). Per addressed permutation, the named ranges must be disjoint and tile
    /// exactly the bytes where the bus is active on the addressed side: that is the one-to-one
    /// matching of push and pop keys.
    pub fn for_each_perm(&self, pub_: &WiringPub, mut f: impl FnMut(&PermInfo)) -> Result<usize, WiringError> {
        self.for_each_perm_mapped(pub_, |_| (), |info, ()| f(info))
    }

    /// [`Self::for_each_perm`], with `map` applied to each permutation's equations on the
    /// worker that derived them (`f` receives both, in permutation order).
    pub fn for_each_perm_mapped<T: Send>(
        &self,
        pub_: &WiringPub,
        map: impl Fn(&PermInfo) -> T + Sync,
        f: impl FnMut(&PermInfo, T),
    ) -> Result<usize, WiringError> {
        self.for_each_perm_split(pub_, MIN_PAR_PERMS, map, f)
    }

    /// [`Self::for_each_perm_mapped`] with at least `min_par` permutations per worker.
    fn for_each_perm_split<T: Send>(
        &self,
        pub_: &WiringPub,
        min_par: usize,
        map: impl Fn(&PermInfo) -> T + Sync,
        mut f: impl FnMut(&PermInfo, T),
    ) -> Result<usize, WiringError> {
        let perms = pub_.perms;
        if pub_.kin.first.len() != perms + 1 || pub_.kout.first.len() != perms + 1 {
            return Err(WiringError::TableShape);
        }
        let side_runs = |side: usize| if side == IN { &pub_.kin } else { &pub_.kout };
        let bits_of = |r: &Run| -> &[u8] {
            if r.bits == NO_BITS { &[] } else { &pub_.bits[r.bits as usize..r.bits as usize + r.len as usize] }
        };
        let lost = |b: &CopyRel, pointer: bool| {
            // A pointer that names no active row, or an active row nobody names.
            WiringError::Matching(match (b.addr_is_push, pointer) {
                (true, true) | (false, false) => "a pop without a push",
                _ => "a push without a pop",
            })
        };

        // Every pointer of every bus, bucketed by addressed permutation (counting sort).
        #[derive(Clone, Copy, Default)]
        struct Ptr {
            row: u8,
            len: u8,
            src_byte: u8,
            src_perm: u32,
        }
        let st = crate::stages::Stages::start();
        let mut incoming: Vec<(Vec<u32>, Vec<Ptr>)> = Vec::with_capacity(self.buses.len());
        for b in &self.buses {
            let (ptr_side, active) = if b.addr_is_push { (b.pop_side, &b.pop_active) } else { (b.push_side, &b.push_active) };
            let runs = side_runs(ptr_side);
            let mut ptrs: Vec<(u32, Ptr)> = Vec::new();
            for p in 0..perms {
                for r in runs.of(p) {
                    if !active[r.flags as usize] {
                        continue;
                    }
                    let row = if b.ptr_link_row { r.link_byte } else { r.start };
                    if r.link as usize >= perms || row as usize + r.len as usize > STATE_BYTES {
                        return Err(lost(b, true));
                    }
                    ptrs.push((r.link, Ptr { row, len: r.len, src_byte: r.start, src_perm: p as u32 }));
                }
            }
            let mut offs = vec![0u32; perms + 1];
            for &(t, _) in &ptrs {
                offs[t as usize + 1] += 1;
            }
            for t in 0..perms {
                offs[t + 1] += offs[t];
            }
            let mut fill = offs.clone();
            let mut sorted = vec![Ptr::default(); ptrs.len()];
            for &(t, ptr) in &ptrs {
                sorted[fill[t as usize] as usize] = ptr;
                fill[t as usize] += 1;
            }
            incoming.push((offs, sorted));
        }

        st.mark("d.buckets");
        let range = |start: usize, len: usize| -> [u64; 4] {
            // Bits `start..start + len` of a 256-bit mask (`len >= 1`).
            let ones = |n: usize| if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
            let below = |n: usize| -> [u64; 4] { core::array::from_fn(|w| ones(n.saturating_sub(64 * w).min(64))) };
            let (a, b) = (below(start), below(start + len));
            core::array::from_fn(|w| b[w] & !a[w])
        };
        let disjoint = |a: &[u64; 4], b: &[u64; 4]| a.iter().zip(b).all(|(x, y)| x & y == 0);
        // `allow`: a source that is the same byte of permutation `p - 1` goes into the chain
        // term; otherwise every source is a lane copy.
        let one_in = |p: usize, src_of: &mut [[(u32, u8); STATE_BYTES]], allow: bool| -> Result<PermInfo, WiringError> {
            let mut covered = [[0u64; 4]; MAX_BUSES];
            let mut active = [[0u64; 4]; MAX_BUSES];
            for (bi, b) in self.buses.iter().enumerate() {
                let (offs, ptrs) = &incoming[bi];
                covered[bi] = [0; 4];
                active[bi] = [0; 4];
                for ptr in &ptrs[offs[p] as usize..offs[p + 1] as usize] {
                    let m = range(ptr.row as usize, ptr.len as usize);
                    if !disjoint(&covered[bi], &m) {
                        return Err(WiringError::Matching(if b.addr_is_push { "two pops with one key" } else { "two pushes with one key" }));
                    }
                    for (c, x) in covered[bi].iter_mut().zip(m) {
                        *c |= x;
                    }
                    if !b.addr_is_push {
                        for i in 0..ptr.len as usize {
                            src_of[bi][ptr.row as usize + i] = (ptr.src_perm, ptr.src_byte.wrapping_add(i as u8));
                        }
                    }
                }
            }
            let mut info = PermInfo { perm: p as u32, chain: false, masks: [0; LANES], consts: [0; STATE_BYTES], copies: Vec::new(), expect: None, expect_lanes: 0 };
            let mut chain: Option<bool> = None;
            // Lanes receiving a digest copy (bit per lane), their source and copied bytes; read
            // only where the bit is set.
            let mut copy_lanes = 0u32;
            let mut lane_copy = [(0u32, 0u8); LANES];
            let mut lane_copied = [0u8; LANES];
            // Anchored input bytes of the range paths, as a 256-bit mask.
            let mut anchored = [0u64; 4];
            for side in [IN, OUT] {
                let t = &self.tables[side];
                let mut out_anchored = 0u64;
                let mut end = 0usize;
                for r in side_runs(side).of(p) {
                    let (start, len) = (r.start as usize, r.len as usize);
                    if start < end || len == 0 || start + len > STATE_BYTES {
                        return Err(WiringError::TableShape);
                    }
                    end = start + len;
                    let fl = r.flags as usize;
                    let act = t.action[fl];
                    if act == Action::Skip && t.addressed[fl] == 0 {
                        continue;
                    }
                    let run_mask = range(start, len);
                    let mut am = t.addressed[fl];
                    while am != 0 {
                        let bi = am.trailing_zeros() as usize;
                        am &= am - 1;
                        for (a, x) in active[bi].iter_mut().zip(run_mask) {
                            *a |= x;
                        }
                    }
                    let bits = bits_of(r);
                    if act == Action::Skip {
                        continue;
                    }
                    // Input runs anchored to constants only: by range.
                    if act == Action::Const {
                        if *chain.get_or_insert(false) {
                            return Err(WiringError::Descriptor("continuation on some anchored bytes of a state only".into()));
                        }
                        match t.runs[fl] {
                            RunEq::Bits { .. } if !bits.is_empty() => info.consts[start..end].copy_from_slice(bits),
                            _ => info.consts[start..end].fill(0),
                        }
                        for (a, x) in anchored.iter_mut().zip(run_mask) {
                            *a |= x;
                        }
                        continue;
                    }
                    // Output runs anchored to constants (an expected digest): by range.
                    if act == Action::Expect {
                        if end > DIGEST_BYTES {
                            return Err(WiringError::Descriptor("output anchors outside an expected digest".into()));
                        }
                        out_anchored |= ((1u64 << len) - 1) << start;
                        let e = info.expect.get_or_insert([0; DIGEST_BYTES]);
                        match t.runs[fl] {
                            RunEq::Bits { .. } if !bits.is_empty() => e[start..end].copy_from_slice(bits),
                            _ => e[start..end].fill(0),
                        }
                        continue;
                    }
                    // Input runs whose every byte is anchored the same way, with auxiliaries bound
                    // only through the run's own link (pointer-side pops): by range, with the same
                    // checks as the byte loop below.
                    if act == Action::Linked
                        && let RunEq::Bits { aux } | RunEq::Zero { aux } = t.runs[fl]
                    {
                        let mut run_chain = false;
                        let mut copy: Option<(u32, usize)> = None;
                        let mut am = aux;
                        while am != 0 {
                            let a = am.trailing_zeros() as usize;
                            am &= am - 1;
                            let b = &self.buses[t.pop_of[fl][a] as usize];
                            if b.push_side != OUT {
                                return Err(WiringError::Descriptor("a bound auxiliary reads an input bit".into()));
                            }
                            let sc0 = if b.ptr_link_row { r.link_byte as usize } else { start };
                            if allow && p > 0 && r.link as usize == p - 1 && sc0 == start {
                                run_chain = !run_chain;
                            } else if copy.replace((r.link, sc0)).is_some() {
                                return Err(WiringError::Descriptor("two copies into one byte".into()));
                            }
                        }
                        if *chain.get_or_insert(run_chain) != run_chain {
                            return Err(WiringError::Descriptor("continuation on some anchored bytes of a state only".into()));
                        }
                        match t.runs[fl] {
                            RunEq::Bits { .. } if !bits.is_empty() => info.consts[start..end].copy_from_slice(bits),
                            _ => info.consts[start..end].fill(0),
                        }
                        for (a, x) in anchored.iter_mut().zip(run_mask) {
                            *a |= x;
                        }
                        if let Some((q, sc0)) = copy {
                            if sc0 + len > DIGEST_BYTES || sc0 % 8 != start % 8 {
                                return Err(WiringError::Descriptor("a digest copy that is not lane aligned".into()));
                            }
                            // `sc0 = start mod 8`, so each destination lane reads one source lane.
                            let mut c = start;
                            while c < end {
                                let lane = c / 8;
                                let hi = end.min(8 * lane + 8);
                                let src = (q, ((sc0 + c - start) / 8) as u8);
                                if copy_lanes >> lane & 1 == 1 {
                                    if lane_copy[lane] != src {
                                        return Err(WiringError::Descriptor("a digest copy that is not lane aligned".into()));
                                    }
                                } else {
                                    copy_lanes |= 1 << lane;
                                    lane_copy[lane] = src;
                                }
                                let mut m = [0u8; LANES];
                                set_bytes(&mut m, c, hi);
                                lane_copied[lane] |= m[lane];
                                c = hi;
                            }
                        }
                        continue;
                    }
                    let konst_of: &dyn Fn(usize) -> Result<Option<(u8, u8)>, WiringError> = match t.runs[fl] {
                        RunEq::Free => continue,
                        RunEq::Unsat => return Err(WiringError::Rejected("statement: unsatisfiable row")),
                        RunEq::Unsupported => return Err(WiringError::Descriptor("a row class the wiring layout cannot express".into())),
                        RunEq::Bits { aux } => &move |i| Ok(Some((bits.get(i).copied().unwrap_or(0), aux))),
                        RunEq::Zero { aux } => &move |_| Ok(Some((0, aux))),
                        RunEq::PerByte => &|i| match t.bytes[fl << 8 | bits.get(i).copied().unwrap_or(0) as usize] {
                            ByteEq::Free => Ok(None),
                            ByteEq::Unsat => Err(WiringError::Rejected("statement: unsatisfiable row")),
                            ByteEq::Unsupported => Err(WiringError::Descriptor("a row class the wiring layout cannot express".into())),
                            ByteEq::Anchored { konst, aux } => Ok(Some((konst, aux))),
                        },
                    };
                    for i in 0..len {
                        let c = start + i;
                        let Some((konst, aux)) = konst_of(i)? else { continue };
                        if side == OUT {
                            if aux != 0 || c >= DIGEST_BYTES {
                                return Err(WiringError::Descriptor("output anchors outside an expected digest".into()));
                            }
                            out_anchored |= 1 << c;
                            info.expect.get_or_insert([0; DIGEST_BYTES])[c] = konst;
                            continue;
                        }
                        info.masks[c / 8] |= 1 << (c % 8);
                        info.consts[c] = konst;
                        let mut byte_chain = false;
                        let mut copy: Option<(u32, u8)> = None;
                        let mut am = aux;
                        while am != 0 {
                            let a = am.trailing_zeros() as usize;
                            am &= am - 1;
                            let bi = t.pop_of[fl][a] as usize;
                            let b = &self.buses[bi];
                            if b.push_side != OUT {
                                return Err(WiringError::Descriptor("a bound auxiliary reads an input bit".into()));
                            }
                            let (q, sc) = if b.addr_is_push {
                                (r.link, if b.ptr_link_row { r.link_byte.wrapping_add(i as u8) } else { c as u8 })
                            } else if (covered[bi][c / 64] >> (c % 64)) & 1 == 1 {
                                src_of[bi][c]
                            } else {
                                return Err(WiringError::Matching("a pop without a push"));
                            };
                            if allow && p > 0 && q as usize == p - 1 && sc as usize == c {
                                byte_chain = !byte_chain;
                            } else if copy.replace((q, sc)).is_some() {
                                return Err(WiringError::Descriptor("two copies into one byte".into()));
                            }
                        }
                        if *chain.get_or_insert(byte_chain) != byte_chain {
                            return Err(WiringError::Descriptor("continuation on some anchored bytes of a state only".into()));
                        }
                        if let Some((q, sc)) = copy {
                            let lane = c / 8;
                            let src = (q, sc / 8);
                            if (sc as usize) >= DIGEST_BYTES || sc % 8 != (c % 8) as u8 || (copy_lanes >> lane & 1 == 1 && lane_copy[lane] != src) {
                                return Err(WiringError::Descriptor("a digest copy that is not lane aligned".into()));
                            }
                            if copy_lanes >> lane & 1 == 0 {
                                copy_lanes |= 1 << lane;
                                lane_copy[lane] = src;
                            }
                            lane_copied[lane] |= 1 << (c % 8);
                        }
                    }
                }
                if side == OUT && out_anchored != 0 {
                    // The first whole lanes of the output, as many as `expect_lanes`.
                    let bytes = out_anchored.trailing_ones() as usize;
                    if out_anchored >> bytes != 0 || bytes % 8 != 0 {
                        return Err(WiringError::Descriptor("an expected digest that is not the output's first whole lanes".into()));
                    }
                    info.expect_lanes = (bytes / 8) as u8;
                }
            }
            for (bi, b) in self.buses.iter().enumerate() {
                if covered[bi] != active[bi] {
                    // A named row that is not active, or an active row nobody names.
                    let named_inactive = covered[bi].iter().zip(&active[bi]).any(|(c, a)| c & !a != 0);
                    return Err(lost(b, named_inactive));
                }
            }
            let mut le = [0u8; 32];
            for (w, &x) in anchored.iter().enumerate() {
                le[8 * w..8 * w + 8].copy_from_slice(&x.to_le_bytes());
            }
            for (m, &x) in info.masks.iter_mut().zip(&le) {
                *m |= x;
            }
            let mut cl = copy_lanes;
            while cl != 0 {
                let lane = cl.trailing_zeros() as usize;
                cl &= cl - 1;
                if lane_copied[lane] != 0xFF {
                    return Err(WiringError::Descriptor("a digest copy that is not a whole lane".into()));
                }
                let (q, l) = lane_copy[lane];
                info.copies.push((lane as u8, q, l));
            }
            info.chain = chain.unwrap_or(false);
            Ok(info)
        };
        // The chain term first; a permutation it cannot express (say, a message starting with the
        // previous call's digest, whose copy reads permutation `p - 1` on some bytes only) is
        // derived again with every source a lane copy (`deriveOk` of the Lean derivation).
        let one = |p: usize, src_of: &mut [[(u32, u8); STATE_BYTES]]| -> Result<PermInfo, WiringError> {
            one_in(p, src_of, true).or_else(|_| one_in(p, src_of, false))
        };
        // Permutations are independent given the pointer buckets: in parallel for large
        // statements, handed to `f` in order. The first error in permutation order is returned.
        let workers = par::threads().min(perms / min_par.max(1)).max(1);
        if workers == 1 {
            let mut src_of = vec![[(0u32, 0u8); STATE_BYTES]; self.buses.len()];
            for p in 0..perms {
                let info = one(p, &mut src_of)?;
                let t = map(&info);
                f(&info, t);
            }
            return Ok(perms);
        }
        let per = perms.div_ceil(workers);
        let (one, map) = (&one, &map);
        let parts: Vec<Result<Vec<(PermInfo, T)>, WiringError>> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..workers)
                .map(|w| {
                    s.spawn(move || {
                        let mut src_of = vec![[(0u32, 0u8); STATE_BYTES]; self.buses.len()];
                        let range = w * per..((w + 1) * per).min(perms);
                        let mut out = Vec::with_capacity(range.len());
                        for p in range {
                            let info = one(p, &mut src_of)?;
                            let t = map(&info);
                            out.push((info, t));
                        }
                        Ok(out)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().expect("wiring worker panicked")).collect()
        });
        st.mark("d.perms");
        for part in parts {
            for (info, t) in part? {
                f(&info, t);
            }
        }
        st.mark("d.fold");
        Ok(perms)
    }
}

/// Set the bits of bytes `start..end` in the per-lane byte masks.
#[inline]
fn set_bytes(masks: &mut [u8; LANES], start: usize, end: usize) {
    let mut c = start;
    while c < end {
        let lane = c / 8;
        let hi = end.min(8 * lane + 8);
        masks[lane] |= ((0xFFu16 << (c - 8 * lane)) & (0xFFu16 >> (8 * lane + 8 - hi))) as u8;
        c = hi;
    }
}

/// The affine equations of a set `proj` of `{0,1}^n` (bit `v` of `proj` = vector `v`):
/// `None` (outer) if it is not an affine subspace cut out by at most one equation through
/// coordinate 0, else `Some(None)` for no equation (or the empty set) and `Some(Some((c, a)))`
/// for `x_0 + sum_j a_j x_{j+1} = c`.
#[allow(clippy::type_complexity)]
fn project(proj: u64, n: usize) -> Option<Option<(bool, u8)>> {
    if proj == 0 {
        return Some(None);
    }
    let size = 1usize << n;
    let members: Vec<usize> = (0..size).filter(|v| (proj >> v) & 1 == 1).collect();
    // Every functional constant on the set, with its value.
    let eqs: Vec<(usize, bool)> = (1..size)
        .filter_map(|a| {
            let val = |v: usize| (a & v).count_ones() & 1 == 1;
            let c = val(members[0]);
            members.iter().all(|&v| val(v) == c).then_some((a, c))
        })
        .collect();
    // The set must be exactly the solutions of those equations.
    let solutions = (0..size).filter(|&v| eqs.iter().all(|&(a, c)| ((a & v).count_ones() & 1 == 1) == c)).count();
    if solutions != members.len() {
        return None;
    }
    match eqs.as_slice() {
        [] => Some(None),
        [(a, c)] if a & 1 == 1 => Some(Some((*c, (a >> 1) as u8))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The parallel pass hands `f` exactly the serial pass's equations, in order.
    #[test]
    fn parallel_and_serial_passes_agree() {
        let rel = Relation::from_descriptor(super::super::wots_merkle_descriptor()).unwrap();
        let calls = super::super::tests::many_xmss_calls(16);
        let columns = super::super::public_columns(&calls, 2048).unwrap();
        let collect = |min_par: usize| {
            let mut out = Vec::new();
            rel.for_each_perm_split(&columns, min_par, |info| info.consts.iter().map(|&v| v as u64).sum::<u64>(), |info, s| out.push((info.clone(), s)))
                .unwrap();
            out
        };
        let serial = collect(usize::MAX);
        assert!(columns.perms >= 4 * 64 && par::threads() >= 1);
        assert_eq!(collect(64), serial);
        assert_eq!(collect(1), serial);
    }

    /// The interpreter's row classes of the pinned descriptor are the projections of the Lean
    /// row relations `wiringKinRow_iff` / `wiringKoutRow_iff` onto the boundary bit and the bound
    /// auxiliaries (`block` when `copy`, `prev` when `sponge`), for every flag combination and
    /// constant byte.
    #[test]
    fn row_classes_are_the_lean_row_relations_projected() {
        let rel = Relation::from_descriptor(super::super::wots_merkle_descriptor()).unwrap();
        let (block, prev) = (1u8 << 1, 1u8 << 2);
        for flags in 0..1usize << FLAGS {
            for bits in [0x00usize, 0xFF, 0xA5] {
                let flag = |f: u8| (flags >> f) & 1 == 1;
                let (is_const, copy, sponge) = (flag(KIN_IS_CONST), flag(KIN_COPY), flag(KIN_SPONGE));
                let chained = if sponge { prev } else { 0 };
                let expected = match (is_const, copy) {
                    // `block = const` and `block = copied bit`: an equation without the row's bit.
                    (true, true) => ByteEq::Unsupported,
                    (true, false) => ByteEq::Anchored { konst: bits as u8, aux: chained },
                    (false, true) => ByteEq::Anchored { konst: 0, aux: block | chained },
                    (false, false) => ByteEq::Free,
                };
                assert_eq!(rel.tables[IN].bytes[flags << 8 | bits], expected, "kin flags {flags:03b} bits {bits:#x}");
                let expected = if (flags >> KOUT_IS_ROOT) & 1 == 1 { ByteEq::Anchored { konst: bits as u8, aux: 0 } } else { ByteEq::Free };
                assert_eq!(rel.tables[OUT].bytes[flags << 8 | bits], expected, "kout flags {flags:03b} bits {bits:#x}");
            }
        }
    }
}
