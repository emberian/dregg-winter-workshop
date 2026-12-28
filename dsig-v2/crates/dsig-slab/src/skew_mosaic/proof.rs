// SPDX-License-Identifier: AGPL-3.0-or-later
//! One proof that a registered book runs from a public entry tuple to a
//! public exit tuple. The schedule (which region ran at which step) is
//! private. Only the lane capacity of each region is public.
//!
//! The receiver needs the book, the statement, the capacities and the mode.
//! It reads no circuit, lane order or count from the proof. All regions, the
//! continuation and the receiver's own bookkeeping share one slab opening
//! with the framing of the registered CFG proofs.
//!
//! # What an accepted proof says
//!
//! Call a lane live when its `active` word is one. The receiver keeps one
//! stamp per physical lane, a copy of the lane's `active`, `continues`, entry
//! clock and exit tuple beside a private step index, and checks:
//!
//! * `active` and `continues` are the words zero or one, and a lane that is
//!   not live continues nowhere;
//! * a live lane of step `i` has entry clock `first + i` and exit clock
//!   `first + i + 1`, where `first` is the statement's entry clock, and
//!   `order[i]` is that lane. So no two live lanes share a step, and the
//!   clock cannot return to an earlier value or wrap;
//! * the statement's entry tuple is the entry tuple of a live lane, and the
//!   exit tuple of a live lane that continues is the entry tuple of a live
//!   lane of the same or a later tier;
//! * the exit tuple of a live lane that does not continue is the statement's.
//!
//! The live lanes are therefore exactly one chain: the chain from the entry
//! tuple has steps 0, 1, 2, ..., it must stop before the lanes run out, and
//! it can stop only on the statement's exit tuple, at the public step
//! `exit clock - first - 1`. A live lane of a later step would have to
//! continue past the last lane, and one of an earlier step is the chain's.
//! Every lane satisfies its region's circuit, and a region's literals are
//! multiples of `active`, so the chain's lanes are steps of the book.
//!
//! A proof fixes the clock to advance by one per step. The number of steps is
//! then the public difference of the two clocks. [`SkewMosaicBook::prepare`]
//! alone accepts any strictly increasing clock.
//!
//! # Ports
//!
//! A read of the registered text or rodata table is a lookup of
//! `(index, outputs)` by every live lane. Regions with memory, store, shift,
//! span or call ports are refused with [`Error::Port`]: those ports are
//! chronological, and a lane carries no cursor that would place its accesses
//! among those of the other lanes. For such a book the statement's memory
//! must be unchanged and its tape empty, as `prepare` requires.

use super::*;
use crate::cfg_slab::{Book, CfgError, Table, Tables, backend, record};
use crate::{IntMulCo, MulShape, RaggedRegionSpec, RaggedSimdWordAndCo, Wiring};
use dsig_field::rng::XofRng;

pub use crate::cfg_slab::CfgMode as SkewMode;

const MAX: usize = 1 << 24;
// Words of a stamp. The exit tuple follows.
const ONE: usize = 0;
const LIVE: usize = 1;
const CONT: usize = 2;
const HALT: usize = 3;
const STEP: usize = 4;
const SLOT: usize = 5;
const CLOCK: usize = 6;
const EXIT: usize = 7;

impl From<CfgError> for Error {
    fn from(e: CfgError) -> Self {
        match e {
            CfgError::Capacity => Error::Capacity,
            CfgError::Backend(s) => Error::Backend(s),
            _ => Error::Proof,
        }
    }
}

/// Public lane capacities, one power of two per region of the book. A hiding
/// proof gives every region at least one lane; choose the capacities before
/// seeing a private run. A transparent proof may omit a region with zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkewShape {
    pub lanes: Vec<usize>,
}

struct Group {
    region: usize,
    table: Table,
    base: usize,
    mask: Option<SegId>,
}

struct Plan<'a> {
    book: Book<'a>,
    groups: Vec<Group>,
    stamps: SegId,
    order: SegId,
    stamp_width: usize,
    first: u64,
}

// A fixed public table. Every row starts with a one, so the zero rows that
// fill the table up to a power of two are no row of it.
fn fixed(
    t: &mut Tables,
    out: &mut Vec<(Table, Vec<u64>)>,
    width: usize,
    rows: impl IntoIterator<Item = Vec<u64>>,
) -> Table {
    let stride = width.next_power_of_two();
    let mut data = Vec::new();
    for row in rows {
        data.extend(row);
        data.resize(data.len().next_multiple_of(stride), 0);
    }
    let n = (data.len() / stride).max(2).next_power_of_two();
    data.resize(n * stride, 0);
    let table = Table::new(t, n, stride);
    out.push((table, data));
    table
}

// Shared receiver policy. A proof format can further restrict the supported
// circuits and ports, but neither accepts effects it cannot check.
pub(super) fn checked_steps(book: &SkewMosaicBook, s: &Statement) -> Result<u64> {
    book.validate()?;
    let arity = book.continuation_arity;
    if s.entry.len() != arity || s.exit.len() != arity {
        return Err(Error::Link);
    }
    for r in &book.regions {
        if r.ports.iter().any(|p| !matches!(p, Port::Read { .. })) {
            return Err(Error::Port);
        }
        if r.circuit.word_and_mul_rows().is_none() || r.circuit.word_system().num_rows() == 0 {
            return Err(Error::Shape);
        }
    }
    if s.initial
        .keys()
        .chain(s.final_memory.keys())
        .any(|&k| k & 7 != 0 || cell(&s.initial, k) != cell(&s.final_memory, k))
    {
        return Err(Error::Memory);
    }
    if !s.tape.is_empty() {
        return Err(Error::Tape);
    }
    let first = s.entry[book.clock];
    s.exit[book.clock]
        .checked_sub(first)
        .filter(|&n| n > 0)
        .ok_or(Error::Clock)
}

impl<'a> Plan<'a> {
    fn new(book: &'a SkewMosaicBook, s: &Statement, shape: &SkewShape, mode: SkewMode) -> Result<Self> {
        let steps = checked_steps(book, s)?;
        let first = s.entry[book.clock];
        let arity = book.continuation_arity;
        let hiding = matches!(mode, SkewMode::Hiding(_));
        if shape.lanes.len() != book.regions.len()
            || shape
                .lanes
                .iter()
                .any(|&n| n > MAX || !(n.is_power_of_two() || (!hiding && n == 0)))
        {
            return Err(Error::Capacity);
        }
        let mut tables = Tables::default();
        let mut public = Vec::new();
        let mut groups = Vec::new();
        let mut total = 0usize;
        for (i, (&n, r)) in shape.lanes.iter().zip(&book.regions).enumerate() {
            if n == 0 {
                continue;
            }
            let width = r.circuit.num_words().next_power_of_two();
            if n > MAX / width || total > MAX - n {
                return Err(Error::Capacity);
            }
            let table = Table::new(&mut tables, n, width);
            let mask = (!r.circuit.word_and_mul_rows().unwrap().is_empty())
                .then(|| tables.add(MulShape::WORD.mask_segment_vars()));
            groups.push(Group {
                region: i,
                table,
                base: total,
                mask,
            });
            total += n;
        }
        let slots = total.max(2).next_power_of_two();
        if total == 0 || steps > total as u64 {
            return Err(Error::Capacity);
        }
        let width = (arity + 1).next_power_of_two();
        let stamp_width = (EXIT + arity).next_power_of_two();
        let root = Table::new(&mut tables, 1, width);
        let end = Table::new(&mut tables, 1, width);
        let stamps = Table::new(&mut tables, slots, stamp_width);
        let order = Table::new(&mut tables, slots, 1);
        // Row `i` is the two clocks of step `i`. A step whose exit clock would
        // wrap is no step: its row is zero, and a live lane's begins with 1.
        let seq = fixed(
            &mut tables,
            &mut public,
            3,
            (0..slots as u64).map(|i| match first.checked_add(i + 1) {
                Some(next) => vec![1, next - 1, next],
                None => vec![0; 3],
            }),
        );
        let control = fixed(
            &mut tables,
            &mut public,
            4,
            [[1u64, 0, 0, 0], [1, 1, 1, 0], [1, 1, 0, 1]].map(Vec::from),
        );
        // A table no present region reads is left out.
        let reads = [(&book.text, true), (&book.rodata, false)].map(|(rows, is_text)| {
            let read = groups.iter().any(|g| {
                let ports = &book.regions[g.region].ports;
                ports.iter().any(|p| matches!(p, Port::Read { text, .. } if *text == is_text))
            });
            rows.first().filter(|_| read).map(|row| {
                let cols = row.len();
                let table = fixed(
                    &mut tables,
                    &mut public,
                    2 + cols,
                    rows.iter().enumerate().map(|(i, row)| {
                        let mut v = vec![1, i as u64];
                        v.extend(row);
                        v
                    }),
                );
                (table, cols)
            })
        });

        // Edges of one tier see the entries of that tier and of later ones.
        let mut specs = Vec::new();
        for tier in [Tier::Fast, Tier::Base, Tier::Fallback] {
            let mut hosts = Vec::new();
            if tier == Tier::Fast {
                hosts.push(root.host(&mut tables, vec![record(0, 0..=arity)]));
            }
            for g in &groups {
                let r = &book.regions[g.region];
                if r.tier == tier {
                    let exit = std::iter::once(r.continues).chain(r.exit.iter().copied());
                    hosts.push(g.table.host(&mut tables, vec![record(r.continues, exit)]));
                }
            }
            if hosts.is_empty() {
                continue;
            }
            let parts = groups
                .iter()
                .filter(|g| book.regions[g.region].tier >= tier)
                .map(|g| {
                    let r = &book.regions[g.region];
                    TargetPart {
                        seg: g.table.id,
                        entry_vars: g.table.lanes,
                        slot_vars: g.table.stride,
                        columns: std::iter::once(r.active)
                            .chain(r.entry.iter().copied())
                            .map(|i| 64 * i)
                            .collect(),
                    }
                })
                .collect();
            specs.push((LinkTarget::records(parts), hosts));
        }
        let halt = record(HALT, std::iter::once(HALT).chain(EXIT..EXIT + arity));
        specs.push((end.target(arity + 1, false), vec![stamps.host(&mut tables, vec![halt])]));
        let clocks = LinkPort {
            en_word: LIVE,
            addr_word: Some(STEP),
            val_words: vec![LIVE, CLOCK, EXIT + book.clock],
        };
        specs.push((seq.target(3, true), vec![stamps.host(&mut tables, vec![clocks])]));
        specs.push((
            order.target(1, true),
            vec![stamps.host(&mut tables, vec![LinkPort::indexed(LIVE, STEP, SLOT)])],
        ));
        specs.push((
            control.target(4, false),
            vec![stamps.host(&mut tables, vec![record(ONE, ONE..=HALT)])],
        ));
        for (k, read) in reads.into_iter().enumerate() {
            let Some((table, cols)) = read else { continue };
            let mut hosts = Vec::new();
            for g in &groups {
                let r = &book.regions[g.region];
                let ports: Vec<_> = r
                    .ports
                    .iter()
                    .filter_map(|p| match p {
                        Port::Read { text, index, outputs } if *text == (k == 0) => Some(record(
                            r.active,
                            [r.active, *index].into_iter().chain(outputs.iter().copied()),
                        )),
                        _ => None,
                    })
                    .collect();
                if !ports.is_empty() {
                    hosts.push(g.table.host(&mut tables, ports));
                }
            }
            if !hosts.is_empty() {
                specs.push((table.target(2 + cols, false), hosts));
            }
        }
        let (layout, desc) = tables.layout()?;
        let mut links = Vec::new();
        for (target, hosts) in specs {
            links.push(
                PointerLinkCo::new(&layout, target, hosts)
                    .map(PointerLinkCo::shared_batches)
                    .map_err(backend)?,
            );
        }

        let mut wiring = Wiring::default();
        let bit = |t: Table| layout.segment(t.id).offset;
        for (t, values) in public {
            wiring.fix_word_slice(bit(t), 1, values);
        }
        let tagged = |xs: &[u64]| std::iter::once(1).chain(xs.iter().copied()).collect::<Vec<_>>();
        wiring.fix_word_slice(bit(root), 1, tagged(&s.entry));
        wiring.fix_word_slice(bit(end), 1, tagged(&s.exit));
        let row = 64 * stamp_width;
        wiring.fix_word_slice(bit(stamps) + 64 * ONE, stamp_width, vec![1; total]);
        wiring.fix_word_slice(bit(stamps) + 64 * SLOT, stamp_width, (0..total as u64).collect());
        wiring.fix_zero_strided(bit(stamps) + row * total, row, slots - total, row);
        let mut regions = Vec::new();
        let mut mul = Vec::new();
        for g in &groups {
            let r = &book.regions[g.region];
            let n = 1usize << g.table.lanes;
            let stride = 1usize << g.table.stride;
            let stamp = bit(stamps) + row * g.base;
            let copies = [(LIVE, r.active), (CONT, r.continues), (CLOCK, r.entry[book.clock])]
                .into_iter()
                .chain(r.exit.iter().enumerate().map(|(k, &word)| (EXIT + k, word)));
            for (col, word) in copies {
                wiring.equal_strided(bit(g.table) + 64 * word, stride, stamp + 64 * col, row, n, 64);
            }
            regions.push(RaggedRegionSpec::new(g.table.id, g.table.lanes, r.circuit.word_system()));
            if let Some(mask) = g.mask {
                let template = r
                    .circuit
                    .word_and_mul_rows()
                    .unwrap()
                    .iter()
                    .flatten()
                    .map(|&w| w as u32)
                    .collect();
                mul.push(
                    IntMulCo::strided(
                        &layout,
                        &layout.segment(g.table.id).name,
                        &layout.segment(mask).name,
                        MulShape::WORD.into(),
                        template,
                        0,
                        (stride / 64) as u64,
                        n,
                    )
                    .map_err(backend)?,
                );
            }
        }
        let rows = RaggedSimdWordAndCo::bound(&layout, &regions).map_err(backend)?;

        // The digest names the circuits, tables and ports. The descriptor
        // names every table size, so the capacities are bound twice.
        let mut w = Writer::new();
        w.part(b"SKWMOSST1");
        w.part(&book.digest()?);
        w.part(&match mode {
            SkewMode::Transparent(t) => [0, t.transcript_tag()],
            SkewMode::Hiding(p) => [1, p.id()],
        });
        w.count(shape.lanes.len());
        for &n in &shape.lanes {
            w.count(n);
        }
        let desc = desc.encode_bytes();
        w.count(desc.len());
        w.part(&desc);
        for &x in s.entry.iter().chain(&s.exit) {
            w.word(x);
        }
        let cells: Vec<_> = s.initial.iter().filter(|c| *c.1 != 0).collect();
        w.count(cells.len());
        for (&address, &value) in cells {
            w.word(address);
            w.word(value);
        }
        Ok(Self {
            book: Book {
                tag: b"dsig-slab/skew-mosaic/v1",
                magic: b"SKWMOSP1",
                layout,
                rows,
                mul,
                links,
                ram: None,
                wiring,
                statement: w.finish(),
            },
            groups,
            stamps: stamps.id,
            order: order.id,
            stamp_width,
            first,
        })
    }

    /// Place lanes in their regions' tables in the order given and write the
    /// stamp each one's words determine. Nothing is checked here: the
    /// relations are the receiver's.
    fn lay<'l>(&self, book: &SkewMosaicBook, lanes: impl IntoIterator<Item = (usize, &'l [u64])>) -> Result<Vec<u64>> {
        let b = &self.book;
        let at = |seg| b.layout.word_range(seg).start;
        let mut data = vec![0; b.layout.words()];
        for &(i, v) in &b.wiring.fixed_words {
            data[i] = v;
        }
        for slice in &b.wiring.fixed_word_slices {
            for (i, &v) in slice.values.iter().enumerate() {
                data[slice.start_bit / 64 + i * slice.stride_words] = v;
            }
        }
        let slots = b.layout.word_range(self.order).len() as u64;
        let mut used = vec![0usize; self.groups.len()];
        for (region, lane) in lanes {
            let k = self
                .groups
                .iter()
                .position(|g| g.region == region)
                .ok_or(Error::Capacity)?;
            let (g, r) = (&self.groups[k], &book.regions[region]);
            let width = 1usize << (g.table.stride - 6);
            if used[k] >> g.table.lanes != 0 || lane.len() != width {
                return Err(Error::Capacity);
            }
            let slot = g.base + used[k];
            data[at(g.table.id) + used[k] * width..][..width].copy_from_slice(lane);
            used[k] += 1;
            let stamp = &mut data[at(self.stamps) + slot * self.stamp_width..][..self.stamp_width];
            let step = lane[r.entry[book.clock]].wrapping_sub(self.first);
            stamp[LIVE] = lane[r.active];
            stamp[CONT] = lane[r.continues];
            stamp[HALT] = u64::from(lane[r.active] == 1 && lane[r.continues] == 0);
            stamp[STEP] = step;
            stamp[CLOCK] = lane[r.entry[book.clock]];
            for (dst, &word) in stamp[EXIT..].iter_mut().zip(&r.exit) {
                *dst = lane[word];
            }
            if lane[r.active] == 1 && step < slots {
                data[at(self.order) + step as usize] = slot as u64;
            }
        }
        Ok(data)
    }

    /// Prove the table `data` as it stands. A hiding retry replays the same
    /// pointers and masks.
    fn prove(&self, mut data: Vec<u64>, mode: SkewMode, rng: &mut XofRng) -> Result<Vec<u8>> {
        let b = &self.book;
        for link in &b.links {
            link.fill_pointers(&b.layout, &mut data);
        }
        let masked = |rng: &mut XofRng| {
            let mut table = data.clone();
            rng.rebind(b"skew-mosaic/prover/v1", &[&b.statement], &[&table]);
            for m in &b.mul {
                m.fill_mask(&b.layout, &mut table, rng);
            }
            Ok(table)
        };
        Ok(b.prove(masked, mode, rng)?)
    }

    fn fill(&self, book: &SkewMosaicBook, s: &Statement, witness: &[u8]) -> Result<Vec<u64>> {
        let packed = book.prepare(s, witness)?;
        let mut lanes = Vec::new();
        for (i, r) in book.regions.iter().enumerate() {
            let width = r.circuit.num_words().next_power_of_two();
            let capacity = self
                .groups
                .iter()
                .find(|g| g.region == i)
                .map_or(0, |g| 1usize << g.table.lanes);
            if packed.active[i] > capacity {
                return Err(Error::Capacity);
            }
            if packed.active[i] < capacity {
                r.circuit
                    .check_witness(&[], &vec![0; r.circuit.num_words()])
                    .map_err(|_| Error::Circuit)?;
            }
            for lane in packed.logical[i].chunks_exact(width).take(packed.active[i]) {
                if lane[r.exit[book.clock]].checked_sub(lane[r.entry[book.clock]]) != Some(1) {
                    return Err(Error::Clock);
                }
                lanes.push((i, lane));
            }
        }
        self.lay(book, lanes)
    }
}

impl SkewMosaicBook {
    /// The ordinary whole-book receiver's physical layout for these public inputs.
    pub fn proof_layout(&self, statement: &Statement, shape: &SkewShape, mode: SkewMode) -> Result<Layout> {
        Ok(Plan::new(self, statement, shape, mode)?.book.layout)
    }

    /// The least capacities that hold the run of `witness`. They disclose how
    /// often each region ran: for a transparent proof, not a hiding policy.
    pub fn exact_shape(&self, statement: &Statement, witness: &[u8]) -> Result<SkewShape> {
        let packed = self.prepare(statement, witness)?;
        Ok(SkewShape {
            lanes: packed
                .active
                .iter()
                .map(|&n| if n == 0 { 0 } else { n.next_power_of_two() })
                .collect(),
        })
    }
}

/// Prove that the book runs from `statement.entry` to `statement.exit`.
/// `witness` is the private SKWMOSW1 record of the run. Use fresh randomness
/// for every proof, and [`SkewMode::Hiding`] with capacities fixed in advance
/// when the run is private.
pub fn prove_skew_mosaic_book(
    book: &SkewMosaicBook,
    statement: &Statement,
    witness: &[u8],
    shape: &SkewShape,
    mode: SkewMode,
    rng: &mut XofRng,
) -> Result<Vec<u8>> {
    let plan = Plan::new(book, statement, shape, mode)?;
    plan.prove(plan.fill(book, statement, witness)?, mode, rng)
}

/// The receiver. The book is the registered one, pinned by its digest; the
/// statement, capacities and mode are the receiver's own.
pub fn verify_skew_mosaic_book(
    book: &SkewMosaicBook,
    statement: &Statement,
    shape: &SkewShape,
    mode: SkewMode,
    proof: &[u8],
) -> Result<()> {
    Ok(Plan::new(book, statement, shape, mode)?.book.verify(proof, mode)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinTarget, BinZkProfile};

    const PLAIN: SkewMode = SkewMode::Transparent(BinTarget::Everyday80);

    // Sixteen words: active, continues, entry (pc, clock, data) at 2..5, exit
    // at 5..8, a text index at 8 and the word read at 9. One row keeps
    // word 15 at the AND of words 13 and 14.
    fn region(tier: Tier) -> Region {
        let mut b = b"SLBC".to_vec();
        for n in [1u32, 16, 0, 1, 0, 0, 0] {
            b.extend(n.to_le_bytes());
        }
        for i in [13u32, 14, 15] {
            b.extend(0u64.to_le_bytes());
            b.extend(1u32.to_le_bytes());
            b.extend(i.to_le_bytes());
            b.extend([0, 0]);
        }
        let seg = |words, owner| Segment { words, owner };
        Region {
            tier,
            circuit: LoadedSlabCircuit::from_slbc_bytes(&b).unwrap(),
            segments: vec![
                seg(8, Owner::Direct),
                seg(1, Owner::Direct),
                seg(1, Owner::Shout),
                seg(2, Owner::Direct),
                seg(4, Owner::Direct),
            ],
            active: 0,
            continues: 1,
            entry: vec![2, 3, 4],
            exit: vec![5, 6, 7],
            ports: vec![Port::Read {
                text: true,
                index: 8,
                outputs: vec![9],
            }],
        }
    }

    fn book() -> SkewMosaicBook {
        SkewMosaicBook {
            continuation_arity: 3,
            pc: 0,
            clock: 1,
            text: (0..3).map(|i| vec![100 + i]).collect(),
            rodata: vec![],
            regions: vec![region(Tier::Fast), region(Tier::Base), region(Tier::Fallback)],
        }
    }

    fn statement(entry: [u64; 3], exit: [u64; 3]) -> Statement {
        Statement {
            entry: entry.to_vec(),
            exit: exit.to_vec(),
            initial: Memory::new(),
            final_memory: Memory::new(),
            tape: vec![],
        }
    }

    /// A live lane from one tuple to another that reads text row `index`.
    fn lane(continues: bool, entry: [u64; 3], exit: [u64; 3], index: u64) -> [u64; 16] {
        let mut x = [0; 16];
        x[0] = 1;
        x[1] = u64::from(continues);
        x[2..5].copy_from_slice(&entry);
        x[5..8].copy_from_slice(&exit);
        x[8] = index;
        x[9] = 100 + index;
        x
    }

    fn direct(l: &[u64; 16]) -> Vec<u64> {
        l.iter().enumerate().filter(|(i, _)| *i != 9).map(|(_, &x)| x).collect()
    }

    // The run every test starts from: a fast lane, a base lane and the
    // fallback lane, steps 0, 1 and 2 of clock 40.
    fn run() -> (Statement, [(usize, [u64; 16]); 3]) {
        let s = statement([7, 40, 1], [9, 43, 3]);
        let lanes = [
            (0, lane(true, [7, 40, 1], [8, 41, 2], 1)),
            (1, lane(true, [8, 41, 2], [8, 42, 5], 2)),
            (2, lane(false, [8, 42, 5], [9, 43, 3], 0)),
        ];
        (s, lanes)
    }

    /// Whether the receiver accepts a table that holds exactly these lanes,
    /// with every stamp and pointer filled as well as the lanes allow.
    fn accepts(
        s: &Statement,
        lanes: &[usize],
        tables: &[(usize, [u64; 16])],
        poke: impl FnOnce(&Plan<'_>, &mut [u64]),
    ) -> bool {
        let b = book();
        let shape = SkewShape { lanes: lanes.to_vec() };
        let plan = Plan::new(&b, s, &shape, PLAIN).unwrap();
        let mut rng = XofRng::from_seed([3; 32]);
        let mut data = plan.lay(&b, tables.iter().map(|(i, l)| (*i, l.as_slice()))).unwrap();
        poke(&plan, &mut data);
        let Ok(proof) = plan.prove(data, PLAIN, &mut rng) else {
            return false;
        };
        verify_skew_mosaic_book(&b, s, &shape, PLAIN, &proof).is_ok()
    }

    #[test]
    fn a_run_proves_in_both_modes_and_binds_its_statement() {
        let b = book();
        let (s, lanes) = run();
        let steps: Vec<_> = lanes.iter().map(|(i, l)| Step { region: *i, direct: direct(l) }).collect();
        let witness = b.witness_bytes(&steps).unwrap();
        let exact = b.exact_shape(&s, &witness).unwrap();
        assert_eq!(exact.lanes, [1, 1, 1]);
        let wide = SkewShape { lanes: vec![2, 4, 1] };
        for (shape, mode) in [
            (&exact, PLAIN),
            (&wide, SkewMode::Transparent(BinTarget::Qrom128)),
            (&wide, SkewMode::Hiding(BinZkProfile::Everyday80)),
        ] {
            let mut rng = XofRng::from_seed([5; 32]);
            let proof = prove_skew_mosaic_book(&b, &s, &witness, shape, mode, &mut rng).unwrap();
            verify_skew_mosaic_book(&b, &s, shape, mode, &proof).unwrap();
            for word in 0..3 {
                for exit in [false, true] {
                    let mut other = statement([7, 40, 1], [9, 43, 3]);
                    if exit {
                        other.exit[word] ^= 1;
                    } else {
                        other.entry[word] ^= 1;
                    }
                    assert!(verify_skew_mosaic_book(&b, &other, shape, mode, &proof).is_err());
                }
            }
            let other = if shape == &exact { &wide } else { &exact };
            assert!(verify_skew_mosaic_book(&b, &s, other, mode, &proof).is_err());
            let mut cut = proof.clone();
            cut.pop();
            assert!(verify_skew_mosaic_book(&b, &s, shape, mode, &cut).is_err());
            let mut rekeyed = book();
            rekeyed.text[2][0] ^= 1;
            assert!(verify_skew_mosaic_book(&rekeyed, &s, shape, mode, &proof).is_err());
        }
        let mut rng = XofRng::from_seed([5; 32]);
        let proof = prove_skew_mosaic_book(&b, &s, &witness, &wide, PLAIN, &mut rng).unwrap();
        let hiding = SkewMode::Hiding(BinZkProfile::Everyday80);
        assert!(verify_skew_mosaic_book(&b, &s, &wide, hiding, &proof).is_err());
        // A clock that advances by two is a run for `prepare` and no proof.
        let mut slow = lanes;
        slow[2].1[6] = 44;
        let late = statement([7, 40, 1], [9, 44, 3]);
        let steps: Vec<_> = slow.iter().map(|(i, l)| Step { region: *i, direct: direct(l) }).collect();
        let witness = b.witness_bytes(&steps).unwrap();
        assert!(b.prepare(&late, &witness).is_ok());
        let room = SkewShape { lanes: vec![1, 2, 1] };
        assert_eq!(
            prove_skew_mosaic_book(&b, &late, &witness, &room, PLAIN, &mut rng).err(),
            Some(Error::Clock)
        );
    }

    #[test]
    fn the_statement_is_checked_before_any_proof() {
        let b = book();
        let shape = SkewShape { lanes: vec![1, 1, 1] };
        let plan = |s: &Statement, shape: &SkewShape, mode| Plan::new(&b, s, shape, mode).err();
        let (s, _) = run();
        assert!(plan(&s, &shape, PLAIN).is_none());
        let mut moved = statement([7, 40, 1], [9, 43, 3]);
        moved.final_memory.insert(64, 1);
        assert_eq!(plan(&moved, &shape, PLAIN), Some(Error::Memory));
        moved.initial.insert(64, 1);
        assert!(plan(&moved, &shape, PLAIN).is_none());
        let mut called = statement([7, 40, 1], [9, 43, 3]);
        called.tape.push(CallRecord { tag: 1, args: vec![], results: vec![] });
        assert_eq!(plan(&called, &shape, PLAIN), Some(Error::Tape));
        assert_eq!(plan(&statement([7, 40, 1], [9, 40, 3]), &shape, PLAIN), Some(Error::Clock));
        assert_eq!(plan(&statement([7, 40, 1], [9, 44, 3]), &shape, PLAIN), Some(Error::Capacity));
        let absent = SkewShape { lanes: vec![1, 0, 2] };
        assert!(plan(&s, &absent, PLAIN).is_none());
        assert_eq!(plan(&s, &absent, SkewMode::Hiding(BinZkProfile::Everyday80)), Some(Error::Capacity));
        assert_eq!(plan(&s, &SkewShape { lanes: vec![1, 3, 1] }, PLAIN), Some(Error::Capacity));
        assert_eq!(plan(&s, &SkewShape { lanes: vec![1, 1] }, PLAIN), Some(Error::Capacity));
        let mut stored = book();
        stored.regions[1].segments[2].owner = Owner::Twist;
        stored.regions[1].ports = vec![Port::Cell { address: 8, old: 9, inc: 10 }];
        assert_eq!(Plan::new(&stored, &s, &shape, PLAIN).err(), Some(Error::Port));
    }

    // Each table below satisfies every relation of the receiver but the one
    // its test names, so each relation is seen to be checked on its own.

    #[test]
    fn the_laid_run_is_accepted() {
        let (s, lanes) = run();
        assert!(accepts(&s, &[1, 1, 1], &lanes, |_, _| {}));
    }

    #[test]
    fn a_stopped_lane_off_the_statement_exit_is_refused() {
        // The chain stops on (9, 43, 3). A second lane of step 3, reached by
        // nothing, stops on the claimed tuple.
        let (s, lanes) = run();
        let claimed = statement([7, 40, 1], [9, 44, 6]);
        let mut tables = lanes.to_vec();
        tables.push((2, lane(false, [8, 43, 2], [9, 44, 6], 0)));
        assert!(!accepts(&claimed, &[1, 1, 2], &tables, |_, _| {}));
        // The same words in a lane that is not live are padding, and the
        // chain's own statement is accepted beside them.
        let mut idle = tables.clone();
        idle[3].1[0] = 0;
        assert!(accepts(&s, &[1, 1, 2], &idle, |_, _| {}));
        // Hiding the chain's own stop from the exit record is no way round.
        assert!(!accepts(&claimed, &[1, 1, 2], &tables, |plan, data| {
            let at = plan.book.layout.word_range(plan.stamps).start;
            data[at + 2 * plan.stamp_width + HALT] = 0;
        }));
    }

    #[test]
    fn a_chain_that_returns_to_an_earlier_clock_is_refused() {
        // Two lanes feed each other and never stop. A third stops on the
        // claimed tuple at the claimed step.
        let claimed = statement([7, 40, 1], [9, 43, 6]);
        let tables = [
            (1, lane(true, [7, 40, 1], [8, 41, 1], 0)),
            (1, lane(true, [8, 41, 1], [7, 40, 1], 0)),
            (2, lane(false, [5, 42, 5], [9, 43, 6], 0)),
        ];
        assert!(!accepts(&claimed, &[1, 2, 1], &tables, |_, _| {}));
    }

    #[test]
    fn a_clock_that_skips_is_refused() {
        // The tuples chain and the clock only grows, which is a run for
        // `prepare`. The last step's exit clock is two past its entry clock.
        let (_, mut lanes) = run();
        lanes[2].1[6] = 44;
        let late = statement([7, 40, 1], [9, 44, 3]);
        assert!(!accepts(&late, &[1, 2, 1], &lanes, |_, _| {}));
    }

    #[test]
    fn the_last_clock_is_a_step_and_the_wrapped_one_is_not() {
        let top = u64::MAX;
        let s = statement([7, top - 2, 1], [9, top, 3]);
        let lanes = [
            (0, lane(true, [7, top - 2, 1], [8, top - 1, 2], 1)),
            (2, lane(false, [8, top - 1, 2], [9, top, 3], 0)),
        ];
        assert!(accepts(&s, &[1, 1, 1], &lanes, |_, _| {}));
        // One more step would end on clock zero. No statement has that as
        // its exit, and a lane that takes the step has no row of the step
        // table (nor the statement's exit tuple).
        let wrapped = statement([7, top - 2, 1], [9, 0, 3]);
        let room = SkewShape { lanes: vec![1, 1, 1] };
        assert_eq!(Plan::new(&book(), &wrapped, &room, PLAIN).err(), Some(Error::Clock));
        let more = [
            lanes[0],
            (1, lane(true, [8, top - 1, 2], [9, top, 3], 0)),
            (2, lane(false, [9, top, 3], [9, 0, 3], 0)),
        ];
        assert!(!accepts(&s, &[1, 1, 1], &more, |_, _| {}));
    }

    #[test]
    fn two_live_lanes_of_one_step_are_refused() {
        // A lane of step 1 that nothing reaches and that continues into the
        // chain's last lane.
        let (s, lanes) = run();
        let mut tables = lanes.to_vec();
        tables.push((1, lane(true, [6, 41, 9], [8, 42, 5], 2)));
        assert!(!accepts(&s, &[1, 2, 1], &tables, |_, _| {}));
        // At a step of its own it is still a lane nothing reaches: the last
        // step it would need a successor for is past the lanes.
        tables[3] = (1, lane(true, [6, 43, 9], [8, 44, 5], 2));
        assert!(!accepts(&s, &[1, 2, 1], &tables, |_, _| {}));
        tables[3].1[0] = 0;
        tables[3].1[1] = 0;
        assert!(accepts(&s, &[1, 2, 1], &tables, |_, _| {}));
    }

    #[test]
    fn an_edge_to_an_earlier_tier_is_refused() {
        let (s, lanes) = run();
        let tables = [(1, lanes[0].1), (0, lanes[1].1), (2, lanes[2].1)];
        assert!(!accepts(&s, &[1, 1, 1], &tables, |_, _| {}));
    }

    #[test]
    fn a_lane_that_is_not_live_is_no_step() {
        // The first lane has every word of a step but `active`.
        let (s, mut lanes) = run();
        lanes[0].1[0] = 0;
        lanes[0].1[1] = 0;
        assert!(!accepts(&s, &[1, 1, 1], &lanes, |_, _| {}));
        // Nor may `active` be another odd word.
        let (s, mut lanes) = run();
        lanes[1].1[0] = 3;
        assert!(!accepts(&s, &[1, 1, 1], &lanes, |_, _| {}));
        // An even word switches every lookup of its lane off, the stamp's
        // too. It is still neither zero nor one beside an honest chain.
        let (s, lanes) = run();
        let mut tables = lanes.to_vec();
        tables.push((1, [0; 16]));
        assert!(accepts(&s, &[1, 2, 1], &tables, |_, _| {}));
        tables[3].1[0] = 2;
        assert!(!accepts(&s, &[1, 2, 1], &tables, |_, _| {}));
    }

    #[test]
    fn a_word_that_is_not_the_table_row_is_refused() {
        let (s, mut lanes) = run();
        lanes[1].1[9] ^= 1;
        assert!(!accepts(&s, &[1, 1, 1], &lanes, |_, _| {}));
        // The table is filled up to four rows with a zero row. Row 3 is none.
        let (s, mut lanes) = run();
        lanes[1].1[8] = 3;
        lanes[1].1[9] = 0;
        assert!(!accepts(&s, &[1, 1, 1], &lanes, |_, _| {}));
    }
}
