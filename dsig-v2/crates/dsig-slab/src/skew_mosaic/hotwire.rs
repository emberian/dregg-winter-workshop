// SPDX-License-Identifier: AGPL-3.0-or-later
//! A single chronological state table, accessed from the unordered regional lanes.
//!
//! The verifier builds the plan from the registered book, statement, public
//! step count and regional counts. A claim on a region splits at aligned
//! segment boundaries. Ordinary words go to the tiled table, entry and exit
//! words go to the cycle argument, and other virtual words keep their owners.
//! A wire used twice, or produced by another virtual owner, incurs a consistency
//! check at a fresh bit/lane point. The private schedule is never a verifier input.

use super::*;
use crate::hotwire_link::{BlockLink, BlockProof, BlockRead, CycleLink, CycleProof, VirtualRead};
use crate::virtual_mosaic::OwnerClaim;
use crate::{Axis, Bits};
use dsig_binfield::{BinExt, BinTranscript, poly::mle_eval_bits};

mod full;
pub use full::{prove_public_hotwire_book, verify_hotwire_book};

const POINTERS: SegId = SegId(0);
const STATES: SegId = SegId(1);
const BLOCKS: SegId = SegId(2);
// RAM keys are aligned byte addresses. One base has 15 radix-16 digits and one bit.
const WIDTHS: [usize; 16] = [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1];

#[derive(Clone, Copy)]
struct Endpoint {
    after: bool,
    column: usize,
}

enum Source {
    Direct(SegId),
    State(bool, Vec<usize>),
    Owner(usize),
    Zero,
}

struct Part {
    start: usize,
    source: Source,
}

struct Regional {
    split: VirtualLayout,
    parts: Vec<Part>,
    active: usize,
    continues: usize,
}

struct Wire {
    region: usize,
    word: usize,
}

struct Span {
    wire: Wire,
    start: usize,
    length: usize,
}

pub struct HotwirePlan {
    pub layout: Layout,
    pub link: CycleLink,
    pub blocks: Option<BlockLink>,
    active: Vec<usize>,
    regions: Vec<Regional>,
    aliases: Vec<(Wire, Endpoint)>,
    spans: Vec<Span>,
    digest: [u8; 32],
}

/// Prover data. Only the tiled image of `words` is committed.
pub struct HotwireBook {
    pub plan: HotwirePlan,
    pub words: Vec<u64>,
    pub logical: Vec<Vec<u64>>,
    pub memory: Vec<MemBatch>,
}

pub struct HotwireProof {
    values: Vec<Vec<BinExt>>,
    bindings: Vec<BinExt>,
    cycles: CycleProof,
    blocks: Option<BlockProof>,
}

#[must_use = "open the table claims and discharge every remaining regional owner"]
#[derive(Debug, PartialEq, Eq, Default)]
pub struct HotwireClaims {
    pub table: Vec<Claim>,
    pub owners: Vec<(usize, OwnerClaim)>,
}

fn axis(n: usize) -> Vec<Axis> {
    if n <= 1 {
        vec![]
    } else {
        vec![Axis::zero(n.next_power_of_two().ilog2() as usize, n)]
    }
}

fn rectangle(width: usize, rows: usize) -> Vec<Axis> {
    let mut axes = axis(width);
    axes.extend(axis(rows));
    axes
}

impl SkewMosaicBook {
    /// Derive the public layout. Row counts exclude inactive lanes and must
    /// sum to the independently supplied execution length.
    pub fn hotwire_plan(&self, s: &Statement, steps: usize, active: &[usize]) -> Result<HotwirePlan> {
        let digest = self.digest()?;
        let layouts = self
            .regions
            .iter()
            .zip(active)
            .map(|(r, &n)| r.layout(self, n.checked_next_power_of_two().ok_or(Error::Capacity)?))
            .collect::<Result<Vec<_>>>()?;
        self.plan_from_layouts(s, steps, active, digest, &layouts)
    }

    fn plan_from_layouts(
        &self,
        s: &Statement,
        steps: usize,
        active: &[usize],
        digest: [u8; 32],
        layouts: &[VirtualLayout],
    ) -> Result<HotwirePlan> {
        if active.len() != self.regions.len()
            || steps == 0
            || steps > 1 << 24
            || active.iter().try_fold(0usize, |n, &m| n.checked_add(m)) != Some(steps)
            || s.entry.len() != self.continuation_arity
            || s.exit.len() != self.continuation_arity
        {
            return Err(Error::Shape);
        }
        let mut lengths = Vec::new();
        let mut spans = Vec::new();
        let mut regional = Vec::new();
        let mut aliases = Vec::new();
        let mut shapes = vec![axis(steps), rectangle(self.continuation_arity, steps + 1)];
        let mut total = 0usize;
        for (i, (region, &n)) in self.regions.iter().zip(active).enumerate() {
            let l = &layouts[i];
            total = total
                .checked_add(l.logical().words())
                .filter(|&x| x <= 1 << 24)
                .ok_or(Error::Capacity)?;
            if n == 0 {
                continue;
            }
            // Copy and compare have two independent bases. Their source comes first,
            // in the same order as Execution::apply. Initial/final are public windows.
            for port in &region.ports {
                let Port::Span {
                    kind,
                    base,
                    other,
                    n: len,
                    ..
                } = *port
                else {
                    continue;
                };
                let mut add = |word| -> Result<()> {
                    let end = lengths
                        .len()
                        .checked_add(n)
                        .filter(|&x| x <= 1 << 22)
                        .ok_or(Error::Capacity)?;
                    spans.push(Span {
                        wire: Wire { region: i, word },
                        start: lengths.len(),
                        length: len,
                    });
                    lengths.resize(end, len);
                    Ok(())
                };
                match kind {
                    SpanKind::Copy | SpanKind::Compare => {
                        add(other)?;
                        add(base)?;
                    }
                    SpanKind::Fill => add(base)?,
                    SpanKind::Initial | SpanKind::Final => {}
                }
            }
        }
        if !lengths.is_empty() {
            shapes.push(rectangle(4, lengths.len()));
        }
        for (i, (reg, &n)) in self.regions.iter().zip(active).enumerate() {
            let l = &layouts[i];
            let mut ends: Vec<Option<Endpoint>> = vec![None; l.width()];
            for (after, ids) in [(false, &reg.entry), (true, &reg.exit)] {
                for (column, &word) in ids.iter().enumerate() {
                    let end = Endpoint { after, column };
                    if ends[word].is_none() && l.owner(word) == Some(Owner::Direct) {
                        ends[word] = Some(end);
                    } else if n != 0 {
                        aliases.push((Wire { region: i, word }, end));
                    }
                }
            }
            let mut segments = Vec::new();
            let mut parts = Vec::new();
            let mut start = 0;
            for (original, seg) in reg.segments.iter().enumerate() {
                let end = start + seg.words;
                while start < end {
                    // Keep the largest aligned subcube with a single owner.
                    let mut len = seg.words;
                    let side = ends[start].map(|e| e.after);
                    while len > end - start
                        || !start.is_multiple_of(len)
                        || ends[start..start + len].iter().any(|e| e.map(|x| x.after) != side)
                    {
                        len /= 2;
                    }
                    let source = if n == 0 || seg.owner == Owner::Padding {
                        Source::Zero
                    } else if seg.owner != Owner::Direct {
                        Source::Owner(original)
                    } else if let Some(after) = side {
                        Source::State(
                            after,
                            ends[start..start + len].iter().flatten().map(|e| e.column).collect(),
                        )
                    } else {
                        let id = SegId(shapes.len());
                        shapes.push(rectangle(len, n));
                        Source::Direct(id)
                    };
                    segments.push(Segment {
                        words: len,
                        owner: seg.owner,
                    });
                    parts.push(Part { start, source });
                    start += len;
                }
            }
            let split = VirtualLayout::new(segments, l.lanes()).map_err(|_| Error::Shape)?;
            regional.push(Regional {
                split,
                parts,
                active: reg.active,
                continues: reg.continues,
            });
        }
        let names: Vec<_> = (0..shapes.len()).map(|i| format!("hotwire/{i}")).collect();
        let spec: Vec<_> = names
            .iter()
            .zip(&shapes)
            .map(|(name, axes)| (name.as_str(), axes.as_slice()))
            .collect();
        let layout = Layout::tiled(&spec).map_err(|_| Error::Capacity)?;
        if layout.bit_vars() > 33 || layout.bit_vars() >= usize::BITS as usize {
            return Err(Error::Capacity);
        }
        let link = CycleLink::new(
            &layout,
            POINTERS,
            STATES,
            steps,
            active.to_vec(),
            s.entry.clone(),
            s.exit.clone(),
        )
        .and_then(|link| link.with_tiers(self.regions.iter().map(|r| r.tier as usize).collect()))
        .map_err(|_| Error::Link)?;
        let blocks = if lengths.is_empty() {
            None
        } else {
            Some(BlockLink::new(&layout, BLOCKS, WIDTHS.to_vec(), lengths).map_err(|_| Error::Memory)?)
        };
        Ok(HotwirePlan {
            layout,
            link,
            blocks,
            active: active.to_vec(),
            regions: regional,
            aliases,
            spans,
            digest,
        })
    }

    /// The witness wire format is unchanged. Build the shared table directly,
    /// without allocating the old packed table or committing a second endpoint.
    pub fn prepare_hotwire(&self, s: &Statement, bytes: &[u8], steps: usize) -> Result<HotwireBook> {
        let mut cycles = vec![Vec::new(); self.regions.len()];
        let CheckedTrace {
            digest,
            memory,
            logical,
            active,
            region_layouts,
        } = self.check_trace(s, bytes, |i, t| cycles[i].push(t))?;
        let plan = self.plan_from_layouts(s, steps, &active, digest, &region_layouts)?;
        let mut words = vec![0; plan.layout.words()];
        let stride = self.continuation_arity.next_power_of_two();
        let mut ptr = plan.layout.word_range(POINTERS).start;
        let state = plan.layout.word_range(STATES).start;
        words[state..state + s.entry.len()].copy_from_slice(&s.entry);
        for (i, region) in plan.regions.iter().enumerate() {
            let width = region.split.width();
            for (&t, row) in cycles[i].iter().zip(logical[i].chunks_exact(width)) {
                words[ptr] = plan.link.encode(t).map_err(|_| Error::Link)?;
                ptr += 1;
                let dst = state + (t + 1) * stride;
                for (j, &word) in self.regions[i].exit.iter().enumerate() {
                    words[dst + j] = row[word];
                }
            }
            for (seg, part) in region.split.segments().iter().zip(&region.parts) {
                if let Source::Direct(id) = part.source {
                    let dst = &mut words[plan.layout.word_range(id)];
                    for (out, row) in dst.chunks_exact_mut(seg.words).zip(logical[i].chunks_exact(width)) {
                        out.copy_from_slice(&row[part.start..part.start + seg.words]);
                    }
                }
            }
        }
        for span in &plan.spans {
            let i = span.wire.region;
            let width = plan.regions[i].split.width();
            for (g, row) in logical[i].chunks_exact(width).take(active[i]).enumerate() {
                let start = plan.layout.word_range(BLOCKS).start + (span.start + g) * 4;
                let base = row[span.wire.word];
                let port =
                    crate::hotwire_link::BlockPort::new(base, span.length, 0, &WIDTHS).map_err(|_| Error::Memory)?;
                words[start..start + 4].copy_from_slice(port.indicators());
            }
        }
        Ok(HotwireBook {
            plan,
            words,
            logical,
            memory,
        })
    }
}

#[derive(Default)]
struct Requests {
    cycles: Vec<VirtualRead>,
    continues: Vec<(usize, Claim)>,
    blocks: Vec<BlockRead>,
    claims: HotwireClaims,
}

impl HotwirePlan {
    /// Bind the public partition and the registered physical wire map before
    /// drawing consistency challenges. The caller first absorbs the commitment.
    fn begin(&self, regional: &[(usize, Claim)], t: &mut BinTranscript) {
        t.absorb_header(b"book", b"skew-mosaic/hotwire/v1");
        t.absorb_digest32(b"key", &self.digest);
        t.absorb_count(b"regions", self.active.len());
        for &n in &self.active {
            t.absorb_count(b"active", n);
        }
        t.absorb_count(b"requests", regional.len());
        for (i, (z, y)) in regional {
            t.absorb_count(b"region", *i);
            t.absorb_count(b"point", z.len());
            t.absorb_ext(b"z", z);
            t.absorb_ext(b"value", &[*y]);
        }
    }

    fn route(&self, i: usize, mut item: OwnerClaim, out: &mut Requests) -> Result<()> {
        let region = &self.regions[i];
        let part = &region.parts[item.segment];
        let len = region.split.segments()[item.segment].words;
        // Direct items from VirtualLayout carry a suffix for its local G.
        // Rebase the local bit/word/lane point into this book's global layout.
        if item.owner == Owner::Direct {
            item.claim
                .0
                .truncate(6 + len.ilog2() as usize + region.split.lanes().ilog2() as usize);
        }
        match &part.source {
            Source::Zero if item.claim.1 != BinExt::ZERO => return Err(Error::Link),
            Source::Zero => {}
            Source::Owner(original) => {
                item.segment = *original;
                out.claims.owners.push((i, item));
            }
            Source::Direct(id) => out
                .claims
                .table
                .push((self.layout.lift(*id, &item.claim.0), item.claim.1)),
            Source::State(after, columns) => out.cycles.push(VirtualRead {
                region: i,
                after: *after,
                columns: columns.clone(),
                claim: item.claim,
            }),
        }
        Ok(())
    }

    fn reduce(
        &self,
        regional: &[(usize, Claim)],
        values: &[Vec<BinExt>],
        offsets: &[BlockRead],
        mut value: impl FnMut(&Wire, &[BinExt]) -> Result<BinExt>,
        t: &mut BinTranscript,
    ) -> Result<Requests> {
        if values.len() != regional.len() || (self.blocks.is_none() && !offsets.is_empty()) {
            return Err(Error::Shape);
        }
        self.begin(regional, t);
        let mut out = Requests::default();
        for ((i, claim), vals) in regional.iter().zip(values) {
            let region = self.regions.get(*i).ok_or(Error::Shape)?;
            let pending = region.split.split(claim, vals, t).map_err(|_| Error::Link)?;
            for item in pending.0 {
                self.route(*i, item, &mut out)?;
            }
        }
        // An alias must equal both its producer and the state (or RAM)
        // coordinate. Use the same evaluation on both sides of each equality.
        let mut bind = |wire: &Wire, out: &mut Requests| -> Result<Claim> {
            let l = &self.regions[wire.region].split;
            let z = t.challenge_exts(6 + l.lanes().ilog2() as usize);
            let y = value(wire, &z)?;
            t.absorb_ext(b"wire", &[y]);
            if l.owner(wire.word) == Some(Owner::Padding) {
                if y != BinExt::ZERO {
                    return Err(Error::Link);
                }
            } else {
                let mut point = z[..6].to_vec();
                point.extend(crate::pointer_link::bits_point::<BinExt>(
                    wire.word,
                    l.width().ilog2() as usize,
                ));
                point.extend_from_slice(&z[6..]);
                point.resize(l.logical().bit_vars(), BinExt::ZERO);
                self.route(wire.region, l.project((point, y)).map_err(|_| Error::Link)?, out)?;
            }
            Ok((z, y))
        };
        for (i, region) in self.regions.iter().enumerate() {
            if self.active[i] == 0 {
                continue;
            }
            let (z, y) = bind(
                &Wire {
                    region: i,
                    word: region.active,
                },
                &mut out,
            )?;
            if y != crate::layout::prefix_weight(&z[..6], 1) * crate::layout::prefix_weight(&z[6..], self.active[i]) {
                return Err(Error::Link);
            }
            let claim = bind(
                &Wire {
                    region: i,
                    word: region.continues,
                },
                &mut out,
            )?;
            out.continues.push((i, claim));
        }
        for (wire, end) in &self.aliases {
            let claim = bind(wire, &mut out)?;
            out.cycles.push(VirtualRead {
                region: wire.region,
                after: end.after,
                columns: vec![end.column],
                claim,
            });
        }
        for span in &self.spans {
            let claim = bind(&span.wire, &mut out)?;
            out.blocks.push(BlockRead::Bases {
                start: span.start,
                count: self.active[span.wire.region],
                claim,
            });
        }
        out.blocks.extend_from_slice(offsets);
        Ok(out)
    }

    /// Replay the reduction on independently derived regional and RAM requests.
    /// The result still requires the table opening and the stated owner proofs.
    /// This also checks tier intervals and the active and continuation flags.
    /// Row semantics, RAM chronology and external calls stay with their owners.
    pub fn verify_links(
        &self,
        regional: &[(usize, Claim)],
        offsets: &[BlockRead],
        proof: &HotwireProof,
        t: &mut BinTranscript,
    ) -> Result<HotwireClaims> {
        let mut values = proof.bindings.iter();
        let mut req = self.reduce(
            regional,
            &proof.values,
            offsets,
            |_, _| values.next().copied().ok_or(Error::Shape),
            t,
        )?;
        if values.next().is_some() {
            return Err(Error::Shape);
        }
        req.claims.table.extend(
            self.link
                .verify_with_flags(&self.layout, &req.cycles, &req.continues, &proof.cycles, t)
                .map_err(|_| Error::Link)?,
        );
        match (&self.blocks, &proof.blocks) {
            (None, None) => {}
            (Some(link), Some(p)) => req.claims.table.extend(
                link.verify(&self.layout, &req.blocks, p, t)
                    .map_err(|_| Error::Memory)?,
            ),
            _ => return Err(Error::Shape),
        }
        Ok(req.claims)
    }
}

impl HotwireBook {
    /// Reduce requests from the regional row proofs and the RAM argument after
    /// commitment. A regional point has the same coordinates as in `prepare`.
    pub fn prove_links(
        &self,
        regional: &[(usize, Claim)],
        offsets: &[BlockRead],
        t: &mut BinTranscript,
    ) -> Result<(HotwireProof, HotwireClaims)> {
        self.plan.prove_links_on(&self.words, &self.logical, regional, offsets, t)
    }
}

impl HotwirePlan {
    // The whole proof borrows the same words back from the slab after commitment.
    fn prove_links_on(
        &self,
        words: &[u64],
        logical: &[Vec<u64>],
        regional: &[(usize, Claim)],
        offsets: &[BlockRead],
        t: &mut BinTranscript,
    ) -> Result<(HotwireProof, HotwireClaims)> {
        let mut values = Vec::new();
        for (i, (z, _)) in regional {
            let l = &self.regions.get(*i).ok_or(Error::Shape)?.split;
            values.push(
                l.values(logical.get(*i).ok_or(Error::Shape)?, z)
                    .map_err(|_| Error::Shape)?,
            );
        }
        let mut bindings = Vec::new();
        let mut req = self.reduce(
            regional,
            &values,
            offsets,
            |wire, z| {
                let l = &self.regions[wire.region].split;
                let words = logical.get(wire.region).ok_or(Error::Shape)?;
                if words.len() != l.logical().words() {
                    return Err(Error::Shape);
                }
                let data: Vec<_> = words
                    .chunks_exact(l.width())
                    .take(l.lanes())
                    .map(|row| row[wire.word])
                    .collect();
                let y = mle_eval_bits(&data, z);
                bindings.push(y);
                Ok(y)
            },
            t,
        )?;
        let table = Bits {
            layout: &self.layout,
            words,
        };
        let (cycles, claims) = self
            .link
            .prove_with_flags(&table, &req.cycles, &req.continues, t)
            .map_err(|_| Error::Link)?;
        req.claims.table.extend(claims);
        let blocks = if let Some(link) = &self.blocks {
            let (proof, claims) = link.prove(&table, &req.blocks, t).map_err(|_| Error::Memory)?;
            req.claims.table.extend(claims);
            Some(proof)
        } else {
            None
        };
        Ok((
            HotwireProof {
                values,
                bindings,
                cycles,
                blocks,
            },
            req.claims,
        ))
    }
}
