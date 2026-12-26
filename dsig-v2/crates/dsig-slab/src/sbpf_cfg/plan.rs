// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::cfg_slab::{Book, Table, Tables, backend, record};
use crate::twist::mem_port::{MemAccess, MemPortCo, PageMap, digits_vars};
use crate::{
    IntMulCo, LinkHost, LinkPort, LinkTarget, MulShape, PointerLinkCo, RaggedRegionSpec,
    RaggedSimdWordAndCo, SegId, TargetPart, Wiring,
};

pub(super) struct Group {
    pub region: usize,
    pub table: Table,
    pub base: usize,
    pub guard: Table,
    mask: Option<SegId>,
}
pub(super) struct Plan<'a> {
    pub book: Book<'a>,
    pub groups: Vec<Group>,
    pub memory: SegId,
    pub stamps: SegId,
    pub order: SegId,
    pub end: SegId,
    pub spans: span::Spans,
}

fn columns(t: Table, indices: &[usize]) -> TargetPart {
    TargetPart {
        columns: indices.iter().map(|i| 64 * i).collect(),
        ..t.part(0)
    }
}

fn indexed(p: &[usize]) -> LinkPort {
    LinkPort {
        en_word: p[0],
        addr_word: Some(p[1]),
        val_words: std::iter::once(p[0])
            .chain(p[2..].iter().copied())
            .collect(),
    }
}

// Public immutable Shout tables. A record begins with a live tag so the
// zero-filled suffix cannot stand for a valid read of zero at address zero.
#[derive(Default)]
struct Public(Vec<(Table, Vec<u64>)>);
impl Public {
    fn table<const N: usize>(
        &mut self,
        t: &mut Tables,
        rows: impl IntoIterator<Item = [u64; N]>,
    ) -> Table {
        let stride = N.next_power_of_two();
        let mut data = vec![];
        for row in rows {
            data.extend(row);
            data.resize(data.len() + stride - N, 0);
        }
        let n = capacity(data.len() / stride);
        data.resize(n * stride, 0);
        let table = Table::new(t, n, stride);
        self.0.push((table, data));
        table
    }
}

impl<'a> Plan<'a> {
    pub fn new(
        vk: &'a SbpfCfgVerifyingKey,
        s: &SbpfStatement,
        shape: &SbpfCfgShape,
        mode: SbpfCfgMode,
    ) -> Result<Self> {
        let image = s.image()?;
        let cap = shape.memory;
        let hiding = matches!(mode, SbpfCfgMode::Hiding(_));
        if !cap.is_power_of_two()
            || cap > MAX / 8
            || shape.lanes.len() != vk.regions.len()
            || shape
                .lanes
                .iter()
                .any(|&n| n > MAX || !(n.is_power_of_two() || (!hiding && n == 0)))
            || shape.accesses.len() > MAX / 4
            || shape.cells.len() > MAX / 4
            || s.calls.len() > MAX / 16
            || image.len() > MAX / 8
        {
            return Err(SbpfCfgError::Capacity);
        }
        let mut tables = Tables::default();
        let mut fixed = Public::default();
        let mut groups = vec![];
        let mut total = 0usize;
        for (i, (&n, r)) in shape.lanes.iter().zip(&vk.regions).enumerate() {
            if n == 0 {
                continue;
            }
            let width = r.circuit.num_words().next_power_of_two();
            if n > MAX / width || total > MAX - n {
                return Err(SbpfCfgError::Capacity);
            }
            let table = Table::new(&mut tables, n, width);
            let mask = (!r.circuit.word_and_mul_rows().unwrap().is_empty())
                .then(|| tables.add(MulShape::WORD.mask_segment_vars()));
            // One extra flag in the slack of the physical lane. Only
            // exact powers of two need a separate, copy-wired view.
            let guard = if width == r.circuit.num_words() {
                Table::new(&mut tables, n, 2 * width)
            } else {
                table
            };
            groups.push(Group {
                guard,
                region: i,
                table,
                base: total,
                mask,
            });
            total += n;
        }
        if total == 0 || total > MAX / 16 {
            return Err(SbpfCfgError::Capacity);
        }
        let slots = capacity(total);
        let root = Table::new(&mut tables, 1, 32);
        let end = Table::new(&mut tables, 1, 8);
        let stamps = Table::new(&mut tables, slots, 16);
        let order = Table::new(&mut tables, slots, 1);
        let seq = fixed.table(&mut tables, (0..slots as u64).map(|i| [1, i + 1]));
        let text = fixed.table(
            &mut tables,
            vk.code
                .iter()
                .enumerate()
                .filter(|(i, _)| {
                    vk.reads
                        .as_ref()
                        .is_none_or(|r| r.slots.contains(&(*i as u64)))
                })
                .map(|(i, &v)| [1, i as u64, v]),
        );
        let ro = fixed.table(
            &mut tables,
            vk.ro
                .iter()
                .enumerate()
                .map(|(i, &v)| [1, vk.ro_addr + 8 * i as u64, v])
                .filter(|row| vk.reads.as_ref().is_none_or(|r| r.rodata.contains(&row[1]))),
        );
        let calls = fixed.table(
            &mut tables,
            s.calls.iter().map(|c| {
                let mut row = [1; 9];
                row[1..].copy_from_slice(&c.header());
                row
            }),
        );
        let allowed = fixed.table(
            &mut tables,
            shape.accesses.iter().filter_map(|&(va, n, write)| {
                (matches!(n, 1 | 2 | 4 | 8) && s.allows(va, n, write)).then_some([
                    1,
                    va,
                    n,
                    write as u64,
                ])
            }),
        );
        // Permissions apply to the original byte range. A last aligned
        // cell can contain a partial word and unmapped bytes.
        let valid_cell = |a: u64| {
            a % 8 == 0
                && (match a >> 32 {
                    2 => a < STACK + STACK_SIZE + 64 * 64, // private frame records after the guest stack
                    3 => a < HEAP + s.heap_size,
                    4 => image.contains_key(&a),
                    _ => false,
                })
        };
        let cells: Vec<_> = shape
            .cells
            .iter()
            .copied()
            .filter(|&a| valid_cell(a))
            .collect();
        let pages = PageMap::covering(
            cells
                .iter()
                .copied()
                .chain(image.keys().copied())
                .chain([0]),
            |_, _| true,
        )
        .filter(|p| p.index_bits() <= 24)
        .ok_or(SbpfCfgError::Memory)?;
        let maps: [Table; 4] = std::array::from_fn(|j| {
            fixed.table(
                &mut tables,
                cells
                    .iter()
                    .filter(move |&&a| {
                        if j == 3 {
                            a < STACK + STACK_SIZE || a >= HEAP
                        } else {
                            a >> 32 == (j + 2) as u64
                        }
                    })
                    .map(|&a| [1, a]),
            )
        });

        // The active part of the tape has a forward indexed lookup per
        // port. In reverse, every physical slot must match a live port
        // with that index or the public (index,0,0,0) no-op. Thus padding
        // cannot change memory before the final public reads.
        let count = cap + image.len();
        let memory = Table::new(&mut tables, capacity(count), 8);
        let dummy = fixed.table(&mut tables, (0..cap as u64).map(|i| [1, i, 0, 0, 0]));
        let digits = tables.add(digits_vars(count));
        let mut reverse = vec![dummy.part(5)];
        let zeros = fixed.table(&mut tables, [[0; 32]]);
        let mut inactive = vec![];
        let mut state = vec![root.host(&mut tables, vec![record(0, 0..STATE)])];
        let mut halt = vec![];
        let mut targets = vec![];
        let mut hosts: [Vec<LinkHost>; 9] = std::array::from_fn(|_| vec![]);
        for g in &groups {
            let r = &vk.regions[g.region];
            let t = g.table;
            // With en=0, every chunk of 32 SLBC words must look up
            // the all-zero tuple. Repeat word zero to fill the last one.
            let width = r.circuit.num_words();
            let chunks = (0..width)
                .step_by(32)
                .map(|j| record(width, (j..j + 32).map(|k| if k < width { k } else { 0 })))
                .collect();
            inactive.push(g.guard.host(&mut tables, chunks));
            targets.push(columns(t, &r.entry));
            state.push(t.host(&mut tables, vec![record(r.next[0], r.next)]));
            halt.push(t.host(
                &mut tables,
                vec![record(
                    r.halt,
                    [
                        r.halt,
                        r.exit,
                        r.next[CU],
                        r.next[CALL],
                        r.next[DEPTH],
                        r.entry[STEP],
                    ],
                )],
            ));
            let mut add = |k: usize, ps: Vec<LinkPort>| {
                if !ps.is_empty() {
                    hosts[k].push(t.host(&mut tables, ps));
                }
            };
            add(0, r.text.iter().map(|p| record(p[0], *p)).collect());
            add(1, r.ro.iter().map(|p| record(p[0], *p)).collect());
            add(2, r.calls.iter().map(|p| indexed(p)).collect());
            add(3, r.accesses.iter().map(|p| record(p[0], *p)).collect());
            add(4, r.ram.iter().flatten().map(|p| indexed(p)).collect());
            for (k, ports) in r.ram.iter().enumerate() {
                add(
                    5 + k,
                    ports.iter().map(|p| record(p[0], [p[0], p[2]])).collect(),
                );
                for p in ports {
                    reverse.push(columns(t, p));
                }
            }
        }
        // [live, step, physical slot, step', hot, mode, mode', cont, halt, one, disabled]
        // A hot region can miss into the base book. A base lane cannot
        // resume hot execution. All three enables are whole Boolean words.
        let mut transitions = vec![];
        for hot in 0..=1 {
            transitions.push([1, 0, hot, 0, 0, 0, 0, 1]);
            for next in (1 - hot)..=1 {
                transitions.push([1, 1, hot, 1 - hot, next, 1, 0, 0]);
            }
            for next in 0..=1 {
                transitions.push([1, 1, hot, 1 - hot, next, 0, 1, 0]);
            }
        }
        let control = fixed.table(&mut tables, transitions);
        let mut specs = vec![
            (LinkTarget::records(targets), state),
            (end.target(6, false), halt),
            (zeros.target(32, false), inactive),
            (
                LinkTarget::records(reverse),
                vec![memory.host(&mut tables, vec![record(0, 0..5)])],
            ),
            (
                order.target(1, true),
                vec![stamps.host(&mut tables, vec![LinkPort::indexed(0, 1, 2)])],
            ),
            (
                seq.target(2, true),
                vec![stamps.host(&mut tables, vec![indexed(&[0, 1, 3])])],
            ),
            (
                control.target(8, false),
                vec![stamps.host(&mut tables, vec![record(9, [9, 0, 4, 5, 6, 7, 8, 10])])],
            ),
        ];
        let ram_target = LinkTarget {
            indexed: true,
            parts: vec![columns(memory, &[0, 2, 3, 4])],
        };
        let targets = [
            text.target(3, false),
            ro.target(3, false),
            calls.target(9, true),
            allowed.target(4, false),
            ram_target,
            maps[0].target(2, false),
            maps[1].target(2, false),
            maps[2].target(2, false),
            maps[3].target(2, false),
        ];
        specs.extend(
            targets
                .into_iter()
                .zip(hosts)
                .filter(|(_, hs)| !hs.is_empty()),
        );
        let mut spans = span::Spans::new(s, cap)?;
        specs.extend(spans.links(&groups, vk, &mut tables)?);
        let (layout, desc) = tables.layout()?;
        let links = specs
            .into_iter()
            .map(|(target, hosts)| {
                PointerLinkCo::new(&layout, target, hosts)
                    .map(PointerLinkCo::shared_batches)
                    .map_err(backend)
            })
            .collect::<Result<_>>()?;
        let mut wiring = Wiring::default();
        spans.wire(&layout, &mut wiring);
        let bit = |t: Table| layout.segment(t.id).offset;
        for (t, values) in fixed.0 {
            wiring.fix_word_slice(bit(t), 1, values);
        }
        wiring.fix_word_slice(bit(root), 1, vk.initial(s).to_vec());
        wiring.fix_word_slice(
            bit(end),
            1,
            vec![
                1,
                s.exit_code,
                s.budget - s.cu_used,
                s.calls.len() as u64,
                0,
            ],
        );
        wiring.fix_word_slice(bit(memory), 8, vec![1; cap]);
        wiring.fix_word_slice(bit(memory) + 64, 8, (0..cap as u64).collect());
        wiring.fix_zero_strided(bit(memory) + 512 * cap, 512, (1 << memory.lanes) - cap, 64);
        for (i, (&addr, &[_, after])) in image.iter().enumerate() {
            wiring.fix_word_slice(
                bit(memory) + (8 * (cap + i) + 2) * 64,
                1,
                vec![addr, after, after],
            );
        }
        // A second lane with the same step would force order[step] to
        // two different physical slots. All chains end at the same step.
        wiring.fix_word_slice(bit(stamps) + 128, 16, (0..total as u64).collect());
        wiring.fix_word_slice(bit(stamps) + 9 * 64, 16, vec![1; total]);
        wiring.fix_zero_strided(bit(stamps) + 1024 * total, 1024, slots - total, 1024);
        let mut regions = vec![];
        let mut mul = vec![];
        for g in &groups {
            let r = &vk.regions[g.region];
            let c = &r.circuit;
            let n = 1 << g.table.lanes;
            let stride = 1 << g.table.stride;
            let stamp = bit(stamps) + g.base * 1024;
            let guard_stride = 1 << g.guard.stride;
            if g.guard.id != g.table.id {
                wiring.equal_strided(
                    bit(g.table),
                    stride,
                    bit(g.guard),
                    guard_stride,
                    n,
                    64 * c.num_words(),
                );
            }
            wiring.equal_strided(
                bit(g.guard) + 64 * c.num_words(),
                guard_stride,
                stamp + 640,
                1024,
                n,
                64,
            );
            wiring.fix_word_slice(stamp + 4 * 64, 16, vec![(r.kind == 2) as u64; n]);
            for (col, word) in [
                (0, r.entry[0]),
                (1, r.entry[STEP]),
                (3, r.next[STEP]),
                (5, r.entry[MODE]),
                (6, r.next[MODE]),
                (7, r.next[0]),
                (8, r.halt),
            ] {
                wiring.equal_strided(
                    bit(g.table) + word * 64,
                    stride,
                    stamp + 64 * col,
                    1024,
                    n,
                    64,
                );
            }
            regions.push(RaggedRegionSpec::new(
                g.table.id,
                g.table.lanes,
                c.word_system(),
            ));
            if let Some(mask) = g.mask {
                let template = c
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
        let accesses = (0..count)
            .map(|i| MemAccess {
                key: 8 * i + 2,
                read: 8 * i + 3,
                written: 8 * i + 4,
            })
            .collect();
        let ram = MemPortCo::new(
            &layout,
            memory.id,
            digits,
            pages,
            |a| image.get(&a).map_or(0, |w| w[0]),
            accesses,
        )
        .map_err(backend)?;
        let statement = s.statement(vk, shape, mode, &desc);
        Ok(Self {
            book: Book {
                tag: b"dsig-slab/sbpf-cfg/v1",
                magic: b"SBPCFGP1",
                layout,
                rows,
                mul,
                links,
                ram: Some(ram),
                wiring,
                statement,
            },
            groups,
            memory: memory.id,
            stamps: stamps.id,
            order: order.id,
            end: end.id,
            spans,
        })
    }
}
