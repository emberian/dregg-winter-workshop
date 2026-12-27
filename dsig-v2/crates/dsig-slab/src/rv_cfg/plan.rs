// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::cfg_slab::{Book, Table, Tables, record};
use crate::twist::mem_port::{MemAccess, MemPortCo, digits_vars};
use crate::{
    IntMulCo, LinkHost, LinkTarget, MulShape, PointerLinkCo, RaggedRegionSpec, RaggedSimdWordAndCo,
    SegId, Wiring,
};
use dsig_field::rng::XofRng;

struct LaneGroup {
    region: usize,
    table: Table,
    base: usize,
    mask: Option<SegId>,
}

pub(super) struct Plan<'a> {
    pub book: Book<'a>,
    groups: Vec<LaneGroup>,
    first_cell: u64,
    root: SegId,
    end: SegId,
    input: SegId,
    memory: SegId,
    stamps: SegId,
    order: SegId,
}

impl<'a> Plan<'a> {
    pub fn new(
        vk: &'a RvCfgVerifyingKey,
        shape: &RvCfgShape,
        output: &[u8],
        hiding: bool,
        public_input: Option<(&[u8], usize)>,
    ) -> Result<Self> {
        let cap = |n: usize| n.is_power_of_two() && n <= (1 << 24);
        if shape.lanes.len() != vk.region_count()
            || shape
                .lanes
                .iter()
                .any(|&n| !(cap(n) || (!hiding && n == 0)))
            || !cap(shape.memory)
            || !cap(shape.input)
            || output.len() > (1 << 24)
            || shape.pages.index_bits() > 24
            || !shape.pages.ok(|a, n| vk.image.free(a, n))
        {
            return Err(RvCfgError::Capacity);
        }
        let mut tables = Tables::default();
        let mut groups = Vec::new();
        let mut total = 0usize;
        for (i, (&n, r)) in shape.lanes.iter().zip(&vk.regions).enumerate() {
            if n == 0 {
                continue;
            }
            let c = &r.circuit;
            let table = Table::new(&mut tables, n, c.num_words().next_power_of_two());
            let mask = (!c.word_and_mul_rows().unwrap().is_empty())
                .then(|| tables.add(MulShape::WORD.mask_segment_vars()));
            groups.push(LaneGroup {
                region: i,
                table,
                base: total,
                mask,
            });
            total = total.checked_add(n).ok_or(RvCfgError::Capacity)?;
        }
        if total == 0 || total > (1 << 24) {
            return Err(RvCfgError::Capacity);
        }
        let slots = total.max(2).next_power_of_two();
        let root = Table::new(&mut tables, 1, 64);
        let end = Table::new(&mut tables, 1, 4);
        let text = Table::new(&mut tables, vk.text.len() / 8, 8);
        let rom = Table::new(&mut tables, vk.rom.len() / 4, 4);
        let memory = Table::new(&mut tables, shape.memory, 4);
        let digits = tables.add(digits_vars(shape.memory));
        let input = Table::new(&mut tables, shape.input, 1);
        let lengths = Table::new(&mut tables, 2 * shape.input, 1);
        let out = Table::new(&mut tables, output.len().max(2).next_power_of_two(), 2);
        let stamps = Table::new(&mut tables, slots, 4);
        let order = Table::new(&mut tables, slots, 1);

        // Root and every continuing lane look up an enabled entry, including
        // pc, all registers, both clocks and the private stream positions.
        let mut state = vec![root.host(&mut tables, vec![record(0, 0..CONT)])];
        let mut halt = Vec::new();
        let mut ports: [Vec<LinkHost>; 5] = std::array::from_fn(|_| Vec::new());
        for g in &groups {
            let r = &vk.regions[g.region];
            state.push(
                g.table
                    .host(&mut tables, vec![record(CONT, CONT..CONT * 2)]),
            );
            // One common private terminal index, exit zero, exact output length.
            halt.push(g.table.host(
                &mut tables,
                vec![record(HALT, [HALT, CONT + OUT_POS, EXIT, STEP])],
            ));
            for (k, (hosts, ps)) in ports.iter_mut().zip(&r.ports).enumerate() {
                if ps.is_empty() {
                    continue;
                }
                let mut ps = ps.clone();
                if k == 2 {
                    // A singleton target has one implicit all-zero record
                    // at index 1. Require a live tag even for (0, 0, 0).
                    for p in &mut ps {
                        p.val_words.push(p.en_word);
                    }
                } else if k == 4 {
                    // A byte in the zero-padded suffix is not an output byte.
                    for p in &mut ps {
                        p.val_words.insert(0, p.en_word);
                    }
                }
                hosts.push(g.table.host(&mut tables, ps));
            }
        }
        let mut specs = vec![
            (
                LinkTarget::records(groups.iter().map(|g| g.table.part(CONT)).collect()),
                state,
            ),
            (end.target(4, false), halt),
            (
                lengths.target(1, true),
                vec![root.host(&mut tables, vec![LinkPort::indexed(0, IN_LEN, 0)])],
            ),
            (
                order.target(1, true),
                vec![stamps.host(&mut tables, vec![LinkPort::indexed(0, 1, 2)])],
            ),
        ];
        let targets = [
            text.target(8, false),
            rom.target(3, false),
            memory.target(4, true),
            input.target(1, true),
            out.target(2, true),
        ];
        specs.extend(
            targets
                .into_iter()
                .zip(ports)
                .filter(|(_, hs)| !hs.is_empty()),
        );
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
        let bit = |table: Table| layout.segment(table.id).offset;
        wiring.fix_word_slice(bit(root), 1, vk.initial().to_vec());
        wiring.fix_word_slice(bit(end), 1, vec![1, output.len() as u64, 0]);
        wiring.fix_word_slice(bit(text), 1, vk.text.clone());
        wiring.fix_word_slice(bit(rom), 1, vk.rom.clone());
        wiring.fix_word_slice(bit(memory) + 3 * 64, 4, vec![1; shape.memory]);
        // The same table supplies every enabled read port. Bind its public
        // prefix here, and the exact stream length in the initial machine
        // state. The suffix remains private, including its unused padding.
        let mut pinned = 0;
        if let Some((prefix, len)) = public_input {
            if prefix.len() > len || len > shape.input {
                return Err(RvCfgError::Capacity);
            }
            wiring.fix_word_slice(bit(root) + 64 * IN_LEN, 1, vec![len as u64]);
            wiring.fix_word_slice(bit(input), 1, prefix.iter().map(|&b| u64::from(b)).collect());
            pinned = prefix.len();
        }
        wiring.fix_zero_strided(bit(input) + 64 * pinned + 8, 64, shape.input - pinned, 56);
        wiring.fix_word_slice(bit(lengths), 1, vec![1; shape.input + 1]);
        wiring.fix_zero_strided(
            bit(lengths) + 64 * (shape.input + 1),
            64,
            shape.input - 1,
            64,
        );
        let mut public = vec![0; 2 << out.lanes];
        for (v, &b) in public.chunks_exact_mut(2).zip(output) {
            v.copy_from_slice(&[1, b as u64]);
        }
        wiring.fix_word_slice(bit(out), 1, public);

        // A forward lookup alone doesn't exclude extra chains. For every
        // enabled physical slot s, order[step_idx] must be s. This plus the
        // common halt index and nonwrapping +1 in each region makes all
        // enabled lanes part of the unique chain rooted at step zero.
        wiring.fix_word_slice(bit(stamps) + 128, 4, (0..total as u64).collect());
        wiring.fix_zero_strided(bit(stamps) + 256 * total, 256, slots - total, 64);
        let mut regions = Vec::new();
        let mut mul = Vec::new();
        for g in &groups {
            let c = &vk.regions[g.region].circuit;
            let n = 1 << g.table.lanes;
            let stride = 1 << g.table.stride;
            for (j, col) in [0, STEP].into_iter().enumerate() {
                wiring.equal_strided(
                    bit(g.table) + 64 * col,
                    stride,
                    bit(stamps) + 256 * g.base + 64 * j,
                    256,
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
        let accesses = (0..shape.memory)
            .map(|i| MemAccess {
                key: 4 * i,
                read: 4 * i + 1,
                written: 4 * i + 2,
            })
            .collect();
        let ram = MemPortCo::new(
            &layout,
            memory.id,
            digits,
            shape.pages.clone(),
            |a| vk.image.cell(a),
            accesses,
        )
        .map_err(backend)?;
        let mut statement = Vec::from(*b"RVCFGST1");
        statement.extend_from_slice(&vk.digest);
        statement.push(u8::from(hiding));
        for &n in &shape.lanes {
            statement.extend_from_slice(&(n as u64).to_le_bytes());
        }
        statement.extend_from_slice(&desc.encode_bytes());
        statement.extend_from_slice(&shape.pages.to_bytes());
        statement.extend_from_slice(&(output.len() as u64).to_le_bytes());
        statement.extend_from_slice(output);
        // Legacy, wholly private statements keep their original bytes.
        if let Some((prefix, len)) = public_input {
            statement.extend_from_slice(b"RVCFGIN1");
            statement.extend_from_slice(&(len as u64).to_le_bytes());
            statement.extend_from_slice(&(prefix.len() as u64).to_le_bytes());
            statement.extend_from_slice(prefix);
        }
        Ok(Self {
            book: Book {
                tag: b"dsig-slab/rv-cfg/v1",
                magic: b"RVCFGP01",
                layout,
                rows,
                mul,
                links,
                ram: Some(ram),
                wiring,
                statement,
            },
            groups,
            first_cell: shape.pages.address(0),
            root: root.id,
            end: end.id,
            input: input.id,
            memory: memory.id,
            stamps: stamps.id,
            order: order.id,
        })
    }

    pub fn fill(
        &self,
        vk: &RvCfgVerifyingKey,
        w: &Witness<'_>,
        rng: &mut XofRng,
    ) -> Result<Vec<u64>> {
        let range = |s| self.book.layout.word_range(s);
        let mut data = vec![0; self.book.layout.words()];
        for &(i, x) in &self.book.wiring.fixed_words {
            data[i] = x;
        }
        for slice in &self.book.wiring.fixed_word_slices {
            for (i, &x) in slice.values.iter().enumerate() {
                data[slice.start_bit / 64 + i * slice.stride_words] = x;
            }
        }
        if w.input.len() > range(self.input).len()
            || w.mem.len() / 24 > range(self.memory).len() / 4
            || w.steps > range(self.order).len()
        {
            return Err(RvCfgError::Capacity);
        }
        data[range(self.root).start + IN_LEN] = w.input.len() as u64;
        data[range(self.end).start + 3] = (w.steps - 1) as u64;
        for (d, &b) in data[range(self.input)].iter_mut().zip(w.input) {
            *d = b as u64;
        }
        // Pad with an idempotent access to the last cell. For an empty
        // trace the initial image supplies the value of the first cell.
        let mut trace = words(w.mem);
        let first = self.first_cell;
        let mut last = (first, vk.image.cell(first));
        for dst in data[range(self.memory)].chunks_exact_mut(4) {
            if let Some(key) = trace.next() {
                dst[0] = key;
                dst[1] = trace.next().unwrap();
                dst[2] = trace.next().unwrap();
                last = (key, dst[2]);
            } else {
                dst[..3].copy_from_slice(&[last.0, last.1, last.1]);
            }
        }

        let mut path = vec![None; w.steps];
        for g in &self.groups {
            let r = &vk.regions[g.region];
            let n = r.circuit.num_words();
            let stride = 1 << (g.table.stride - 6);
            let lanes = w.lanes[g.region].chunks_exact(n * 8);
            if lanes.len() > 1 << g.table.lanes {
                return Err(RvCfgError::Capacity);
            }
            for (j, b) in lanes.enumerate() {
                let at = range(g.table.id).start + j * stride;
                let lane = &mut data[at..at + n];
                for (dst, x) in lane.iter_mut().zip(words(b)) {
                    *dst = x;
                }
                if lane[0] != 1 || r.leader.is_some_and(|pc| pc != lane[1]) {
                    return Err(RvCfgError::Transition);
                }
                let step = usize::try_from(lane[STEP]).map_err(|_| RvCfgError::Transition)?;
                if step >= path.len() || path[step].replace((at, g.region)).is_some() {
                    return Err(RvCfgError::Transition);
                }
                if !r.circuit.word_system().eval_check(lane)
                    || !r
                        .circuit
                        .word_and_mul_rows()
                        .unwrap()
                        .iter()
                        .all(|&[a, b, lo, hi]| {
                            u128::from(lane[a]) * u128::from(lane[b])
                                == (u128::from(lane[lo]) | (u128::from(lane[hi]) << 64))
                        })
                {
                    return Err(RvCfgError::Region(g.region));
                }
                let slot = g.base + j;
                data[range(self.stamps).start + 4 * slot..][..2].copy_from_slice(&[1, step as u64]);
                data[range(self.order).start + step] = slot as u64;
            }
        }
        // Diagnostics for bad witness files, before any expensive cryptography.
        // The verifier uses only the circuit and the corresponding links above.
        let mut prev = range(self.root).start;
        let mut clocks = [0usize; 3];
        let mut cells = std::collections::HashMap::new();
        for (i, row) in path.into_iter().enumerate() {
            let (at, k) = row.ok_or(RvCfgError::Capacity)?;
            let r = &vk.regions[k];
            let x = &data[at..at + r.circuit.num_words()];
            let final_row = i + 1 == w.steps;
            if x[..CONT] != data[prev..prev + CONT]
                || x[CONT] != u64::from(!final_row)
                || x[HALT] != u64::from(final_row)
                || x[78] != x[HALT]
                || (final_row && x[EXIT] != 0)
                || x[CONT + STEP] != (i + 1) as u64
                || x[CONT + IN_LEN] != x[IN_LEN]
            {
                return Err(RvCfgError::Transition);
            }
            for (p, ps) in r.ports[2..].iter().enumerate() {
                for port in ps {
                    if x[port.en_word] == 0 {
                        continue;
                    }
                    let pos = clocks[p];
                    if x[port.en_word] != 1 || x[port.addr_word.unwrap()] != pos as u64 {
                        return Err(RvCfgError::Transition);
                    }
                    let v = &port.val_words;
                    if p == 0 {
                        if pos >= w.mem.len() / 24 {
                            return Err(RvCfgError::Memory);
                        }
                        let op = &data[range(self.memory).start + 4 * pos..][..3];
                        let cell = cells.entry(op[0]).or_insert_with(|| vk.image.cell(op[0]));
                        if op != [x[v[0]], x[v[1]], x[v[2]]] || op[1] != *cell {
                            return Err(RvCfgError::Memory);
                        }
                        *cell = op[2];
                    } else {
                        let stream = if p == 1 { w.input } else { w.output };
                        if stream.get(pos).copied().map(u64::from) != Some(x[v[0]]) {
                            return Err(RvCfgError::Io);
                        }
                    }
                    clocks[p] += 1;
                }
                if x[CONT + [CLOCK, IN_POS, OUT_POS][p]] != clocks[p] as u64 {
                    return Err(RvCfgError::Transition);
                }
            }
            prev = at + CONT;
        }
        if clocks[0] != w.mem.len() / 24 || clocks[2] != w.output.len() {
            return Err(RvCfgError::Io);
        }
        for link in &self.book.links {
            link.fill_pointers(&self.book.layout, &mut data);
        }
        self.book
            .ram
            .as_ref()
            .ok_or(RvCfgError::Memory)?
            .fill(&self.book.layout, &mut data)
            .map_err(|_| RvCfgError::Memory)?;
        rng.rebind(b"rv-cfg/prover/v1", &[&self.book.statement], &[&data]);
        for m in &self.book.mul {
            m.fill_mask(&self.book.layout, &mut data, rng);
        }
        Ok(data)
    }
}
