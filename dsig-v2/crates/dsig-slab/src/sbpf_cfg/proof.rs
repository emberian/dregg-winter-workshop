// SPDX-License-Identifier: AGPL-3.0-or-later
use super::plan::Plan;
use super::*;
use dsig_field::rng::XofRng;

impl SbpfCfgVerifyingKey {
    /// Read the invocation claimed by a witness for comparison with the
    /// caller's own inputs. This is unverified prover-side information.
    pub fn statement(&self, witness: &[u8]) -> Result<SbpfStatement> {
        Ok(Witness::decode(self, witness)
            .ok_or(SbpfCfgError::Witness)?
            .public)
    }
    /// Accumulate read addresses from a public reference run. This reveals
    /// the visited PCs and constant addresses. Use a common set for all
    /// private invocations, or keep the default full tables.
    pub fn include_public_reads(&self, witness: &[u8], reads: &mut SbpfReadCover) -> Result<()> {
        let w = Witness::decode(self, witness).ok_or(SbpfCfgError::Witness)?;
        for (r, g) in self.regions.iter().zip(w.groups) {
            for lane in g.chunks_exact(r.circuit.num_words() * 8) {
                let x = |i: usize| u64::from_le_bytes(lane[8 * i..8 * i + 8].try_into().unwrap());
                for (ports, set) in [(&r.text, &mut reads.slots), (&r.ro, &mut reads.rodata)] {
                    for &[en, idx, _] in ports {
                        if x(en) != 0 {
                            set.insert(x(idx));
                        }
                    }
                }
            }
        }
        Ok(())
    }
    /// Count live aligned effects in an unverified witness, broken down
    /// by stack, heap and mapped input. Excludes padding and final reads.
    pub fn memory_counts(&self, witness: &[u8]) -> Result<[usize; 3]> {
        let w = Witness::decode(self, witness).ok_or(SbpfCfgError::Witness)?;
        let mut counts = [0; 3];
        for va in words(w.ops).step_by(3) {
            match va >> 32 {
                n @ 2..=4 => counts[n as usize - 2] += 1,
                _ => return Err(SbpfCfgError::Memory),
            }
        }
        Ok(counts)
    }
    /// Minimal public cover for a single trace. Reveals accessed addresses.
    pub fn transparent_shape(&self, b: &[u8]) -> Result<SbpfCfgShape> {
        let w = Witness::decode(self, b).ok_or(SbpfCfgError::Witness)?;
        let mut lanes = vec![];
        let mut accesses = BTreeSet::new();
        for (r, group) in self.regions.iter().zip(&w.groups) {
            let rows = group.chunks_exact(8 * r.circuit.num_words());
            lanes.push(if rows.len() == 0 {
                0
            } else {
                rows.len().next_power_of_two()
            });
            for row in rows {
                let get = |i: usize| u64::from_le_bytes(row[8 * i..8 * i + 8].try_into().unwrap());
                for &[en, va, n, write] in &r.accesses {
                    if get(en) != 0 {
                        accesses.insert((get(va), get(n), get(write) != 0));
                    }
                }
            }
        }
        Ok(SbpfCfgShape {
            lanes,
            memory: capacity(w.ops.len() / 24),
            accesses,
            cells: words(w.ops).step_by(3).collect(),
        })
    }
    /// Committed slab words, excluding PCS expansion and hiding masks
    /// outside the slab, using the same convention as SemVmProgram.
    pub fn committed_words(
        &self,
        s: &SbpfStatement,
        shape: &SbpfCfgShape,
        mode: SbpfCfgMode,
    ) -> Result<usize> {
        let (plan, _) = Plan::prepare(self, s, shape, mode)?;
        Ok(plan.book.layout.committed_words())
    }
    /// Use fresh randomness. The public statement is returned independently
    /// of the proof bytes so applications can compare it with expected I/O.
    pub fn prove(
        &self,
        witness: &[u8],
        shape: &SbpfCfgShape,
        mode: SbpfCfgMode,
        rng: &mut XofRng,
    ) -> Result<(SbpfStatement, Vec<u8>)> {
        let w = Witness::decode(self, witness).ok_or(SbpfCfgError::Witness)?;
        let (plan, image) = Plan::prepare(self, &w.public, shape, mode)?;
        if w.ops.len() / 24 > shape.memory
            || w.groups
                .iter()
                .enumerate()
                .any(|(i, g)| g.len() / (8 * self.regions[i].circuit.num_words()) > shape.lanes[i])
        {
            return Err(SbpfCfgError::Capacity);
        }
        check_memory(w.ops, &shape.cells, image)?;
        let proof = plan
            .book
            .prove(|r| plan.fill(self, &w, shape, r), mode, rng)?;
        Ok((w.public, proof))
    }
    pub fn verify(
        &self,
        s: &SbpfStatement,
        shape: &SbpfCfgShape,
        mode: SbpfCfgMode,
        proof: &[u8],
    ) -> Result<()> {
        let (plan, _) = Plan::prepare(self, s, shape, mode)?;
        plan.book.verify(proof, mode)
    }
}

// Consume the planner's validated image once, before the hiding prover
// can replay fill. Every replay reads the same immutable witness tape.
pub(super) fn check_memory(ops: &[u8], cells: &BTreeSet<u64>, mut image: Image) -> Result<()> {
    for op in ops.chunks_exact(24) {
        let [addr, old, new] =
            std::array::from_fn(|i| u64::from_le_bytes(op[8 * i..8 * i + 8].try_into().unwrap()));
        let cell = image.entry(addr).or_default();
        if !cells.contains(&addr) || cell[0] != old {
            return Err(SbpfCfgError::Memory);
        }
        cell[0] = new;
    }
    if image.range(INPUT..).any(|(_, &[old, new])| old != new) {
        return Err(SbpfCfgError::Memory);
    }
    Ok(())
}

impl Plan<'_> {
    fn fill(
        &self,
        vk: &SbpfCfgVerifyingKey,
        w: &Witness<'_>,
        shape: &SbpfCfgShape,
        rng: &mut XofRng,
    ) -> Result<Vec<u64>> {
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
        data[at(self.end) + 5] = (w.steps - 1) as u64;
        for (j, op) in w.ops.chunks_exact(24).enumerate() {
            let start = at(self.memory) + 8 * j + 2;
            for (x, v) in data[start..start + 3].iter_mut().zip(words(op)) {
                *x = v;
            }
        }
        let mut path = vec![None; w.steps];
        for g in &self.groups {
            let r = &vk.regions[g.region];
            let n = r.circuit.num_words();
            let rows = w.groups[g.region].chunks_exact(8 * n);
            for j in rows.len()..shape.lanes[g.region] {
                data[at(g.guard.id) + (j << (g.guard.stride - 6)) + n] = 1;
                data[at(self.stamps) + 16 * (g.base + j) + 10] = 1;
            }
            for (j, row) in rows.enumerate() {
                let start = at(g.table.id) + (j << (g.table.stride - 6));
                let lane = &mut data[start..start + n];
                for (x, v) in lane.iter_mut().zip(words(row)) {
                    *x = v;
                }
                let step =
                    usize::try_from(lane[r.entry[STEP]]).map_err(|_| SbpfCfgError::Transition)?;
                if step >= w.steps
                    || path[step].replace((g.region, start)).is_some()
                    || lane[r.entry[0]] != 1
                    || (r.kind != 1 && r.pc != lane[r.entry[PC]])
                {
                    return Err(SbpfCfgError::Transition);
                }
                if !r.circuit.word_system().eval_check(lane)
                    || !r
                        .circuit
                        .word_and_mul_rows()
                        .unwrap()
                        .iter()
                        .all(|&[a, b, l, h]| {
                            u128::from(lane[a]) * u128::from(lane[b])
                                == u128::from(lane[l]) | (u128::from(lane[h]) << 64)
                        })
                {
                    return Err(SbpfCfgError::Region(g.region));
                }
                let slot = g.base + j;
                let values = [
                    1,
                    step as u64,
                    slot as u64,
                    lane[r.next[STEP]],
                    (r.kind == 2) as u64,
                    lane[r.entry[MODE]],
                    lane[r.next[MODE]],
                    lane[r.next[0]],
                    lane[r.halt],
                ];
                if g.guard.id != g.table.id {
                    data.copy_within(
                        start..start + n,
                        at(g.guard.id) + (j << (g.guard.stride - 6)),
                    );
                }
                data[at(self.stamps) + 16 * slot..][..9].copy_from_slice(&values);
                data[at(self.order) + step] = slot as u64;
            }
        }

        // Early diagnostics only. Verification rebuilds the same public
        // links and Twist instance without acquiring a witness or a path.
        let mut expected = vk.initial(&w.public);
        let mut spans = vec![];
        let (mut mem, mut calls) = (0usize, 0usize);
        for (j, row) in path.into_iter().enumerate() {
            let (i, start) = row.ok_or(SbpfCfgError::Transition)?;
            let r = &vk.regions[i];
            let x = &data[start..start + r.circuit.num_words()];
            let last = j + 1 == w.steps;
            if r.entry.map(|k| x[k]) != expected
                || x[r.halt] != last as u64
                || x[r.next[0]] != (!last) as u64
                || x[r.next[STEP]] != (j + 1) as u64
                || (last
                    && (x[r.exit] != w.public.exit_code
                        || x[r.next[CU]] != w.public.budget - w.public.cu_used
                        || x[r.next[DEPTH]] != 0))
            {
                return Err(SbpfCfgError::Transition);
            }
            expected = r.next.map(|k| x[k]);
            for (&[en, idx, val], text) in r
                .text
                .iter()
                .map(|p| (p, true))
                .chain(r.ro.iter().map(|p| (p, false)))
            {
                if x[en] == 0 {
                    continue;
                }
                if let Some(reads) = &vk.reads {
                    let allowed = if text { &reads.slots } else { &reads.rodata };
                    if !allowed.contains(&x[idx]) {
                        return Err(SbpfCfgError::Capacity);
                    }
                }
                let v = if text {
                    usize::try_from(x[idx]).ok().and_then(|i| vk.code.get(i))
                } else {
                    x[idx]
                        .checked_sub(vk.ro_addr)
                        .filter(|i| i % 8 == 0)
                        .and_then(|i| vk.ro.get((i / 8) as usize))
                };
                if x[en] != 1 || v != Some(&x[val]) {
                    return Err(SbpfCfgError::Region(i));
                }
            }
            let mut ports: Vec<_> = r.ram.iter().flatten().filter(|p| x[p[0]] != 0).collect();
            ports.sort_by_key(|p| x[p[1]]);
            for &[en, index, a, old, new] in ports {
                if mem >= w.ops.len() / 24
                    || x[en] != 1
                    || x[index] != mem as u64
                    || data[at(self.memory) + 8 * mem + 2..][..3] != [x[a], x[old], x[new]]
                {
                    return Err(SbpfCfgError::Memory);
                }
                mem += 1;
            }
            for p in &r.calls {
                if x[p[0]] == 0 {
                    continue;
                }
                let call = w.public.calls.get(calls).ok_or(SbpfCfgError::Io)?;
                if x[p[0]] != 1
                    || x[p[1]] != calls as u64
                    || p[2..].iter().map(|&j| x[j]).ne(call.header())
                {
                    return Err(SbpfCfgError::Io);
                }
                spans.push((calls, i, start));
                calls += 1;
            }
            for &[en, a, n, wr] in &r.accesses {
                if x[en] != 0
                    && (x[en] != 1
                        || x[wr] > 1
                        || !shape.accesses.contains(&(x[a], x[n], x[wr] == 1))
                        || !w.public.allows(x[a], x[n], x[wr] == 1))
                {
                    return Err(SbpfCfgError::Memory);
                }
            }
            if expected[MEM] != mem as u64 || expected[CALL] != calls as u64 {
                return Err(SbpfCfgError::Transition);
            }
        }
        if mem != w.ops.len() / 24 || calls != w.public.calls.len() {
            return Err(SbpfCfgError::Io);
        }
        for (idx, i, start) in spans {
            self.spans
                .fill(&b.layout, &mut data, idx, &vk.regions[i], start)?;
        }
        for link in &b.links {
            link.fill_pointers(&b.layout, &mut data);
        }
        b.ram
            .as_ref()
            .ok_or(SbpfCfgError::Memory)?
            .fill(&b.layout, &mut data)
            .map_err(|_| SbpfCfgError::Memory)?;
        rng.rebind(b"sbpf-cfg/prover/v1", &[&b.statement], &[&data]);
        for m in &b.mul {
            m.fill_mask(&b.layout, &mut data, rng);
        }
        Ok(data)
    }
}

#[test]
fn sbpf_cfg_memory_calls_replay_checks_initial_chain_and_final_words() {
    let image = Image::from([(INPUT, [11, 13]), (INPUT + 8, [21, 21])]);
    let cells = BTreeSet::from([INPUT, STACK]);
    let ops: Vec<_> = [INPUT, 11, 12, STACK, 0, 33, INPUT, 12, 13]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
    check_memory(&ops, &cells, image.clone()).unwrap();
    for i in [0, 1, 2, 4, 7, 8] {
        let mut bad = ops.clone();
        bad[8 * i] ^= 1;
        assert!(matches!(
            check_memory(&bad, &cells, image.clone()),
            Err(SbpfCfgError::Memory)
        ));
    }
    // An untouched mapped word still has to match its public final value.
    let mut changed = image;
    changed.get_mut(&(INPUT + 8)).unwrap()[1] ^= 1;
    assert!(matches!(
        check_memory(&ops, &cells, changed),
        Err(SbpfCfgError::Memory)
    ));
}
