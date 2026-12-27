// SPDX-License-Identifier: AGPL-3.0-or-later
//! SIMD by (deployed program, region), one Twist tape for the batch.
//! The public route is advice. It chooses which *deployed* constraints to
//! instantiate. Every edge, permission and enabled effect is wired below.
//! Handlers must still be checked against the caller's own transaction.
mod input;
pub use super::execwit::{
    AccountChange, AccountState, ExecwitBlock, ExecwitTx, PostedInstruction, capture_checksum,
};
use super::*;
use crate::cfg_slab::{Book, Table, Tables, backend};
use crate::twist::mem_port::{MemAccess, MemPortCo, PageMap, digits_vars};
use crate::{Bits, IntMulCo, MulShape, RaggedRegionSpec, RaggedSimdWordAndCo, Wiring};
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
pub use input::Post;
use std::sync::Arc;

/// Default hiding batch mode (Everyday80 zero-knowledge slab profile).
pub const MODE_BATCH_HIDING: SbpfCfgMode = SbpfCfgMode::Hiding(BinZkProfile::Everyday80);
/// Transparent Common128 batch mode for public-witness verification (no hiding VOLE overhead).
pub const MODE_BATCH_TRANSPARENT: SbpfCfgMode = SbpfCfgMode::Transparent(BinTarget::Common128);

const MODE_BATCH: SbpfCfgMode = MODE_BATCH_HIDING;

/// Only constructed by running the local compiler on the deployment.
#[derive(Clone)]
pub struct Registration(Arc<SbpfCfgVerifyingKey>);

#[derive(Clone)]
pub struct InvocationWitness {
    key: Registration,
    public: SbpfStatement,
    lanes: Vec<Vec<u64>>,
    route: Vec<Visit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Visit {
    pub region: usize,
    // None means disabled. A live memory port publishes (timestamp, address).
    pub ram: Vec<Option<[u64; 2]>>,
    pub ro: Vec<Option<u64>>,
    pub accesses: Vec<Option<[u64; 3]>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchStatement {
    pub registrations: Vec<[u8; 32]>,
    pub invocations: Vec<SbpfStatement>,
    pub routes: Vec<Vec<Visit>>,
}

#[derive(Debug)]
pub struct BatchProof {
    pub bytes: Vec<u8>,
    pub committed_words: usize,
}

fn diagnostic(e: SbpfCfgError) -> String {
    format!("trjitt batch: {e:?}")
}

impl Registration {
    pub fn digest(&self) -> [u8; 32] {
        self.0.vk_digest()
    }

    pub fn region_count(&self) -> usize {
        self.0.region_count()
    }

    pub fn witness(&self, bytes: &[u8]) -> std::result::Result<InvocationWitness, String> {
        let w = Witness::decode(&self.0, bytes).ok_or("witness does not match deployment")?;
        let mut ordered = vec![None; w.steps];
        for (id, (r, group)) in self.0.regions.iter().zip(w.groups).enumerate() {
            for row in group.chunks_exact(8 * r.circuit.num_words()) {
                let lane = words(row).collect::<Vec<_>>();
                let step = usize::try_from(lane[r.entry[STEP]]).map_err(|_| "step overflow")?;
                let slot = ordered.get_mut(step).ok_or("invalid visit")?;
                if slot.is_some()
                    || !r.circuit.word_system().eval_check(&lane)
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
                    return Err("duplicate visit or unsatisfied deployed region".into());
                }
                let visit = Visit {
                    region: id,
                    ram: r
                        .ram
                        .iter()
                        .flatten()
                        .map(|p| (lane[p[0]] != 0).then(|| [lane[p[1]], lane[p[2]]]))
                        .collect(),
                    ro: r
                        .ro
                        .iter()
                        .map(|p| (lane[p[0]] != 0).then(|| lane[p[1]]))
                        .collect(),
                    accesses: r
                        .accesses
                        .iter()
                        .map(|p| (lane[p[0]] != 0).then(|| [lane[p[1]], lane[p[2]], lane[p[3]]]))
                        .collect(),
                };
                *slot = Some((visit, lane));
            }
        }
        let (route, lanes): (Vec<_>, Vec<_>) = ordered
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("missing step")?
            .into_iter()
            .unzip();
        let mut mem = w.ops.chunks_exact(24);
        let mut state = self.0.initial(&w.public);
        for (visit, lane) in route.iter().zip(&lanes) {
            let r = &self.0.regions[visit.region];
            if r.entry.map(|j| lane[j]) != state {
                return Err("broken continuation".into());
            }
            state = r.next.map(|j| lane[j]);
            let mut ports = r
                .ram
                .iter()
                .flatten()
                .filter(|p| lane[p[0]] != 0)
                .collect::<Vec<_>>();
            ports.sort_by_key(|p| lane[p[1]]);
            for p in ports {
                if words(mem.next().ok_or("short tape")?).ne([lane[p[2]], lane[p[3]], lane[p[4]]]) {
                    return Err("memory tape mismatch".into());
                }
            }
        }
        if mem.next().is_some() {
            return Err("trailing memory tape".into());
        }
        super::proof::check_memory(
            w.ops,
            &words(w.ops).step_by(3).collect(),
            w.public.image().map_err(diagnostic)?,
        )
        .map_err(diagnostic)?;
        Ok(InvocationWitness {
            key: self.clone(),
            public: w.public,
            lanes,
            route,
        })
    }
}

impl InvocationWitness {
    pub fn statement(&self) -> &SbpfStatement {
        &self.public
    }
    fn registration(&self) -> Registration {
        self.key.clone()
    }
}

struct Plan<'a> {
    book: Book<'a>,
    #[cfg(feature = "test-tamper")]
    digit: Option<usize>,
    starts: Vec<Vec<usize>>,
    copies: Vec<(usize, usize)>,
    constants: Vec<(usize, u64)>,
}

// Repeated indices (constant wires, the enable and unchanged registers)
// must agree. Emit each fixed word once.
fn pin(fixed: &mut BTreeMap<usize, u64>, at: usize, value: u64) -> Result<()> {
    if fixed.insert(at, value).is_some_and(|v| v != value) {
        return Err(SbpfCfgError::Transition);
    }
    Ok(())
}

impl<'a> Plan<'a> {
    fn new(keys: &'a [Registration], s: &BatchStatement, mode: SbpfCfgMode) -> Result<Self> {
        let n = keys.len();
        if n == 0
            || n > MAX / 32
            || s.invocations.len() != n
            || s.routes.len() != n
            || keys
                .iter()
                .map(Registration::digest)
                .ne(s.registrations.iter().copied())
        {
            return Err(SbpfCfgError::Key);
        }
        let mut tables = Tables::default();
        let mut groups = BTreeMap::new();
        let mut total = 0usize;
        for (i, (k, route)) in keys.iter().zip(&s.routes).enumerate() {
            if route.is_empty() {
                return Err(SbpfCfgError::Transition);
            }
            for (j, v) in route.iter().enumerate() {
                let r = k.0.regions.get(v.region).ok_or(SbpfCfgError::Key)?;
                let width = r.circuit.num_words().next_power_of_two();
                total = total
                    .checked_add(width)
                    .filter(|&m| m <= MAX)
                    .ok_or(SbpfCfgError::Capacity)?;
                groups
                    .entry((k.digest(), v.region))
                    .or_insert_with(Vec::new)
                    .push((i, j));
            }
        }
        let mut regions = Vec::new();
        let mut packs = Vec::new();
        for ((_, id), indices) in groups {
            let c = &keys[indices[0].0].0.regions[id].circuit;
            let lanes = indices.len().next_power_of_two();
            let stride = c.num_words().next_power_of_two();
            let t = Table::new(&mut tables, lanes, stride);
            let mask = (!c.word_and_mul_rows().unwrap().is_empty())
                .then(|| tables.add(MulShape::WORD.mask_segment_vars()));
            regions.push(RaggedRegionSpec::new(t.id, t.lanes, c.word_system()));
            packs.push((indices, t, stride, mask, c));
        }
        let mut init = Vec::new();
        let mut cycles = Vec::new();
        let mut probes = Vec::new();
        let mut fixed = Vec::new();
        let mut statement = b"TRJSTMT2".to_vec();
        number(&mut statement, n);
        for (i, (key, io)) in keys.iter().zip(&s.invocations).enumerate() {
            let vk = &key.0;
            if io.accounts.is_empty()
                || io.accounts.len() > 130
                || io.heap_size > 262144
                || io
                    .calls
                    .iter()
                    .any(|c| !c.reads.is_empty() || !c.writes.is_empty())
            {
                return Err(SbpfCfgError::Io);
            }
            let image = io.image()?;
            let mut dense = BTreeMap::new();
            let (mut mem, mut call) = (0usize, 0usize);
            let route = &s.routes[i];
            number(&mut statement, route.len());
            for (j, v) in route.iter().enumerate() {
                let r = &vk.regions[v.region];
                if r.kind == 2
                    || r.text.is_empty()
                    || v.ram.len() != r.ram.iter().map(Vec::len).sum::<usize>()
                    || v.ro.len() != r.ro.len()
                    || v.accesses.len() != r.accesses.len()
                {
                    return Err(SbpfCfgError::Key);
                }
                let mut f = BTreeMap::new();
                if j == 0 {
                    for (at, value) in r.entry.into_iter().zip(vk.initial(io)) {
                        pin(&mut f, at, value)?;
                    }
                }
                let last = j + 1 == route.len();
                for (at, value) in [
                    (r.entry[0], 1),
                    (r.entry[STEP], j as u64),
                    (r.entry[PC], r.pc),
                    (r.entry[MODE], 1),
                    (r.entry[MEM], mem as u64),
                    (r.entry[CALL], call as u64),
                    (r.halt, last as u64),
                    (r.next[0], (!last) as u64),
                    (r.next[STEP], (j + 1) as u64),
                ] {
                    pin(&mut f, at, value)?;
                }
                for (off, p) in r.text.iter().enumerate() {
                    let pc = r.pc as usize + off;
                    let word = *vk.code.get(pc).ok_or(SbpfCfgError::Key)?;
                    for (at, value) in p.iter().zip([1, pc as u64, word]) {
                        pin(&mut f, *at, value)?;
                    }
                }
                for (p, addr) in r.ro.iter().zip(&v.ro) {
                    pin(&mut f, p[0], addr.is_some() as u64)?;
                    if let Some(a) = addr {
                        let off = a
                            .checked_sub(vk.ro_addr)
                            .filter(|d| d % 8 == 0)
                            .ok_or(SbpfCfgError::Memory)?;
                        let x = *vk.ro.get((off / 8) as usize).ok_or(SbpfCfgError::Memory)?;
                        pin(&mut f, p[1], *a)?;
                        pin(&mut f, p[2], x)?;
                    }
                }
                for (p, range) in r.accesses.iter().zip(&v.accesses) {
                    pin(&mut f, p[0], range.is_some() as u64)?;
                    if let Some([a, n, wr]) = *range {
                        if !matches!(n, 1 | 2 | 4 | 8) || wr > 1 || !io.allows(a, n, wr == 1) {
                            return Err(SbpfCfgError::Memory);
                        }
                        for (at, value) in p[1..].iter().zip([a, n, wr]) {
                            pin(&mut f, *at, value)?;
                        }
                    }
                }
                let mut active = Vec::new();
                for (p, op) in r.ram.iter().flatten().zip(&v.ram) {
                    pin(&mut f, p[0], op.is_some() as u64)?;
                    if let Some([idx, a]) = *op {
                        pin(&mut f, p[1], idx)?;
                        pin(&mut f, p[2], a)?;
                        active.push((idx, a, p));
                    }
                }
                active.sort_by_key(|o| o.0);
                for (idx, a, p) in active {
                    if idx != mem as u64 || a % 8 != 0 {
                        return Err(SbpfCfgError::Memory);
                    }
                    let local = (STACK..STACK + STACK_SIZE + 4096).contains(&a)
                        || (HEAP..HEAP + io.heap_size).contains(&a);
                    let [before, after] = if local {
                        [0, 0]
                    } else {
                        *image.get(&a).ok_or(SbpfCfgError::Memory)?
                    };
                    let slot = *dense.entry(a).or_insert_with(|| {
                        let slot = init.len() as u64 * 8;
                        init.push(before);
                        if !local {
                            probes.push((slot, after));
                        }
                        slot
                    });
                    cycles.push((slot, i, j, p[3], p[4]));
                    mem += 1;
                }
                for p in &r.calls {
                    let c = io.calls.get(call).ok_or(SbpfCfgError::Io)?;
                    for (at, value) in p.iter().zip([1, call as u64].into_iter().chain(c.header()))
                    {
                        pin(&mut f, *at, value)?;
                    }
                    call += 1;
                }
                pin(&mut f, r.next[MEM], mem as u64)?;
                pin(&mut f, r.next[CALL], call as u64)?;
                if last {
                    let cu_left = io.budget.checked_sub(io.cu_used).ok_or(SbpfCfgError::Io)?;
                    for (at, value) in [
                        (r.exit, io.exit_code),
                        (r.next[CU], cu_left),
                        (r.next[DEPTH], 0),
                    ] {
                        pin(&mut f, at, value)?;
                    }
                }
                number(&mut statement, v.region);
                number(&mut statement, f.len());
                for (&at, &value) in &f {
                    number(&mut statement, at);
                    statement.extend(value.to_le_bytes());
                }
                fixed.push((i, j, f));
            }
            if call != io.calls.len()
                || image
                    .iter()
                    .any(|(a, v)| v[0] != v[1] && !dense.contains_key(a))
            {
                return Err(SbpfCfgError::Io);
            }
        }
        let count = cycles.len();
        if count + probes.len() > MAX / 4 {
            return Err(SbpfCfgError::Capacity);
        }
        let m = cycles.len() + probes.len();
        let ram_seg = (m > 0).then(|| {
            (
                Table::new(&mut tables, capacity(m), 4).id,
                tables.add(digits_vars(m)),
            )
        });
        let (layout, desc) = tables.layout()?;
        let mut wiring = Wiring::default();
        let mut starts = s
            .routes
            .iter()
            .map(|r| vec![0; r.len()])
            .collect::<Vec<_>>();
        let mut mul = Vec::new();
        for (indices, t, stride, mask, c) in packs {
            let start = layout.word_range(t.id).start;
            for (lane, &(i, j)) in indices.iter().enumerate() {
                starts[i][j] = start + lane * stride;
            }
            let lanes = 1usize << t.lanes;
            if lanes > indices.len() {
                wiring.fix_zero_strided(
                    64 * (start + stride * indices.len()),
                    64 * stride,
                    lanes - indices.len(),
                    64 * stride,
                );
            }
            if let Some(mask) = mask {
                let template = c
                    .word_and_mul_rows()
                    .unwrap()
                    .iter()
                    .flatten()
                    .map(|&x| x as u32)
                    .collect();
                mul.push(
                    IntMulCo::strided(
                        &layout,
                        &layout.segment(t.id).name,
                        &layout.segment(mask).name,
                        MulShape::WORD.into(),
                        template,
                        0,
                        stride as u64,
                        lanes,
                    )
                    .map_err(backend)?,
                );
            }
        }

        for (i, j, f) in fixed {
            let start = starts[i][j];
            for (at, v) in f {
                wiring.fix_word((start + at) * 64, v, 64);
            }
            if j > 0 {
                let to = &keys[i].0.regions[s.routes[i][j].region];
                let from = &keys[i].0.regions[s.routes[i][j - 1].region];
                for (x, y) in from.next.into_iter().zip(to.entry) {
                    wiring.equal_word_slice(64 * (starts[i][j - 1] + x), 64 * (start + y), 1);
                }
            }
        }
        for (i, (k, io)) in keys.iter().zip(&s.invocations).enumerate() {
            let shape = SbpfCfgShape {
                lanes: vec![s.routes[i].len()],
                memory: 0,
                accesses: BTreeSet::new(),
                cells: BTreeSet::new(),
            };
            part(&mut statement, &io.statement(&k.0, &shape, mode, &desc));
        }
        let mut constants = Vec::new();
        let mut copies = Vec::new();
        let ram = if let Some((host, digits)) = ram_seg {
            let start = layout.word_range(host).start;
            for (t, (slot, i, j, rd, wr)) in cycles.into_iter().enumerate() {
                constants.push((start + t * 4, slot));
                copies.push((starts[i][j] + rd, start + t * 4 + 1));
                copies.push((starts[i][j] + wr, start + t * 4 + 2));
            }
            for (t, (slot, value)) in probes.into_iter().enumerate() {
                let at = start + 4 * (count + t);
                constants.extend([(at, slot), (at + 1, value), (at + 2, value)]);
            }
            for &(a, b) in &copies {
                wiring.equal_word_slice(64 * a, 64 * b, 1);
            }
            for &(i, v) in &constants {
                wiring.fix_word(i * 64, v, 64);
            }
            let map = PageMap::covering((0..init.len() as u64).map(|i| i * 8), |_, _| true)
                .ok_or(SbpfCfgError::Capacity)?;
            let accesses = (0..m)
                .map(|i| MemAccess {
                    key: 4 * i,
                    read: 4 * i + 1,
                    written: 4 * i + 2,
                })
                .collect();
            Some(
                MemPortCo::new(
                    &layout,
                    host,
                    digits,
                    map,
                    |a| init.get((a / 8) as usize).copied().unwrap_or(0),
                    accesses,
                )
                .map_err(backend)?,
            )
        } else {
            None
        };
        let rows = RaggedSimdWordAndCo::bound(&layout, &regions).map_err(backend)?;
        Ok(Self {
            #[cfg(feature = "test-tamper")]
            digit: ram_seg.map(|(_, id)| layout.word_range(id).start),
            book: Book {
                tag: b"dsig-slab/trjitt-batch/v2",
                magic: b"TRJSLAB2",
                layout,
                rows,
                mul,
                links: vec![],
                ram,
                wiring,
                statement,
            },
            starts,
            copies,
            constants,
        })
    }

    fn fill(&self, runs: &[InvocationWitness], rng: &mut XofRng) -> Result<Vec<u64>> {
        let b = &self.book;
        let mut data = vec![0; b.layout.words()];
        for (starts, w) in self.starts.iter().zip(runs) {
            for (&at, lane) in starts.iter().zip(&w.lanes) {
                data[at..at + lane.len()].copy_from_slice(lane);
            }
        }
        for &(i, v) in &self.constants {
            data[i] = v;
        }
        for &(a, b) in &self.copies {
            data[b] = data[a];
        }
        if !b.wiring.holds(&Bits {
            layout: &b.layout,
            words: &data,
        }) {
            return Err(SbpfCfgError::Transition);
        }
        if let Some(ram) = &b.ram {
            ram.fill(&b.layout, &mut data).map_err(backend)?;
        }
        rng.rebind(b"trjitt-batch/prover/v2", &[&b.statement], &[&data]);
        for m in &b.mul {
            m.fill_mask(&b.layout, &mut data, rng);
        }
        Ok(data)
    }
}

pub fn prove_trjitt_batch_with_mode(
    runs: &[InvocationWitness],
    mode: SbpfCfgMode,
) -> std::result::Result<(BatchStatement, BatchProof), String> {
    let keys = runs
        .iter()
        .map(InvocationWitness::registration)
        .collect::<Vec<_>>();
    let s = BatchStatement {
        routes: runs.iter().map(|w| w.route.clone()).collect(),
        registrations: keys.iter().map(Registration::digest).collect(),
        invocations: runs.iter().map(|w| w.public.clone()).collect(),
    };
    let plan = Plan::new(&keys, &s, mode).map_err(diagnostic)?;
    let committed_words = plan.book.layout.committed_words();
    let mut rng = XofRng::from_os().map_err(|e| e.to_string())?;
    let bytes = plan
        .book
        .prove(|r| plan.fill(runs, r), mode, &mut rng)
        .map_err(diagnostic)?;
    Ok((
        s,
        BatchProof {
            bytes,
            committed_words,
        },
    ))
}

/// Keys must come from the receiver's own registrations, in transaction order.
pub fn verify_trjitt_batch_with_mode(
    keys: &[Registration],
    s: &BatchStatement,
    proof: &BatchProof,
    mode: SbpfCfgMode,
) -> std::result::Result<(), String> {
    let plan = Plan::new(keys, s, mode).map_err(diagnostic)?;
    if proof.committed_words != plan.book.layout.committed_words() {
        return Err("wrong slab size".into());
    }
    plan.book.verify(&proof.bytes, mode).map_err(diagnostic)
}

pub fn prove_trjitt_batch(
    runs: &[InvocationWitness],
) -> std::result::Result<(BatchStatement, BatchProof), String> {
    prove_trjitt_batch_with_mode(runs, MODE_BATCH)
}

/// Keys must come from the receiver's own registrations, in transaction order.
pub fn verify_trjitt_batch(
    keys: &[Registration],
    s: &BatchStatement,
    proof: &BatchProof,
) -> std::result::Result<(), String> {
    verify_trjitt_batch_with_mode(keys, s, proof, MODE_BATCH)
}

/// Prove a batch in transparent Common128 mode (no hiding VOLE overhead).
pub fn prove_trjitt_batch_transparent(
    runs: &[InvocationWitness],
) -> std::result::Result<(BatchStatement, BatchProof), String> {
    prove_trjitt_batch_with_mode(runs, MODE_BATCH_TRANSPARENT)
}

/// Verify a transparent Common128 batch proof against receiver registrations.
pub fn verify_trjitt_batch_transparent(
    keys: &[Registration],
    s: &BatchStatement,
    proof: &BatchProof,
) -> std::result::Result<(), String> {
    verify_trjitt_batch_with_mode(keys, s, proof, MODE_BATCH_TRANSPARENT)
}

/// Exercise the commitment path with a wrong address digit after RAM fill.
#[cfg(feature = "test-tamper")]
pub fn check_twist_mutation_with_mode(
    runs: &[InvocationWitness],
    s: &BatchStatement,
    mode: SbpfCfgMode,
) -> std::result::Result<(), String> {
    let keys = runs
        .iter()
        .map(InvocationWitness::registration)
        .collect::<Vec<_>>();
    let plan = Plan::new(&keys, s, mode).map_err(diagnostic)?;
    let index = plan.digit.ok_or("no memory cycles")?;
    let mut rng = XofRng::from_os().map_err(|e| e.to_string())?;
    let mut data = plan.fill(runs, &mut rng).map_err(diagnostic)?;
    data[index] ^= 1;
    if let Ok(bytes) = plan.book.prove(|_| Ok(data.clone()), mode, &mut rng) {
        if plan.book.verify(&bytes, mode).is_ok() {
            return Err("mutated Twist digit accepted".into());
        }
    }
    Ok(())
}

/// Exercise the commitment path with a wrong address digit after RAM fill (default hiding mode).
#[cfg(feature = "test-tamper")]
pub fn check_twist_mutation(
    runs: &[InvocationWitness],
    s: &BatchStatement,
) -> std::result::Result<(), String> {
    check_twist_mutation_with_mode(runs, s, MODE_BATCH)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sbpf_cfg_memory_calls_static_plan_bounds_and_permissions() {
        let region = |va, writable| MappedRegion {
            va,
            writable,
            before: vec![0; 8],
            after: vec![0; 8],
        };
        let mut io = SbpfStatement {
            accounts: vec![region(INPUT, true), region(INPUT + 8, true)],
            calls: vec![],
            ix_data: vec![],
            heap_size: 32768,
            initial_r2: 0,
            budget: 100,
            cu_used: 3,
            exit_code: 0,
        };
        assert!(io.allows(INPUT, 8, true));
        assert!(io.allows(INPUT + 8, 8, true));
        assert!(!io.allows(INPUT + 4, 8, true));
        io.accounts[1].writable = false;
        assert!(!io.allows(INPUT + 8, 8, true));
        assert!(io.allows(INPUT + 8, 8, false));

        // Empty key set and mismatched statement vectors must be rejected cleanly.
        let empty = BatchStatement {
            registrations: vec![],
            invocations: vec![],
            routes: vec![],
        };
        assert!(matches!(
            Plan::new(&[], &empty, MODE_BATCH_TRANSPARENT),
            Err(SbpfCfgError::Key)
        ));
        let bad_io = BatchStatement {
            registrations: vec![[0; 32]],
            invocations: vec![io],
            routes: vec![],
        };
        assert!(matches!(
            Plan::new(&[], &bad_io, MODE_BATCH_TRANSPARENT),
            Err(SbpfCfgError::Key)
        ));
    }
}
