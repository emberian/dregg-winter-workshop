// SPDX-License-Identifier: AGPL-3.0-or-later
//! One slab commitment and one chronological Twist memory for any mixture
//! of registered public path specializations. The registration is supplied
//! independently to verification. Never take a registration from a proof.
//! Each specialized circuit spans an entire invocation. Its only receive
//! is its indexed public root and its only send is the terminal port.
//! A syscall is conditional on the published tape. Its handler, transaction
//! context and the account join must be checked by the receiving runtime.
mod input;
use super::*;
use crate::cfg_slab::{Book, Table, Tables, backend};
use crate::twist::mem_port::{MemAccess, MemPortCo, PageMap, digits_vars};
use crate::{Bits, IntMulCo, MulShape, RaggedRegionSpec, RaggedSimdWordAndCo, Wiring};
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
pub use input::ExecwitTx;
use std::sync::Arc;

/// Default hiding batch mode (Everyday80 zero-knowledge slab profile).
pub const MODE_BATCH_HIDING: SbpfCfgMode = SbpfCfgMode::Hiding(BinZkProfile::Everyday80);
/// Transparent Common128 batch mode for public-witness verification (no hiding VOLE overhead).
pub const MODE_BATCH_TRANSPARENT: SbpfCfgMode = SbpfCfgMode::Transparent(BinTarget::Common128);

const MODE_BATCH: SbpfCfgMode = MODE_BATCH_HIDING;

/// Exact public path specialization produced by solana-trjitt-batch.
/// The caller authenticates this separately from the batch.
#[derive(Clone)]
pub struct Registration(Arc<Registered>);

struct Registered {
    vk: SbpfCfgVerifyingKey,
    id: [u8; 32],
    addresses: Vec<u64>,
    ranges: Vec<[u64; 4]>,
    windows: Vec<std::ops::Range<usize>>,
    slots: Vec<u64>,
    calls: Vec<CallRecord>,
}

#[derive(Clone)]
pub struct InvocationWitness {
    key: Registration,
    public: SbpfStatement,
    lane: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchStatement {
    pub registrations: Vec<[u8; 32]>,
    pub invocations: Vec<SbpfStatement>,
}

#[derive(Debug)]
pub struct BatchProof {
    pub bytes: Vec<u8>,
    pub committed_words: usize,
}

fn diagnostic(e: SbpfCfgError) -> String {
    format!("trjitt batch: {e:?}")
}

// The standard W1 codec expresses a guard as consecutive 1/2/4/8-byte
// pieces. Try a single translation for the whole run. Two independently
// legal guards can abut different mappings, so retain their original
// pieces for a miss. No individual access can be split across mappings.
fn windows(rows: &[[u64; 4]]) -> Result<Vec<std::ops::Range<usize>>> {
    let mut groups = Vec::new();
    let mut start = 0;
    let mut end = 0;
    for (i, &[on, addr, n, wr]) in rows.iter().enumerate() {
        if on != 1 || wr > 1 || !matches!(n, 1 | 2 | 4 | 8) {
            return Err(SbpfCfgError::Memory);
        }
        if i > 0 && (end != addr || wr != rows[start][3]) {
            groups.push(start..i);
            start = i;
        }
        end = addr.checked_add(n).ok_or(SbpfCfgError::Memory)?;
    }
    if start < rows.len() {
        groups.push(start..rows.len());
    }
    Ok(groups)
}

fn allowed(io: &SbpfStatement, rows: &[[u64; 4]]) -> bool {
    let [_, va, _, wr] = rows[0];
    let [_, last, n, _] = rows[rows.len() - 1];
    io.allows(va, last + n - va, wr == 1)
        || (rows.len() > 1
            && rows
                .iter()
                .all(|&[_, a, len, _]| io.allows(a, len, wr == 1)))
}

impl Registration {
    pub fn digest(&self) -> [u8; 32] {
        self.0.id
    }

    /// Read a trusted compiler output once. Only public projections are
    /// retained here, never intermediate register or RAM payloads.
    pub fn from_compiler(bytes: &[u8]) -> std::result::Result<Self, String> {
        Self::register(bytes).map_err(diagnostic)
    }

    fn register(bytes: &[u8]) -> Result<Self> {
        let mut c = Cursor(bytes);
        if c.take(8) != Some(b"SBPCFGW1".as_slice()) {
            return Err(SbpfCfgError::Witness);
        }
        let vk = SbpfCfgVerifyingKey::register(c.blob().ok_or(SbpfCfgError::Key)?)?;
        let w = Witness::decode(&vk, bytes).ok_or(SbpfCfgError::Witness)?;
        let [r] = vk.regions.as_slice() else {
            return Err(SbpfCfgError::Key);
        };
        if w.steps != 1
            || r.pc != vk.entry
            || r.kind != 0
            || r.text.is_empty()
            || !r.ro.is_empty()
            || !r.ram[0].is_empty()
            || !r.ram[1].is_empty()
            || !r.ram[3].is_empty()
            || r.ram[2].len() != w.ops.len() / 24
            || r.calls.len() != w.public.calls.len()
        {
            return Err(SbpfCfgError::Key);
        }
        let lane = words(w.groups[0]).collect::<Vec<_>>();
        let addresses = words(w.ops).step_by(3).collect::<Vec<_>>();
        let slots = r.text.iter().map(|p| lane[p[1]]).collect::<Vec<_>>();
        let ranges = r
            .accesses
            .iter()
            .map(|p| p.map(|j| lane[j]))
            .collect::<Vec<_>>();
        let mut binding = b"TRJPATH1".to_vec();
        binding.extend(vk.vk_digest());
        for xs in [&addresses, &slots] {
            number(&mut binding, xs.len());
            binding.extend(xs.iter().flat_map(|v| v.to_le_bytes()));
        }
        number(&mut binding, ranges.len());
        binding.extend(ranges.iter().flatten().flat_map(|v| v.to_le_bytes()));
        binding.extend(w.public.tape_digest());
        Ok(Self(Arc::new(Registered {
            vk,
            id: digest(&binding),
            addresses,
            windows: windows(&ranges)?,
            ranges,
            slots,
            calls: w.public.calls,
        })))
    }

    pub fn witness(&self, bytes: &[u8]) -> std::result::Result<InvocationWitness, String> {
        let w = Witness::decode(&self.0.vk, bytes).ok_or("invalid registered witness")?;
        let r = &self.0.vk.regions[0];
        if w.steps != 1 || w.ops.len() / 24 != self.0.addresses.len() {
            return Err("expected one complete lane".into());
        }
        let lane = words(w.groups[0]).collect::<Vec<_>>();
        if !r.circuit.word_system().eval_check(&lane)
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
            return Err("unsatisfied registered equations".into());
        }
        let mut cells = w.public.image().map_err(diagnostic)?;
        for ((p, op), &addr) in r.ram[2]
            .iter()
            .zip(w.ops.chunks_exact(24))
            .zip(&self.0.addresses)
        {
            let pair = cells.get_mut(&addr).ok_or("unmapped aligned cell")?;
            if words(op).ne([addr, lane[p[3]], lane[p[4]]]) || pair[0] != lane[p[3]] {
                return Err("RAM tape mismatch".into());
            }
            pair[0] = lane[p[4]];
        }
        if cells.values().any(|v| v[0] != v[1]) {
            return Err("wrong final memory".into());
        }
        Ok(InvocationWitness {
            key: self.clone(),
            public: w.public,
            lane,
        })
    }
}

impl InvocationWitness {
    pub fn registration(&self) -> Registration {
        self.key.clone()
    }
    pub fn statement(&self) -> &SbpfStatement {
        &self.public
    }
}

struct Plan<'a> {
    book: Book<'a>,
    #[cfg(feature = "test-tamper")]
    digit: Option<usize>,
    starts: Vec<usize>,
    // Logical copy constraints from live lane payloads to the Twist host.
    copies: Vec<(usize, usize)>,
    constants: Vec<(usize, u64)>,
}

impl<'a> Plan<'a> {
    fn new(keys: &'a [Registration], s: &BatchStatement, mode: SbpfCfgMode) -> Result<Self> {
        let n = keys.len();
        if n == 0
            || n > MAX / 32
            || n != s.invocations.len()
            || keys
                .iter()
                .map(Registration::digest)
                .ne(s.registrations.iter().copied())
        {
            return Err(SbpfCfgError::Key);
        }
        let mut tables = Tables::default();
        let mut by_key = BTreeMap::<[u8; 32], Vec<usize>>::new();
        let mut count = 0usize;
        for (i, k) in keys.iter().enumerate() {
            by_key.entry(k.digest()).or_default().push(i);
            count = count
                .checked_add(k.0.addresses.len())
                .filter(|&x| x <= MAX / 8)
                .ok_or(SbpfCfgError::Capacity)?;
        }
        let mut regions = Vec::new();
        let mut groups = Vec::new();
        let mut total = 0usize;
        for indices in by_key.values() {
            let c = &keys[indices[0]].0.vk.regions[0].circuit;
            let lanes = indices.len().next_power_of_two();
            let stride = c.num_words().next_power_of_two();
            total = total
                .checked_add(lanes.checked_mul(stride).ok_or(SbpfCfgError::Capacity)?)
                .filter(|&x| x <= MAX)
                .ok_or(SbpfCfgError::Capacity)?;
            let t = Table::new(&mut tables, lanes, stride);
            let mask = (!c.word_and_mul_rows().unwrap().is_empty())
                .then(|| tables.add(MulShape::WORD.mask_segment_vars()));
            regions.push(RaggedRegionSpec::new(t.id, t.lanes, c.word_system()));
            groups.push((indices, t, stride, mask));
        }
        // At most one final probe per actual access. Unaddressed bytes are
        // compared directly by the receiver. Compress (ordinal, VA) into a
        // dense index in receiver order, so stack gaps never cost pages.
        let mut init = Vec::new();
        let mut cycles = Vec::new();
        let mut probes = Vec::new();
        let mut statement = b"TRJSTMT1".to_vec();
        number(&mut statement, n);
        for (i, (k, io)) in keys.iter().zip(&s.invocations).enumerate() {
            let k = &k.0;
            if io.accounts.is_empty()
                || io.accounts.len() > 130
                || io.calls != k.calls
                || io.heap_size > 262144
            {
                return Err(SbpfCfgError::Io);
            }
            let image = io.image()?;
            for window in &k.windows {
                if !allowed(io, &k.ranges[window.clone()]) {
                    return Err(SbpfCfgError::Memory);
                }
            }
            let mut dense = BTreeMap::new();
            for (j, &a) in k.addresses.iter().enumerate() {
                let &[before, after] = image.get(&a).ok_or(SbpfCfgError::Memory)?;
                let slot = *dense.entry(a).or_insert_with(|| {
                    let word = (init.len() as u64) * 8;
                    init.push(before);
                    probes.push((word, after));
                    word
                });
                cycles.push((slot, i, j));
            }
            if image
                .iter()
                .any(|(a, v)| v[0] != v[1] && !dense.contains_key(a))
            {
                return Err(SbpfCfgError::Memory);
            }
            statement.extend(k.id);
            number(&mut statement, i);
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
        let mut starts = vec![0; n];
        let mut mul = Vec::new();
        for (indices, t, stride, mask) in groups {
            let start = layout.word_range(t.id).start;
            for (lane, &i) in indices.iter().enumerate() {
                starts[i] = start + lane * stride;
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
                let c = &keys[indices[0]].0.vk.regions[0].circuit;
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
        for (i, (k, io)) in keys.iter().zip(&s.invocations).enumerate() {
            let reg = &k.0;
            let vk = &reg.vk;
            let r = &vk.regions[0];
            let shape = SbpfCfgShape {
                lanes: vec![1],
                memory: reg.addresses.len(),
                cells: BTreeSet::new(),
                accesses: BTreeSet::new(),
            };
            part(&mut statement, &io.statement(vk, &shape, mode, &desc));
            let mut fixed = vec![None; r.circuit.num_words()];
            let mut conflict = false;
            let mut pin = |j: usize, x: u64| {
                if let Some(first) = fixed[j] {
                    conflict |= x != first;
                } else {
                    fixed[j] = Some(x);
                    wiring.fix_word(64 * (starts[i] + j), x, 64);
                }
            };
            for (j, x) in r.entry.into_iter().zip(vk.initial(io)) {
                pin(j, x);
            }
            for (j, x) in [
                (r.halt, 1),
                (r.exit, io.exit_code),
                (r.next[0], 0),
                (r.next[STEP], 1),
                (r.next[MEM], reg.addresses.len() as u64),
                (r.next[CALL], io.calls.len() as u64),
                (r.next[CU], io.budget - io.cu_used),
                (r.next[DEPTH], 0),
            ] {
                pin(j, x);
            }
            for (p, &pc) in r.text.iter().zip(&reg.slots) {
                let word = *vk
                    .code
                    .get(usize::try_from(pc).map_err(backend)?)
                    .ok_or(SbpfCfgError::Key)?;
                for (j, x) in p.iter().copied().zip([1, pc, word]) {
                    pin(j, x);
                }
            }
            for (p, range) in r.accesses.iter().zip(&reg.ranges) {
                for (&j, &x) in p.iter().zip(range) {
                    pin(j, x);
                }
            }
            for (idx, (p, c)) in r.calls.iter().zip(&io.calls).enumerate() {
                for (&j, x) in p.iter().zip([1, idx as u64].into_iter().chain(c.header())) {
                    pin(j, x);
                }
            }
            for (idx, (p, &a)) in r.ram[2].iter().zip(&reg.addresses).enumerate() {
                pin(p[0], 1);
                pin(p[1], idx as u64);
                pin(p[2], a);
            }
            if conflict {
                return Err(SbpfCfgError::Transition);
            }
        }
        let mut constants = Vec::new();
        let mut copies = Vec::new();
        let ram = if let Some((host, digits)) = ram_seg {
            let start = layout.word_range(host).start;
            for (t, (slot, i, j)) in cycles.into_iter().enumerate() {
                let p = keys[i].0.vk.regions[0].ram[2][j];
                constants.push((start + t * 4, slot));
                copies.push((starts[i] + p[3], start + t * 4 + 1));
                copies.push((starts[i] + p[4], start + t * 4 + 2));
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
                tag: b"dsig-slab/trjitt-batch/v1",
                magic: b"TRJSLAB1",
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
        for (&at, w) in self.starts.iter().zip(runs) {
            data[at..at + w.lane.len()].copy_from_slice(&w.lane);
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
        rng.rebind(b"trjitt-batch/prover/v1", &[&b.statement], &[&data]);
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
    plan.book
        .verify(&proof.bytes, mode)
        .map_err(diagnostic)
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
    fn sbpf_cfg_memory_calls_guard_cover() {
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
        let ranges = [[1, INPUT, 8, 1], [1, INPUT + 8, 8, 1]];
        assert_eq!(windows(&ranges).unwrap(), vec![0..2]);
        assert!(allowed(&io, &ranges));
        assert!(!allowed(&io, &[[1, INPUT + 4, 8, 1]]));
        io.accounts[1].writable = false;
        assert!(!allowed(&io, &ranges));
        assert!(allowed(&io, &[[1, INPUT + 8, 8, 0]]));
        assert!(windows(&[[1, u64::MAX, 8, 1]]).is_err());
    }
}
