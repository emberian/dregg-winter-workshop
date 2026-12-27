// SPDX-License-Identifier: AGPL-3.0-or-later
//! A v3 entry block followed by a sparse SemVM continuation. The code
//! pages opened for the block and both entry digests use the *same* pair
//! of subtree roots. Only the PC, registers and remaining meter change.
//! This transparent boundary discloses the registers and the call records.
//! A record names the units consumed when its call starts. The receipt has
//! the records of the whole run, and the receiver restates each for the
//! suffix, whose meter starts at zero (Lean `Resume.runRec_shift`).

use super::*;
use crate::sbpf_zk_exec::cpi::SbpfCallRecord;
use crate::sbpf_zk_exec::{SbpfLayout, SbpfVersion, compute_sbpf_init_regs_digest, recorded_calls, tape_digest};

type Root = [u64; 4];
type Page = ([u64; 8], Vec<Root>);

struct Header {
    layout: SbpfLayout,
    height: u64,
    slots: usize,
    entry: usize,
    ro_len: usize,
    roots: [Root; 2],
}

fn bytes(d: Root) -> Hash {
    std::array::from_fn(|i| d[i / 8].to_le_bytes()[i % 8])
}

impl Header {
    fn digest(&self, entry: usize) -> Root {
        SparseProgramImage::digest_from_roots(SbpfVersion::V3, self.slots, entry, self.ro_len, &self.layout, self.roots)
    }

    fn resume(&self, n: u32) -> Result<usize> {
        if !(2..=1025).contains(&n) || self.slots as u64 >= 1 << 32 || self.ro_len as u64 > 1 << 33 {
            return Err("sBPF block or image size".into());
        }
        self.entry.checked_add(n as usize).filter(|&end| end < self.slots).ok_or_else(|| "sBPF fall-through".into())
    }

    fn init(&self, r: &[u64; 10]) -> Root {
        compute_sbpf_init_regs_digest(r, &self.layout, self.height)
    }

    // Authenticate exactly the pages intersecting [entry, resume), at most
    // 29 siblings each. Never accept a prover-selected page index or depth.
    fn lower(&self, n: u32, pages: &[Page]) -> Result<Kernel> {
        let end = self.resume(n)?;
        let first = self.entry / 8;
        let depth = self.slots.div_ceil(8).next_power_of_two().ilog2() as usize;
        if pages.len() != end.div_ceil(8) - first { return Err("sBPF page count".into()); }
        for (j, (leaf, path)) in pages.iter().enumerate() {
            if path.len() != depth { return Err("sBPF path depth".into()); }
            let mut index = first + j;
            let mut d = crate::ts12(*leaf);
            for &other in path {
                let [l, r] = if index & 1 == 0 { [d, other] } else { [other, d] };
                d = crate::ts12([l[0], l[1], l[2], l[3], r[0], r[1], r[2], r[3]]);
                index >>= 1;
            }
            if d != self.roots[0] { return Err("sBPF path root".into()); }
        }
        let ops: Vec<_> = (self.entry..end).map(|i| pages[i / 8 - first].0[i % 8]).collect();
        Kernel::compile_sbpf(bytes(self.digest(self.entry)), self.entry as u64, &ops)
    }
}

enum Specialization {
    Inline { n: u32, pages: Vec<Page>, mosvk: Vec<u8> },
    Registered(Digest),
}

pub struct LoopReceipt {
    header: Header,
    start: [u64; 10],
    desc: Specialization,
    hot: HotProof,
    /// The records of the whole run, counted from its first instruction.
    calls: Vec<SbpfCallRecord>,
    suffix: SparseRunProof,
}

/// The records as a run counts them that starts `spent` units later with
/// a meter at zero. No other field of a record names the meter.
fn resumed(calls: &[SbpfCallRecord], spent: u64) -> Result<Vec<SbpfCallRecord>> {
    calls.iter().map(|c| {
        let at = c.spent.checked_sub(spent).ok_or("sBPF call record before the cut")?;
        Ok(SbpfCallRecord { spent: at, ..c.clone() })
    }).collect()
}

fn registers(r: &[u64; 10]) -> [u64; 32] {
    let mut regs = [0; 32];
    regs[1..11].copy_from_slice(r);
    regs
}

fn stitch(header: &Header, k: &Kernel, hot: &HotProof, frame: u64) -> Result<(usize, [u64; 10], u64)> {
    let pc = header.resume(k.slots)?;
    let spent = u64::from(k.slots) * u64::from(hot.count);
    if spent == 0 || spent >= MAX_FUEL || hot.end[0] != 0 || hot.end[10] != frame || hot.end[11..].iter().any(|&w| w != 0) {
        return Err("sBPF register or meter boundary".into());
    }
    Ok((pc, hot.end[1..11].try_into().unwrap(), spent))
}

impl UniversalHolographicVk {
    fn sbpf_lookup(&self, key: &Digest, header: &Header) -> Result<&Kernel> {
        self.registered_sbpf.get(key).filter(|k| k.root == bytes(header.digest(header.entry)) && k.entry == header.entry as u64)
            .ok_or_else(|| "unregistered sBPF image".into())
    }

    /// Use the same sparse image and public statement in all three gears.
    /// The inline and registered receipts expose the two register boundaries.
    pub fn prove_sbpf_gear(&self, mut input: SbpfShardInput, image: &SparseProgramImage, gear: Gear) -> Result<(PublicIo, Proof)> {
        if matches!(gear, Gear::U0) { return Self::prove_sbpf(&input, image); }
        if input.version != SbpfVersion::V3 || !image.fits(&input) || input.fuel_budget > MAX_FUEL {
            return Err("sBPF profile".into());
        }
        let header = Header {
            layout: input.layout, height: input.sys.stack_height, slots: input.code_slots.len(),
            entry: input.entry_pc, ro_len: input.rodata.len(), roots: image.roots(),
        };
        let compiled;
        let (kernel, desc) = match gear {
            Gear::U0 => unreachable!(),
            Gear::U1 { slots } => {
                let end = header.resume(slots)?;
                let pages = (header.entry / 8..end.div_ceil(8)).map(|i| image.code_page(i).ok_or("sBPF code page"))
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                compiled = header.lower(slots, &pages)?;
                let mosvk = compiled.artifact.to_mosvk_bytes();
                (&compiled, Specialization::Inline { n: slots, pages, mosvk })
            }
            Gear::U2 { key } => (self.sbpf_lookup(&key, &header)?, Specialization::Registered(key)),
        };
        let start = input.initial_regs;
        let hot = kernel.prove(&registers(&start), input.fuel_budget)?;
        let (pc, regs, spent) = stitch(&header, kernel, &hot, start[9])?;
        input.fuel_budget = input.fuel_budget.checked_sub(spent).ok_or("sBPF fuel")?;
        input.entry_pc = pc;
        input.initial_regs = regs;
        // The caller's invocation records are those of the whole run.
        input.sys.calls = resumed(&input.sys.calls, spent)?;
        let cut = image.at_entry(pc).ok_or("sBPF resume")?;
        let (suffix, trace) = prove_sparse_run(&input, &cut, BinZkProfile::Standard128, [0; 32]).map_err(|e| format!("sBPF suffix: {e:?}"))?;
        let mut calls = recorded_calls(&trace);
        for c in &mut calls { c.spent = c.spent.checked_add(spent).ok_or("sBPF call meter")?; }
        let mut io = suffix.public_io.clone();
        io.calls_digest = tape_digest(&calls);
        io.prog_digest = image.digest(&input.layout);
        io.init_regs_digest = header.init(&start);
        io.cu_used = io.cu_used.checked_add(spent).filter(|&cu| cu <= MAX_FUEL).ok_or("sBPF total units")?;
        Ok((PublicIo::Sbpf(io), Proof::SbpfLoop(Box::new(LoopReceipt { header, start, desc, hot, calls, suffix }))))
    }

    pub(super) fn checked_sbpf(&self, key: &Digest, io: &SparsePublicIo, p: &LoopReceipt, budget: u32) -> Result<Option<Kernel>> {
        let h = &p.header;
        if io.version != SbpfVersion::V3 || io.cu_used > MAX_FUEL || io.calls_digest != tape_digest(&p.calls)
            || io.prog_digest != h.digest(h.entry) || io.init_regs_digest != h.init(&p.start)
        {
            return Err("sBPF header binding".into());
        }
        let mut admitted = None;
        let k: &Kernel = match &p.desc {
            Specialization::Inline { n, pages, mosvk } if *key == universal_key() => {
                let compiled = h.lower(*n, pages)?;
                if *mosvk != compiled.artifact.to_mosvk_bytes() { return Err("sBPF descriptor".into()); }
                admitted.insert(compiled)
            }
            Specialization::Registered(id) if key == id => self.sbpf_lookup(id, h)?,
            _ => return Err("sBPF key mismatch".into()),
        };
        if k.realize_steps() > budget { return Err("sBPF witness budget".into()); }
        let (pc, regs, spent) = stitch(h, k, &p.hot, p.start[9])?;
        let mut expected = io.clone();
        expected.cu_used = io.cu_used.checked_sub(spent).filter(|&cu| cu != 0).ok_or("sBPF suffix units")?;
        expected.prog_digest = h.digest(pc);
        expected.init_regs_digest = h.init(&regs);
        expected.calls_digest = tape_digest(&resumed(&p.calls, spent)?);
        k.verify(&registers(&p.start), &p.hot)?;
        verify_sparse_run(&expected, &p.suffix, BinZkProfile::Standard128).map_err(|e| format!("sBPF suffix: {e:?}"))?;
        Ok(admitted)
    }
}

#[cfg(test)]
impl LoopReceipt {
    pub(super) fn check_boundaries(&mut self, vk: &UniversalHolographicVk, io: &SparsePublicIo) {
        let rejects = |p: &Self| assert!(vk.checked_sbpf(&universal_key(), io, p, u32::MAX).is_err());
        assert_eq!((self.hot.count, self.suffix.public_io.cu_used), (32, 4));
        assert_eq!(self.header.digest(16), self.suffix.public_io.prog_digest);
        let Specialization::Inline { pages, .. } = &mut self.desc else { panic!() };
        assert_eq!(pages.len(), 2);
        pages[1].1[0][2] ^= 1;
        rejects(self);
        let Specialization::Inline { pages, .. } = &mut self.desc else { panic!() };
        pages[1].1[0][2] ^= 1;
        self.hot.end[2] ^= 1;
        rejects(self);
        self.hot.end[2] ^= 1;
        self.hot.count -= 1;
        rejects(self);
        self.hot.count += 1;
        self.header.roots[1][0] ^= 1;
        rejects(self);
        self.header.roots[1][0] ^= 1;
        self.suffix.public_io.prog_digest = self.header.digest(17);
        rejects(self);
    }

    /// A receipt whose run made one recorded call after `spent` units of the
    /// loop and one more instruction. Each change of the record, or of which
    /// meter the statement counts it by, is refused.
    pub(super) fn check_calls(&mut self, vk: &UniversalHolographicVk, io: &SparsePublicIo, spent: u64) {
        let key = universal_key();
        let rejects = |p: &Self, io: &SparsePublicIo| assert!(vk.checked_sbpf(&key, io, p, u32::MAX).is_err());
        vk.checked_sbpf(&key, io, self, u32::MAX).unwrap();
        let whole = self.calls.clone();
        let later = resumed(&whole, spent).unwrap();
        assert_eq!((whole.len(), whole[0].spent, later[0].spent), (1, spent + 2, 2));
        assert_eq!(self.suffix.public_io.calls_digest, tape_digest(&later));
        assert!(resumed(&whole, spent + 3).is_err());
        self.calls = later;
        rejects(self, io);
        let mut suffix_tape = io.clone();
        suffix_tape.calls_digest = self.suffix.public_io.calls_digest;
        rejects(self, &suffix_tape);
        self.calls = whole.clone();
        rejects(self, &suffix_tape);
        let changes: [fn(&mut SbpfCallRecord); 3] = [|c| c.spent += 1, |c| c.units += 1, |c| c.r0 = 1];
        for change in changes {
            self.calls = whole.clone();
            change(&mut self.calls[0]);
            rejects(self, io);
        }
        self.calls = vec![];
        rejects(self, io);
        self.calls = whole;
        vk.checked_sbpf(&key, io, self, u32::MAX).unwrap();
    }
}
