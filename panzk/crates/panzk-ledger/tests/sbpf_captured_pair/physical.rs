// SPDX-License-Identifier: AGPL-3.0-or-later
//! Physical comparison for the pinned pair only. EXECWIT1 has no VM tape.
//! The two companion files are the ED interpreter observations from the same
//! run (test_zk_execwit --pair). Reconstruct the five ABI-v1 regions from the
//! signed wire and captured prestate, and run the ELF on solana-sbpf directly.
//! The ledger still refuses feature 7. Its proofs cover the original flat entries.

use dsig_slab::sbpf_cfg::execwit::{AccountChange, ExecwitTx};
use panzk_ledger::{
    gigacircuit_ram::SparseRamOp,
    sbpf_instructions::{InstructionProof, SignedMessage},
    sbpf_zk_exec::{self as sbpf, cpi},
    solana_squared::{
        evidence::{self, INSTRUCTION_UNITS},
        step::sbpf_evidence_book::legacy_stack_len,
    },
};
use solana_program_runtime::solana_sbpf::{
    ebpf::{self, MM_HEAP_START, MM_INPUT_START as INPUT, MM_STACK_START},
    elf::Executable,
    memory_region::{AccessType, MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::{ptr::NonNull, sync::Arc};

// SolanaLift.Path.Mapped.serialize_mapped and ED fd_bpf_loader_serialization.c.
// Each first reference reserves a further 10 KiB, even the empty payer.
// Only the counter data belongs to this program. No growth on either path.
const DATA: usize = 8 + 88;
const PAYER: usize = DATA + 40 + 10_240;
const EMPTY: usize = PAYER + 8 + 88;
const TAIL: usize = EMPTY + 10_240;

struct Windows<'a> {
    first: Vec<u8>,
    data: &'a mut [u8],
    second: Vec<u8>,
    tail: Vec<u8>,
}

fn header(prefix: u64, row: AccountChange<'_>, debit: u64) -> Vec<u8> {
    let a = row.before;
    let mut b = prefix.to_le_bytes().to_vec();
    b.extend([255, (row.flags & 1) as u8, ((row.flags >> 1) & 1) as u8, a.executable as u8, 0, 0, 0, 0]);
    b.extend(row.key);
    b.extend(a.owner);
    b.extend((a.lamports - debit).to_le_bytes());
    b.extend((a.data.len() as u64).to_le_bytes());
    b
}

struct Meter {
    left: u64,
    mapping: MemoryMapping,
}

impl ContextObject for Meter {
    fn consume(&mut self, n: u64) {
        self.left = self.left.checked_sub(n).unwrap();
    }
    fn get_remaining(&self) -> u64 {
        self.left
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from(&mut self.mapping)
    }
}

impl Windows<'_> {
    // Layout.Cut: compare every byte at its guest offset and require zero
    // throughout the two holes in the flat input. Never map these zeros.
    fn flat(&self) -> Vec<u8> {
        let mut b = self.first.clone();
        assert_eq!(b.len(), DATA);
        b.extend_from_slice(self.data);
        b.resize(PAYER, 0);
        b.extend(&self.second);
        assert_eq!(b.len(), EMPTY);
        b.resize(TAIL, 0);
        b.extend(&self.tail);
        b
    }

    fn run(&mut self, exe: &Executable<Meter>, r2: u64, left: &mut u64, trace: &sbpf::SbpfExecutionTrace) -> Vec<[u64; 12]> {
        let cfg = exe.get_config();
        let mut stack = vec![0u8; cfg.stack_size()];
        let mut heap = vec![0u8; 32_768];
        let regs = {
            let regions = vec![
                exe.get_ro_region(),
                MemoryRegion::new(&raw mut stack[..], MM_STACK_START),
                MemoryRegion::new(&raw mut heap[..], MM_HEAP_START),
                MemoryRegion::new(&raw mut self.first[..], INPUT),
                MemoryRegion::new(&raw mut self.data[..], INPUT + DATA as u64),
                MemoryRegion::new(&raw mut self.second[..], INPUT + PAYER as u64),
                MemoryRegion::new_empty(INPUT + EMPTY as u64),
                MemoryRegion::new(&raw mut self.tail[..], INPUT + TAIL as u64),
            ];
            // SAFETY: the executable and all disjoint byte slices outlive the
            // mapping. Writable storage accepts arbitrary bytes. No resizing,
            // host calls or other access to the slices while the VM runs.
            let mapping = unsafe { MemoryMapping::new(regions, cfg, SBPFVersion::V3).unwrap() };
            for hole in [DATA + 40, EMPTY] {
                assert!(mapping.map(AccessType::Load, INPUT + hole as u64, 1).is_err());
            }
            let mut meter = Meter { left: *left, mapping };
            let mut vm = EbpfVm::new(exe.get_loader().clone(), SBPFVersion::V3, &mut meter, cfg.stack_size());
            vm.registers[1] = INPUT;
            vm.registers[2] = r2;
            let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
            let (used, result) = vm.execute_program(exe, &mut ExecutionMode::Interpreted, &mut frames);
            assert_eq!(result.unwrap(), 0);
            assert_eq!(used, trace.cu_used);
            *left = vm.context().left;
            vm.register_trace
        };
        for (base, bytes) in [(MM_STACK_START, stack), (MM_HEAP_START, heap)] {
            for (i, b) in bytes.chunks_exact(8).enumerate() {
                let va = base + 8 * i as u64;
                assert_eq!(
                    u64::from_le_bytes(b.try_into().unwrap()),
                    trace.post_ram.get(&va).copied().unwrap_or(0),
                    "post RAM {va:#x}"
                );
            }
        }
        regs
    }
}

fn same_bytes(call: usize, side: &str, mapped: &[u8], flat: &[u8]) {
    assert_eq!(mapped.len(), flat.len(), "call {call} {side} length");
    if let Some(i) = mapped.iter().zip(flat).position(|(a, b)| a != b) {
        panic!("call {call} {side} at {:#x}: mapped {:#04x}, flat {:#04x}", INPUT + i as u64, mapped[i], flat[i]);
    }
}

// Recover the ordered aligned effects from the mapped interpreter's pre-step
// registers. Include stores undone before return, the unaligned program-id
// loads (two words each), stack spills and even writes of an unchanged value.
fn compare_steps(call: usize, text: &[u8], regs: &[[u64; 12]], input: &sbpf::SbpfShardInput, trace: &sbpf::SbpfExecutionTrace) {
    let line = include_str!("block-101.pc.txt").lines().nth(call).unwrap();
    let pcs = line.strip_prefix(&format!("pc[{call}]=")).unwrap().split(',').map(|s| s.parse::<u32>().unwrap());
    let mut words = input.initial_ram.clone();
    let mut ops = trace.ram_ops.iter();
    let mut scratch = Vec::new();
    assert_eq!(regs.len(), trace.pcs.len());
    assert_eq!(pcs.clone().count(), regs.len());
    for (step, (r, pc)) in regs.iter().zip(pcs).enumerate() {
        assert_eq!((r[11], trace.pcs[step]), (u64::from(pc), pc), "call {call} step {step}, ED PC {pc}");
        let ins = ebpf::get_insn(text, pc as usize);
        let src = r[ins.src as usize];
        let dst = r[ins.dst as usize];
        let (base, store) = match ins.opc & 7 {
            ebpf::BPF_LDX => (src, None),
            ebpf::BPF_ST => (dst, Some(ins.imm as u64)),
            ebpf::BPF_STX => (dst, Some(src)),
            _ => continue,
        };
        let va = base.wrapping_add_signed(i64::from(ins.off));
        assert!(va >= MM_STACK_START, "unexpected rodata at PC {pc}");
        let width = match ins.opc & 0x18 {
            ebpf::BPF_B => 1,
            ebpf::BPF_H => 2,
            ebpf::BPF_W => 4,
            ebpf::BPF_DW => 8,
            _ => unreachable!(),
        };
        let addr = va & !7;
        let off = (va - addr) as usize;
        let mut bytes = [0; 16];
        let cells = (off + width).div_ceil(8);
        for k in 0..cells {
            let w = words.get(&(addr + 8 * k as u64)).copied().unwrap_or(0);
            bytes[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
        }
        if let Some(val) = store {
            bytes[off..off + width].copy_from_slice(&val.to_le_bytes()[..width]);
        } else {
            let mut loaded = [0; 8];
            loaded[..width].copy_from_slice(&bytes[off..off + width]);
            assert_eq!(regs[step + 1][ins.dst as usize], u64::from_le_bytes(loaded), "call {call} PC {pc} load {va:#x}");
        }
        for k in 0..cells {
            let addr = addr + 8 * k as u64;
            let val = u64::from_le_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap());
            let op = if store.is_some() {
                words.insert(addr, val);
                if addr == INPUT + 8 {
                    scratch.push((pc, val));
                }
                SparseRamOp::Write { addr, val }
            } else {
                SparseRamOp::Read { addr, val }
            };
            assert_eq!(ops.next(), Some(&op), "call {call} step {step} PC {pc} access {va:#x}/{width}");
        }
    }
    assert_eq!(ops.next(), None, "extra sparse operation in call {call}");
    let stamp = (40u64 << 32) | 0x100ff;
    if call == 0 {
        assert_eq!(scratch, [(560, stamp), (1869, stamp - 255), (1933, stamp)]);
    } else {
        assert_eq!(scratch, [(560, stamp), (77, stamp - 1), (94, stamp), (1892, stamp - 255), (1907, stamp)]);
    }
}

pub(super) fn check(tx: &ExecwitTx<'_>, signed: &SignedMessage<'_>, proofs: &[InstructionProof]) {
    assert_eq!(tx.features, 7);
    let rows = tx.changes().unwrap();
    let (payer, counter, program) = (rows[0], rows[1], rows[2]);
    assert_eq!(counter.before.owner, program.key);
    assert_eq!(counter.before.data.len(), 40);
    assert!(payer.before.data.is_empty());
    let mut data = counter.before.data.to_vec();
    let mut left = 400_000;
    let cfg = Config { enable_stack_frame_gaps: false, enable_register_tracing: true, ..Config::default() };
    let exe = Executable::<Meter>::load(super::ELF, Arc::new(BuiltinProgram::new_loader(cfg))).unwrap();
    exe.verify::<RequisiteVerifier>().unwrap();
    assert_eq!(exe.get_sbpf_version(), SBPFVersion::V3);
    let (key, prog) = &signed.chain.programs.deployed[0];
    assert_eq!(*key, program.key);
    let mut count = 0;
    let walk = evidence::walk(signed.chain, signed.message, signed.before, signed.aside, &Default::default(), &mut |i, txn, ix| {
        assert_eq!(i, count);
        count += 1;
        let proof = &proofs[i];
        let c = proof.cursor;
        let msg = signed.message;
        let indices = &msg[c.accounts..c.data - 1];
        let tag = &msg[c.data..c.end];
        assert_eq!(indices, &[1, 0, 1][..2 + i]);
        assert_eq!(msg[c.program], 2);
        let mut tail = u64::MAX.to_le_bytes().to_vec(); // payer rent epoch
        if indices.len() == 3 {
            tail.extend(0u64.to_le_bytes()); // duplicate of position zero
        }
        tail.extend((tag.len() as u64).to_le_bytes());
        let r2 = INPUT + (TAIL + tail.len()) as u64;
        tail.extend(tag);
        tail.extend(program.key);
        let mut mapped = Windows {
            first: header(indices.len() as u64, counter, 0),
            data: &mut data,
            second: header(u64::MAX, payer, tx.fee),
            tail,
        };
        let entry = mapped.flat();
        let (mut input, sr) = prog.start(txn, ix, INSTRUCTION_UNITS, Some(&signed.chain.programs.rent)).unwrap();
        same_bytes(i, "entry", &entry, &sr.buffer);
        input.layout.stack_len = legacy_stack_len(prog);
        let (trace, io, _) = sbpf::execute_sparse_run(&input, prog.sparse_image()).unwrap();
        assert_eq!(io, proof.proof.public_io);
        assert_eq!(trace.slots, proof.slots);
        assert!(trace.syscalls.is_empty());

        let before = left;
        let regs = mapped.run(&exe, r2, &mut left, &trace);
        compare_steps(i, exe.get_text_bytes().1, &regs, &input, &trace);
        assert_eq!(&regs.last().unwrap()[..11], &trace.final_regs);
        // The feature-7 pointer is live on entry. PC 557 overwrites it
        // with the account count before either path reads it.
        assert_eq!(input.initial_regs[1], 0);
        let mut native = input.initial_regs;
        native[1] = r2;
        assert_eq!(&regs[0][1..11], &native);
        assert_eq!((regs[4][11], regs[4][2], regs[5][2]), (557, r2, indices.len() as u64));

        // Run the actual sparse book again with the mapped entry registers,
        // full stack and shared meter. The zero-filled holes are still flat.
        // The mapped execution above establishes that this pair never uses them.
        let mut projected = input.clone();
        projected.initial_regs = native;
        projected.layout.stack_len = exe.get_config().stack_size() as u64;
        projected.fuel_budget = before;
        assert_eq!((input.layout.stack_len, projected.layout.stack_len), (65_536, 262_144));
        assert_eq!(input.fuel_budget, 200_000);
        let (other, statement, _) = sbpf::execute_sparse_run(&projected, prog.sparse_image()).unwrap();
        assert_eq!(other.pcs, trace.pcs);
        assert_eq!(other.ram_ops, trace.ram_ops);
        assert_eq!(other.slots, proof.slots);
        assert_eq!(other.final_regs, trace.final_regs);
        assert_ne!(statement.init_regs_digest, io.init_regs_digest);
        assert_ne!(statement.settled_root(), io.settled_root());
        assert!(sbpf::verify_sparse_run(&statement, &proof.proof, signed.chain.profile).is_err());
        let expected_io = sbpf::SparsePublicIo { init_regs_digest: statement.init_regs_digest, ..io };
        assert_eq!(statement, expected_io);

        let post = cpi::input_after(&sr, &proof.slots.iter().map(|s| (s.addr, s.post_val)).collect());
        let returned = mapped.flat();
        same_bytes(i, "return", &returned, &post);
        // Require exactly the entrypoint's original_data_len scratch stamp
        // plus the observed data. The next call constructs fresh metadata.
        let mut expected = entry.clone();
        assert_eq!(&entry[8..16], &0x100ffu64.to_le_bytes());
        expected[12..16].copy_from_slice(&40u32.to_le_bytes());
        expected[DATA..DATA + 40].copy_from_slice(mapped.data);
        same_bytes(i, "permitted writes", &returned, &expected);
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        let observed = format!(
            "ix={i} height={} tag={} cu_before={before} cu_after={left} units={} steps={} ic={} r0={} payer={} counter={} before={} after={}",
            txn.stack.len(), tag[0], before - left, regs.len(), trace.pcs.len(), trace.exit_code,
            txn.accounts[0].lamports, txn.accounts[1].lamports, hex(&entry[DATA..DATA + 40]), hex(mapped.data)
        );
        assert_eq!(observed, include_str!("block-101.vm.txt").lines().nth(i).unwrap());

        let mut next = txn.clone();
        cpi::deserialize(&mut next, ix, &sr, &post).unwrap();
        assert_eq!(next.accounts[1].data.as_slice(), &*mapped.data);
        assert_eq!(next.accounts[0], txn.accounts[0]);

        // A missing stamp is invisible after deserialization but changes
        // the proof opening. Exercise this distinction on both calls.
        let mut unstamped = proof.slots.clone();
        let flags = unstamped.iter_mut().find(|s| s.addr == INPUT + 8).unwrap();
        flags.post_val = flags.pre_val;
        let stripped = cpi::input_after(&sr, &unstamped.iter().map(|s| (s.addr, s.post_val)).collect());
        let mut same = txn.clone();
        cpi::deserialize(&mut same, ix, &sr, &stripped).unwrap();
        assert_eq!(same, next);
        let unstamped_io = sbpf::SparsePublicIo { words_digest: sbpf::touched_digest(&unstamped), ..proof.proof.public_io.clone() };
        assert_ne!(unstamped_io.words_digest, proof.proof.public_io.words_digest);
        assert!(sbpf::verify_sparse_run(&unstamped_io, &proof.proof, signed.chain.profile).is_err());
        eprintln!("physical call {i} r2 {r2:#x} vs 0, stack 262144 vs 65536, CU {before}->{left} vs {}->{}, {} PCs, {} RAM ops, {} slots, distinct entry roots",
            input.fuel_budget, input.fuel_budget - trace.cu_used, regs.len(), trace.ram_ops.len(), trace.slots.len());
        Ok(next)
    }).unwrap();
    assert_eq!(count, 2);
    assert_eq!(400_000 - left, tx.units);
    assert_eq!(walk.fee, tx.fee);
    assert_eq!(data, counter.after.data);
}
