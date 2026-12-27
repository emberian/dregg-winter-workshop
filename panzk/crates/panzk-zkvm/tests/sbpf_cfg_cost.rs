// SPDX-License-Identifier: AGPL-3.0-or-later
//! Inputs shared by SolanaLift.Cfg and SbpfSparse. Set SBPF_CFG_RUNS to export
//! SVMRUN02 records for the Lean emitter. No witness is read by the sparse book.
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_solana_wire::claim_run::TOKEN;
use panzk_zkvm::gigacircuit_ram::SparseRamOp;
use panzk_zkvm::sbpf_zk_exec::{self, cpi::*, insn::*, *};
use std::path::Path;
use std::time::Instant;

#[path = "solana_squared_l1/elf.rs"]
mod elf;

const INPUT: u64 = SBPF_MM_INPUT_START;
const TEXT: u64 = SBPF_MM_RODATA_START;
const BUDGET: u64 = 200_000;
const SPL: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../solana-lift/programs/spl_token.so"
);

// (offset in the virtual input, actual mapped bytes, writable).
type Region = (usize, usize, bool);
struct Case {
    elf: Vec<u8>,
    input: SbpfShardInput,
    regions: Vec<Region>,
}

fn spl(tag: u8, decimals: u8) -> Case {
    let account = |lamports, data| Account {
        owner: TOKEN,
        lamports,
        data,
        executable: false,
    };
    let token = |owner, amount: u64| {
        let mut data = vec![0; 165];
        data[..32].fill(0x11);
        data[32..64].fill(owner);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        account(2_039_280, data)
    };
    let mut keys = vec![[0x55; 32]];
    let mut accounts = vec![token(0x22, if tag == 9 { 0 } else { 1_000_000 })];
    let mut data = vec![tag];
    if tag != 9 {
        data.extend(250_000u64.to_le_bytes());
    }
    if tag == 12 {
        let mut mint = vec![0; 82];
        mint[0] = 1;
        mint[4..36].fill(0x22);
        mint[36..44].copy_from_slice(&1_000_000u64.to_le_bytes());
        mint[44..46].copy_from_slice(&[6, 1]);
        keys.push([0x11; 32]);
        accounts.push(account(1_461_600, mint));
        data.push(decimals);
    }
    keys.extend([[0x66; 32], [0x22; 32], TOKEN]);
    accounts.extend([
        token(0x77, 5),
        Account {
            owner: [0; 32],
            ..account(1_000_000_000, vec![])
        },
    ]);
    let program = accounts.len();
    let instruction = Instr {
        program,
        data,
        accounts: (0..program)
            .map(|index| InstrAccount {
                index,
                writable: index + 1 < program,
                signer: index + 1 == program,
            })
            .collect(),
    };
    let mut txn = Txn {
        keys,
        accounts,
        trace: 0,
        stack: vec![],
        resize: 0,
        came: None,
    };
    txn.push(&instruction).unwrap();
    let (input, serialized) = elf::load_elf(Path::new(SPL))
        .start(&txn, &instruction, BUDGET, None)
        .unwrap();
    // Path.CutToken: omit each 10 KiB realloc reservation from the map.
    let mut regions = vec![];
    let mut at = 0;
    for (i, p) in serialized.places.iter().enumerate() {
        let start = (p.data - INPUT) as usize;
        regions.push((at, start - at, true));
        regions.push((start, p.len, instruction.accounts[i].writable));
        at = start + p.len + 10_240;
    }
    regions.push((at, serialized.buffer.len() - at, true));
    Case {
        elf: std::fs::read(SPL).unwrap(),
        input,
        regions,
    }
}

fn words(out: &mut Vec<u8>, xs: impl IntoIterator<Item = u64>) {
    out.extend(xs.into_iter().flat_map(u64::to_le_bytes));
}
fn blob(out: &mut Vec<u8>, bytes: &[u8]) {
    words(out, [bytes.len() as u64]);
    out.extend(bytes);
}

// ELF64, ET_DYN, one executable PT_LOAD after optional read-only data.
fn guest(v: SbpfVersion, code: Vec<u64>, ro: Vec<u8>, regions: Vec<Region>, input: &[u64]) -> Case {
    let phnum = 1 + u16::from(!ro.is_empty());
    let mut elf = vec![0; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16] = 3;
    elf[18] = 247;
    elf[20] = 1;
    elf[24..32].copy_from_slice(&TEXT.to_le_bytes());
    elf[32] = 64;
    elf[48] = v as u8;
    elf[52] = 64;
    elf[54] = 56;
    elf[56..58].copy_from_slice(&phnum.to_le_bytes());
    let base = 64 + 56 * u64::from(phnum);
    let r = ro.len() as u64;
    if r != 0 {
        words(&mut elf, [1 | 4 << 32, base, 0, 0, r, r, 8]);
    }
    let n = 8 * code.len() as u64;
    words(&mut elf, [1 | 1 << 32, base + r, TEXT, TEXT, n, n, 8]);
    elf.extend(&ro);
    words(&mut elf, code.iter().copied());
    if v == SbpfVersion::V3 {
        let (text, data, pc) = dsig_solana_wire::crossing::strict_elf(&elf).unwrap();
        assert_eq!(
            (text, data, pc),
            (&elf[(base + r) as usize..], ro.as_slice(), 0)
        );
    }
    let mut initial_regs = [0; 10];
    initial_regs[0] = INPUT;
    initial_regs[9] = SBPF_MM_STACK_START
        + if v.manual_stack_frame_bump() {
            0x40000
        } else {
            4096
        };
    let length = regions.iter().map(|(at, len, _)| at + len).max().unwrap();
    Case {
        elf,
        regions,
        input: SbpfShardInput {
            shard_index: 0,
            version: v,
            code_slots: code,
            entry_pc: 0,
            rodata: ro,
            initial_regs,
            initial_ram: input
                .iter()
                .enumerate()
                .map(|(i, &w)| (INPUT + 8 * i as u64, w))
                .collect(),
            layout: SbpfLayout::for_version(v, length as u64),
            sys: SbpfSysCfg::default(),
            fuel_budget: BUDGET,
        },
    }
}

// Fixed-point interest accrual. Each iteration spills and reuses the current
// principal at [r10-8] inside the same basic block.
fn interest() -> Case {
    accrual(1_000_000, 37)
}

fn accrual(principal: u64, rounds: u64) -> Case {
    let v = SbpfVersion::V3;
    guest(
        v,
        vec![
            ldxdw(v, 2, 1, 0),
            ldxdw(v, 3, 1, 8),
            stxdw(v, 10, 2, -8),
            mul64_imm(v, 2, 97),
            rsh64_imm(2, 16),
            ldxdw(v, 4, 10, -8),
            add64_reg(2, 4),
            add64_imm(3, -1),
            jne_imm(3, 0, -7),
            stxdw(v, 1, 2, 0),
            mov64_imm(0, 0),
            exit(),
        ],
        vec![],
        vec![(0, 16, true)],
        &[principal, rounds],
    )
}

fn torture(rounds: u64) -> Case {
    let v = SbpfVersion::V3;
    let mut c = vec![
        ldxdw(v, 6, 1, 0),
        mov64_reg(7, 1),
        add64_imm(7, 128),
        mov64_imm(2, 0),
        ldxdw(v, 4, 2, 0),
    ];
    c.extend(lddw(8, SBPF_MM_HEAP_START));
    // In all three spaces the half, word and doubleword straddle cells.
    for (reg, off) in [(10, -25), (8, 7), (7, 7)] {
        c.extend([
            stxb(v, reg, 4, off),
            ldxb(v, 5, reg, off),
            stxh(v, reg, 4, off),
            ldxh(v, 5, reg, off),
            stxw(v, reg, 4, off),
            ldxw(v, 5, reg, off),
            stxdw(v, reg, 4, off),
            ldxdw(v, 4, reg, off),
        ]);
    }
    let call = c.len();
    c.extend([call_rel(0), add64_imm(6, -1), jne_imm(6, 0, -3)]);
    let indirect = c.len();
    c.extend(lddw(5, 0));
    c.extend([
        callx(v, 5),
        stxdw(v, 8, 4, 7),
        mov64_reg(1, 7),
        add64_imm(1, 23),
        mov64_reg(2, 8),
        add64_imm(2, 7),
        mov64_imm(3, 8),
        syscall(syscall_number::MEMCPY),
        mov64_imm(0, 0),
        exit(),
    ]);
    c[call] = call_rel((c.len() - call - 1) as i32);
    c.extend([add64_imm(4, 1), exit()]);
    let target = TEXT + 8 * c.len() as u64;
    c[indirect..indirect + 2].copy_from_slice(&lddw(5, target));
    c.extend([xor64_imm(4, 0x55), exit()]);
    guest(
        v,
        c,
        0x0102030405060708u64.to_le_bytes().to_vec(),
        vec![(0, 8, false), (128, 32 + rounds as usize, true)],
        &[rounds],
    )
}

fn bytes(ram: &std::collections::BTreeMap<u64, u64>, off: usize, n: usize) -> Vec<u8> {
    (off..off + n)
        .map(|i| {
            ram.get(&(INPUT + (i & !7) as u64))
                .copied()
                .unwrap_or_default()
                .to_le_bytes()[i % 8]
        })
        .collect()
}

// SolanaLift.Path.RunDump.parseRun. The two absent parent coordinates are
// none64. No transaction identity or runtime hash is claimed for a generated run.
fn dump(case: &Case, t: &SbpfExecutionTrace) -> Vec<u8> {
    let i = &case.input;
    let mut b = b"SVMRUN02".to_vec();
    let text_off = if i.version == SbpfVersion::V0 && case.elf.len() > 1000 {
        // The mainnet ELF's first section is .text.
        let sh = u64::from_le_bytes(case.elf[40..48].try_into().unwrap()) as usize;
        let at = sh + 64 + 24;
        u64::from_le_bytes(case.elf[at..at + 8].try_into().unwrap())
    } else {
        (case.elf.len() - 8 * i.code_slots.len()) as u64
    };
    words(
        &mut b,
        [
            0,
            0,
            u64::MAX,
            u64::MAX,
            0,
            i.version.as_u64(),
            i.entry_pc as u64,
            text_off,
            0,
            i.code_slots.len() as u64,
            1,
        ],
    );
    blob(&mut b, &case.elf);
    words(&mut b, [11, 0]);
    words(&mut b, i.initial_regs);
    words(
        &mut b,
        [
            i.fuel_budget,
            i.layout.heap_len,
            i.layout.stack_len,
            case.regions.len() as u64,
        ],
    );
    for &(off, n, w) in &case.regions {
        words(&mut b, [off as u64, n as u64, w as u64, off as u64]);
        blob(&mut b, &bytes(&i.initial_ram, off, n));
    }
    words(&mut b, [t.syscalls.len() as u64]);
    let mut extra = 0;
    for s in &t.syscalls {
        let before = i.fuel_budget - (s.insn as u64 + 1 + extra);
        extra += s.charge;
        words(&mut b, [u64::from(s.number), u64::from(t.pcs[s.insn])]);
        words(&mut b, s.args);
        let writes: Vec<_> = s.accesses.iter().filter(|a| a.write).collect();
        words(
            &mut b,
            [
                before,
                before - s.charge,
                s.r0,
                0,
                u64::MAX,
                writes.len() as u64,
            ],
        );
        for a in writes {
            words(&mut b, [a.vaddr]);
            blob(&mut b, &a.bytes);
        }
        words(&mut b, [case.regions.len() as u64]);
        words(&mut b, case.regions.iter().map(|r| r.1 as u64));
    }
    words(
        &mut b,
        [
            0,
            t.pcs.len() as u64,
            t.exit_code,
            i.fuel_budget - t.cu_used,
            case.regions.len() as u64,
        ],
    );
    for (idx, &(off, n, w)) in case.regions.iter().enumerate() {
        let after = bytes(&t.post_ram, off, n);
        if !w {
            assert_eq!(after, bytes(&i.initial_ram, off, n));
        }
        words(&mut b, [idx as u64]);
        blob(&mut b, &after);
    }
    b
}

#[test]
fn mapped_guests() {
    let out = std::env::var_os("SBPF_CFG_RUNS").map(std::path::PathBuf::from);
    let record = |name: &str, k: usize, c: Case, expected: u64| {
        let t = trace_sbpf_shard(&c.input).unwrap();
        let run = dump(&c, &t);
        println!(
            "{name}{k} slots={} instructions={} cu={} exit={} ops={} calls={} record={}",
            c.input.code_slots.len(),
            t.pcs.len(),
            t.cu_used,
            t.exit_code,
            t.ram_ops.len(),
            t.syscalls.len(),
            run.len()
        );
        assert_eq!(t.exit_code, expected);
        if let Some(out) = &out {
            let dir = out.join(name);
            std::fs::create_dir_all(&dir).unwrap();
            let elf = dir.join("program.so");
            if k == 0 {
                std::fs::write(&elf, &c.elf).unwrap();
            }
            assert_eq!(std::fs::read(elf).unwrap(), c.elf);
            std::fs::write(dir.join(format!("run{k}.bin")), run).unwrap();
        }
        t
    };
    for v in [
        SbpfVersion::V0,
        SbpfVersion::V1,
        SbpfVersion::V2,
        SbpfVersion::V3,
    ] {
        for r in 0..2 {
            let mut c = guest(
                v,
                vec![jne_imm(2, 0, 1), mov64_imm(0, 1), exit()],
                vec![],
                vec![(0, 8, true)],
                &[0],
            );
            c.input.initial_regs[1] = r;
            record(&format!("tiny{}", v.as_u64()), r as usize, c, 1 - r);
        }
    }
    let mut paths = std::collections::BTreeSet::new();
    for (k, n) in [3, 7, 19, 37].into_iter().enumerate() {
        let t = record("torture", k, torture(n), 0);
        assert_eq!(
            bytes(&t.post_ram, 151, 8),
            ((0x0102030405060708u64 + n) ^ 0x55).to_le_bytes()
        );
        paths.insert(t.pcs);
    }
    assert_eq!(paths.len(), 4);
    let t = record("interest", 0, interest(), 0);
    let expected = (0..37).fold(1_000_000u64, |p, _| p + ((p * 97) >> 16));
    assert_eq!(t.post_ram[&INPUT], expected);
    // Both multiplication and the final addition wrap at the first step.
    for n in [1u64, 2] {
        let t = record("interest", n as usize, accrual(u64::MAX, n), 0);
        let x = (0..n).fold(u64::MAX, |x, _| x.wrapping_add(x.wrapping_mul(97) >> 16));
        assert_eq!(t.post_ram[&INPUT], x);
        assert_eq!(t.cu_used, 5 + 7 * n);
    }
    for (k, (tag, dec, exit_code)) in [(3, 6, 0), (12, 6, 0), (9, 6, 0), (12, 7, 18)]
        .into_iter()
        .enumerate()
    {
        let t = record("token", k, spl(tag, dec), exit_code);
        if k == 2 {
            assert_eq!(t.post_ram[&(INPUT + 80)], 0);
            assert_eq!(t.post_ram[&(INPUT + 10584)], 4_078_560);
        } else {
            let ok = k != 3;
            assert_eq!(
                t.post_ram[&(INPUT + 160)],
                if ok { 750_000 } else { 1_000_000 }
            );
            let dst = if tag == 3 { 10600 } else { 21024 };
            assert_eq!(
                t.post_ram[&(INPUT + dst + 64)],
                if ok { 250_005 } else { 5 }
            );
        }
    }
}

#[test]
fn sparse_cost() {
    let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
    for (name, c) in [("TransferChecked", spl(12, 6)), ("interest", interest())] {
        let i = c.input;
        let image = SparseProgramImage::new(i.version, &i.code_slots, i.entry_pc, &i.rodata);
        let profile = BinZkProfile::Everyday80;
        let mut seed = [0; 32];
        XofRng::from_os().unwrap().fill(&mut seed);
        let start = Instant::now();
        let (proof, trace) = prove_sparse_run(&i, &image, profile, seed).unwrap();
        let prove = start.elapsed();
        let (_, expected, _) = execute_sparse_run(&i, &image).unwrap();
        assert_eq!(expected.exit_code, 0);
        let start = Instant::now();
        verify_sparse_run(&expected, &proof, profile).unwrap();
        let verify = start.elapsed();
        let words = book.zk_trace_bits(&proof.zk_proof.trace_shape).unwrap() / 64;
        let stack = trace
            .ram_ops
            .iter()
            .filter(|op| match op {
                SparseRamOp::Read { addr, .. } | SparseRamOp::Write { addr, .. } => addr >> 32 == 2,
            })
            .count();
        assert!(trace.syscalls.iter().all(|s| s.accesses.is_empty()));
        println!(
            "SbpfSparse {name} {profile:?} instructions={} cu={} committed_words={words} ram_records={} stack_records={stack} proof_bytes={} prover={prove:?} verifier={verify:?}",
            trace.pcs.len(),
            trace.cu_used,
            trace.ram_ops.len(),
            proof.proof_byte_len()
        );
    }
}

#[path = "sbpf_cfg_cost/trjitt_runs.rs"]
mod trjitt_runs;
