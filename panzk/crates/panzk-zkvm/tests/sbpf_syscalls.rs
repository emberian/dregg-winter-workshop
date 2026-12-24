// SPDX-License-Identifier: AGPL-3.0-or-later
//! The syscalls of the sBPF interpreter: small runs computed by hand, and the runs of the Lean word
//! machine (`PanZk.Zkvm.SbpfWordSem.run` with `builtinSys`) compared with the interpreter's.

use std::collections::BTreeMap;

use panzk_zkvm::sbpf_zk_exec::{
    SBPF_MM_HEAP_START as HEAP, SBPF_MM_INPUT_START as INPUT, SBPF_MM_STACK_START as STACK,
    SYSVAR_CLOCK_ID, SYSVAR_RENT_ID, SbpfExecutionTrace, SbpfLayout, SbpfShardInput,
    SbpfSliceAccess, SbpfSysCfg, SbpfVersion, SbpfZkError, insn, syscall_number as sys,
    syscall_ram_ops, trace_sbpf_shard,
};
use panzk_zkvm::gigacircuit_ram::SparseRamOp;

/// `syscall; exit` with `r1..r5 = args` over 64 bytes of input holding `0, 1, 2, …`.
fn call(number: u32, args: &[u64]) -> SbpfShardInput {
    let version = SbpfVersion::V3;
    let mut initial_regs = [0u64; 10];
    initial_regs[..args.len()].copy_from_slice(args);
    let mut inp = SbpfShardInput {
        shard_index: 0,
        version,
        code_slots: vec![insn::syscall(number), insn::exit()],
        entry_pc: 0,
        rodata: b"read-only".to_vec(),
        initial_regs,
        initial_ram: BTreeMap::new(),
        layout: SbpfLayout::for_version(version, 64),
        sys: SbpfSysCfg::default(),
        fuel_budget: 100_000,
    };
    poke(&mut inp, INPUT, &(0..64).collect::<Vec<u8>>());
    inp
}

fn poke(inp: &mut SbpfShardInput, addr: u64, bytes: &[u8]) {
    for (i, &b) in bytes.iter().enumerate() {
        let at = addr + i as u64;
        let sh = 8 * (at & 7);
        let word = inp.initial_ram.entry(at & !7).or_insert(0);
        *word = *word & !(0xFF << sh) | u64::from(b) << sh;
    }
}

fn peek(ram: &BTreeMap<u64, u64>, addr: u64, n: usize) -> Vec<u8> {
    (addr..addr + n as u64)
        .map(|a| (ram.get(&(a & !7)).copied().unwrap_or(0) >> (8 * (a & 7))) as u8)
        .collect()
}

fn poke_descs(inp: &mut SbpfShardInput, addr: u64, slices: &[(u64, u64)]) {
    let bytes: Vec<u8> =
        slices.iter().flat_map(|&(p, n)| [p.to_le_bytes(), n.to_le_bytes()].concat()).collect();
    poke(inp, addr, &bytes);
}

/// Run to the exit; the units must be the two instructions' and `charge`.
#[track_caller]
fn ok(inp: &SbpfShardInput, charge: u64, r0: u64) -> SbpfExecutionTrace {
    let t = trace_sbpf_shard(inp).expect("runs");
    assert_eq!((t.cu_used, t.exit_code), (2 + charge, r0));
    assert_eq!((t.div_hints.len(), t.syscalls.len()), (2, 1));
    assert_eq!((t.syscalls[0].charge, t.syscalls[0].r0), (charge, r0));
    // The last unit is the exit's; one less stops the run, and the syscall stops one before that.
    for short in 1..=2 {
        refused(&SbpfShardInput { fuel_budget: 2 + charge - short, ..inp.clone() });
    }
    t
}

#[track_caller]
fn refused(inp: &SbpfShardInput) {
    let got = trace_sbpf_shard(inp).map(|t| t.exit_code);
    assert!(matches!(got, Err(SbpfZkError::ExecutionFault(_))), "{got:?}");
}

#[test]
fn copies_and_fills() {
    let t = ok(&call(sys::MEMCPY, &[HEAP + 3, INPUT + 5, 9]), 10, 0);
    assert_eq!(peek(&t.post_ram, HEAP, 14), [0, 0, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0]);
    let src: Vec<u8> = (5..14).collect();
    assert_eq!(t.syscalls[0].accesses, [
        SbpfSliceAccess { write: false, vaddr: INPUT + 5, bytes: src.clone() },
        SbpfSliceAccess { write: true, vaddr: HEAP + 3, bytes: src },
    ]);
    let touched: Vec<u64> = t.slots.iter().map(|s| s.addr).collect();
    assert_eq!(touched, [HEAP, HEAP + 8, INPUT, INPUT + 8]);
    assert!(t.ram_ops.is_empty());

    // Overlap: refused by memcpy, the old source by memmove, both ways.
    for (dst, src, want) in [(2u64, 0u64, [0u8, 1, 0, 1, 2, 3]), (0, 2, [2, 3, 4, 5, 4, 5])] {
        refused(&call(sys::MEMCPY, &[INPUT + dst, INPUT + src, 4]));
        let t = ok(&call(sys::MEMMOVE, &[INPUT + dst, INPUT + src, 4]), 10, 0);
        assert_eq!(peek(&t.post_ram, INPUT, 6), want);
    }
    ok(&call(sys::MEMCPY, &[INPUT + 4, INPUT, 4]), 10, 0);

    // From the read-only data, never to it; an empty copy looks at no address.
    let t = ok(&call(sys::MEMCPY, &[HEAP, 5, 4]), 10, 0);
    assert_eq!(peek(&t.post_ram, HEAP, 4), b"only");
    refused(&call(sys::MEMCPY, &[HEAP, 6, 4]));
    refused(&call(sys::MEMCPY, &[0, HEAP, 4]));
    assert!(ok(&call(sys::MEMCPY, &[7, u64::MAX, 0]), 10, 0).slots.is_empty());

    let t = ok(&call(sys::MEMSET, &[HEAP + 1, 0x1FE, 2]), 10, 0);
    assert_eq!(peek(&t.post_ram, HEAP, 4), [0, 0xFE, 0xFE, 0]);
    ok(&call(sys::MEMSET, &[HEAP, 0, 2749]), 10, 0);
    ok(&call(sys::MEMSET, &[HEAP, 0, 2750]), 11, 0);
    refused(&call(sys::MEMSET, &[INPUT + 60, 0, 5]));
    refused(&call(sys::MEMSET, &[0, 0, 1]));

    // A gapped stack's slice lies in one frame.
    let mut inp = call(sys::MEMSET, &[STACK + 4092, 1, 4]);
    inp.layout.gaps = true;
    ok(&inp, 10, 0);
    inp.initial_regs[2] = 5;
    refused(&inp);
}

#[test]
fn compares() {
    let cmp = |a: u8, b: u8, out: u64| {
        let mut inp = call(sys::MEMCMP, &[HEAP + 1, HEAP + 17, 3, out]);
        poke(&mut inp, HEAP + 1, &[9, a, 1]);
        poke(&mut inp, HEAP + 17, &[9, b, 2]);
        inp
    };
    for (a, b, want) in [(5, 5, -1i32), (7, 5, 2), (0, 255, -255)] {
        let t = ok(&cmp(a, b, HEAP + 32), 10, 0);
        assert_eq!(peek(&t.post_ram, HEAP + 32, 4), want.to_le_bytes());
    }
    let mut off = cmp(1, 2, HEAP + 34);
    refused(&off);
    off.sys.check_aligned = false;
    ok(&off, 10, 0);
    // The alignment is the host's: the input may start at an odd one.
    let mut inp = cmp(1, 2, INPUT + 3);
    refused(&inp);
    inp.sys.input_host_base = 1;
    ok(&inp, 10, 0);
    refused(&cmp(1, 2, 0));
}

#[test]
fn logs_and_heights() {
    let text = |bytes: &[u8]| {
        let mut inp = call(sys::LOG, &[HEAP + 1, bytes.len() as u64]);
        poke(&mut inp, HEAP + 1, bytes);
        inp
    };
    ok(&text("caf\u{e9}".as_bytes()), 100, 0);
    ok(&text(&[b'a'; 101]), 101, 0);
    refused(&text(&[b'a', 0xC3]));
    refused(&text(&[0xED, 0xA0, 0x80]));
    refused(&call(sys::LOG, &[INPUT + 60, 5]));

    ok(&call(sys::LOG_64, &[1, 2, 3, 4, 5]), 100, 0);
    ok(&call(sys::LOG_COMPUTE_UNITS, &[]), 100, 0);
    let mut inp = call(sys::GET_STACK_HEIGHT, &[]);
    inp.sys.stack_height = 3;
    ok(&inp, 100, 3);
    ok(&call(sys::LOG_PUBKEY, &[INPUT + 32]), 100, 0);
    refused(&call(sys::LOG_PUBKEY, &[INPUT + 33]));

    let data = |at: u64, slices: &[(u64, u64)]| {
        let mut inp = call(sys::LOG_DATA, &[at, slices.len() as u64]);
        poke_descs(&mut inp, at, slices);
        inp
    };
    ok(&data(HEAP + 8, &[(INPUT + 1, 7), (u64::MAX, 0)]), 100 + 207, 0);
    refused(&data(HEAP + 4, &[(INPUT + 1, 7)]));
    refused(&data(HEAP + 8, &[(INPUT + 1, 64)]));
    refused(&data(HEAP + 8, &[(INPUT, u64::MAX), (INPUT, 1)]));
    refused(&call(sys::LOG_DATA, &[HEAP, 10_001]));

    refused(&call(sys::ABORT, &[]));
    refused(&call(sys::PANIC, &[]));
    refused(&call(0x1234_5678, &[]));
}

#[test]
fn return_data() {
    let set = |n: u64| call(sys::SET_RETURN_DATA, &[INPUT + 1, n]);
    assert_eq!(ok(&set(3), 100, 0).return_data, [1, 2, 3]);
    refused(&set(64));
    let mut long = call(sys::SET_RETURN_DATA, &[HEAP, 1024]);
    ok(&long, 104, 0);
    long.initial_regs[1] = 1025;
    refused(&long);
    ok(&call(sys::GET_RETURN_DATA, &[0, 9, 0]), 100, 0);

    // Set three bytes, then get at most `n` of them and the program.
    let get = |n: i32| {
        let mut inp = set(3);
        inp.sys.program_id = [0xAB; 32];
        inp.code_slots = vec![insn::syscall(sys::SET_RETURN_DATA)];
        inp.code_slots.extend(insn::lddw(1, HEAP + 1));
        inp.code_slots.push(insn::mov64_imm(2, n));
        inp.code_slots.extend(insn::lddw(3, HEAP + 8));
        inp.code_slots.extend([insn::syscall(sys::GET_RETURN_DATA), insn::exit()]);
        trace_sbpf_shard(&inp).expect("runs")
    };
    for (n, want) in [(0, [0u8; 3]), (2, [1, 2, 0]), (9, [1, 2, 3])] {
        let t = get(n);
        assert_eq!((t.exit_code, t.cu_used), (3, 6 + 200));
        assert_eq!(peek(&t.post_ram, HEAP + 1, 3), want);
        assert_eq!(peek(&t.post_ram, HEAP + 8, 32), [if n == 0 { 0 } else { 0xAB }; 32]);
        assert_eq!((t.syscalls[1].insn, t.div_hints.len()), (4, 6));
    }
}

#[test]
fn sha256_of_slices() {
    // FIPS 180-4: SHA-256("abc").
    let abc = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22,
        0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00,
        0x15, 0xad,
    ];
    let hash = |descs: u64, out: u64| {
        let mut inp = call(sys::SHA256, &[descs, 3, out]);
        poke(&mut inp, HEAP, b"bca");
        poke_descs(&mut inp, descs, &[(HEAP + 2, 1), (9, 0), (HEAP, 2)]);
        inp
    };
    let t = ok(&hash(HEAP + 8, HEAP + 101), 85 + 30, 0);
    assert_eq!(peek(&t.post_ram, HEAP + 101, 32), abc);
    refused(&hash(HEAP + 12, HEAP + 101));
    refused(&hash(HEAP + 8, INPUT + 33));
    refused(&call(sys::SHA256, &[HEAP, 20_001, HEAP + 64]));
    let mut inp = call(sys::SHA256, &[HEAP + 8, 1, HEAP + 64]);
    poke_descs(&mut inp, HEAP + 8, &[(INPUT, 64)]);
    ok(&inp, 85 + 32, 0);
    poke_descs(&mut inp, HEAP + 8, &[(INPUT, 65)]);
    refused(&inp);
}

#[test]
fn sysvars() {
    let table = vec![(SYSVAR_RENT_ID, (1..=17).collect()), (SYSVAR_CLOCK_ID, vec![7; 40])];
    let with = |number: u32, args: &[u64]| {
        let mut inp = call(number, args);
        inp.sys.sysvars = table.clone();
        inp
    };
    let t = ok(&with(sys::GET_RENT_SYSVAR, &[INPUT + 8]), 124, 0);
    let mut rent: Vec<u8> = (1..=17).collect();
    rent.extend([0; 7]);
    rent.push(32);
    assert_eq!(peek(&t.post_ram, INPUT + 8, 25), rent);
    ok(&with(sys::GET_CLOCK_SYSVAR, &[HEAP]), 140, 0);
    for number in [sys::GET_RENT_SYSVAR, sys::GET_CLOCK_SYSVAR] {
        refused(&call(number, &[HEAP]));
        refused(&with(number, &[HEAP + 4]));
        refused(&with(number, &[INPUT + 48]));
        let mut inp = with(number, &[INPUT]);
        inp.sys.param_addr_restrict = true;
        refused(&inp);
        inp.sys.param_addr_restrict = false;
        inp.sys.check_aligned = false;
        refused(&inp);
        inp.sys.check_aligned = true;
        inp.sys.sysvars.iter_mut().for_each(|(_, d)| d.push(0));
        refused(&inp);
    }

    let get = |id: &[u8; 32], out: u64, off: u64, n: u64| {
        let mut inp = with(sys::GET_SYSVAR, &[HEAP + 1, out, off, n]);
        poke(&mut inp, HEAP + 1, id);
        inp
    };
    let t = ok(&get(&SYSVAR_RENT_ID, HEAP + 65, 15, 2), 110, 0);
    assert_eq!(peek(&t.post_ram, HEAP + 64, 4), [0, 16, 17, 0]);
    ok(&get(&SYSVAR_RENT_ID, HEAP + 65, 16, 2), 110, 1);
    ok(&get(&[1; 32], HEAP + 65, 0, 2), 110, 2);
    refused(&get(&SYSVAR_RENT_ID, HEAP + 65, u64::MAX, 1));
    refused(&get(&SYSVAR_RENT_ID, 0, 0, 1));
    let mut inp = get(&SYSVAR_RENT_ID, INPUT, 0, 1);
    ok(&inp, 110, 0);
    inp.sys.param_addr_restrict = true;
    refused(&inp);
}

#[test]
fn program_addresses() {
    let (descs, seeds, program, out) = (HEAP, HEAP + 300, INPUT, HEAP + 400);
    let derive = |number: u32, lens: &[u64], extra: &[u8]| {
        let mut inp = call(number, &[descs, lens.len() as u64, program, out, out + 32]);
        let slices: Vec<(u64, u64)> = lens.iter().map(|&n| (seeds, n)).collect();
        poke_descs(&mut inp, descs, &slices);
        poke(&mut inp, seeds, extra);
        inp
    };
    // The bump found is the first from 255 whose address `sol_create_program_address` accepts, and
    // both give the same address.
    let find = trace_sbpf_shard(&derive(sys::TRY_FIND_PROGRAM_ADDRESS, &[3], b"abc")).expect("runs");
    let bump = peek(&find.post_ram, out + 32, 1)[0];
    assert_eq!(find.syscalls[0].charge, 1500 * (256 - u64::from(bump)));
    for b in bump..=255 {
        let mut inp = derive(sys::CREATE_PROGRAM_ADDRESS, &[4], b"abc");
        poke(&mut inp, seeds + 3, &[b]);
        let t = ok(&inp, 1500, u64::from(b != bump));
        let found = peek(&t.post_ram, out, 32) == peek(&find.post_ram, out, 32);
        assert_eq!(found, b == bump);
    }

    for number in [sys::CREATE_PROGRAM_ADDRESS, sys::TRY_FIND_PROGRAM_ADDRESS] {
        refused(&derive(number, &[33], b""));
        refused(&derive(number, &[1; 17], b""));
        for (arg, val) in [(0, descs + 4), (2, INPUT + 33), (3, 0)] {
            let mut inp = derive(number, &[3], b"abc");
            // An address `create` accepts, so that it reaches the write.
            poke(&mut inp, seeds + 3, &[bump]);
            poke_descs(&mut inp, descs, &[(seeds, 4)]);
            assert!(trace_sbpf_shard(&inp).is_ok());
            inp.initial_regs[arg] = val;
            refused(&inp);
        }
    }
    trace_sbpf_shard(&derive(sys::CREATE_PROGRAM_ADDRESS, &[1; 16], b"")).expect("16 seeds");
    refused(&derive(sys::TRY_FIND_PROGRAM_ADDRESS, &[1; 16], b""));
    let mut inp = derive(sys::TRY_FIND_PROGRAM_ADDRESS, &[3], b"abc");
    inp.initial_regs[4] = out + 31;
    refused(&inp);
}

#[test]
fn a_call_slot_is_a_syscall_by_version_and_source() {
    for (version, src, served) in [
        (SbpfVersion::V0, 0, true),
        (SbpfVersion::V0, 2, true),
        (SbpfVersion::V2, 2, true),
        (SbpfVersion::V3, 0, true),
        (SbpfVersion::V3, 2, false),
    ] {
        let mut inp = call(sys::LOG_64, &[]);
        inp.version = version;
        inp.code_slots[0] |= src << 12;
        assert_eq!(trace_sbpf_shard(&inp).is_ok(), served, "{version:?} {src}");
    }
}

/// The word accesses of a one-syscall run: each reads what memory holds then, and together they
/// touch the run's words and leave its memory.
#[track_caller]
fn replay(inp: &SbpfShardInput, t: &SbpfExecutionTrace) -> Option<Vec<SparseRamOp>> {
    let [syscall] = t.syscalls.as_slice() else { panic!("one syscall") };
    let before = |a: u64| inp.initial_ram.get(&a).copied().unwrap_or(0);
    let ops = syscall_ram_ops(syscall, inp.layout.ro_vaddr, before)?;
    let mut now: BTreeMap<u64, u64> = BTreeMap::new();
    for op in &ops {
        match *op {
            SparseRamOp::Read { addr, val } => {
                assert_eq!(*now.entry(addr).or_insert(before(addr)), val);
            }
            SparseRamOp::Write { addr, val } => {
                now.insert(addr, val);
            }
        }
    }
    let slots: BTreeMap<u64, u64> = t.slots.iter().map(|s| (s.addr, s.post_val)).collect();
    assert_eq!(now, slots);
    Some(ops)
}

#[test]
fn word_accesses_in_the_order_of_the_syscall_regions() {
    let order = |number: u32, args: &[u64]| -> Vec<(bool, u64)> {
        let inp = call(number, args);
        let ops = replay(&inp, &trace_sbpf_shard(&inp).expect("runs")).expect("has a region");
        ops.iter()
            .map(|op| match *op {
                SparseRamOp::Read { addr, .. } => (false, addr - INPUT),
                SparseRamOp::Write { addr, .. } => (true, addr - INPUT),
            })
            .collect()
    };
    let (rd, wr) = (|a: u64| (false, a), |a: u64| (true, a));
    // Up from a source above, down from one below; a source word before the word it goes to.
    let up = order(sys::MEMMOVE, &[INPUT + 6, INPUT + 9, 12]);
    assert_eq!(up, [rd(8), wr(0), rd(8), rd(16), wr(8), rd(16), wr(16)]);
    let down = order(sys::MEMMOVE, &[INPUT + 9, INPUT + 6, 12]);
    assert_eq!(down, [rd(8), rd(16), wr(16), rd(0), rd(8), wr(8)]);
    assert_eq!(order(sys::MEMCPY, &[INPUT + 7, 1, 4]), [wr(0), wr(8)]);
    assert_eq!(order(sys::MEMSET, &[INPUT + 7, 1, 2]), [wr(0), wr(8)]);
    // The words of `a`, each with those of `b`, then the result.
    let cmp = order(sys::MEMCMP, &[INPUT + 4, INPUT + 22, 6, INPUT + 40]);
    assert_eq!(cmp, [rd(0), rd(16), rd(24), rd(8), rd(24), wr(40)]);
    assert_eq!(order(sys::MEMCMP, &[3, INPUT + 16, 6, INPUT + 40]), [rd(16), rd(16), wr(40)]);
    assert_eq!(order(sys::MEMCMP, &[0, 0, 0, INPUT + 40]), [wr(40)]);
    assert!(order(sys::LOG_64, &[]).is_empty());
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The byte the Lean cases start memory with, the read-only data included.
fn pattern(addr: u64) -> u8 {
    (addr.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 56) as u8
}

/// Every run of the Lean word machine that `lake exe sbpf-word-vectors` wrote, one a line: every opcode byte in every version, every
/// built-in syscall, and short programs (`panzk/lean/SbpfWordVectorsEmit.lean`).
#[test]
fn agrees_with_the_lean_word_machine() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sbpf/word_vectors.txt");
    let text = std::fs::read_to_string(file).expect("scripts/emit-all panzk/sbpf-word-vectors");
    let word = |s: &str| u64::from_str_radix(s, 16).unwrap();
    let list = |s: &str| s.split(',').filter(|x| !x.is_empty()).map(str::to_owned).collect::<Vec<_>>();
    let pair = |s: &str| s.split_once(':').map(|(a, b)| (a.to_owned(), b.to_owned())).unwrap();
    let (mut runs, mut refusals, mut expanded, mut wrong) = (0, 0, 0, Vec::new());
    for line in text.lines() {
        let f: Vec<&str> = line.split('|').collect();
        let num = |i: usize| f[i].parse::<u64>().unwrap();
        let ro_vaddr = word(f[3]);
        let layout = SbpfLayout {
            text_vaddr: 1 << 32,
            ro_vaddr,
            gaps: f[2] == "1",
            stack_len: num(4),
            heap_len: num(5),
            input_len: num(6),
        };
        let mut initial_ram = BTreeMap::new();
        let stack_span = layout.stack_len * if layout.gaps { 2 } else { 1 };
        for (base, len) in [(STACK, stack_span), (HEAP, layout.heap_len), (INPUT, layout.input_len)] {
            for at in (base..base + len).step_by(8) {
                let bytes = core::array::from_fn(|k| pattern(at + k as u64));
                initial_ram.insert(at, u64::from_le_bytes(bytes));
            }
        }
        let regs: Vec<u64> = list(f[15]).iter().map(|r| word(r)).collect();
        let mut inp = SbpfShardInput {
            shard_index: 0,
            version: [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V2, SbpfVersion::V3]
                [num(1) as usize],
            code_slots: list(f[13]).iter().map(|c| word(c)).collect(),
            entry_pc: 0,
            rodata: (0..num(14)).map(|k| pattern(ro_vaddr + k)).collect(),
            initial_regs: regs.try_into().unwrap(),
            initial_ram,
            layout,
            sys: SbpfSysCfg {
                calls: vec![],
                check_aligned: f[8] == "1",
                input_host_base: num(9),
                param_addr_restrict: f[10] == "1",
                stack_height: num(11),
                sysvars: list(f[17])
                    .iter()
                    .map(|s| {
                        let (id, data) = pair(s);
                        (unhex(&id).try_into().unwrap(), unhex(&data))
                    })
                    .collect(),
                program_id: unhex(f[12]).try_into().unwrap(),
                hosted: false,
            },
            fuel_budget: num(7),
        };
        for s in list(f[16]).iter().rev() {
            let (at, bytes) = pair(s);
            poke(&mut inp, word(&at), &unhex(&bytes));
        }
        let got = trace_sbpf_shard(&inp);
        let agree = match &got {
            Err(_) => f[19] == "none",
            Ok(_) if f[19] == "none" => false,
            Ok(t) => {
                let want: Vec<u64> = list(f[19]).iter().map(|r| word(r)).collect();
                let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
                let dumps: Vec<String> = list(f[18])
                    .iter()
                    .map(|d| {
                        let (at, n) = pair(d);
                        // Unmapped addresses hold the pattern in the Lean memory.
                        let byte = |k: u64| {
                            let a = word(&at).wrapping_add(k);
                            let held = t.post_ram.get(&(a & !7));
                            held.map_or(pattern(a), |w| (w >> (8 * (a & 7))) as u8)
                        };
                        hex(&(0..n.parse().unwrap()).map(byte).collect::<Vec<_>>())
                    })
                    .collect();
                t.final_regs[..] == want[..]
                    && t.cu_used == num(20)
                    && dumps.join(",") == f[21]
                    && hex(&t.return_data) == f[22]
            }
        };
        if let Ok(t) = &got
            && t.syscalls.len() == 1
        {
            expanded += usize::from(replay(&inp, t).is_some());
        }
        runs += 1;
        refusals += usize::from(f[19] == "none");
        if !agree {
            let brief = got.map(|t| (t.final_regs, t.cu_used));
            wrong.push(format!("{}: interpreter {brief:x?}, Lean {:.200}", f[0], f[19..].join("|")));
        }
    }
    println!("{runs} runs compared, {refusals} of them refused by the Lean machine, {expanded} syscalls expanded");
    assert!(runs > 10_000, "only {runs} runs in the file");
    assert!(wrong.is_empty(), "{} disagreements:\n{}", wrong.len(), wrong[..wrong.len().min(40)].join("\n"));
}
