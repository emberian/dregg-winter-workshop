// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential fixture. The only substitution is one zero-fee buy on the
//! program below. This does not register a shortcut for arbitrary pool ELFs.
use super::*;
use panzk_zkvm::sbpf_zk_exec::{self, prove_sparse_run, verify_sparse_run};
use panzk_zkvm::sem_vm::{SemVmProgram, SemVmZkProof};
use panzk_zkvm::solana_squared::{fission as pool, step::chain};
use std::{path::Path, time::Instant};

#[path = "../solana_squared_l1/elf.rs"]
mod elf;

const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const ZERO: pool::Rate = pool::Rate { parts: 0, cap: 0 };
const KEY: pool::PoolKey = pool::PoolKey {
    terms: pool::Terms {
        fee: ZERO,
        transfer: ZERO,
    },
    asset: 7,
};
const BEFORE: pool::Pool = pool::Pool {
    lamports: 3000,
    tokens: 1000,
    fees: 0,
    withheld: 0,
};
const BUY: pool::Ask = pool::Ask {
    sell: false,
    amount: 1000,
    least: 1,
};
const POOL: usize = COUNT;
const MINT: usize = PAID;

fn encode(p: pool::Pool) -> Vec<u8> {
    [p.lamports, p.tokens, p.fees, p.withheld]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect()
}

const SWAP_VERSION: SbpfVersion = SbpfVersion::V3;

// One writable account with four u64s. Input at 96 + 32 + 10240 + 8 + 8.
// On this domain the intermediate product fits and the order always fills.
fn swap() -> [u64; 12] {
    use insn::*;
    [
        ldxdw(SWAP_VERSION, 2, 1, 96),
        ldxdw(SWAP_VERSION, 3, 1, 104),
        ldxdw(SWAP_VERSION, 4, 1, 10384),
        add64_reg(2, 4),
        mov64_reg(5, 3),
        mul64_reg(SWAP_VERSION, 5, 4),
        div64_reg(SWAP_VERSION, 5, 2),
        sub64_reg(3, 5),
        stxdw(SWAP_VERSION, 1, 2, 96),
        stxdw(SWAP_VERSION, 1, 3, 104),
        mov64_imm(0, 0),
        exit(),
    ]
}

// Same single-segment ELF as SolanaLift.Cpi.SwapExample.elf.
fn swap_elf() -> Vec<u8> {
    let mut elf = vec![0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16] = 3;
    elf[18] = 247;
    elf[20] = 1;
    let text = 1u64 << 32;
    elf[24..32].copy_from_slice(&text.to_le_bytes());
    elf[32] = 64;
    elf[48] = SWAP_VERSION as u8;
    elf[52] = 64;
    elf[54] = 56;
    elf[56] = 1;
    let n = 8 * swap().len() as u64;
    elf.extend(
        [1 | 1 << 32, 120, text, text, n, n, 8]
            .into_iter()
            .chain(swap())
            .flat_map(u64::to_le_bytes),
    );
    elf
}

fn fixture() -> (Txn, Instr, Programs) {
    let (mut txn, instr) = world();
    txn.pop().unwrap();
    txn.trace = 0;
    txn.accounts[POOL].data = encode(BEFORE);
    txn.accounts[7].data = swap_elf();
    txn.keys[MINT] = [0x33; 32];
    let mut mint = vec![0; 82];
    mint[0] = 1;
    mint[4..36].copy_from_slice(&vault());
    mint[36..44].copy_from_slice(&1005u64.to_le_bytes());
    mint[44..46].copy_from_slice(&[6, 1]);
    txn.accounts[MINT] = Account {
        lamports: 1_461_600,
        data: mint,
        owner: TOKEN,
        executable: false,
    };
    txn.push(&instr).unwrap();

    let mut heap = Heap::default();
    let buy = arguments(
        &mut heap,
        &txn,
        &instr,
        &Ask {
            c: true,
            program: COUNTER,
            metas: &[(POOL, true, false)],
            data: BUY.amount.to_le_bytes().to_vec(),
            seeds: &[],
        },
    );
    let pay = arguments(
        &mut heap,
        &txn,
        &instr,
        &Ask {
            c: true,
            program: TOKEN,
            seeds: &[SEED],
            metas: &[
                (SRC, true, false),
                (MINT, false, false),
                (DST, true, false),
                (VAULT, false, true),
            ],
            data: vec![12, 0, 0, 0, 0, 0, 0, 0, 0, 6],
        },
    );
    let mut code = insn::lddw(1, HEAP).to_vec();
    for (k, bytes) in heap.0.chunks_exact(8).enumerate() {
        let v = u64::from_le_bytes(bytes.try_into().unwrap());
        if v != 0 {
            code.extend(insn::lddw(2, v));
            code.push(insn::stxdw(V, 1, 2, (8 * k) as i16));
        }
    }
    let call = |code: &mut Vec<u64>, args: [u64; 5]| {
        for (i, a) in args.into_iter().enumerate() {
            code.extend(insn::lddw((i + 1) as u8, a));
        }
        code.push(insn::syscall(INVOKE_SIGNED_C));
    };
    // The router computes the TransferChecked amount from the first call's
    // writeback. Neither the transferred amount nor the post-reserves are literals.
    code.extend(insn::lddw(6, serialize(&txn, &instr).unwrap().places[POOL].data + 8));
    code.push(insn::ldxdw(V, 7, 6, 0));
    call(&mut code, buy);
    code.extend([insn::ldxdw(V, 8, 6, 0), insn::sub64_reg(7, 8)]);
    code.extend(insn::lddw(6, pay[0]));
    code.extend([insn::ldxdw(V, 6, 6, 24), insn::stxdw(V, 6, 7, 1)]);
    call(&mut code, pay);
    code.extend([insn::mov64_imm(0, 0), insn::exit()]);
    let mut p = programs(Program::new(V, code, 0, vec![]));
    p.deployed[1].1 = Program::from_elf(&txn.accounts[7].data).unwrap();
    // The token shortcut handles ordinary Transfer. Run the actual checked path.
    p.token = [0xff; 32];
    p.deployed.push((
        TOKEN,
        elf::load_elf(Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../solana-lift/programs/spl_token.so"
        ))),
    ));
    (txn, instr, p)
}

// This fixture admits exactly one program, account, initial pool and buy.
// Charge the twelve single-slot instructions even on the algebraic route.
fn effect(p: &Programs, t: &Txn, i: &Instr, u: u64, post: pool::Pool) -> Result<Outcome, CpiError> {
    let program = p
        .deployed
        .iter()
        .find(|(key, _)| key == &COUNTER)
        .ok_or(CpiError::Callee("missing swap program"))?;
    let (image, _) = program.1.start(t, i, u, Some(&p.rent))?;
    if image.version != SWAP_VERSION
        || image.entry_pc != 0
        || !image.rodata.is_empty()
        || image.code_slots != swap()
        || t.accounts[i.program].data != swap_elf()
        || !t.accounts[i.program].executable
        || t.accounts[i.program].owner != LOADER
        || t.keys[i.program] != COUNTER
        || i.accounts
            != [InstrAccount {
                index: POOL,
                writable: true,
                signer: false,
            }]
        || i.data != BUY.amount.to_le_bytes()
        || t.keys[POOL] != [4; 32]
        || t.accounts[POOL].owner != COUNTER
        || t.accounts[POOL].executable
        || t.accounts[POOL].data != encode(BEFORE)
        || u < swap().len() as u64
    {
        return Err(CpiError::Callee("outside the swap fixture"));
    }
    let mut out = t.clone();
    out.accounts[POOL].data = encode(post);
    Ok((out, swap().len() as u64))
}

fn check_leg(leg: &pool::PoolLeg, post: pool::Pool) -> Result<(), CpiError> {
    let err = CpiError::Callee("CPMM statement");
    let paid = BEFORE.tokens.checked_sub(post.tokens).ok_or(err.clone())?;
    if leg.pool != BEFORE
        || leg.key != KEY
        || leg.orders != 1
        || paid < BUY.least
        || post
            != (pool::Pool {
                lamports: BEFORE.lamports + BUY.amount,
                tokens: post.tokens,
                ..BEFORE
            })
        || leg.fills != chain(&[[BUY.sell as u64, BUY.amount, BUY.least, paid]])
    {
        return Err(err);
    }
    leg.verify(
        &BEFORE.commitment(),
        &post.commitment(),
        &[BUY.amount as i64, -(paid as i64)],
        PROFILE,
    )
    .map_err(|_| err)
}

fn cost(name: &str, book: &SemVmProgram, proof: &SemVmZkProof) -> [u64; 2] {
    let shape = &proof.trace_shape;
    let rows = book.zk_word_rows(shape).unwrap() as u64;
    let words = book.zk_trace_bits(shape).unwrap() / 64;
    println!("{name} padded_word_rows={rows} committed_words={words}");
    [rows, words]
}

#[test]
fn swap_then_transfer_checked() {
    let (txn, instr, p) = fixture();
    let router = &p.deployed[0].1;
    let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
    let _ = pool::book();
    for (_, program) in &p.deployed {
        let _ = program.sparse_image();
    }

    let prove_full = |seed: u8| {
        let start = Instant::now();
        let (full, expected) = prove_run(&p, &txn, &instr, UNITS, PROFILE, [seed; 32]).unwrap();
        let baseline = start.elapsed();
        (full, expected, baseline)
    };
    let prove_mixed = |seed: u8| {
        let mut receipt = None;
        let mut checked = None;
        let start = Instant::now();
        let (input, after, used) = run_program(
            router,
            &txn,
            &instr,
            UNITS,
            (&p.reserved, Some(&p.rent)),
            &mut |t, i, u| {
                if t.keys[i.program] == COUNTER {
                    let (result, leg) = pool::prove(&KEY, &BEFORE, &[BUY], PROFILE, [seed + 1; 32]).unwrap();
                    assert!(receipt.replace((leg, result.after)).is_none());
                    effect(&p, t, i, u, result.after)
                } else {
                    assert_eq!(t.keys[i.program], TOKEN);
                    let (run, out) = prove_run(&p, t, i, u, PROFILE, [seed + 2; 32]).unwrap();
                    assert!(checked.replace(run).is_none());
                    Ok(out)
                }
            },
        )
        .unwrap();
        let (proof, trace) = prove_sparse_run(&input, router.sparse_image(), PROFILE, [seed + 3; 32]).unwrap();
        let mixed = start.elapsed();
        (
            receipt.unwrap(),
            checked.unwrap(),
            proof,
            trace,
            input.sys.calls,
            after,
            used,
            mixed,
        )
    };

    // One warm-up pair followed by four timed pairs in alternating order.
    // The differential assertions and both verifiers are outside the timers.
    let mut full_times = Vec::new();
    let mut mixed_times = Vec::new();
    for round in 0..5u8 {
        let seed = 31 + 4 * round;
        let (a, b) = if round % 2 == 0 {
            (prove_full(seed), prove_mixed(seed))
        } else {
            let b = prove_mixed(seed);
            (prove_full(seed), b)
        };
        let (full, expected, baseline) = a;
        let ((leg, post), spl, proof, trace, records, after, used, mixed) = b;
        let tape = &records;
        if round != 0 {
            full_times.push(baseline.as_nanos());
            mixed_times.push(mixed.as_nanos());
        }
        assert_eq!(verify_run(&p, &txn, &instr, UNITS, PROFILE, &full).unwrap(), expected);
        let [(_, CalleeProof::Run(venue)), (_, CalleeProof::Run(token))] = full.calls.as_slice() else {
            panic!("expected two bytecode callees")
        };
        assert_eq!(venue.proof.public_io.cu_used, swap().len() as u64);
        let full_router = cost("router", book, &full.proof.zk_proof);
        let full_spl = cost("SPL", book, &token.proof.zk_proof);
        let full_swap = cost("bytecode", book, &venue.proof.zk_proof);

        assert_eq!(tape, &full.calls.iter().map(|x| x.0.clone()).collect::<Vec<_>>());
        assert_eq!(proof.public_io, full.proof.public_io);
        // Rebuild the mixed statement from the router entry and the disclosed
        // words and records, independently of the baseline proof.
        let (entry, sr) = router.start(&txn, &instr, UNITS, Some(&p.rent)).unwrap();
        let mut buffer = sr.buffer.clone();
        for slot in &trace.slots {
            assert_eq!(slot.pre_val, entry.initial_ram.get(&slot.addr).copied().unwrap_or(0));
            if let Some(off) = slot.addr.checked_sub(sbpf_zk_exec::SBPF_MM_INPUT_START) {
                for (b, v) in buffer.iter_mut().skip(off as usize).zip(slot.post_val.to_le_bytes()) {
                    *b = v;
                }
            }
        }
        let io = sbpf_zk_exec::SparsePublicIo {
            version: entry.version,
            prog_digest: router.sparse_image().digest(&entry.layout),
            init_regs_digest: sbpf_zk_exec::compute_sbpf_init_regs_digest(
                &entry.initial_regs,
                &entry.layout,
                entry.sys.stack_height,
            ),
            words_digest: sbpf_zk_exec::touched_digest(&trace.slots),
            words: trace.slots.len() as u64,
            calls_digest: tape_digest(tape),
            cu_used: used,
            exit_code: 0,
            salt: [0; 4],
        };
        assert!(used <= UNITS);
        verify_sparse_run(&io, &proof, PROFILE).unwrap();
        check_leg(&leg, post).unwrap();
        let mut now = txn.clone();
        for (n, record) in tape.iter().enumerate() {
            let caller = Caller {
                txn: &now,
                instr: &instr,
                input: &sr,
                reserved: &p.reserved,
                units: UNITS - record.spent,
            };
            now = join(&caller, record, &mut |t, i, u| {
                if n == 0 {
                    effect(&p, t, i, u, post)
                } else {
                    assert_eq!(t.keys[i.program], TOKEN);
                    verify_run(&p, t, i, u, PROFILE, &spl)
                }
            })
            .unwrap();
        }
        sbpf_zk_exec::cpi::deserialize(&mut now, &instr, &sr, &buffer).unwrap();
        assert_eq!(now, after);
        assert_eq!((after, used), expected);
        assert_eq!(
            (u64_in(&now.accounts[SRC], 64), u64_in(&now.accounts[DST], 64)),
            (750, 255)
        );
        assert_eq!((post.lamports, post.tokens), (4000, 750));
        let mut wrong = leg.clone();
        wrong.key.asset += 1;
        assert!(check_leg(&wrong, post).is_err());
        let mut wrong = leg.clone();
        wrong.fills[0] ^= 1;
        assert!(check_leg(&wrong, post).is_err());
        assert!(
            check_leg(
                &leg,
                pool::Pool {
                    tokens: post.tokens + 1,
                    ..post
                }
            )
            .is_err()
        );
        let mut wrong = leg.clone();
        wrong.fills = chain(&[[0, BUY.amount, 1, 249]]);
        assert!(check_leg(&wrong, pool::Pool { tokens: 751, ..post }).is_err());
        // Substitution at the same address must invalidate both routes.
        let mut changed = p.clone();
        changed.deployed[1].1 = counter();
        assert!(verify_run(&changed, &txn, &instr, UNITS, PROFILE, &full).is_err());
        let mut bad = tape[0].clone();
        bad.units += 1;
        let caller = Caller {
            txn: &txn,
            instr: &instr,
            input: &sr,
            reserved: &p.reserved,
            units: UNITS - bad.spent,
        };
        assert!(join(&caller, &tape[0], &mut |t, i, u| effect(&changed, t, i, u, post)).is_err());
        assert!(join(&caller, &bad, &mut |t, i, u| effect(&p, t, i, u, post)).is_err());

        assert_eq!(full_router, cost("mixed router", book, &proof.zk_proof));
        assert_eq!(full_spl, cost("mixed SPL", book, &spl.proof.zk_proof));
        let algebraic = cost("CPMM", pool::book(), &leg.proof);
        let total = |v: [u64; 2]| [full_router[0] + full_spl[0] + v[0], full_router[1] + full_spl[1] + v[1]];
        println!(
            "router_insns={} spl_cu={} total_cu={used} calls={:?}",
            trace.pcs.len(),
            spl.proof.public_io.cu_used,
            tape.iter().map(|r| (r.spent, r.units)).collect::<Vec<_>>()
        );
        println!(
            "full={:?} mixed={:?} full_ns={} mixed_ns={} ratio={:.5}",
            total(full_swap),
            total(algebraic),
            baseline.as_nanos(),
            mixed.as_nanos(),
            baseline.as_secs_f64() / mixed.as_secs_f64()
        );
    }
    full_times.sort_unstable();
    mixed_times.sort_unstable();
    let median = |ts: &[u128]| (ts[1] + ts[2]) as f64 / 2.;
    println!(
        "full_ns={full_times:?} mixed_ns={mixed_times:?} median_ratio={:.5}",
        median(&full_times) / median(&mixed_times)
    );
}
