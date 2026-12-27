// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired input generation. Set TRJITT_RUNS to an existing directory to
//! write SVMRUN02. TRJITT_SPARSE=1 also measures independent sparse proofs.
use super::*;

fn counter() -> Case {
    let elf = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"
    ))
    .unwrap();
    let program = Program::from_elf(&elf).unwrap();
    let mut txn = Txn {
        keys: vec![[0xc1; 32], [0x22; 32], [0xc0; 32]],
        accounts: vec![
            Account {
                owner: [0xc0; 32],
                lamports: 5_000_000,
                data: [&[0x22; 32][..], &3u64.to_le_bytes()].concat(),
                executable: false,
            },
            Account {
                owner: [0; 32],
                lamports: 1_000_000_000,
                data: vec![],
                executable: false,
            },
        ],
        trace: 0,
        stack: vec![],
        resize: 0,
        came: None,
    };
    let ix = Instr {
        program: 2,
        data: vec![7u8],
        accounts: vec![
            InstrAccount {
                index: 0,
                writable: true,
                signer: false,
            },
            InstrAccount {
                index: 1,
                writable: false,
                signer: true,
            },
        ],
    };
    txn.push(&ix).unwrap();
    let (mut input, s) = program.start(&txn, &ix, BUDGET, None).unwrap();
    input.initial_regs[1] = INPUT + (s.buffer.len() - 32 - ix.data.len()) as u64;
    let mut regions = vec![];
    let mut at = 0;
    for (i, p) in s.places.iter().enumerate() {
        let start = (p.data - INPUT) as usize;
        regions.push((at, start - at, true));
        regions.push((start, p.len, ix.accounts[i].writable));
        at = start + p.len + 10_240;
    }
    regions.push((at, s.buffer.len() - at, true));
    Case {
        elf,
        input,
        regions,
    }
}
#[test]
fn paired_trjitt_runs() {
    let mut checked = spl(12, 6);
    let &(off, n, _) = checked.regions.last().unwrap();
    // SPL TransferChecked has a one-byte tag, u64 amount, and decimals.
    checked.input.initial_regs[1] = INPUT + (off + n - 32 - 10) as u64;

    for (name, c) in [("counter", counter()), ("checked", checked)] {
        let i = &c.input;
        let t = trace_sbpf_shard(i).unwrap();
        assert_eq!(t.exit_code, 0);
        println!(
            "fixture {name} r2={:#x} insns={} cu={} calls={} ops={} opcodes={:?}",
            i.initial_regs[1],
            t.pcs.len(),
            t.cu_used,
            t.syscalls.len(),
            t.ram_ops.len(),
            t.pcs
                .iter()
                .map(|pc| format!("{:02x}", i.code_slots[*pc as usize] as u8))
                .collect::<std::collections::BTreeSet<_>>()
        );
        let start = (i.initial_regs[1] - INPUT) as usize;
        assert_eq!(
            bytes(&i.initial_ram, start, 1)[0],
            if name == "counter" { 7 } else { 12 }
        );
        if name == "checked" {
            assert_eq!(t.post_ram[&(INPUT + 160)], 750000);
            assert_eq!(t.post_ram[&(INPUT + 21024 + 64)], 250005);
        } else {
            assert_eq!(t.post_ram[&(INPUT + 128)], 10);
        }
        if let Some(dir) = std::env::var_os("TRJITT_RUNS") {
            std::fs::write(Path::new(&dir).join(format!("{name}.bin")), dump(&c, &t)).unwrap();
        }
        if std::env::var("TRJITT_SPARSE").as_deref() != Ok("1") {
            continue;
        }
        let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
        let image = SparseProgramImage::new(i.version, &i.code_slots, i.entry_pc, &i.rodata);
        let (_, expected, _) = execute_sparse_run(i, &image).unwrap();
        let profile = BinZkProfile::Everyday80;
        for n in [1, 16, 64] {
            let mut dt = std::time::Duration::ZERO;
            let (mut words, mut bytes) = (0, 0);
            for _ in 0..n {
                let mut seed = [0; 32];
                XofRng::from_os().unwrap().fill(&mut seed);
                let start = Instant::now();
                let (proof, _) = prove_sparse_run(i, &image, profile, seed).unwrap();
                dt += start.elapsed();
                verify_sparse_run(&expected, &proof, profile).unwrap();
                words += book.zk_trace_bits(&proof.zk_proof.trace_shape).unwrap() / 64;
                bytes += proof.proof_byte_len();
            }
            println!(
                "sparse {name} n={n} words={words} bytes={bytes} prove_ms={:.3}",
                dt.as_secs_f64() * 1000.
            );
        }
    }
}
