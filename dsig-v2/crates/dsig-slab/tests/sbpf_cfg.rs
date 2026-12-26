// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run scripts/emit-all solift/sbpf-cfg to materialize the ELF registrations
//! and mapped witnesses. No SLBC or witness is constructed by the receiver.
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::sbpf_cfg::{
    CallRecord, MappedRegion, SbpfCfgError, SbpfCfgMode as Mode, SbpfCfgShape,
    SbpfCfgVerifyingKey as Key, SbpfStatement,
};
use std::{path::Path, time::Instant};

const INPUT: u64 = 4 << 32;
const STACK_WORD: u64 = 0x200000ff8;
const HIDE: Mode = Mode::Hiding(BinZkProfile::Everyday80);

fn read(dir: &str, name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../solana-lift/artifacts/sbpf_cfg")
        .join(dir)
        .join(name);
    std::fs::read(&path)
        .unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all solift/sbpf-cfg)", path.display()))
}

fn key(dir: &str) -> Key {
    let b = read(dir, "key");
    let mut v = read(dir, "key.mosvk");
    let k = Key::from_bytes(&b, &v).unwrap();
    assert_eq!(k.mosvk(), v);
    *v.last_mut().unwrap() ^= 1;
    assert!(Key::from_bytes(&b, &v).is_err());
    let mut other = b;
    other[12 + 8] ^= 1; // ELF identification padding
    assert!(Key::from_bytes(&other, &k.mosvk()).is_err());
    k
}

fn statement(before: Vec<u8>, after: Vec<u8>, r2: u64, used: u64, exit: u64) -> SbpfStatement {
    SbpfStatement {
        budget: 200_000,
        cu_used: used,
        exit_code: exit,
        heap_size: 32768,
        initial_r2: r2,
        ix_data: vec![],
        calls: vec![],
        accounts: vec![MappedRegion {
            va: INPUT,
            writable: true,
            before,
            after,
        }],
    }
}

fn check(k: &Key, w: &[u8], s: &SbpfStatement, cover: &SbpfCfgShape, mode: Mode) -> Vec<u8> {
    let mut rng = XofRng::from_os().unwrap();
    let committed = k.committed_words(s, cover, mode).unwrap();
    let start = Instant::now();
    let (actual, proof) = k.prove(w, cover, mode, &mut rng).unwrap();
    let prove = start.elapsed();
    assert_eq!(&actual, s);
    let start = Instant::now();
    k.verify(s, cover, mode, &proof).unwrap();
    let verify = start.elapsed();
    println!(
        "SbpfCfg {mode:?} cu={} committed_words={committed} proof_bytes={} prover={prove:?} verifier={verify:?}",
        s.cu_used,
        proof.len()
    );
    proof
}

fn mutations(k: &Key, s: &SbpfStatement, cover: &SbpfCfgShape, proof: &[u8]) {
    let reject = |changed: &SbpfStatement| assert!(k.verify(changed, cover, HIDE, proof).is_err());
    for f in [
        (|x: &mut SbpfStatement| x.exit_code ^= 1) as fn(&mut SbpfStatement),
        |x| x.cu_used ^= 1,
        |x| x.budget += 1,
        |x| x.initial_r2 ^= 1,
        |x| x.ix_data.push(0),
        |x| x.accounts[0].before[0] ^= 1,
        |x| x.accounts[0].va += 8,
        |x| {
            x.accounts.push(MappedRegion {
                va: INPUT + 256,
                writable: false,
                before: vec![0],
                after: vec![0],
            })
        },
        |x| {
            x.calls.push(CallRecord {
                key: 1,
                args: [0; 5],
                result: 0,
                cost: 1,
                reads: vec![],
                writes: vec![],
            })
        },
    ] {
        let mut changed = s.clone();
        f(&mut changed);
        reject(&changed);
    }
    for i in 0..s.accounts[0].after.len() {
        let mut changed = s.clone();
        changed.accounts[0].after[i] ^= 1;
        reject(&changed);
    }
    let mut bad = proof.to_vec();
    bad[proof.len() / 2] ^= 1;
    assert!(k.verify(s, cover, HIDE, &bad).is_err());
    let mut bad = proof.to_vec();
    bad.push(0);
    assert!(k.verify(s, cover, HIDE, &bad).is_err());
    assert!(
        k.verify(s, cover, Mode::Transparent(BinTarget::Everyday80), proof)
            .is_err()
    );
}

#[test]
fn sbpf_cfg_interest() {
    let k = key("interest");
    let w = read("interest", "wit0");
    let data = |x: u64| [x.to_le_bytes(), 37u64.to_le_bytes()].concat();
    let x = (0..37).fold(1_000_000u64, |x, _| x + ((x * 97) >> 16));
    assert_eq!(x, 1_056_231);
    let s = statement(data(1_000_000), data(x), 0, 264, 0);
    let cover = SbpfCfgShape {
        lanes: vec![1, 64, 1],
        memory: 64,
        cells: [INPUT, INPUT + 8, STACK_WORD].into(),
        accesses: [
            (INPUT, 8, false),
            (INPUT + 8, 8, false),
            (STACK_WORD, 8, true),
            (STACK_WORD, 8, false),
            (INPUT, 8, true),
        ]
        .into(),
    };
    assert_eq!(k.transparent_shape(&w).unwrap(), cover);
    // W1 contains one 16-byte writable region and no calls or ix bytes.
    let ops = 12 + read("interest", "key").len() + 40 + 4 + 4 + 12 + 2 * (4 + 16) + 4;
    assert_eq!(&w[ops..ops + 4], &40u32.to_le_bytes());
    let mem = ops + 4;
    let stack = w[mem..mem + 40 * 24]
        .chunks_exact(24)
        .filter(|op| op[..8] == STACK_WORD.to_le_bytes())
        .count();
    assert_eq!(stack, 37);
    println!("interest active_twist=40 stack={stack} capacity=64 final_reads=2");
    let proof = check(&k, &w, &s, &cover, HIDE);
    mutations(&k, &s, &cover, &proof);
    // A one- or two-iteration wraparound must use this same registration
    // and the same padded cover as 37 iterations.
    for n in [1u64, 2] {
        let data = |x: u64| [x.to_le_bytes(), n.to_le_bytes()].concat();
        let x = (0..n).fold(u64::MAX, |x, _| x.wrapping_add(x.wrapping_mul(97) >> 16));
        if n == 1 {
            assert_eq!(x, 0x0000fffffffffffe);
        }
        let short = statement(data(u64::MAX), data(x), 0, 5 + 7 * n, 0);
        let bytes = read("interest", &format!("wit{n}"));
        check(&k, &bytes, &short, &cover, HIDE);
    }
    // Change the branch displacement in the registered text table. Even
    // a caller that recomputes the new key cannot reuse the old proof.
    let mut table = read("interest", "key");
    let elf_size = u32::from_le_bytes(table[8..12].try_into().unwrap()) as usize;
    table[32 + elf_size + 8 * 8 + 2] ^= 1;
    assert!(Key::from_bytes(&table, &k.mosvk()).is_err());
    let wrong = Key::register(&table).unwrap();
    assert!(wrong.verify(&s, &cover, HIDE, &proof).is_err());
    // First stack read must see zero. Next stack read must see the previous spill.
    let mut rng = XofRng::from_os().unwrap();
    for i in [2, 3] {
        let mut stale = w.clone();
        stale[mem + 24 * i + 8] ^= 1;
        assert_eq!(
            k.prove(&stale, &cover, HIDE, &mut rng),
            Err(SbpfCfgError::Memory)
        );
    }
    // Skip the count and the first group's header, lane and next header.
    let mut branch = w;
    branch[mem + 40 * 24 + 4 + 12 + 35 * 8 + 12 + 36 * 8] ^= 1;
    assert!(k.prove(&branch, &cover, HIDE, &mut rng).is_err());
}

#[test]
fn sbpf_cfg_conditional() {
    let mut digests = std::collections::BTreeSet::new();
    for v in 0..4 {
        let name = format!("tiny{v}");
        let k = key(&name);
        assert!(digests.insert(k.vk_digest()));
        let cover = SbpfCfgShape {
            lanes: vec![2, 2],
            memory: 2,
            cells: Default::default(),
            accesses: Default::default(),
        };
        for r in 0..=1 {
            let w = read(&name, &format!("wit{r}"));
            let s = statement(vec![0; 8], vec![0; 8], r, 3 - r, 1 - r);
            check(&k, &w, &s, &cover, HIDE);
            if v == 3 {
                for mode in [
                    Mode::Transparent(BinTarget::Everyday80),
                    Mode::Transparent(BinTarget::Qrom128),
                    Mode::Hiding(BinZkProfile::Standard128),
                ] {
                    check(&k, &w, &s, &cover, mode);
                }
            }
        }
    }
}

#[test]
fn sbpf_cfg_tape_framing() {
    let mut s = statement(vec![0; 8], vec![0; 8], 0, 3, 1);
    s.calls.push(CallRecord {
        key: 1,
        args: [1, 2, 3, 4, 5],
        cost: 10,
        result: 0,
        reads: vec![(INPUT, vec![1, 2])],
        writes: vec![(INPUT + 8, vec![3, 4])],
    });
    let d = s.tape_digest();
    for i in 0..5 {
        let mut t = s.clone();
        t.calls[0].args[i] ^= 1;
        assert_ne!(t.tape_digest(), d);
    }
    let mut t = s.clone();
    std::mem::swap(&mut t.calls[0].writes, &mut s.calls[0].reads);
    assert_ne!(t.tape_digest(), d);
    assert_ne!(s.tape_digest(), d);
}

#[test]
fn sbpf_cfg_four_mapped_paths() {
    const HEAP: u64 = 3 << 32;
    const SECOND: u64 = INPUT + 128;
    const PATTERN: u64 = 0x0102030405060708;
    let k = key("torture");
    let mut shape = SbpfCfgShape {
        lanes: vec![1, 64, 16],
        memory: 64,
        cells: [INPUT, SECOND + 16, SECOND + 24].into(),
        accesses: [(INPUT, 8, false), (SECOND + 23, 8, true)].into(),
    };
    for va in [0x200000fe0, HEAP, SECOND] {
        shape.cells.extend([va, va + 8]);
        for size in [1, 2, 4, 8] {
            shape
                .accesses
                .extend([(va + 7, size, false), (va + 7, size, true)]);
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    for (i, n) in [3u64, 7, 19, 37].into_iter().enumerate() {
        let w = read("torture", &format!("wit{i}"));
        let value = (PATTERN + n) ^ 0x55;
        let first = n.to_le_bytes().to_vec();
        let before = vec![0; 32 + n as usize];
        let mut after = before.clone();
        after[7..15].copy_from_slice(&PATTERN.to_le_bytes());
        after[23..31].copy_from_slice(&value.to_le_bytes());
        let mut s = statement(first.clone(), first, 0, 53 + 5 * n, 0);
        s.accounts[0].writable = false;
        s.accounts.push(MappedRegion {
            va: SECOND,
            writable: true,
            before,
            after,
        });
        s.calls.push(CallRecord {
            key: 0x717cc4a3,
            args: [SECOND + 23, HEAP + 7, 8, value, 0x100000180],
            result: 0,
            cost: 10,
            reads: vec![(HEAP + 7, value.to_le_bytes().to_vec())],
            writes: vec![(SECOND + 23, value.to_le_bytes().to_vec())],
        });
        assert_eq!(k.statement(&w).unwrap(), s);
        let mut actual = k.transparent_shape(&w).unwrap();
        assert!(seen.insert(actual.lanes[1]));
        actual.lanes[1] = 64;
        assert_eq!(actual, shape);
        // W1's final four memory records project memcpy onto two
        // unaligned source and destination cells. Keep the chunk and
        // public output fixed while changing a neighboring byte read.
        let lo = value << 56;
        let hi = value >> 8;
        let copy: Vec<_> = [
            [HEAP, lo, lo],
            [HEAP + 8, hi, hi],
            [SECOND + 16, 0, lo],
            [SECOND + 24, 0, hi],
        ]
        .into_iter()
        .flatten()
        .flat_map(u64::to_le_bytes)
        .collect();
        let mut positions = w
            .windows(copy.len())
            .enumerate()
            .filter(|(_, b)| *b == copy);
        let at = positions.next().unwrap().0;
        assert!(positions.next().is_none());
        let mut stale = w.clone();
        stale[at + 2 * 24 + 8] ^= 1;
        assert_eq!(
            k.prove(&stale, &shape, HIDE, &mut XofRng::from_os().unwrap()),
            Err(SbpfCfgError::Memory)
        );
        let proof = check(&k, &w, &s, &shape, HIDE);
        if i == 0 {
            for f in [
                (|x: &mut SbpfStatement| x.calls[0].key ^= 1) as fn(&mut SbpfStatement),
                |x| x.calls[0].result ^= 1,
                |x| x.calls[0].cost ^= 1,
                |x| x.calls[0].reads[0].1[1] ^= 1,
                |x| x.calls[0].writes[0].1[7] ^= 1,
                |x| x.accounts[1].after[23] ^= 1,
                |x| x.accounts[1].writable = false,
            ] {
                let mut bad = s.clone();
                f(&mut bad);
                assert!(k.verify(&bad, &shape, HIDE, &proof).is_err());
            }
            for j in 0..5 {
                let mut bad = s.clone();
                bad.calls[0].args[j] ^= 1;
                assert!(k.verify(&bad, &shape, HIDE, &proof).is_err());
            }
        }
    }
}

// Read expected public I/O from SbpfSparse's replay record, independently
// of the Lean grouped witness and its account and syscall projections.
struct Run<'a>(&'a [u8]);
impl<'a> Run<'a> {
    fn word(&mut self) -> u64 {
        let (a, b) = self.0.split_at(8);
        self.0 = b;
        u64::from_le_bytes(a.try_into().unwrap())
    }
    fn blob(&mut self) -> &'a [u8] {
        let n = self.word() as usize;
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        a
    }
}

fn token_statement(i: usize, elf: &[u8]) -> SbpfStatement {
    let raw = read("token", &format!("run{i}.bin"));
    assert_eq!(&raw[..8], b"SVMRUN02");
    let mut r = Run(&raw[8..]);
    for _ in 0..5 {
        r.word();
    }
    assert_eq!(r.word(), 0);
    assert_eq!(r.word(), 225);
    r.word();
    r.word();
    assert_eq!(r.word(), 12826);
    assert_eq!(r.word(), 1);
    assert_eq!(r.blob(), elf);
    assert_eq!(r.word(), 11);
    let regs: [u64; 11] = std::array::from_fn(|_| r.word());
    assert_eq!(regs, [0, INPUT, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]);
    let budget = r.word();
    let heap_size = r.word();
    r.word();
    let mut accounts = vec![];
    for _ in 0..r.word() {
        let va = INPUT + r.word();
        r.word();
        let writable = r.word() != 0;
        r.word();
        accounts.push(MappedRegion {
            va,
            writable,
            before: r.blob().to_vec(),
            after: vec![],
        });
    }
    let mut calls = vec![];
    for _ in 0..r.word() {
        let key = r.word();
        r.word();
        let args = std::array::from_fn(|_| r.word());
        let cost = r.word() - r.word();
        let result = r.word();
        assert_eq!(r.word(), 0);
        assert_eq!(r.word(), u64::MAX);
        let writes = (0..r.word())
            .map(|_| (r.word(), r.blob().to_vec()))
            .collect();
        for _ in 0..r.word() {
            r.word();
        }
        calls.push(CallRecord {
            key,
            args,
            cost,
            result,
            reads: vec![],
            writes,
        });
    }
    assert_eq!(r.word(), 0);
    assert_eq!(r.word(), [76, 105, 118, 123][i]);
    let exit_code = r.word();
    let cu_used = budget - r.word();
    assert_eq!(
        (exit_code, cu_used),
        [(0, 76), (0, 105), (0, 128), (18, 223)][i]
    );
    assert_eq!(r.word() as usize, accounts.len());
    for (j, a) in accounts.iter_mut().enumerate() {
        assert_eq!(r.word() as usize, j);
        a.after = r.blob().to_vec();
    }
    assert!(r.0.is_empty());
    let mut ix_data = vec![[3, 12, 9, 12][i]];
    if i != 2 {
        ix_data.extend(250_000u64.to_le_bytes());
    }
    if i == 1 || i == 3 {
        ix_data.push(if i == 1 { 6 } else { 7 });
    }
    let word = |j: usize, off: usize| {
        u64::from_le_bytes(accounts[j].after[off..off + 8].try_into().unwrap())
    };
    if i == 2 {
        assert_eq!((word(0, 80), word(2, 83)), (0, 4_078_560));
    } else {
        let balances = (word(1, 64), word(if i == 0 { 3 } else { 5 }, 64));
        assert_eq!(
            balances,
            if i == 3 {
                (1_000_000, 5)
            } else {
                (750_000, 250_005)
            }
        );
    }
    SbpfStatement {
        budget,
        heap_size,
        ix_data,
        accounts,
        calls,
        initial_r2: 0,
        cu_used,
        exit_code,
    }
}

#[test]
fn sbpf_cfg_spl_token() {
    let elf = std::fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../solana-lift/programs/spl_token.so"),
    )
    .unwrap();
    assert_eq!(elf.len(), 108600);
    assert_eq!(&read("token", "key")[12..12 + elf.len()], elf.as_slice());
    let mut k = key("token");
    assert_eq!(k.region_count(), 8);
    let cases: Vec<_> = (0..4)
        .map(|i| (read("token", &format!("wit{i}")), token_statement(i, &elf)))
        .collect();
    // These public fixtures define a single common cover before any proof.
    let mut shape = SbpfCfgShape {
        lanes: vec![1; 8],
        memory: 64,
        cells: Default::default(),
        accesses: Default::default(),
    };
    let mut reads = dsig_slab::sbpf_cfg::SbpfReadCover::default();
    for (w, s) in &cases {
        k.include_public_reads(w, &mut reads).unwrap();
        assert_eq!(k.statement(w).unwrap(), *s);
        let public = k.transparent_shape(w).unwrap();
        assert!(public.memory <= shape.memory && public.lanes.iter().all(|&n| n <= 1));
        shape.cells.extend(public.cells);
        shape.accesses.extend(public.accesses);
    }
    println!(
        "SPL cover cells={} accesses={}",
        shape.cells.len(),
        shape.accesses.len()
    );
    let digest = k.vk_digest();
    assert_eq!((reads.slots.len(), reads.rodata.len()), (326, 9)); // 323 PCs, 3 LDDW tails
    let full = key("token");
    k.restrict_reads(reads).unwrap();
    assert_eq!(k.vk_digest(), digest);
    for (i, (w, s)) in cases.iter().enumerate() {
        let counts = k.memory_counts(w).unwrap();
        let cells: std::collections::BTreeSet<_> = s
            .accounts
            .iter()
            .flat_map(|a| (0..a.before.len()).map(|j| (a.va + j as u64) & !7))
            .collect();
        println!(
            "token{i} stack_heap_input={counts:?} active_twist={} final_reads={}",
            counts.iter().sum::<usize>(),
            cells.len()
        );
        for mode in [
            Mode::Transparent(BinTarget::Everyday80),
            Mode::Transparent(BinTarget::Qrom128),
            Mode::Hiding(BinZkProfile::Standard128),
        ] {
            check(&k, w, s, &shape, mode);
        }
        let proof = check(&k, w, s, &shape, HIDE);
        let mut altered = s.clone();
        altered.accounts[1].after[64] ^= 1;
        assert!(k.verify(&altered, &shape, HIDE, &proof).is_err());
        if i == 1 {
            assert!(k.verify(&cases[3].1, &shape, HIDE, &proof).is_err());
            println!("TransferChecked with full immutable tables");
            let baseline = check(&full, w, s, &shape, HIDE);
            assert!(k.verify(s, &shape, HIDE, &baseline).is_err());
            let mut altered = s.clone();
            altered.ix_data[9] ^= 1;
            assert!(k.verify(&altered, &shape, HIDE, &proof).is_err());
        }
    }
}
