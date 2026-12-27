// SPDX-License-Identifier: AGPL-3.0-or-later
//! cargo run -p dsig-slab --example trjitt_batch -- /path/to/solana-trjitt-batch [ELF SVMRUN02]...
//! With no pairs, exercise both arms and the back edge of one v3 program.
use dsig_slab::sbpf_cfg::trjitt_batch::{
    Registration, prove_trjitt_batch_transparent, verify_trjitt_batch_transparent,
};
use std::path::Path;

fn words(out: &mut Vec<u8>, xs: &[u64]) {
    out.extend(xs.iter().flat_map(|x| x.to_le_bytes()));
}

fn guest() -> Vec<u8> {
    // r3 = offset, r4 = rounds. Skip the entire loop and store if r4 == 0.
    // Otherwise add one per iteration to the u64 at the computed address.
    let code = [
        0x1379,
        0x81479,
        0x310f,
        0x1079,
        0x40415,
        0x100000007,
        0xffffffff00000407,
        0xfffd0455,
        0x017b,
        0x95,
    ];
    let mut elf = vec![0; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, v) in [
        (16, 3),
        (18, 247),
        (20, 1),
        (28, 1),
        (32, 64),
        (48, 3),
        (52, 64),
        (54, 56),
        (56, 1),
    ] {
        elf[at] = v;
    }
    let len = 8 * code.len() as u64;
    words(&mut elf, &[1 | 1 << 32, 120, 1 << 32, 1 << 32, len, len, 8]);
    words(&mut elf, &code);
    elf
}

fn record(elf: &[u8], offset: usize, rounds: u64) -> Vec<u8> {
    let mut b = b"SVMRUN02".to_vec();
    words(
        &mut b,
        &[
            0,
            1,
            u64::MAX,
            u64::MAX,
            0,
            3,
            0,
            120,
            0,
            10,
            1,
            elf.len() as u64,
        ],
    );
    b.extend(elf);
    words(
        &mut b,
        &[11, 0, 4 << 32, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000],
    );
    words(&mut b, &[100, 32768, 262144, 1, 0, 40, 1, 0, 40]);
    let mut data = [0xa5u8; 40];
    data[..8].copy_from_slice(&(offset as u64).to_le_bytes());
    data[8..16].copy_from_slice(&rounds.to_le_bytes());
    let old = 0xa5123400fffffffdu64;
    data[offset..offset + 8].copy_from_slice(&old.to_le_bytes());
    b.extend(data);
    let count = 6 + 3 * rounds + u64::from(rounds != 0);
    words(&mut b, &[0, 0, count, old + rounds, 100 - count, 1, 0, 40]);
    data[offset..offset + 8].copy_from_slice(&(old + rounds).to_le_bytes());
    b.extend(data);
    b
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(
        !args.is_empty(),
        "COMPILER [--capture [DIR] | ELF SVMRUN02 ...]"
    );
    let compiler = Path::new(&args[0]);
    if matches!(args.len(), 2 | 3) && args[1] == "--capture" {
        return capture(compiler, args.get(2).map(Path::new));
    }
    assert!(args.len() % 2 == 1, "expected ELF and SVMRUN02 pairs");
    let mut keys = Vec::new();
    let mut runs = Vec::new();
    let fixture = args.len() == 1;
    if fixture {
        let elf = guest();
        let key = Registration::deploy(compiler, &elf).unwrap();
        assert!(key.region_count() > 1);
        assert_eq!(
            key.digest(),
            Registration::deploy(compiler, &elf).unwrap().digest()
        );
        for (at, n) in [(16, 0), (17, 1), (23, 3), (32, 2)] {
            runs.push(key.from_svmrun(compiler, &record(&elf, at, n)).unwrap());
            keys.push(key.clone());
        }
    } else {
        for pair in args[1..].chunks_exact(2) {
            let key = Registration::deploy(compiler, &std::fs::read(&pair[0]).unwrap()).unwrap();
            runs.push(
                key.from_svmrun(compiler, &std::fs::read(&pair[1]).unwrap())
                    .unwrap(),
            );
            keys.push(key);
        }
    }
    let (s, mut p) = prove_trjitt_batch_transparent(&runs).unwrap();
    verify_trjitt_batch_transparent(&keys, &s, &p).unwrap();
    println!(
        "verified {} calls, visits {:?}, {} committed words, {} proof bytes",
        keys.len(),
        s.routes.iter().map(Vec::len).collect::<Vec<_>>(),
        p.committed_words,
        p.bytes.len()
    );
    if fixture {
        assert!(s.registrations.iter().all(|id| *id == keys[0].digest()));
        assert_ne!(s.routes[0], s.routes[1]);
        let mut wrong = s.clone();
        wrong.routes[2].remove(1);
        assert!(verify_trjitt_batch_transparent(&keys, &wrong, &p).is_err());
        let mut wrong = s.clone();
        let last = wrong.routes[1]
            .iter_mut()
            .flat_map(|v| &mut v.ram)
            .rev()
            .find(|x| x.is_some())
            .unwrap();
        *last = None;
        assert!(verify_trjitt_batch_transparent(&keys, &wrong, &p).is_err());
        let mut wrong = s.clone();
        wrong.invocations[1].accounts[0].after[17] ^= 1;
        assert!(verify_trjitt_batch_transparent(&keys, &wrong, &p).is_err());
        let mut elf = guest();
        elf[120 + 5 * 8 + 4] = 2;
        let mut other = keys.clone();
        other[0] = Registration::deploy(compiler, &elf).unwrap();
        assert!(verify_trjitt_batch_transparent(&other, &s, &p).is_err());
        #[cfg(feature = "test-tamper")]
        dsig_slab::sbpf_cfg::trjitt_batch::check_twist_mutation_with_mode(
            &runs,
            &s,
            dsig_slab::sbpf_cfg::trjitt_batch::MODE_BATCH_TRANSPARENT,
        )
        .unwrap();
    }
    *p.bytes.last_mut().unwrap() ^= 1;
    assert!(verify_trjitt_batch_transparent(&keys, &s, &p).is_err());
}

fn capture(compiler: &Path, dir: Option<&Path>) {
    use dsig_slab::sbpf_cfg::trjitt_batch::{ExecwitBlock, Post, capture_checksum};
    let read = |f: &str| {
        if let Some(dir) = dir {
            return std::fs::read(dir.join(f)).unwrap();
        }
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let hit = std::fs::read_to_string(root.join(format!("tests/data/{f}.hex.txt"))).unwrap();
        hit.lines()
            .flat_map(|s| {
                s.as_bytes()
                    .chunks_exact(2)
                    .map(|x| u8::from_str_radix(std::str::from_utf8(x).unwrap(), 16).unwrap())
            })
            .collect()
    };
    let file = read("block-101.execwit");
    let wire = read("block-101.wire");
    let mut signed = wire.strip_prefix(b"SVMWIRE1").unwrap();
    let block = ExecwitBlock::read(&file).unwrap();
    assert_eq!(block.len(), 2);
    let mut keys = vec![];
    let mut wires = vec![];
    let token = [
        6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133,
        237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
    ];
    let word = |at| u64::from_le_bytes(file[at..at + 8].try_into().unwrap()) as usize;
    for (i, program, name, units) in [
        (0, [0xc0; 32], "crossing_counter.so", 110),
        (1, token, "spl_token.so", 105),
    ] {
        let tx = block.transaction(i).unwrap();
        let n = u16::from_le_bytes(signed[..2].try_into().unwrap()) as usize;
        let (expected, tail) = signed[2..].split_at(n);
        signed = tail;
        // The recorded deployment can differ from today's builder output.
        // Pin the captured program bytes *before* calling the local compiler.
        let elf = if dir.is_some() {
            read(name)
        } else {
            use sha2::{Digest, Sha256};
            let (at, offset, digest) = if i == 0 {
                (
                    3,
                    45,
                    "ecdc1086bf04b8f6c77d67a9151f48fa18259dd440e31bf686c34775c50a390b",
                )
            } else {
                (
                    4,
                    0,
                    "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697",
                )
            };
            let bytes = &tx.changes().unwrap()[at].before.data[offset..];
            assert_eq!(format!("{:x}", Sha256::digest(bytes)), digest);
            bytes.to_vec()
        };
        let key = Registration::deploy(compiler, &elf).unwrap();
        assert_eq!(tx.units, units);
        wires.push(expected);
        let table = word(32) + 64 * i as usize;
        let after = word(word(table + 40) + 72 + 64);
        let post = after + 48 + if i == 0 { 32 } else { 64 };
        assert_eq!(word(post), if i == 0 { 7 } else { 993 });
        let mut bad_elf = elf.clone();
        bad_elf[120] ^= 1;
        assert!(tx.posted_instruction(&program, &bad_elf).is_err());
        for at in [post, word(table + 32) + n - 1] {
            let mut corrupted = file.clone();
            corrupted[at] ^= 1;
            let (body, end) = corrupted.split_at_mut(file.len() - 8);
            end.copy_from_slice(&capture_checksum(body).to_le_bytes());
            let changed = ExecwitBlock::read(&corrupted)
                .unwrap()
                .transaction(i)
                .unwrap();
            assert!(
                changed
                    .compile_posted(compiler, &key, &program, expected)
                    .is_err()
            );
        }
        println!("{name} {} regions, {units} CU", key.region_count());
        keys.push(key);
    }
    assert!(signed.is_empty());
    let posts = [
        Post {
            key: &keys[0],
            program: [0xc0; 32],
            signed_wire: wires[0],
        },
        Post {
            key: &keys[1],
            program: token,
            signed_wire: wires[1],
        },
    ];
    let runs = block.compile_posts(compiler, &posts).unwrap();
    assert_eq!(runs[0].statement().ix_data, [7]);
    assert_eq!(runs[1].statement().ix_data, [12, 7, 0, 0, 0, 0, 0, 0, 0, 6]);
    let (statement, proof) = prove_trjitt_batch_transparent(&runs).unwrap();
    verify_trjitt_batch_transparent(&keys, &statement, &proof).unwrap();
    println!(
        "EXECWIT1 verified, {} words, {} bytes",
        proof.committed_words,
        proof.bytes.len()
    );
}
