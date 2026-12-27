// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tests of the region ABI independent of a cross compiler. The small book
//! here tests the wiring contract, not instruction decoding.
use dsig_binfield::{BinTarget, BinZkProfile, mosaic_gbf2::MosaicSubcubeDesc};
use dsig_field::rng::XofRng;
use dsig_slab::mosaic_vk::{MosaicVkArtifact, derive_gbf_root_from_bytes, derive_mosaic_vk};
use dsig_slab::rv_cfg::{RvCfgMode, RvCfgShape, RvCfgVerifyingKey};

const SP: u64 = 0x7ff00000;
const WORDS: usize = 96;

fn u32s(out: &mut Vec<u8>, xs: &[usize]) {
    for &x in xs {
        out.extend_from_slice(&(x as u32).to_le_bytes());
    }
}
fn u64s(out: &mut Vec<u8>, xs: &[u64]) {
    for &x in xs {
        out.extend_from_slice(&x.to_le_bytes());
    }
}

fn lin(c: u64, terms: &[(usize, u8)]) -> Vec<u8> {
    let mut b = c.to_le_bytes().to_vec();
    u32s(&mut b, &[terms.len()]);
    for &(i, s) in terms {
        u32s(&mut b, &[i]);
        b.extend([u8::from(s != 0), s]);
    }
    b
}

fn word(i: usize) -> Vec<u8> {
    lin(0, &[(i, 0)])
}

// Slot 0 takes an input byte, stores it in a zero-initialized cell and
// branches on bit 3. The other two slots load the cell, write and halt.
fn lane(pc: u64, byte: u64) -> [u64; WORDS] {
    let mut x = [0; WORDS];
    let last = u64::from(pc != 0x100);
    x[0] = 1;
    x[1] = pc;
    x[3] = SP;
    x[4] = last * byte;
    x[33..39].copy_from_slice(&[last, last, last, 0, 0, 1]);
    x[39] = 1 - last;
    x[40] = 0x104 | (byte & 8);
    x[42] = SP;
    x[43] = byte;
    x[72..81].copy_from_slice(&[last + 1, last + 1, 1, last, 0, 1, last, 0, last]);
    x[81..89].copy_from_slice(&[!0, SP - 8, last * byte, byte, byte & 8, 0x104, 0x100, 4]);
    x[89] = byte * byte;
    x
}

fn circuit(pc: u64) -> Vec<u8> {
    // The enable expands to a mask m by m XOR (m << 1) = enable.
    let mut rows = vec![
        [word(0), lin(!1, &[]), lin(0, &[])],
        [
            lin(0, &[]),
            lin(0, &[]),
            lin(0, &[(0, 0), (81, 0), (81, 1)]),
        ],
        [word(84), lin(8, &[]), word(85)],
        [
            lin(0, &[]),
            lin(0, &[]),
            lin(0, &[(40, 0), (85, 0), (86, 0)]),
        ],
    ];
    for (i, v) in lane(pc, 0).into_iter().enumerate() {
        match i {
            40 | 81 | 84 | 85 | 89 => (),
            43 => rows.push([word(84), word(81), word(i)]),
            4 | 83 if pc != 0x100 => rows.push([word(84), word(81), word(i)]),
            _ => rows.push([word(81), lin(v, &[]), word(i)]),
        }
    }
    let mut out = b"SLBC".to_vec();
    u32s(&mut out, &[1, WORDS, 0, rows.len(), 1, 0, 0]);
    for row in rows {
        for side in row {
            out.extend(side);
        }
    }
    for i in [84, 84, 89, 90] {
        out.extend(word(i));
    }
    out
}

fn key() -> (Vec<u8>, MosaicVkArtifact) {
    let mut b = b"RVCFGK01".to_vec();
    b.extend([3; 32]);
    u64s(&mut b, &[0x100, SP]);
    u32s(&mut b, &[3, 2, 3]);
    for pc in [0x100, 0x104, 0x10c] {
        u64s(&mut b, &[pc, 0, 0, 0, 0, 0, 4]);
    }
    u32s(&mut b, &[1]);
    u64s(&mut b, &[0x100, 0]);
    u32s(&mut b, &[28]);
    u64s(&mut b, &[0x100, 16]);
    u32s(&mut b, &[5]);
    u64s(&mut b, &[0]);
    for (i, pc) in [0x100, 0x104, 0x10c].into_iter().enumerate() {
        let c = circuit(pc);
        u32s(&mut b, &[i]);
        b.push(u8::from(i == 2));
        u64s(&mut b, &[pc]);
        u32s(&mut b, &[1, c.len()]);
        b.extend(c);
        u32s(&mut b, &[1, 0, 0, 1, 90, 90, 90, 90, 90, 88]); // text
        u32s(&mut b, &[1, 0, 0, 87, 90]); // ROM
        u32s(&mut b, &[1, 0, 34, 82, 83, 84]); // memory
        if i == 0 {
            u32s(&mut b, &[1, 0, 35, 84, 0]);
        } else {
            u32s(&mut b, &[0, 1, 0, 36, 83]);
        }
    }
    let desc = MosaicSubcubeDesc::pack_layout(&[(0, 13), (1, 13), (2, 13), (3, 11), (4, 9)]);
    let gbf_structure_root = derive_gbf_root_from_bytes(&b);
    let vk = derive_mosaic_vk(&desc, &gbf_structure_root);
    (
        b,
        MosaicVkArtifact {
            desc,
            gbf_structure_root,
            vk,
        },
    )
}

fn run(id: &[u8; 32], byte: u8) -> Vec<u8> {
    let mut b = b"RVCFGW01".to_vec();
    b.extend(id);
    u64s(&mut b, &[2, 2, 1]);
    b.push(byte);
    u64s(&mut b, &[1]);
    b.push(byte);
    let x = u64::from(byte);
    u64s(&mut b, &[2, SP - 8, 0, x, SP - 8, x, x]);
    u32s(&mut b, &[3]);
    for (i, pc) in [0x100, 0x104, 0x10c].into_iter().enumerate() {
        let active = i == 0 || pc == 0x104 | (x & 8);
        u32s(&mut b, &[i, WORDS, usize::from(active)]);
        if active {
            u64s(&mut b, &lane(pc, x));
        }
    }
    b
}

fn policy(vk: &RvCfgVerifyingKey) -> RvCfgShape {
    RvCfgShape {
        lanes: vec![2, 1, 4],
        memory: 4,
        input: 4,
        pages: vk.pages([SP - 8]).unwrap(),
    }
}

// Walk the successful hiding wire, then flip a payload byte in the
// opening and in every coprocessor (including state, memory and Twist).
// Avoid testing just the magic or length prefixes.
fn corruptions(
    vk: &RvCfgVerifyingKey,
    out: &[u8],
    shape: &RvCfgShape,
    mode: RvCfgMode,
    proof: &mut Vec<u8>,
) {
    let count = |i: usize| u64::from_le_bytes(proof[i..i + 8].try_into().unwrap()) as usize;
    let mut offsets = vec![16 + count(8) / 2];
    let mut at = 16 + count(8);
    while at < proof.len() {
        let len = count(at);
        offsets.push(at + 8 + len - 1);
        at += 8 + len.next_multiple_of(8);
        at += 8 + count(at) * 3 * dsig_binfield::BIN_EXT_BYTES;
    }
    assert_eq!(at, proof.len());
    for pos in offsets {
        proof[pos] ^= 1;
        assert!(
            vk.verify(out, shape, mode, proof).is_err(),
            "accepted mutation at {pos}"
        );
        proof[pos] ^= 1;
    }
    proof.push(0);
    assert!(vk.verify(out, shape, mode, proof).is_err());
    proof.pop();
}

#[test]
fn rv_cfg_ragged_roundtrip() {
    let (b, m) = key();
    let vk = RvCfgVerifyingKey::from_bytes(&b, &m.to_mosvk_bytes()).unwrap();
    let mut rng = XofRng::from_os().unwrap();
    let shape = policy(&vk);
    let mode = RvCfgMode::Hiding(BinZkProfile::Everyday80);
    let mut len = None;
    for x in [5, 9, 13] {
        let w = run(&m.vk, x);
        let (out, mut proof) = vk.prove(&w, &shape, mode, &mut rng).unwrap();
        assert_eq!(out, [x]);
        // The PCS multiproof coalesces siblings of random queries. The
        // coprocessor wire after that opening has a fixed shape.
        let opening = u64::from_le_bytes(proof[8..16].try_into().unwrap()) as usize;
        let body = proof.len() - 16 - opening;
        assert_eq!(*len.get_or_insert(body), body);
        vk.verify(&out, &shape, mode, &proof).unwrap();
        assert!(vk.verify(&[x ^ 1], &shape, mode, &proof).is_err());
        if x == 9 {
            corruptions(&vk, &out, &shape, mode, &mut proof);
            let shape = vk.transparent_shape(&w).unwrap();
            assert_eq!(shape.lanes, [1, 0, 1]);
            let mode = RvCfgMode::Transparent(BinTarget::Everyday80);
            let (out, p) = vk.prove(&w, &shape, mode, &mut rng).unwrap();
            vk.verify(&out, &shape, mode, &p).unwrap();
        }
    }
}

#[test]
fn rv_cfg_rejects_bad_files_and_lanes() {
    let (mut b, m) = key();
    let vk = RvCfgVerifyingKey::from_bytes(&b, &m.to_mosvk_bytes()).unwrap();
    let desc = MosaicSubcubeDesc::pack_layout(&[(0, 13)]);
    let other = MosaicVkArtifact {
        vk: derive_mosaic_vk(&desc, &m.gbf_structure_root),
        desc,
        gbf_structure_root: m.gbf_structure_root,
    };
    assert!(RvCfgVerifyingKey::from_bytes(&b, &other.to_mosvk_bytes()).is_err());
    b[8] ^= 1;
    assert!(RvCfgVerifyingKey::from_bytes(&b, &m.to_mosvk_bytes()).is_err());
    let mut rng = XofRng::from_os().unwrap();
    let shape = policy(&vk);
    let mode = RvCfgMode::Hiding(BinZkProfile::Everyday80);
    let mut w = run(&m.vk, 5);
    let start = 8 + 32 + 24 + 1 + 8 + 1 + 8 + 48 + 4 + 12;
    let last = start + 8 * WORDS + 12;
    // Wrong key, stale read, next pc, neighboring byte, duplicate step, exit.
    for pos in [
        8,
        start - 16 - 16,
        start + 40 * 8,
        start + 84 * 8 + 1,
        last + 33 * 8,
        last + 79 * 8,
    ] {
        w[pos] ^= 1;
        assert!(vk.prove(&w, &shape, mode, &mut rng).is_err(), "{pos}");
        w[pos] ^= 1;
    }
    w.push(0);
    assert!(vk.prove(&w, &shape, mode, &mut rng).is_err());
}

// Locate actual control transfers instead of treating the witness as an
// opaque blob. Offsets are from RVCFGW01. The test vectors have one trip
// through the dispatch site and one dynamic activation per loop iteration.
fn check_path(w: &mut [u8], i: usize, vk: &RvCfgVerifyingKey, policy: &RvCfgShape) {
    let field = |n| u64::from_le_bytes(w[n..n + 8].try_into().unwrap()) as usize;
    let count = |n| u32::from_le_bytes(w[n..n + 4].try_into().unwrap()) as usize;
    let out = 64 + field(56);
    let memory = out + 8 + field(out) + 8;
    let mut at = memory + 24 * field(48);
    let regions = count(at);
    at += 4;
    let mut dispatch = None;
    let mut exit = None;
    let mut changes = Vec::new();
    for r in 0..regions {
        assert_eq!(count(at), r);
        let stride = 8 * count(at + 4);
        let n = count(at + 8);
        at += 12;
        if r == 24 {
            assert_eq!(n, [7, 53, 19][i]);
            // Redirect the first back edge and make a disconnected clock.
            assert_eq!(field(at + 8), field(at + 40 * 8));
            changes.extend([at + 40 * 8, at + 72 * 8]);
        }
        for _ in 0..n {
            if field(at + 8) == 2099520 {
                assert!(dispatch.replace(field(at + 40 * 8)).is_none());
                changes.push(at + 40 * 8);
            }
            if field(at + 80 * 8) == 1 {
                assert!(exit.replace(at + 79 * 8).is_none());
            }
            at += stride;
        }
    }
    assert_eq!(at, w.len());
    assert_eq!(dispatch, Some([2099220, 2099322, 2099336][i]));
    changes.push(exit.unwrap());
    let mut rng = XofRng::from_os().unwrap();
    let mode = RvCfgMode::Hiding(BinZkProfile::Everyday80);
    if i == 1 {
        // At offset 1 the SD, SW, SH and SB in the first scatter must
        // all preserve byte zero of the low cell. Also repeat a stale read.
        for cycle in [90, 92, 94, 96] {
            let op = memory + cycle * 24;
            assert_eq!(w[op + 8], w[op + 16]);
            changes.push(op + 16);
        }
        let before = memory + 90 * 24;
        let after = memory + 92 * 24;
        assert_eq!(field(before), field(after));
        assert_ne!(field(before + 8), field(after + 8));
        let saved = field(after + 8) as u64;
        w.copy_within(before + 8..before + 16, after + 8);
        assert!(vk.prove(w, policy, mode, &mut rng).is_err());
        w[after + 8..after + 16].copy_from_slice(&saved.to_le_bytes());
    }
    for pos in changes {
        w[pos] ^= 1;
        assert!(
            vk.prove(w, policy, mode, &mut rng).is_err(),
            "input {i}, byte {pos}"
        );
        w[pos] ^= 1;
    }
}

/// Public bounds for the pinned RV64IMC guest. The loop can use 64 lanes,
/// the crossing-store and recursion blocks 8, and the fallback 128. None
/// of the capacities is chosen by a prover or read out of a witness.
#[test]
fn cfg_torture_one_elf() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/rvlift/cfg");
    let read = |p: &str| {
        std::fs::read(dir.join(p)).unwrap_or_else(|e| {
            panic!("{p}: {e} (scripts/emit-all rvlift/cfg-wit0 rvlift/cfg-wit1 rvlift/cfg-wit2)")
        })
    };
    let key = read("key/cfg.key");
    let mos = read("key/cfg.mosvk");
    let vk = RvCfgVerifyingKey::from_bytes(&key, &mos).unwrap();
    let id = vk.vk_digest();
    let mut lanes = vec![1; 43];
    lanes[2..9].fill(8);
    lanes[24] = 64;
    lanes[33..38].fill(8);
    lanes[42] = 128;
    let policy = RvCfgShape {
        lanes,
        input: 32,
        memory: 512,
        pages: vk.pages((SP - 4096..SP).step_by(8)).unwrap(),
    };
    // Values from the native guest. Also compare with the reference machine
    // output outside witness.bin, independently of the committed IO words.
    let expected: [&[u8]; 3] = [
        &[159, 135, 20, 4, 14, 4, 26, 113, 239],
        &[143, 6, 98, 200, 78, 105, 18, 196, 151, 50],
        &[48, 64, 80, 96, 248, 205, 17, 19, 242, 241, 109],
    ];
    let mut steps = [0u64; 3];
    let witnesses = [0, 1, 2].map(|i| {
        let mut w = read(&format!("wit{i}/witness.bin"));
        assert_eq!(read(&format!("wit{i}/output.bin")), expected[i]);
        let input = std::fs::read(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(format!("../../../rvlift/guests/inputs/cfg_torture_{i}.bin")),
        )
        .unwrap();
        let field = |n| u64::from_le_bytes(w[n..n + 8].try_into().unwrap());
        steps[i] = field(40);
        assert_eq!(field(56) as usize, input.len());
        assert_eq!(&w[64..64 + input.len()], input);
        assert_eq!(field(48), [268, 454, 352][i]);
        check_path(&mut w, i, &vk, &policy);
        w
    });
    assert_eq!(steps, [114, 148, 144]);
    println!(
        "{} regions, steps {steps:?}, {} RAM slots",
        vk.region_count(),
        policy.memory
    );
    let mode = RvCfgMode::Hiding(BinZkProfile::Everyday80);
    let mut rng = XofRng::from_os().unwrap();
    // The receiver gets one independently loaded program and the common
    // public limits. None of its inputs is a lane count from a single run.
    let receiver = RvCfgVerifyingKey::from_bytes(&key, &mos).unwrap();
    let transparent = RvCfgMode::Transparent(BinTarget::Everyday80);
    let compact = vk.transparent_shape(&witnesses[1]).unwrap();
    assert!(compact.lanes.contains(&0));
    let (out, proof) = vk
        .prove(&witnesses[1], &compact, transparent, &mut rng)
        .unwrap();
    receiver
        .verify(&out, &compact, transparent, &proof)
        .unwrap();
    let strong = RvCfgMode::Hiding(BinZkProfile::Standard128);
    for (i, w) in witnesses.iter().enumerate() {
        let (out, proof) = vk.prove(w, &policy, strong, &mut rng).unwrap();
        assert_eq!(out, expected[i]);
        receiver.verify(&out, &policy, strong, &proof).unwrap();
        assert!(receiver.verify(&out, &policy, mode, &proof).is_err());
    }
    let proofs = witnesses.map(|w| {
        let (out, proof) = vk.prove(&w, &policy, mode, &mut rng).unwrap();
        (vk.vk_digest(), out, proof)
    });
    assert_eq!(proofs.each_ref().map(|p| p.0), [id; 3]);
    assert!(receiver == vk);
    for (i, (_, out, mut proof)) in proofs.into_iter().enumerate() {
        assert_eq!(out, expected[i]);
        receiver.verify(&out, &policy, mode, &proof).unwrap();
        for (j, &other) in expected.iter().enumerate() {
            if j != i {
                assert!(receiver.verify(other, &policy, mode, &proof).is_err());
            }
        }
        let mut same_len = out.clone();
        same_len[i] ^= 1;
        assert!(receiver.verify(&same_len, &policy, mode, &proof).is_err());
        corruptions(&receiver, &out, &policy, mode, &mut proof);
        println!(
            "input {i}: {} public bytes, {} proof bytes",
            out.len(),
            proof.len()
        );
    }
}

#[test]
fn rv_cfg_pins_stdin_bytes_and_exact_length_in_hiding_mode() {
    let (key, m) = key();
    let vk = RvCfgVerifyingKey::from_bytes(&key, &m.to_mosvk_bytes()).unwrap();
    let mut rng = XofRng::from_os().unwrap();
    let shape = policy(&vk);
    let profile = BinZkProfile::Standard128;
    let w = run(&m.vk, 9);
    let (out, proof) = vk.prove_bound(&w, &shape, profile, (&[9], 1), &mut rng).unwrap();
    vk.verify_bound(&out, &shape, profile, (&[9], 1), &proof).unwrap();
    for input in [(&[8][..], 1), (&[9], 2), (&[9], 0), (&[], 1)] {
        assert!(vk.verify_bound(&out, &shape, profile, input, &proof).is_err());
    }
    assert!(vk.prove_bound(&w, &shape, profile, (&[8], 1), &mut rng).is_err());
    assert!(vk.verify(&out, &shape, RvCfgMode::Hiding(profile), &proof).is_err());
    let (out, hidden) = vk.prove_bound(&w, &shape, profile, (&[], 1), &mut rng).unwrap();
    vk.verify_bound(&out, &shape, profile, (&[], 1), &hidden).unwrap();
    assert!(vk.verify_bound(&out, &shape, profile, (&[9], 1), &hidden).is_err());
}
