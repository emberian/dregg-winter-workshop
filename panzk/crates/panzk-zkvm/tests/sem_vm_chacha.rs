//! A `sem_vm` region hosting the Lean-emitted ChaCha20 block as a block of its own rows
//! (`dsig-v2/notes/structure.md` section 4.7; Lean `PanZk.Zkvm.SemVmChaCha`, book
//! `chacha20_block.sembook`).
//!
//! Region `chacha_root` reads, for each of `arg1` blocks, eleven arena cells from `arg0 + 11 k`
//! (key, counter and nonce, plaintext, expected ciphertext) and calls region `chacha_block` with
//! their words as `(arg0, arg1, carry..)`. `chacha_block` hosts the block (168 of its rows) and
//! traps when an output word differs from its expected word. Lean proves that the output words of
//! a satisfying lane are the ChaCha20 ciphertext of its inputs (`chachaLane_block`); these tests
//! run the machine on it.

use dsig_binfield::BinTarget;
use dsig_slab::word_ops::{BitAndEntry, WordLin, WordSystem};
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmError, SemVmProgram, SemBinPcsPolicy, SemProveInput, SemProveOptions};
use panzk_zktls::aead::chacha20_block;

/// Lean `compile chachaBlockSrc`: the block's eight output words are lane words `187 .. 195`, and
/// its first round sum (hosted word 14) is lane word `27` (the lane's 27 fixed and carried words
/// come first).
const OUT_WORD: usize = 187;
const ROUND0_WORD: usize = 27;

struct Block {
    key: [u8; 32],
    ctr: u32,
    nonce: [u8; 12],
    pt: [u8; 64],
}

fn u32le(b: &[u8], i: usize) -> u64 {
    u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as u64
}

/// The block's fourteen input words (key, counter and nonce, plaintext) as the Lean circuit packs
/// them, and its eight ciphertext words from the reference cipher.
fn block_words(b: &Block) -> ([u64; 14], [u64; 8]) {
    let mut ins = [0u64; 14];
    for i in 0..4 {
        ins[i] = u32le(&b.key, 2 * i) | (u32le(&b.key, 2 * i + 1) << 32);
    }
    ins[4] = b.ctr as u64 | (u32le(&b.nonce, 0) << 32);
    ins[5] = u32le(&b.nonce, 1) | (u32le(&b.nonce, 2) << 32);
    for i in 0..8 {
        ins[6 + i] = u64::from_le_bytes(b.pt[8 * i..8 * i + 8].try_into().unwrap());
    }
    let ks = chacha20_block(&b.key, b.ctr, &b.nonce);
    let ct = core::array::from_fn(|i| {
        let k = u64::from_le_bytes(ks[8 * i..8 * i + 8].try_into().unwrap());
        k ^ ins[6 + i]
    });
    (ins, ct)
}

/// The arena: a zero cell, then eleven cells per block. Returns it and the first block's cell.
fn arena_of(blocks: &[Block], wrong: Option<(usize, usize)>) -> (Vec<u64>, u64) {
    let mut arena = vec![0u64, 0];
    let p = (arena.len() / 2) as u64;
    for (k, b) in blocks.iter().enumerate() {
        let (ins, mut ct) = block_words(b);
        if let Some((wk, wj)) = wrong {
            if wk == k {
                ct[wj] ^= 1 << 17;
            }
        }
        arena.extend_from_slice(&ins);
        arena.extend_from_slice(&ct);
    }
    (arena, p)
}

struct SplitMix(u64);
impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        core::array::from_fn(|_| self.next() as u8)
    }
}

fn rfc_block() -> Block {
    Block { key: core::array::from_fn(|i| i as u8), ctr: 1, nonce: [0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0], pt: [0; 64] }
}

fn blocks(n: usize, seed: u64) -> Vec<Block> {
    let mut rng = SplitMix(seed);
    let mut v = vec![rfc_block()];
    while v.len() < n {
        v.push(Block { key: rng.bytes(), ctr: rng.next() as u32, nonce: rng.bytes(), pt: rng.bytes() });
    }
    v.truncate(n);
    v
}

fn run(prog: &SemVmProgram, blocks: &[Block], wrong: Option<(usize, usize)>) -> SemExecution {
    let (arena, p) = arena_of(blocks, wrong);
    prog.execute(0, p, blocks.len() as u64, 1 << 40, [0; 4], arena).unwrap()
}

fn prove_verify(prog: &SemVmProgram, e: &SemExecution) -> Result<usize, SemVmError> {
    let proof = prog.prove(e, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x2c; 32]))?;
    prog.verify(&e.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))?;
    Ok(proof.to_bytes().len())
}

/// A lane of `chacha_block` from its inputs `(en, arg0, arg1, fuel_in, carry..)`, solved by the
/// region's staged witness schedule.
fn lane_words(prog: &SemVmProgram, inputs: &[u64]) -> Vec<u64> {
    prog.regions()[1].jit.eval_1_vec(inputs)
}

#[test]
fn chacha_block_region_proves_and_matches_reference() {
    let prog = SemVmProgram::embedded_chacha20_block().unwrap();
    assert_eq!(prog.regions()[1].name, "chacha_block");
    let bs = blocks(5, 0xC4AC_4A20);
    let exec = run(&prog, &bs, None);
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.activation_counts, vec![bs.len() + 1, bs.len()]);
    let want_ret = bs.iter().fold(0u64, |acc, b| acc ^ block_words(b).1[0]);
    assert_eq!(exec.statement.ret0, want_ret);
    // Every lane: its words satisfy the region's rows, and its output words are the reference
    // cipher's ciphertext of the inputs the lane itself holds.
    for inputs in &exec.region_lane_inputs[1] {
        let lane = lane_words(&prog, inputs);
        assert!(prog.regions()[1].system.eval_check(&lane));
        let carry = &inputs[4..24];
        let key_words = [inputs[1], inputs[2], carry[0], carry[1]];
        let key: [u8; 32] = core::array::from_fn(|i| (key_words[i / 8] >> (8 * (i % 8))) as u8);
        let ctr = carry[2] as u32;
        let nonce: [u8; 12] = core::array::from_fn(|i| {
            let w = if i < 4 { carry[2] >> 32 } else { carry[3] >> (32 * ((i - 4) / 4)) };
            (w >> (8 * (i % 4))) as u8
        });
        let pt: [u8; 64] = core::array::from_fn(|i| (carry[4 + i / 8] >> (8 * (i % 8))) as u8);
        let (_, ct) = block_words(&Block { key, ctr, nonce, pt });
        assert_eq!(&lane[OUT_WORD..OUT_WORD + 8], &ct);
        assert_eq!(&carry[12..20], &ct);
    }
    // The RFC 8439 section 2.3.2 lane's output is the RFC's keystream (plaintext zero).
    let rfc = lane_words(&prog, &exec.region_lane_inputs[1][0]);
    assert_eq!(rfc[OUT_WORD], 0x1559_3bd1_e4e7_f110);
    assert_eq!(rfc[OUT_WORD + 7], 0x4e3c_50a2_e883_d0cb);
    let bytes = prove_verify(&prog, &exec).unwrap();
    println!("chacha_block: {} blocks, proof {bytes} B", bs.len());
}

#[test]
fn chacha_block_wrong_expected_word_traps_and_proves() {
    let prog = SemVmProgram::embedded_chacha20_block().unwrap();
    let bs = blocks(3, 0x7EE7);
    let exec = run(&prog, &bs, Some((1, 5)));
    assert_eq!(exec.statement.outcome, SemOutcome::Trap);
    prove_verify(&prog, &exec).unwrap();
}

/// The same system without the rows that read `word`.
fn without_rows_reading(sys: &WordSystem, word: usize) -> (WordSystem, usize) {
    let mut out = WordSystem::new(sys.word_count);
    let mut dropped = 0;
    for row in 0..sys.num_rows() {
        let sides: [Vec<_>; 3] = core::array::from_fn(|s| sys.row_terms(row, s).to_vec());
        if sides.iter().flatten().any(|t| t.word_index() == word) {
            dropped += 1;
            continue;
        }
        let lin = |s: usize| WordLin {
            terms: sides[s].iter().map(|t| (t.word_index(), t.shift_op())).collect(),
            constant: sys.consts[row][s],
        };
        out.push(BitAndEntry { a: lin(0), b: lin(1), c: lin(2) });
    }
    (out, dropped)
}

#[test]
fn chacha_block_forged_round_word_refused_by_region_rows() {
    let prog = SemVmProgram::embedded_chacha20_block().unwrap();
    let bs = blocks(2, 0xF0F0);
    let exec = run(&prog, &bs, None);
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    let forged = || {
        let mut tbl = prog.assemble_plain_table(&exec, false).unwrap();
        tbl.flip_region_word_bit(&prog.regions()[1], 0, ROUND0_WORD, 3);
        tbl
    };
    // The first round sum of lane 0 altered: refused, by the regions coprocessor.
    let p = prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table: forged() }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x5a; 32])).unwrap();
    match prog.verify(&exec.statement, &p, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)) {
        Err(SemVmError::Rejected { coprocessor, .. }) => assert_eq!(coprocessor, "regions"),
        other => panic!("forged block word accepted or refused elsewhere: {other:?}"),
    }
    // With the block's rows that read that word removed (the check switched off), the same forged
    // table proves and verifies under the regions coprocessor: those rows are what refused it.
    let (sys, dropped) = without_rows_reading(&prog.regions()[1].system, ROUND0_WORD);
    assert!(dropped >= 2, "its defining row and the rows that use it");
    let check_regions = |r1_sys: &WordSystem| -> Result<(), String> {
        let tbl = forged();
        let specs: Vec<_> = [(&prog.regions()[0].system, 0usize), (r1_sys, 1usize)]
            .into_iter()
            .map(|(s, k)| {
                let lv = tbl.shape.region_lane_vars[k].unwrap();
                let seg = tbl.layout.id(&format!("r{k}")).unwrap();
                dsig_slab::RaggedRegionSpec::new(seg, lv, s)
            })
            .collect();
        let co = dsig_slab::RaggedSimdWordAndCo::bound(&tbl.layout, &specs).unwrap();
        let mut tp = dsig_binfield::BinTranscript::new(b"chacha-regions");
        let mut sp = dsig_slab::SlabProver::commit(tbl.layout.clone(), tbl.words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut tp).unwrap();
        let pf = sp.run(&co, &mut dsig_field::rng::XofRng::from_seed([0x5a; 32]), &mut tp).unwrap();
        let op = sp.open(&mut tp).unwrap();
        let mut tv = dsig_binfield::BinTranscript::new(b"chacha-regions");
        let mut sv = dsig_slab::SlabVerifier::new(tbl.layout, &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut tv).unwrap();
        sv.run(&co, &pf, &mut tv).map_err(|e| format!("{e:?}"))?;
        sv.finish(&op, &mut tv).map_err(|e| format!("{e:?}"))
    };
    assert!(check_regions(&prog.regions()[1].system).is_err(), "with the rows present, RaggedSimdWordAndCo rejects the forged table");
    check_regions(&sys).expect("without the rows reading ROUND0_WORD, the forged table verifies");
}

/// What a hosted block costs: the region's words per lane, the committed bits per block (the
/// `chacha_block` segment and the whole table over the block count), and the proof's bytes, at 1,
/// 16 and 256 blocks. Prints one line per size; times are one run each.
#[test]
fn chacha_block_cost() {
    let prog = SemVmProgram::embedded_chacha20_block().unwrap();
    let r = &prog.regions()[1];
    println!(
        "chacha_block region: {} words, {} rows, lane stride {} words; chacha_root: {} words",
        r.system.word_count,
        r.system.num_rows(),
        r.jit.lane_stride(),
        prog.regions()[0].system.word_count
    );
    for n in [1usize, 16, 256] {
        let bs = blocks(n, 0xC057 + n as u64);
        let exec = run(&prog, &bs, None);
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        let tbl = prog.assemble_plain_table(&exec, false).unwrap();
        let total_bits = 64 * tbl.layout.words();
        let r1 = tbl.layout.id("r1").unwrap();
        let r1_bits = 64 * tbl.layout.word_range(r1).len();
        let t0 = std::time::Instant::now();
        let proof = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x2c; 32])).unwrap();
        let t_prove = t0.elapsed();
        let t1 = std::time::Instant::now();
        prog.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
        let t_verify = t1.elapsed();
        println!(
            "blocks {n}: table 2^{} bits ({total_bits}), chacha_block segment {r1_bits} bits = {} per block, \
             table {} bits per block, proof {} B, prove {:.3} s, verify {:.3} s",
            tbl.layout.bit_vars(),
            r1_bits / n,
            total_bits / n,
            proof.to_bytes().len(),
            t_prove.as_secs_f64(),
            t_verify.as_secs_f64()
        );
    }
}
