use super::*;
use crate::slab::{SlabError, SlabProver, SlabVerifier};
use crate::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};
use dsig_binfield::{BinTarget, BinZkProfile};

/// `ARXP` bytes of a small test program, written the way Lean's `encode` writes them.
struct Enc(Vec<u8>, usize);

impl Enc {
    fn new(width: u32, inputs: u32) -> Self {
        let mut v = b"ARXP".to_vec();
        for x in [1, width, inputs, 0, 0] {
            v.extend_from_slice(&x.to_le_bytes());
        }
        Self(v, 0)
    }
    fn u32(&mut self, x: usize) {
        self.0.extend_from_slice(&(x as u32).to_le_bytes());
    }
    fn add(&mut self, i: usize, j: usize) {
        self.0.push(0);
        self.u32(i);
        self.u32(j);
        self.1 += 1;
    }
    fn addc(&mut self, i: usize, c: u64) {
        self.0.push(1);
        self.u32(i);
        self.0.extend_from_slice(&c.to_le_bytes());
        self.1 += 1;
    }
    fn lin(&mut self, c: u64, ts: &[(usize, u8, u8)]) {
        self.0.push(2);
        self.0.extend_from_slice(&c.to_le_bytes());
        self.u32(ts.len());
        for &(r, s, k) in ts {
            self.u32(r);
            self.0.extend_from_slice(&[s, k]);
        }
        self.1 += 1;
    }
    fn andx(&mut self, i: usize, j: usize, k: usize) {
        self.0.push(3);
        self.u32(i);
        self.u32(j);
        self.u32(k);
        self.1 += 1;
    }
    fn mul(&mut self, i: usize, j: usize) {
        self.0.push(4);
        self.u32(i);
        self.u32(j);
        self.0.push(5);
        self.u32(i);
        self.u32(j);
        self.1 += 2;
    }
    fn copy(&mut self, i: usize) {
        self.0.push(6);
        self.u32(i);
        self.1 += 1;
    }
    fn two(&mut self, tag: u8, i: usize, j: usize) {
        self.0.push(tag);
        self.u32(i);
        self.u32(j);
        self.1 += 1;
    }
    fn sub(&mut self, i: usize, j: usize) {
        self.two(7, i, j);
    }
    fn ltu(&mut self, i: usize, j: usize) {
        self.two(8, i, j);
    }
    fn andc(&mut self, i: usize, c: u64) {
        self.0.push(9);
        self.u32(i);
        self.0.extend_from_slice(&c.to_le_bytes());
        self.1 += 1;
    }
    fn sar(&mut self, i: usize, k: usize) {
        self.two(10, i, k);
    }
    fn finish(mut self, outputs: &[usize]) -> Vec<u8> {
        self.0[16..20].copy_from_slice(&(self.1 as u32).to_le_bytes());
        self.0[20..24].copy_from_slice(&(outputs.len() as u32).to_le_bytes());
        for &o in outputs {
            self.u32(o);
        }
        self.0
    }
}

/// A quarter of a BLAKE3 `G` with an AND and a constant addition: inputs `a b c d x` (0..5).
fn mini(width: u32) -> ArxProgram {
    let mut e = Enc::new(width, 5);
    e.add(0, 1); // 5: a + b
    e.add(5, 4); // 6: + x
    e.lin(0, &[(3, 0, 0), (6, 0, 0)]); // 7: d ^ a1
    e.lin(0x5a, &[(7, 1, 16)]); // 8: rotr 16, xor a constant
    e.add(2, 8); // 9: c + d1
    e.lin(0, &[(1, 0, 0), (9, 1, 12), (9, 2, 3), (6, 3, 5)]); // 10: b ^ rotr(c1,12) ^ c1>>3 ^ a1<<5
    e.andx(6, 10, 9); // 11: (a1 & b1) ^ c1
    e.addc(11, 0x9e37_79b9); // 12
    ArxProgram::from_bytes(&e.finish(&[6, 10, 9, 8, 12])).expect("a well-formed program")
}

/// The ops lifted RISC-V code adds (difference, comparison, constant mask, arithmetic shift) with
/// the others: inputs `a b c d x` (0..5).
fn rv(width: u32) -> ArxProgram {
    let mut e = Enc::new(width, 5);
    e.sub(0, 1); // 5: a - b
    e.ltu(0, 1); // 6: a < b
    e.ltu(5, 2); // 7: (a - b) < c
    e.andc(5, 0x00ff_f00f); // 8: (a - b) & k
    e.sar(5, 7); // 9: (a - b) >>s 7
    e.sar(3, width as usize - 1); // 10: d's sign in every bit
    e.lin(0, &[(9, 1, 3), (6, 3, 4)]); // 11: rotr(9, 3) ^ (6 << 4)
    e.add(11, 10); // 12
    e.sub(12, 4); // 13
    e.andx(13, 9, 7); // 14
    e.ltu(4, 4); // 15: x < x
    ArxProgram::from_bytes(&e.finish(&[5, 6, 7, 8, 9, 10, 13, 14, 15])).expect("a well-formed program")
}

fn inputs(width: usize, n: usize, seed: u64) -> Vec<Vec<u64>> {
    let mut rng = dsig_field::rng::SplitMix64::new(seed);
    (0..n).map(|_| (0..5).map(|_| rng.next_u64() & mask(width)).collect()).collect()
}

/// A layout of the segments of `n` runs of `p` named under `"arx"`, then `extra`.
fn layout_for(p: &ArxProgram, n: usize, extra: &[(&str, usize)]) -> Layout {
    let segments = ArxCo::segments(p, "arx", n);
    let mut named: Vec<(&str, usize)> = segments.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    named.extend_from_slice(extra);
    Layout::new(&named).unwrap()
}

fn setup(p: &ArxProgram, n: usize) -> (Layout, ArxCo<'_>, Vec<u64>) {
    let layout = layout_for(p, n, &[]);
    let co = ArxCo::in_layout(p, &layout, "arx", n).unwrap();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &inputs(p.width, n, 7 + n as u64), &mut words);
    (layout, co, words)
}

fn run(co: &ArxCo<'_>, layout: &Layout, words: &[u64]) -> Result<usize, SlabError<ArxError>> {
    let mut rng = XofRng::from_seed([5; 32]);
    let mut tp = BinTranscript::new(b"arx-test");
    let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp).unwrap();
    let proof = sp.run(co, &mut rng, &mut tp)?;
    let opening = sp.open(&mut tp).unwrap();
    let bytes = proof.to_bytes();
    let decoded = ArxProof::from_bytes(&bytes).expect("decodes");
    assert_eq!(decoded, proof);
    let mut tv = BinTranscript::new(b"arx-test");
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv).unwrap();
    sv.run(co, &decoded, &mut tv)?;
    sv.finish(&opening, &mut tv).map_err(SlabError::from)?;
    Ok(bytes.len())
}

#[test]
fn program_bytes_round_trip_and_reject_bad_shapes() {
    let p = mini(32);
    assert_eq!(p.advice_words(), 5);
    assert_eq!(p.constraints(), 10);
    assert_eq!(ArxProgram::from_bytes(p.bytes()).unwrap(), p);
    let mut long = p.bytes().to_vec();
    long.push(0);
    assert_eq!(ArxProgram::from_bytes(&long), Err(ArxError::Malformed("trailing bytes")));
    let mut e = Enc::new(32, 2);
    e.add(0, 2);
    assert_eq!(ArxProgram::from_bytes(&e.finish(&[0])), Err(ArxError::Malformed("register out of range")));
    let mut e = Enc::new(32, 1);
    e.lin(0, &[(0, 1, 32)]);
    assert_eq!(ArxProgram::from_bytes(&e.finish(&[1])), Err(ArxError::Malformed("shift amount")));
}

/// A program that commits no word has no slot to split: the empty one, and one whose only op is a
/// constant nothing outputs.
#[test]
fn a_program_without_committed_words_is_refused() {
    for width in [32, 64] {
        let empty = Enc::new(width, 0).finish(&[]);
        assert_eq!(ArxProgram::from_bytes(&empty), Err(ArxError::Malformed("no committed words")));
        let mut e = Enc::new(width, 0);
        e.lin(7, &[]);
        assert_eq!(ArxProgram::from_bytes(&e.finish(&[])), Err(ArxError::Malformed("no committed words")));
        let mut e = Enc::new(width, 0);
        e.lin(7, &[]);
        assert_eq!(ArxProgram::from_bytes(&e.finish(&[0])).unwrap().slot_words(), 1);
    }
}

/// The carries of a 32-bit addition are those of the low words, whatever lies above them.
#[test]
fn carries_read_the_low_words() {
    let mut e = Enc::new(32, 2);
    e.add(0, 1);
    let p = ArxProgram::from_bytes(&e.finish(&[2])).unwrap();
    for (x, y) in [(1u64, 2u64), (0xffff_ffff, 1), (0x8000_0000, 0x8000_0000), (0xffff_ffff, 0xffff_ffff)] {
        let want = (0..32).fold(0u64, |c, b| {
            let low = (1u64 << (b + 1)) - 1;
            c | ((x & low) + (y & low)) >> (b + 1) << b
        });
        for (hx, hy) in [(0, 0), (1u64 << 32, 0), (0, 3 << 32), (u64::MAX << 32, u64::MAX << 32)] {
            assert_eq!(p.slot(&[x | hx, y | hy])[2], want, "{x:#x} + {y:#x}");
        }
    }
}

/// The new ops compute what RISC-V's SUB, SLTU, ANDI and SRAI do on `w`-bit words, on edge
/// inputs and random ones.
#[test]
fn rv_ops_compute_the_machine_values() {
    for width in [32usize, 64] {
        let p = rv(width as u32);
        let m = mask(width);
        let top = 1u64 << (width - 1);
        let mut cases = inputs(width, 64, 11);
        for (a, b) in [(0, 0), (0, 1), (1, 0), (m, m), (m, 0), (0, m), (top, top - 1), (top - 1, top), (5, 5)] {
            cases.push(vec![a, b, b, a, a]);
        }
        for inp in cases {
            let r = p.eval(&inp);
            let (a, b, c, d) = (inp[0], inp[1], inp[2], inp[3]);
            let sext = |v: u64| if width == 64 { v as i64 } else { (v as u32) as i32 as i64 };
            let diff = a.wrapping_sub(b) & m;
            assert_eq!(r[5], diff);
            assert_eq!(r[6], u64::from(a < b));
            assert_eq!(r[7], u64::from(diff < c));
            assert_eq!(r[8], diff & 0x00ff_f00f);
            assert_eq!(r[9], (sext(diff) >> 7) as u64 & m);
            assert_eq!(r[10], (sext(d) >> (width - 1)) as u64 & m);
            assert_eq!(r[15], 0);
        }
    }
}

/// The honest slot is what the registers say: the outputs are the program's, and the
/// registers recomputed from the committed carries are the run's.
#[test]
fn honest_slots_carry_the_run() {
    for p in [mini(32), mini(64), rv(32), rv(64)] {
        let width = p.width;
        let m = mask(width);
        let mut cases = inputs(width, 32, 3);
        cases.extend([vec![0; 5], vec![m; 5], vec![1, 1, 0, m, 1]]);
        for inp in cases {
            let slot = p.slot(&inp);
            assert_eq!(p.lin_registers(&slot), p.eval(&inp));
            assert_eq!(&slot[p.inputs + p.advice..], p.outputs_of(&inp).as_slice());
            // The same instance beside others in lockstep.
            let lanes: Vec<[u64; 3]> = inp.iter().map(|&x| [!x & super::mask(p.width), x, 0]).collect();
            assert!(p.outputs_of_lanes(&lanes).iter().map(|v| v[1]).eq(p.outputs_of(&inp)));
            let mut ops = vec![[0u64; 3]; p.constraints()];
            p.operands(&slot, &mut ops);
            assert!(ops.iter().all(|[a, b, c]| a & b == *c));
        }
    }
}

#[test]
fn honest_batches_verify() {
    // Counts with one part, then with two, three and four parts.
    for (width, n) in [(32, 2), (32, 8), (32, 128), (64, 1), (64, 4), (64, 64), (32, 6), (32, 44), (64, 5), (64, 13), (64, 15)] {
        let p = mini(width);
        let (layout, co, words) = setup(&p, n);
        assert_eq!(co.parts.len(), n.count_ones() as usize);
        let bytes = run(&co, &layout, &words).unwrap_or_else(|e| panic!("w {width} n {n}: {e:?}"));
        eprintln!("arx mini w {width} x{n}: proof {bytes} B");
    }
}

/// Batches of the program with differences, comparisons, masks and arithmetic shifts verify,
/// and one changed carry word of a difference or of a comparison, or a changed comparison
/// output, is not accepted.
#[test]
fn rv_op_batches_verify_and_changed_words_are_not() {
    for (width, n) in [(32, 8), (32, 44), (64, 4), (64, 13)] {
        let p = rv(width);
        let (layout, co, words) = setup(&p, n);
        run(&co, &layout, &words).unwrap_or_else(|e| panic!("w {width} n {n}: {e:?}"));
        let base: Vec<Vec<u64>> = inputs(p.width, n, 7 + n as u64).iter().map(|i| p.slot(i)).collect();
        // (instance, slot word, bit): sub's carries, ltu's carries (top bit), the last ltu output.
        for (inst, word, bit) in [(n - 1, p.inputs, 3), (1, p.inputs + 1, width as usize - 1), (0, co.output_word(8), 0)] {
            let mut slots = base.clone();
            slots[inst][word] ^= 1 << bit;
            let mut changed = words.clone();
            co.write_slots(&layout, &mut changed, &slots);
            assert!(run(&co, &layout, &changed).is_err(), "w {width}: instance {inst} word {word} bit {bit}");
        }
    }
}

/// A count is rounded up to at most four parts and at most an eighth more, and a count that is
/// not a multiple of the instances per operand word has no coprocessor.
#[test]
fn capacity_is_at_most_four_parts() {
    let (p32, p64) = (mini(32), mini(64));
    for (count, cap) in [(1, 2), (2, 2), (3, 4), (35, 36), (4097, 4608), (6076, 6144), (8192, 8192)] {
        assert_eq!(ArxCo::capacity(&p32, count), cap);
    }
    for (count, cap) in [(1, 1), (3, 3), (5, 5), (17, 18), (6076, 6144)] {
        assert_eq!(ArxCo::capacity(&p64, count), cap);
    }
    for count in 1..5000 {
        for p in [&p32, &p64] {
            let cap = ArxCo::capacity(p, count);
            assert!(cap >= count && cap.count_ones() <= 4 && (cap - count) * 8 <= count.max(8) && cap.is_multiple_of(64 / p.width));
        }
    }
    let layout = layout_for(&p32, 6, &[]);
    assert_eq!(layout.segments().len(), 2);
    assert!(ArxCo::in_layout(&p32, &layout, "arx", 6).is_ok());
    assert!(matches!(ArxCo::in_layout(&p32, &layout, "arx", 7), Err(ArxError::InstanceCount)));
}

/// One committed word changed in one instance (an output, a carry word, an AND value, an input
/// with the rest kept): the run is not accepted.
#[test]
fn a_changed_committed_bit_is_not_accepted() {
    // One part, then parts of 8 + 4 and of 4 + 1: the last instance is in the last part.
    for (width, n) in [(32, 8), (64, 4), (32, 12), (64, 5)] {
        let p = mini(width);
        let (layout, co, words) = setup(&p, n);
        let base: Vec<Vec<u64>> = inputs(p.width, n, 7 + n as u64).iter().map(|i| p.slot(i)).collect();
        // (instance, slot word, bit): an output, the first carry word, the AND's value, an input.
        let and_word = p.inputs + 3;
        for (inst, word, bit) in [(n - 1, co.output_word(2), 7), (1, p.inputs, 30), (2, and_word, 0), (0, 3, 12)] {
            let mut slots = base.clone();
            slots[inst][word] ^= 1 << bit;
            let mut changed = words.clone();
            co.write_slots(&layout, &mut changed, &slots);
            assert!(run(&co, &layout, &changed).is_err(), "w {width}: instance {inst} word {word} bit {bit}");
        }
    }
}

fn hidden(p: &ArxProgram, n: usize, words: &[u64], layout: &Layout, co: &ArxCo<'_>) -> Result<(), String> {
    let shapes = vec![co.hidden_shape(layout).mask_shape()];
    let mut rng = XofRng::from_seed([9; 32]);
    let _ = (p, n);
    for _ in 0..16 {
        let mut t = BinTranscript::new(b"arx-hidden");
        let mut zp = ZkSlabProver::commit_uniform(layout.clone(), words, &shapes, b"stmt", BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
            .map_err(|e| format!("{e:?}"))?;
        let proof = zp.run_hidden(co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
        let opening = match zp.open_uniform(&mut t) {
            Ok(o) => o,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("{e:?}")),
        };
        let mut t = BinTranscript::new(b"arx-hidden");
        let mut zv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t)
            .map_err(|e| format!("{e:?}"))?;
        zv.run_hidden(co, &proof, &mut t).map_err(|e| format!("{e:?}"))?;
        return zv.finish_uniform(&opening, &mut t).map_err(|e| format!("{e:?}"));
    }
    Err("general position retries exhausted".into())
}

#[test]
fn hidden_mode_proves_the_relation() {
    for (width, n) in [(32, 4), (64, 2), (32, 6), (64, 7)] {
        let p = mini(width);
        let (layout, co, words) = setup(&p, n);
        hidden(&p, n, &words, &layout, &co).unwrap();
        // An instance of the first part, then the last instance (of the last part).
        for i in [1, n - 1] {
            let mut words = words.clone();
            let at = co.word_position(&layout, i, co.output_word(0), 3);
            words[at / 64] ^= 1 << (at % 64);
            assert!(hidden(&p, n, &words, &layout, &co).is_err());
        }
    }
}

/// The transparent mode of the shared implementation sends what the transparent prover sends.
#[test]
fn plain_mode_matches_the_transparent_prover() {
    let p = mini(32);
    let (layout, co, words) = setup(&p, 8);
    let bits = Bits { layout: &layout, words: &words };
    let mut rng = XofRng::from_seed([1; 32]);
    let mut a = BinTranscript::new(b"arx-modes");
    let mut b = a.clone();
    let (pa, ca) = CoProver::prove(&co, &bits, &mut rng, &mut a).unwrap();
    let (pb, cb) = co.prove_in(&bits, &mut rng, &mut Tx::plain(&mut b)).unwrap();
    assert_eq!(pa, pb);
    assert_eq!(ca, cb);
    assert_eq!(pa.field_count(), Some(co.hidden_shape(&layout).sends));
}

const SHA256: &[u8] = include_bytes!("../../descriptors/sha256_compress.arxp");
const SHA512: &[u8] = include_bytes!("../../descriptors/sha512_compress.arxp");

const SHA256_H0: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const SHA512_H0: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

/// The emitted programs compute FIPS 180-4's compression of the one-block "abc" message
/// (Lean: `Sha256Arx.prog_eval`, `Sha512Arx.prog_eval`).
#[test]
fn emitted_sha2_programs_hash_abc() {
    let p = ArxProgram::from_bytes(SHA256).unwrap();
    assert_eq!((p.width, p.inputs, p.advice_words(), p.outputs.len()), (32, 24, 728, 8));
    let mut inp = SHA256_H0.to_vec();
    inp.extend([0x61626380u64]);
    inp.extend([0u64; 14]);
    inp.push(0x18);
    assert_eq!(
        p.outputs_of(&inp),
        [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
    );
    let p = ArxProgram::from_bytes(SHA512).unwrap();
    assert_eq!((p.width, p.inputs, p.advice_words(), p.outputs.len()), (64, 24, 920, 8));
    let mut inp = SHA512_H0.to_vec();
    inp.push(0x6162638000000000);
    inp.extend([0u64; 14]);
    inp.push(0x18);
    assert_eq!(
        p.outputs_of(&inp),
        [
            0xddaf35a193617aba, 0xcc417349ae204131, 0x12e6fa4e89a97ea2, 0x0a9eeee64b55d39a,
            0x2192992a274fc1a8, 0x36ba3c23a3feebbd, 0x454d4423643ce80e, 0x2a9ac94fa54ca49f,
        ]
    );
}

fn sha_batch(bytes: &[u8], n: usize, seed: u64) -> (ArxProgram, Layout, Vec<u64>) {
    let p = ArxProgram::from_bytes(bytes).unwrap();
    let layout = layout_for(&p, n, &[]);
    let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
    let mut rng = dsig_field::rng::SplitMix64::new(seed);
    let ins: Vec<Vec<u64>> = (0..n).map(|_| (0..p.inputs).map(|_| rng.next_u64() & mask(p.width)).collect()).collect();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &ins, &mut words);
    (p, layout, words)
}

/// Batches of SHA-256 and SHA-512 compressions on random chaining values and blocks prove and
/// verify, in both modes, and a changed digest bit, input bit (both in sub-slot B for SHA-256) or
/// carry bit (the first advice word, in sub-slot A) in one of them is not accepted.
#[test]
fn sha2_compression_batches_prove() {
    for (bytes, n) in [(SHA256, 2), (SHA256, 64), (SHA512, 1), (SHA512, 16), (SHA256, 6), (SHA512, 3)] {
        let (p, layout, words) = sha_batch(bytes, n, 11);
        let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
        let t = std::time::Instant::now();
        let size = run(&co, &layout, &words).unwrap();
        eprintln!("arx sha{} x{n}: proof {size} B, prove+verify {:.1} ms", p.width * 8, t.elapsed().as_secs_f64() * 1e3);
        hidden(&p, n, &words, &layout, &co).unwrap();
        for (i, word, b) in [(n - 1, co.output_word(7), 1), (0, 3, 9), (n / 2, p.inputs, 4)] {
            let at = co.word_position(&layout, i, word, b);
            let mut changed = words.clone();
            changed[at / 64] ^= 1 << (at % 64);
            assert!(run(&co, &layout, &changed).is_err(), "instance {i} word {word} bit {b}");
        }
    }
}

const BLAKE3: &[u8] = include_bytes!("../../descriptors/blake3_compress.arxp");

/// The emitted BLAKE3 program (Lean `Blake3Arx.prog_eval`) gives BLAKE3 of the empty input as
/// the root compression of one empty chunk, and batches of compressions prove.
#[test]
fn emitted_blake3_program_hashes_and_proves() {
    let p = ArxProgram::from_bytes(BLAKE3).unwrap();
    assert_eq!((p.width, p.inputs, p.advice_words(), p.outputs.len()), (32, 28, 336, 16));
    let mut inp = SHA256_H0.to_vec();
    inp.extend([0u64; 16 + 3]);
    inp.push(1 | 2 | 8);
    assert_eq!(
        p.outputs_of(&inp)[..8],
        [0xb94913af, 0xa6a1f9f5, 0xea4d40a0, 0x49c9dc36, 0xc925cb9b, 0xb712c1ad, 0xca939acc, 0x62321fe4]
    );
    for n in [2, 64] {
        let (p, layout, words) = sha_batch(BLAKE3, n, 21);
        let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
        let t = std::time::Instant::now();
        let size = run(&co, &layout, &words).unwrap();
        eprintln!("arx blake3 x{n}: proof {size} B, prove+verify {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
        hidden(&p, n, &words, &layout, &co).unwrap();
    }
}

/// A 64-bit program with products: inputs `x y` (0, 1); `lo hi = x * y` (2, 3); `s = lo + hi` (4);
/// `copy s` (5); `lo2 hi2 = s * x` (6, 7).
fn products() -> ArxProgram {
    let mut e = Enc::new(64, 2);
    e.mul(0, 1); // 2, 3
    e.add(2, 3); // 4
    e.copy(4); // 5
    e.mul(5, 0); // 6, 7
    ArxProgram::from_bytes(&e.finish(&[3, 6, 7, 4])).expect("a well-formed program")
}

#[test]
fn product_ops_parse_only_in_pairs_of_committed_words() {
    let p = products();
    let x: u64 = 0xfedc_ba98_7654_3210;
    let y: u64 = 0x0123_4567_89ab_cdef;
    let lo = x.wrapping_mul(y);
    let hi = ((x as u128 * y as u128) >> 64) as u64;
    let s = lo.wrapping_add(hi);
    let p2 = s as u128 * x as u128;
    assert_eq!(p.outputs_of(&[x, y]), vec![hi, p2 as u64, (p2 >> 64) as u64, s]);
    // Slot words: x y | lo hi carries(lo + hi) s lo2 hi2 | outputs.
    assert_eq!(p.mul_pairs(), vec![[0, 1, 2, 3], [5, 0, 6, 7]]);
    // A mul without its mulhi, a product of an affine register, a 32-bit product.
    let mut e = Enc::new(64, 2);
    e.0.push(4);
    e.u32(0);
    e.u32(1);
    e.1 += 1;
    assert!(ArxProgram::from_bytes(&e.finish(&[2])).is_err());
    let mut e = Enc::new(64, 2);
    e.add(0, 1);
    e.mul(2, 0);
    assert!(ArxProgram::from_bytes(&e.finish(&[3])).is_err());
    let mut e = Enc::new(32, 2);
    e.mul(0, 1);
    assert!(ArxProgram::from_bytes(&e.finish(&[2])).is_err());
}

/// `ArxCo` and the multiplier over one segment, transparently; `Err` when either refuses.
fn run_products(p: &ArxProgram, n: usize, change: Option<(usize, usize)>) -> Result<(), String> {
    use crate::intmul::{IntMulCo, MulShape};
    // A program with products keeps its slot in one segment, so the multiplier's rows name words
    // of segment "arx".
    assert_eq!(p.sub_slots().1, None);
    let layout = layout_for(p, n, &[("mask", MulShape::WORD.mask_segment_vars())]);
    let co = ArxCo::in_layout(p, &layout, "arx", n).unwrap();
    let (seg, template, stride, count) = co.mul_templates().pop().expect("a product program");
    assert_eq!((seg, count), (co.parts[0].seg, n));
    let mul = IntMulCo::strided(&layout, "arx", "mask", MulShape::WORD.into(), template, 0, stride, count)
        .map_err(|e| format!("{e:?}"))?;
    let mut rng = dsig_field::rng::SplitMix64::new(91);
    let ins: Vec<Vec<u64>> = (0..n).map(|_| vec![rng.next_u64(), rng.next_u64()]).collect();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &ins, &mut words);
    if let Some((i, word)) = change {
        let base = layout.word_range(co.parts[0].seg).start + i * (1 << (p.sub_slots().0 - 6));
        words[base + word] ^= 1 << 17;
    }
    let mut xr = XofRng::from_seed([6; 32]);
    mul.fill_mask(&layout, &mut words, &mut xr);
    let mut tp = BinTranscript::new(b"arx-products");
    let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp).unwrap();
    let ap = sp.run(&co, &mut xr, &mut tp).map_err(|e| format!("{e:?}"))?;
    let mp = sp.run(&mul, &mut xr, &mut tp).map_err(|e| format!("{e:?}"))?;
    let opening = sp.open(&mut tp).unwrap();
    let mut tv = BinTranscript::new(b"arx-products");
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv).unwrap();
    sv.run(&co, &ap, &mut tv).map_err(|e| format!("{e:?}"))?;
    sv.run(&mul, &mp, &mut tv).map_err(|e| format!("{e:?}"))?;
    sv.finish(&opening, &mut tv).map_err(|e| format!("{e:?}"))
}

#[test]
fn products_prove_with_the_multiplier_on_the_same_segment() {
    let p = products();
    run_products(&p, 8, None).expect("honest slots and rows verify");
    // A changed product word (instance 3's `lo`, slot word 2) is refused by the multiplier; a
    // changed copy word (instance 5's slot word 5) by ArxCo's copy relation and the multiplier.
    assert!(run_products(&p, 8, Some((3, 2))).is_err());
    assert!(run_products(&p, 8, Some((5, 5))).is_err());
}

/// The emitted hash programs' slots split into the two sub-slots the layout commits, and every
/// committed bit of every instance has its own table position inside the coprocessor's segments.
#[test]
fn sub_slots_place_every_slot_bit_once() {
    for (bytes, split, n) in [(BLAKE3, (13, Some(12)), 4), (SHA256, (14, Some(13)), 2), (SHA512, (16, None), 2)] {
        let p = ArxProgram::from_bytes(bytes).unwrap();
        assert_eq!(p.sub_slots(), split);
        let layout = layout_for(&p, n, &[]);
        let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
        let segs: Vec<std::ops::Range<usize>> = [Some(co.parts[0].seg), co.parts[0].seg_b]
            .into_iter()
            .flatten()
            .map(|s| layout.position(s, 0)..layout.position(s, 0) + (1 << layout.segment(s).vars))
            .collect();
        // The ports of a split slot are all in sub-slot B.
        if let Some(seg_b) = co.parts[0].seg_b {
            let b_range = layout.position(seg_b, 0)..layout.position(seg_b, 0) + (1 << layout.segment(seg_b).vars);
            for k in (0..p.inputs).chain((0..p.outputs.len()).map(|q| co.output_word(q))) {
                assert!(b_range.contains(&co.word_position(&layout, n - 1, k, 0)), "port word {k}");
            }
            assert!(!b_range.contains(&co.word_position(&layout, 0, p.inputs, 0)), "the first advice word is in A");
        }
        let mut seen = std::collections::HashSet::new();
        for i in 0..n {
            for k in 0..p.slot_words() {
                for b in [0, p.width - 1] {
                    let at = co.word_position(&layout, i, k, b);
                    assert!(segs.iter().any(|r| r.contains(&at)));
                    assert!(seen.insert(at), "instance {i} word {k} bit {b}");
                }
            }
        }
        // The word point at a Boolean point is the word's position.
        let lw = p.width.trailing_zeros() as usize;
        let (i, k, b) = (n - 1, co.output_word(0), 5);
        let bit_point: Vec<BinExt> = (0..lw).map(|j| BinExt::from_bit((b >> j) & 1 == 1)).collect();
        let inst_point: Vec<BinExt> = (0..n.trailing_zeros() as usize).map(|j| BinExt::from_bit((i >> j) & 1 == 1)).collect();
        let z = co.word_point(&layout, k, &bit_point, &inst_point);
        let at = co.word_position(&layout, i, k, b);
        let expect: Vec<BinExt> = (0..layout.bit_vars()).map(|j| BinExt::from_bit((at >> j) & 1 == 1)).collect();
        assert_eq!(z, expect);
    }
    assert_eq!(products().sub_slots(), (products().slot_vars(), None));
}

/// A run opened without the claim batch ([`SlabProver::open_direct`]).
fn run_direct(co: &ArxCo<'_>, layout: &Layout, words: &[u64]) -> Result<(), String> {
    let mut rng = XofRng::from_seed([5; 32]);
    let mut tp = BinTranscript::new(b"arx-direct");
    let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp).unwrap();
    let proof = sp.run(co, &mut rng, &mut tp).map_err(|e| format!("{e:?}"))?;
    let opening = sp.open_direct(&mut tp).map_err(|e| format!("{e:?}"))?;
    assert!(opening.batch.is_none());
    let mut tv = BinTranscript::new(b"arx-direct");
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv).unwrap();
    sv.run(co, &proof, &mut tv).map_err(|e| format!("{e:?}"))?;
    // The batched check does not accept a direct opening of two claims or more (one claim per
    // sub-slot and part; a single claim's direct opening is its batched one).
    if co.parts.len() * (1 + co.program.sub_slots().1.is_some() as usize) >= 2 {
        let mut tb = BinTranscript::new(b"arx-direct");
        let mut sb = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tb).unwrap();
        sb.run(co, &proof, &mut tb).map_err(|e| format!("{e:?}"))?;
        assert!(sb.finish(&opening, &mut tb).is_err());
    }
    sv.finish_direct(&opening, &mut tv).map_err(|e| format!("{e:?}"))
}

/// The opening without the claim batch accepts honest batches (one part and several, split and
/// unsplit slots) and not a batch with a changed committed bit.
#[test]
fn the_direct_opening_proves_the_batch() {
    for (width, n) in [(32, 8), (64, 4), (32, 12), (64, 5)] {
        let p = mini(width);
        let (layout, co, words) = setup(&p, n);
        run_direct(&co, &layout, &words).unwrap_or_else(|e| panic!("w {width} n {n}: {e}"));
        let at = co.word_position(&layout, n - 1, co.output_word(1), 2);
        let mut changed = words.clone();
        changed[at / 64] ^= 1 << (at % 64);
        assert!(run_direct(&co, &layout, &changed).is_err(), "w {width} n {n}");
    }
    let (p, layout, words) = sha_batch(SHA256, 8, 3);
    let co = ArxCo::in_layout(&p, &layout, "arx", 8).unwrap();
    run_direct(&co, &layout, &words).unwrap();
}

/// The `A`, `B` operand words of [`ArxProgram::operands`], one instance at a time: the reference.
fn operand_tables_by_slot(co: &ArxCo<'_>, instances: usize, seg_a: &[u64], seg_b: &[u64]) -> [Vec<u64>; 2] {
    let p = co.program;
    let kp = 1usize << p.k_vars();
    let per = p.per_word();
    let groups = instances / per;
    let mut out: [Vec<u64>; 2] = core::array::from_fn(|_| vec![0u64; kp * groups]);
    let mut ops = vec![[0u64; 3]; p.constraints()];
    for g in 0..groups {
        for h in 0..per {
            p.operands(&co.read_slot(seg_a, seg_b, g * per + h), &mut ops);
            for (k, o) in ops.iter().enumerate() {
                for side in 0..2 {
                    out[side][g * kp + k] |= o[side] << (h * p.width);
                }
            }
        }
    }
    out
}

/// Segments of arbitrary bits (not runs of the program): zeros, ones, sparse and random words.
fn arbitrary_words(n: usize, rng: &mut dsig_field::rng::SplitMix64) -> Vec<u64> {
    (0..n)
        .map(|_| match rng.next_u64() % 6 {
            0 => 0,
            1 => u64::MAX,
            2 => 1u64 << (rng.next_u64() % 64),
            _ => rng.next_u64(),
        })
        .collect()
}

/// The lane kernel computes the reference's operand words on arbitrary segments, for every
/// emitted program and the test programs, at group counts below, at and above the lane count.
#[test]
fn the_lane_kernel_computes_the_operand_words() {
    let programs = [mini(32), mini(64), rv(32), rv(64), products(), ArxProgram::from_bytes(BLAKE3).unwrap(), ArxProgram::from_bytes(SHA256).unwrap(), ArxProgram::from_bytes(SHA512).unwrap()];
    let mut rng = dsig_field::rng::SplitMix64::new(29);
    for p in &programs {
        let (sa, sb) = p.sub_slots();
        for log_n in [1usize, 2, 4, 5] {
            let n = 1usize << log_n;
            if n < p.per_word() {
                continue;
            }
            let co = ArxCo::new(p, &[(SegId(0), sb.map(|_| SegId(1)))], n).unwrap();
            let seg_a = arbitrary_words(((n << sa) / 64).max(1), &mut rng);
            let seg_b = sb.map_or_else(Vec::new, |sb| arbitrary_words(((n << sb) / 64).max(1), &mut rng));
            let [a, b] = co.operand_tables(n, &seg_a, &seg_b);
            assert_eq!([a.to_vec(), b.to_vec()], operand_tables_by_slot(&co, n, &seg_a, &seg_b), "w {} n {n}", p.width);
        }
    }
}

/// Inside a GPU scope a part of at least `SKIP_GPU_MIN_ROWS` rows evaluates its operand words on
/// the device from its sub-slot segments (`arx_operands.comp`): the proof and the claims are the
/// CPU prover's, for both widths, one and two sub-slots, products, and arbitrary segment bits.
#[cfg(feature = "vulkan")]
#[test]
fn the_device_operand_rows_give_the_cpu_proof() {
    use crate::gpu::{GpuService, SKIP_GPU_MIN_ROWS, try_with_gpu};
    let service = GpuService::start().expect("a Vulkan device for the GPU prover");
    let programs = [mini(32), rv(64), products(), ArxProgram::from_bytes(SHA256).unwrap(), ArxProgram::from_bytes(SHA512).unwrap()];
    let mut rng = dsig_field::rng::SplitMix64::new(37);
    for p in &programs {
        let kp = 1usize << p.k_vars();
        let n = (2 * SKIP_GPU_MIN_ROWS * p.per_word() / kp).next_power_of_two().max(p.per_word());
        let layout = layout_for(p, n, &[]);
        let co = ArxCo::in_layout(p, &layout, "arx", n).unwrap();
        let words = arbitrary_words(layout.words(), &mut rng);
        let prove = || {
            let mut tp = BinTranscript::new(b"arx-gpu-operands");
            let mut tx = Tx::plain(&mut tp);
            let (proof, claims) = co.prove_in(&Bits { layout: &layout, words: &words }, &mut XofRng::from_seed([3; 32]), &mut tx).unwrap();
            (proof, claims, tp.challenge_ext())
        };
        let slots = lanes::Rows::new(p).device_program(kp, usize::MAX).expect("a program")[4];
        println!("w {} kp {kp} n {n}: {} ops in {slots} register slots", p.width, p.ops.len());
        let cpu = prove();
        let (gpu, stats) = try_with_gpu(&service.client(), prove).expect("a GPU scope");
        assert_eq!(stats.skip_regions, 1, "w {} n {n}: the part ran on the GPU", p.width);
        assert!(cpu == gpu, "w {} n {n}: the GPU prover's proof and claims are the CPU prover's", p.width);
    }
}

/// Every op kind the device run has (add, addc, lin, andx, sub, ltu, andc, sar, copy) and every
/// term form (id, rotr, shr, shl, shifts 0 and `w - 1`, a rotation by 0, which is the identity),
/// with an output that is an input, and a last op nothing reads: inputs `a b c d x` (0..5).
#[cfg(feature = "vulkan")]
fn every_kind(width: u32) -> ArxProgram {
    let w = width as usize;
    let mut e = Enc::new(width, 5);
    e.add(0, 1); // 5
    e.addc(1, u64::MAX >> (64 - w)); // 6: + all ones
    e.lin(1, &[(0, 1, 1), (1, 1, w as u8 - 1), (2, 2, 0), (3, 2, w as u8 - 1), (4, 3, 0), (0, 3, w as u8 - 1), (1, 0, 0), (2, 1, 0)]); // 7
    e.andx(5, 6, 7); // 8
    e.sub(0, 1); // 9
    e.ltu(1, 0); // 10
    e.andc(9, 0xf0f0_f0f0_f0f0_f0f0 >> (64 - w)); // 11
    e.sar(9, 1); // 12
    e.sar(0, w - 1); // 13
    e.copy(8); // 14
    e.lin(0, &[(0, 0, 0)]); // 15: read by no op and no output
    ArxProgram::from_bytes(&e.finish(&[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0])).expect("a well-formed program")
}

/// `arx_run.comp` (the device run that writes a bank step's ARX slots and checks its outputs in place
/// of the witness check) writes the slots the lane run writes (`lanes::Rows::run` by way of
/// [`ArxCo::fill`]), word for word, on programs that between them use every op kind the device run
/// has (0-3, 5-8 and 10; 4 and 9 are the products, which have no device run) and every term form,
/// both widths, on edge inputs (zero, a single bit, the top bit, all ones, all ones but the top);
/// with every port word honest no instance fails. A port word changed at one instance fails that
/// instance and no other; a program whose op, or whose `lin` term, carries a kind the kernel does
/// not run fails every instance.
#[cfg(feature = "vulkan")]
#[test]
fn the_device_arx_run_writes_the_lane_slots_and_fails_exactly_the_wrong_instances() {
    use crate::gpu::GpuService;
    use crate::gpu::dsig_vulkan::service::{ServiceTable, arx_run};
    let service = GpuService::start().expect("a Vulkan device for the GPU prover");
    let client = service.client();
    let mut rng = dsig_field::rng::SplitMix64::new(41);
    for p in [every_kind(32), every_kind(64), mini(32), mini(64), rv(32), rv(64)] {
        let w = p.width;
        let m = mask(w);
        let n = ArxCo::capacity(&p, 40);
        let layout = layout_for(&p, n, &[]);
        let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
        let inputs: Vec<Vec<u64>> = (0..n)
            .map(|i| {
                (0..p.inputs)
                    .map(|k| match (i + k) % 7 {
                        0 => 0,
                        1 => 1u64 << (i % w),
                        2 => m,
                        3 => m >> 1,
                        4 => 1u64 << (w - 1),
                        _ => rng.next_u64() & m,
                    })
                    .collect()
            })
            .collect();
        let mut want = vec![0u64; layout.words()];
        co.fill(&layout, &inputs, &mut want);
        // The witness: each instance's inputs, its outputs, then one word that is not output 0 of
        // instance `t`.
        let n_out = p.outputs.len();
        let outs: Vec<u64> = inputs.iter().flat_map(|x| p.outputs_of(x)).collect();
        let mut witness: Vec<u64> = inputs.iter().flatten().copied().collect();
        let out_at = witness.len();
        witness.extend(&outs);
        let t = n / 3;
        witness.push(outs[t * n_out] ^ 1);
        let code = |word: usize| 2 * word as u32;
        let codes_in: Vec<u32> = (0..n * p.inputs).map(code).collect();
        let codes_out: Vec<u32> = (0..n * n_out).map(|q| code(out_at + q)).collect();
        let (program, parts) = co.device_run(&layout).expect("a program the kernel runs");
        let wit = ServiceTable::upload(&client, &witness, &[]).unwrap();
        let run = |program: &[u32], codes_out: &[u32]| -> (Vec<u64>, Vec<usize>) {
            let table = ServiceTable::upload(&client, &vec![0u64; layout.words()], &[]).unwrap();
            let (bits, _) = arx_run(&client, program, &wit, &codes_in, codes_out, &table, &parts, n, n).unwrap();
            let mut got = vec![0u64; layout.words()];
            table.download_into(0, &mut got).unwrap();
            (got, (0..n).filter(|&i| (bits[i / 32] >> (i % 32)) & 1 == 1).collect())
        };
        let (got, failed) = run(&program, &codes_out);
        assert!(got == want, "w {w}, {} ops: the device's slots are the lane run's", p.ops.len());
        assert_eq!(failed, Vec::<usize>::new(), "w {w}: every port word honest");
        let mut changed = codes_out.clone();
        changed[t * n_out] = code(witness.len() - 1);
        assert_eq!(run(&program, &changed).1, vec![t], "w {w}: one changed port word fails its instance alone");
        let all: Vec<usize> = (0..n).collect();
        // The last op and the first `lin` term carry kind 4: the failures come from the kind itself,
        // not from the outputs (in `every_kind` nothing reads the last op).
        let ops_at = program[14] as usize;
        let last = ops_at + 10 * (p.ops.len() - 1);
        let mut unnamed = program.clone();
        unnamed[last] = (unnamed[last] & !0xff) | 4;
        assert_eq!(run(&unnamed, &codes_out).1, all, "w {w}: an op of kind 4 fails every instance");
        let lin = (0..p.ops.len()).find(|&o| program[ops_at + 10 * o] & 0xff == 2);
        if let Some(o) = lin {
            let first = program[ops_at + 10 * o + 2] as usize;
            let tr = program[15] as usize + 4 * first;
            let mut unnamed = program.clone();
            unnamed[tr] = (4 << 24) | (unnamed[tr] & 0x00ff_ffff);
            assert_eq!(run(&unnamed, &codes_out).1, all, "w {w}: a term of kind 4 fails every instance");
        }
    }
}

/// The block-ordered fold is the sum of the slots weighed by `eq(r, .)`.
#[test]
fn the_fold_is_the_weighed_sum_of_the_slots() {
    let p = mini(32);
    let co = ArxCo::new(&p, &[(SegId(0), None)], 2).unwrap();
    let mut rng = dsig_field::rng::SplitMix64::new(31);
    for (sv, log_n) in [(6usize, 0usize), (6, 3), (7, 6), (8, 7), (6, 9)] {
        let n = 1usize << log_n;
        let seg = arbitrary_words((n << sv) / 64, &mut rng);
        let r: Vec<BinExt> = (0..log_n).map(|_| BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64::new(rng.next_u64())))).collect();
        let eq = eq_table(&r);
        let by_def: Vec<BinExt> = (0..1usize << sv)
            .map(|pos| {
                (0..n).fold(BinExt::ZERO, |acc, i| {
                    let bit = (i << sv) | pos;
                    if (seg[bit / 64] >> (bit % 64)) & 1 == 1 { acc ^ eq[i] } else { acc }
                })
            })
            .collect();
        assert_eq!(co.fold_instances(&seg, sv, &r), by_def, "sv {sv} n {n}");
    }
}

/// The lane run writes the slots of [`ArxProgram::slot`], for every program and part shape.
#[test]
fn the_lane_run_writes_the_honest_slots() {
    let programs = [mini(32), mini(64), rv(32), rv(64), products(), ArxProgram::from_bytes(BLAKE3).unwrap(), ArxProgram::from_bytes(SHA256).unwrap(), ArxProgram::from_bytes(SHA512).unwrap()];
    let mut rng = dsig_field::rng::SplitMix64::new(37);
    for p in &programs {
        for count in [2usize, 6, 18, 40] {
            if !p.mul_pairs().is_empty() && !count.is_power_of_two() {
                continue;
            }
            let n = ArxCo::capacity(p, count);
            let layout = layout_for(p, n, &[]);
            let co = ArxCo::in_layout(p, &layout, "arx", n).unwrap();
            let ins: Vec<Vec<u64>> = (0..n)
                .map(|_| (0..p.inputs).map(|_| match rng.next_u64() % 4 { 0 => 0, 1 => u64::MAX, _ => rng.next_u64() } & mask(p.width)).collect())
                .collect();
            let mut by_lanes: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
            let mut by_slot = by_lanes.clone();
            co.fill(&layout, &ins, &mut by_lanes);
            let slots: Vec<Vec<u64>> = ins.iter().map(|x| p.slot(x)).collect();
            co.write_slots(&layout, &mut by_slot, &slots);
            assert_eq!(by_lanes, by_slot, "w {} n {n}", p.width);
        }
    }
}

/// The positions sum-check sends what the generic sum-check sends on the zero-extended tables.
#[test]
fn the_positions_sumcheck_is_the_generic_one_on_padded_tables() {
    let mut rng = dsig_field::rng::SplitMix64::new(41);
    let mut ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64::new(rng.next_u64())));
    for (vars, sizes) in [(0usize, vec![0usize]), (1, vec![1, 0]), (5, vec![5, 5, 3, 3]), (9, vec![9, 9, 6, 6]), (7, vec![7, 0, 2])] {
        let products: Vec<[Vec<BinExt>; 2]> = sizes.iter().map(|&v| [(0..1 << v).map(|_| ext()).collect(), (0..1 << v).map(|_| ext()).collect()]).collect();
        let challenges: Vec<BinExt> = (0..vars).map(|_| ext()).collect();
        let mut sent = Vec::new();
        let mut k = 0;
        let point = positions_sumcheck(products.clone(), vars, |m| {
            sent.push(m.to_vec());
            k += 1;
            challenges[k - 1]
        });
        let padded: Vec<Vec<BinExt>> = products
            .iter()
            .flat_map(|pair| pair.iter().map(|t| {
                let mut t = t.clone();
                t.resize(1 << vars, BinExt::ZERO);
                t
            }))
            .collect();
        let mut generic = Vec::new();
        let mut k = 0;
        let (gpoint, _) = dsig_field::sumcheck::prove_multivariate_with(
            padded,
            2,
            |t| t.chunks_exact(2).fold(BinExt::ZERO, |acc, pair| acc + pair[0] * pair[1]),
            |m| {
                generic.push(m.to_vec());
                k += 1;
                challenges[k - 1]
            },
        );
        assert_eq!((sent, point), (generic, gpoint), "{vars} variables, tables {sizes:?}");
    }
}

/// Where the second table of each product is bits, the rounds read off the bits are the generic ones, and so are the values at the end.
#[test]
fn the_positions_sumcheck_on_bits_is_the_one_on_their_table() {
    let mut rng = dsig_field::rng::SplitMix64::new(43);
    for (vars, sizes) in [(6usize, vec![6usize]), (9, vec![9, 6]), (15, vec![15, 8])] {
        let mut words = |n: usize| -> Vec<u64> { (0..n).map(|_| rng.next_u64()).collect() };
        let mut ext = |n: usize| -> Vec<BinExt> { words(5 * n).chunks(5).map(|c| BinExt(core::array::from_fn(|i| dsig_binfield::GF2_64::new(c[i])))).collect() };
        let weights: Vec<Vec<BinExt>> = sizes.iter().map(|&v| ext(1 << v)).collect();
        let challenges = ext(vars);
        // Some words that are zero, and some weights.
        let bits: Vec<Vec<u64>> = sizes.iter().map(|&v| words(1 << (v - 6)).into_iter().enumerate().map(|(i, x)| if i % 5 == 3 { 0 } else { x }).collect()).collect();
        let tables: Vec<Vec<BinExt>> =
            bits.iter().map(|b| (0..64 * b.len()).map(|i| if b[i / 64] >> (i % 64) & 1 == 1 { BinExt::ONE } else { BinExt::ZERO }).collect()).collect();
        let answers = |sent: &mut Vec<Vec<BinExt>>, m: &[BinExt]| {
            sent.push(m.to_vec());
            challenges[sent.len() - 1]
        };
        let (mut on_bits, mut on_tables) = (Vec::new(), Vec::new());
        let (point, at) =
            positions_on_bits(weights.iter().cloned().zip(bits.iter().map(Vec::as_slice)).collect(), vars, |m| answers(&mut on_bits, m));
        let same = positions_sumcheck(weights.iter().cloned().zip(tables.iter().cloned()).map(|(w, x)| [w, x]).collect(), vars, |m| answers(&mut on_tables, m));
        assert_eq!((on_bits, &point), (on_tables, &same), "{vars} variables, tables {sizes:?}");
        for ((x, &v), at) in tables.iter().zip(&sizes).zip(at) {
            assert_eq!(at, dot(x, &eq_table(&point[..v])));
        }
    }
}
