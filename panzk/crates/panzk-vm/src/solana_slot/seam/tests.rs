// SPDX-License-Identifier: AGPL-3.0-or-later
use std::time::Instant;

use super::*;
use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitTransparentProof, begin_slab_circuit_transparent, prove_slab_circuit_transparent,
    verify_slab_circuit_transparent_with_claims,
};

const TARGET: BinTarget = BinTarget::Everyday80;
const DEST: Destination = Destination::Offchain;
const CONTEXT: &[u8] = b"seam-test";

/// `words` words with the one row `w0 & w1 = w2`, `w2` public: every other word is free.
fn circuit(words: u32) -> LoadedSlabCircuit {
    let mut b = b"SLBC".to_vec();
    for v in [1, words, 1, 1, 0, 0, 0, 2] {
        b.extend(u32::to_le_bytes(v));
    }
    for w in 0..3u32 {
        b.extend(0u64.to_le_bytes());
        b.extend(1u32.to_le_bytes());
        b.extend(w.to_le_bytes());
        b.extend([0, 0]);
    }
    LoadedSlabCircuit::from_slbc_bytes(&b).unwrap()
}

/// Regions and picks a test may change.
#[derive(Clone)]
struct Step {
    words: usize,
    added: usize,
    add: Vec<RecordWindow>,
    read: Vec<RecordWindow>,
    picks: Vec<Pick>,
}

/// A bank step's record arrays: 50 words of every 64 from `head`, 256 of every 256 from `lat`.
fn arrays(head: usize, lat: usize) -> Vec<RecordWindow> {
    vec![RecordWindow { base: head, stride: 64, len: 50 }, RecordWindow { base: lat, stride: 256, len: 256 }]
}

struct Span {
    steps: Vec<Step>,
    witness: Vec<Vec<u64>>,
}

fn pick(back: usize, index: usize) -> Pick {
    Pick { back, index }
}

fn seam_steps(steps: &[Step]) -> Vec<SeamStep<'_>> {
    steps.iter().map(|s| SeamStep { added: s.added, add: &s.add, read: &s.read, picks: &s.picks }).collect()
}

/// Random words, with every READ record its source.
fn fill(steps: Vec<Step>) -> Span {
    let mut rng = XofRng::from_seed([7; 32]);
    let mut witness: Vec<Vec<u64>> = Vec::new();
    for (t, s) in steps.iter().enumerate() {
        let mut w: Vec<u64> = (0..s.words).map(|_| rng.next_u64()).collect();
        w[2] = w[0] & w[1];
        for (j, p) in s.picks.iter().enumerate() {
            for (a, b) in steps[t - p.back].add.iter().zip(&s.read) {
                let (src, dst) = (a.base + a.stride * p.index, b.base + b.stride * j);
                w[dst..dst + b.len].copy_from_slice(&witness[t - p.back][src..src + a.len]);
            }
        }
        witness.push(w);
    }
    Span { steps, witness }
}

/// Three steps of tables of 2^12, 2^13 and 2^11 words: neighbours read together, a record read twice
/// and out of order, records read two steps back; arrays off their strides' alignment and one step
/// whose ADDED heads are packed at another stride.
fn span() -> Span {
    let packed = vec![RecordWindow { base: 3000, stride: 51, len: 50 }, RecordWindow { base: 4097, stride: 256, len: 256 }];
    fill(vec![
        Step { words: 3500, added: 9, add: arrays(128, 1024), read: vec![], picks: vec![] },
        Step { words: 6000, added: 7, add: packed, read: arrays(67, 512), picks: vec![pick(1, 4), pick(1, 5), pick(1, 6), pick(1, 0), pick(1, 4)] },
        Step { words: 1700, added: 1, add: arrays(1500, 1200), read: arrays(41, 300), picks: vec![pick(2, 5), pick(1, 5), pick(1, 6)] },
    ])
}

struct Proved {
    circuits: Vec<LoadedSlabCircuit>,
    pub_io: Vec<Vec<u64>>,
    seam: SeamProof,
    proofs: Vec<SlabCircuitTransparentProof>,
}

/// Prove the span on its words, whether or not the records match.
fn prove(span: &Span) -> Proved {
    let circuits: Vec<_> = span.steps.iter().map(|s| circuit(s.words as u32)).collect();
    let pub_io: Vec<_> = span.witness.iter().map(|w| vec![w[2]]).collect();
    let mut rng = XofRng::from_seed([8; 32]);
    let pending: Vec<_> = circuits
        .iter()
        .zip(&pub_io)
        .zip(&span.witness)
        .map(|((c, io), w)| begin_slab_circuit_transparent(c, io, w, CONTEXT, TARGET, DEST, &mut rng).unwrap())
        .collect();
    let steps = seam_steps(&span.steps);
    let tables: Vec<_> = pending.iter().map(|p| SeamTable { commitment: p.commitment(), table: p.table() }).collect();
    let words: Vec<_> = pending.iter().map(|p| p.words()).collect();
    let bs = bands(&steps, &tables.iter().map(|t| t.table).collect::<Vec<_>>()).unwrap();
    let (seam, claims) = prove_unchecked(&steps, &tables, &words, &bs);
    let proofs = pending.into_iter().zip(&claims).map(|(p, c)| p.finish(Some(c)).unwrap()).collect();
    Proved { circuits, pub_io, seam, proofs }
}

fn verify_steps(steps: &[Step], p: &Proved) -> Result<Vec<ExtraClaims>, String> {
    let placed: Vec<_> = p.circuits.iter().map(|c| c.transparent_table(TARGET, DEST).unwrap()).collect();
    let tables: Vec<_> = p.proofs.iter().zip(&placed).map(|(p, table)| SeamTable { commitment: &p.opening.commitment, table }).collect();
    verify_seam(&seam_steps(steps), &tables, &p.seam)
}

fn verify_banks(p: &Proved, claims: &[ExtraClaims]) -> Result<(), String> {
    for (t, c) in p.circuits.iter().enumerate() {
        verify_slab_circuit_transparent_with_claims(c, &p.pub_io[t], CONTEXT, TARGET, DEST, &p.proofs[t], Some(&claims[t]))
            .map_err(|e| format!("bank {t}: {e:?}"))?;
    }
    Ok(())
}

#[test]
fn a_span_whose_read_records_are_its_picks_verifies() {
    let span = span();
    let p = prove(&span);
    verify_banks(&p, &verify_steps(&span.steps, &p).unwrap()).unwrap();
    let bytes = p.seam.to_bytes();
    assert_eq!(SeamProof::from_bytes(&bytes).as_ref(), Some(&p.seam));
    assert!(SeamProof::from_bytes(&bytes[..bytes.len() - 8]).is_none());
    // The checking prover makes the same proof, and refuses another word.
    let mut other = Span { steps: span.steps.clone(), witness: span.witness.clone() };
    let check = |s: &Span| {
        let circuits: Vec<_> = s.steps.iter().map(|s| circuit(s.words as u32)).collect();
        let mut rng = XofRng::from_seed([8; 32]);
        let pending: Vec<_> = circuits
            .iter()
            .zip(&s.witness)
            .map(|(c, w)| begin_slab_circuit_transparent(c, &[w[2]], w, CONTEXT, TARGET, DEST, &mut rng).unwrap())
            .collect();
        prove_seam(&seam_steps(&s.steps), &pending).map(|(p, _)| p)
    };
    assert_eq!(check(&other), Ok(p.seam));
    other.witness[2][300 + 256 * 2 + 255] ^= 1;
    assert!(check(&other).unwrap_err().contains("record 2 of step 2 is not record 6 of step 1"));
}

/// One bit of the last word of a READ record, or of its source.
#[test]
fn a_read_record_that_differs_in_one_bit_does_not_verify() {
    for (t, word) in [(2, 300 + 3 * 256 - 1), (2, 41 + 64 * 2 + 49), (1, 4097 + 7 * 256 - 1), (1, 3000 + 51 * 5), (0, 128 + 64 * 5 + 49), (1, 67)] {
        let mut s = span();
        s.witness[t][word] ^= 1 << 63;
        let p = prove(&s);
        assert!(verify_steps(&s.steps, &p).unwrap_err().contains("do not add to zero"), "step {t}, word {word}");
    }
    // The words between a head and the next one are the step's own.
    let mut s = span();
    s.witness[1][67 + 64 + 50] ^= 1;
    s.witness[0][128 + 64 * 5 + 63] ^= 1;
    let p = prove(&s);
    verify_banks(&p, &verify_steps(&s.steps, &p).unwrap()).unwrap();
}

/// A prover that states its own false sums so that they add to zero is caught by a sum-check, and one
/// that also fits its last value, by the bank proof's opening.
#[test]
fn sums_made_to_add_to_zero_do_not_verify() {
    let mut s = span();
    s.witness[2][41] ^= 1;
    let mut p = prove(&s);
    let off = p.seam.sums.iter().fold(BinExt::ZERO, |a, &b| a ^ b);
    assert!(off != BinExt::ZERO);
    p.seam.sums[0] ^= off;
    assert!(verify_steps(&s.steps, &p).unwrap_err().contains("step 0: Final"));

    // The sum-check ends at `W(rho) value`: choose the value that makes the verifier's check hold.
    let placed: Vec<_> = p.circuits.iter().map(|c| c.transparent_table(TARGET, DEST).unwrap()).collect();
    let tables: Vec<_> = p.proofs.iter().zip(&placed).map(|(p, table)| SeamTable { commitment: &p.opening.commitment, table }).collect();
    let steps = seam_steps(&s.steps);
    let bs = bands(&steps, &placed.iter().collect::<Vec<_>>()).unwrap();
    let (mut t, r) = bind(&steps, &tables);
    let (lift, pow) = powers(&bs, r);
    t.absorb_ext(b"sums", &p.seam.sums);
    let (block, b0) = bs[0].as_ref().unwrap();
    let mut end = None;
    let _ = verify_sum(block.vars, p.seam.sums[0], &p.seam.tables[0], |rho| {
        let w = weight_at(b0, rho, r, lift, &pow);
        end = Some((rho.to_vec(), w));
        w
    }, &mut t);
    let (rho, w) = end.unwrap();
    let mut claim = p.seam.sums[0];
    for (msg, x) in p.seam.tables[0].rounds.iter().zip(&rho) {
        claim = dsig_field::sumcheck::reduce_round(claim, msg, 2, *x).unwrap();
    }
    p.seam.tables[0].value = claim * w.inverse();
    // Later steps' challenges moved with the value; step 0 passes, so the refusal is not its own.
    assert!(!verify_steps(&s.steps, &p).unwrap_err().contains("step 0"));
}

/// Another statement than the one proved: the picks and the regions are what the receiver says.
#[test]
fn another_pick_or_region_does_not_verify() {
    let s = span();
    let p = prove(&s);
    let refused = |edit: &dyn Fn(&mut Vec<Step>)| {
        let mut steps = s.steps.clone();
        edit(&mut steps);
        // The words of the edited statement differ too, so its own prover fails with it.
        let own = prove(&Span { steps: steps.clone(), witness: s.witness.clone() });
        assert!(verify_steps(&steps, &own).is_err());
        verify_steps(&steps, &p).unwrap_err()
    };
    refused(&|x| x[1].picks[3].index = 1);
    refused(&|x| x[2].picks[0].back = 1);
    refused(&|x| x[1].picks.swap(0, 1));
    refused(&|x| x[2].read[0].base = 42);
    refused(&|x| x[0].add[1].base = 1025);
    // Picks that name no record are refused before the proof is read.
    let out = |edit: &dyn Fn(&mut Vec<Step>)| {
        let mut steps = s.steps.clone();
        edit(&mut steps);
        verify_steps(&steps, &p).unwrap_err()
    };
    assert!(out(&|x| x[1].picks[0].back = 2).contains("2 steps back"));
    assert!(out(&|x| x[1].picks[0].back = 0).contains("0 steps back"));
    assert!(out(&|x| x[1].picks[0].index = 9).contains("record 9 of 9"));
    assert!(out(&|x| x[2].added = 9).contains("pass its"));
    assert!(out(&|x| x[2].read[1].stride = 255).contains("overlap"));
    assert!(out(&|x| x[2].read[0].len = 49).contains("other windows"));
    assert!(out(&|x| x[2].read.truncate(1)).contains("other windows"));
}

/// A seam of other commitments: proved for the same words under other salts, or with two steps of
/// another span.
#[test]
fn a_seam_of_other_commitments_does_not_verify() {
    let s = span();
    let p = prove(&s);
    let mut other = span();
    other.witness[0][15] ^= 1;
    let q = prove(&other);
    let mixed = Proved { seam: q.seam, ..prove(&s) };
    assert!(verify_steps(&s.steps, &mixed).is_err());
    // The seam verifies on its own commitments; its claims do not open another proof.
    let claims = verify_steps(&s.steps, &p).unwrap();
    let swapped = Proved { proofs: vec![q.proofs[0].clone(), p.proofs[1].clone(), p.proofs[2].clone()], ..prove(&s) };
    assert!(verify_banks(&swapped, &claims).unwrap_err().contains("bank 0"));
}

/// A bank proof is received with exactly the claims it was finished with.
#[test]
fn extra_claims_dropped_or_altered_do_not_verify() {
    let s = span();
    let p = prove(&s);
    let claims = verify_steps(&s.steps, &p).unwrap();
    let one = |t: usize, c: Option<&ExtraClaims>| {
        verify_slab_circuit_transparent_with_claims(&p.circuits[t], &p.pub_io[t], CONTEXT, TARGET, DEST, &p.proofs[t], c).is_ok()
    };
    for t in 0..3 {
        assert!(one(t, Some(&claims[t])));
        assert!(!one(t, None), "dropped");
        let mut c = claims[t].clone();
        c.claims.clear();
        assert!(!one(t, Some(&c)), "the transcript's end without its claim");
        let mut c = claims[t].clone();
        c.claims[0].1 ^= BinExt::ONE;
        assert!(!one(t, Some(&c)), "another value");
        let mut c = claims[t].clone();
        c.claims[0].0[9] ^= BinExt::ONE;
        assert!(!one(t, Some(&c)), "another point");
        let mut c = claims[t].clone();
        c.bound[0] ^= 1;
        assert!(!one(t, Some(&c)), "another transcript");
    }
    // A true claim on the table that the proof was not finished with.
    let plain = prove_slab_circuit_transparent(
        &p.circuits[0], &p.pub_io[0], &s.witness[0], CONTEXT, TARGET, DEST, &mut XofRng::from_seed([8; 32]),
    )
    .unwrap();
    let with = |c| verify_slab_circuit_transparent_with_claims(&p.circuits[0], &p.pub_io[0], CONTEXT, TARGET, DEST, &plain, c).is_ok();
    assert!(with(None) && !with(Some(&claims[0])));
}

/// Without extra claims the two phases make the one-phase proof.
#[test]
fn a_proof_finished_without_claims_is_the_one_phase_proof() {
    let s = span();
    let (c, w) = (circuit(3500), &s.witness[0]);
    let rng = || XofRng::from_seed([3; 32]);
    let whole = prove_slab_circuit_transparent(&c, &[w[2]], w, CONTEXT, TARGET, DEST, &mut rng()).unwrap();
    let pending = begin_slab_circuit_transparent(&c, &[w[2]], w, CONTEXT, TARGET, DEST, &mut rng()).unwrap();
    assert_eq!(&pending.words()[..3500], &w[..]);
    assert!(pending.finish(None).unwrap().to_bytes() == whole.to_bytes());
}

/// The extension of a step's weight is the weight's: `Σ_y W(y) eq(rho, y)`.
#[test]
fn the_receivers_weight_is_the_provers() {
    let s = span();
    let placed: Vec<_> = s.steps.iter().map(|s| circuit(s.words as u32).transparent_table(TARGET, DEST).unwrap()).collect();
    let bs = bands(&seam_steps(&s.steps), &placed.iter().collect::<Vec<_>>()).unwrap();
    let mut t = BinTranscript::new(b"weight");
    let r = t.challenge_ext();
    let (lift, pow) = powers(&bs, r);
    for (block, bands) in bs.iter().flatten() {
        let rho = t.challenge_exts(block.vars);
        let eq = dsig_field::poly::eq_table(&rho);
        let direct = bands.iter().fold(BinExt::ZERO, |acc, b| {
            (0..b.count).flat_map(|k| (0..b.len).map(move |x| b.stride * k + x)).fold(acc, |acc, y| acc ^ (pow.at(lift + b.place + y) * eq[b.at + y]))
        });
        assert_eq!(weight_at(bands, &rho, r, lift, &pow), direct);
    }
}

/// The seam alone at a bank step's sizes: three tables of 2^22 words with 1,628 records added and 1,091
/// read, the picks ascending with gaps, one or two steps back. Prints prover and verifier ms and the
/// proof's bytes.
#[test]
#[ignore = "a measurement; run in a measure-profile binary"]
fn seam_time_at_bank_size() {
    let (words, added, reads) = (3_800_000usize, 1_628usize, 1_091usize);
    let (head, lat) = (1 << 13, 1 << 19);
    let step = |t: usize| Step {
        words,
        added,
        add: arrays(head, lat),
        read: if t == 0 { vec![] } else { arrays(head + 64 * 2048, lat + 256 * 2048) },
        // Two sorted lists of accounts meeting: a gap every third record, a tenth of the reads two back.
        picks: if t == 0 { vec![] } else { (0..reads).map(|j| pick(if t == 2 && j >= 980 { 2 } else { 1 }, (j * 3 / 2) % added)).collect() },
    };
    let s = fill((0..3).map(step).collect());
    let placed = circuit(words as u32).transparent_table(TARGET, DEST).unwrap();
    let commitment = BinCommitment { root: [0; 48] };
    let tables = vec![SeamTable { commitment: &commitment, table: &placed }; 3];
    let steps = seam_steps(&s.steps);
    let padded: Vec<Vec<u64>> = s.witness.iter().map(|w| [&w[..], &vec![0; (1 << 22) - words]].concat()).collect();
    let refs: Vec<&[u64]> = padded.iter().map(|w| &w[..]).collect();
    for (t, b) in bands(&steps, &[&placed; 3]).unwrap().iter().enumerate() {
        let (block, bands) = b.as_ref().unwrap();
        println!("step {t}: {} bands on 2^{} words", bands.len(), block.vars);
    }
    for _ in 0..3 {
        let t = Instant::now();
        let (proof, claims) = prove_on(&steps, &tables, &refs).unwrap();
        let prove = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        assert_eq!(verify_seam(&steps, &tables, &proof).unwrap(), claims);
        let verify = t.elapsed().as_secs_f64() * 1e3;
        println!("seam: 3 steps, {reads} picks a step: prove {prove:.1} ms, verify {verify:.2} ms, {} bytes", proof.to_bytes().len());
    }
}

/// Consecutive bank steps end to end: `SEAM_STEPS` lists their files' stems in slot order, separated by
/// `:`. Beside a step's `.slcl`, `.vec` and `.slrn`, `<stem>.records` says where its records are, a line
/// each: `added COUNT`, `add BASE STRIDE LEN` and `read BASE STRIDE LEN` for each array, and
/// `picks BACK INDEX COUNT` for each run of picks.
#[test]
#[ignore = "proves real bank steps from SEAM_STEPS (about 7 GB each)"]
fn seam_of_captured_bank_steps() {
    let stems = std::env::var("SEAM_STEPS").expect("SEAM_STEPS");
    let load = |stem: &str, ext: &str| std::fs::read(format!("{stem}.{ext}")).unwrap();
    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
    let mut rng = XofRng::from_seed([5; 32]);
    let (mut circuits, mut ios, mut pending, mut regions) = (Vec::new(), Vec::new(), Vec::new(), Vec::<Step>::new());
    for stem in stems.split(':') {
        let c = LoadedSlabCircuit::from_slcl_bytes(&load(stem, "slcl")).unwrap();
        let vec = load(stem, "vec");
        let (_, values, _) = super::super::placed(&vec);
        let w = c.run(&load(stem, "slrn"), &values).unwrap();
        let mut step = Step { words: w.len(), added: 0, add: vec![], read: vec![], picks: vec![] };
        for line in String::from_utf8(load(stem, "records")).unwrap().lines() {
            let mut it = line.split_whitespace();
            let kind = it.next().unwrap();
            let n: Vec<usize> = it.map(|x| x.parse().unwrap()).collect();
            match (kind, &n[..]) {
                ("added", &[count]) => step.added = count,
                ("add", &[base, stride, len]) => step.add.push(RecordWindow { base, stride, len }),
                ("read", &[base, stride, len]) => step.read.push(RecordWindow { base, stride, len }),
                ("picks", &[back, index, count]) => step.picks.extend((index..index + count).map(|i| pick(back, i))),
                _ => panic!("{stem}.records: {line}"),
            }
        }
        let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
        let t = Instant::now();
        pending.push(begin_slab_circuit_transparent(&c, &io, &w, CONTEXT, TARGET, DEST, &mut rng).unwrap());
        println!("{stem}: {} added, {} read; to its claims {:.0} ms, 2^{} bits", step.added, step.picks.len(), ms(t), pending.last().unwrap().table().layout.bit_vars());
        regions.push(step);
        circuits.push(c);
        ios.push(io);
    }
    let steps = seam_steps(&regions);
    let t = Instant::now();
    let (seam, claims) = prove_seam(&steps, &pending).unwrap();
    println!("seam proved {:.1} ms, {} bytes", ms(t), seam.to_bytes().len());
    let own: Vec<usize> = pending.iter().map(|p| p.claims().len()).collect();
    let proofs: Vec<_> = pending
        .into_iter()
        .zip(&claims)
        .zip(own)
        .map(|((p, c), own)| {
            let t = Instant::now();
            let p = p.finish(Some(c)).unwrap();
            println!("opened {own} + {} claims in {:.0} ms, proof {} bytes", c.claims.len(), ms(t), p.to_bytes().len());
            p
        })
        .collect();
    let p = Proved { circuits, pub_io: ios, seam, proofs };
    let t = Instant::now();
    let got = verify_steps(&regions, &p).unwrap();
    println!("seam verified {:.2} ms (with the tables' layouts)", ms(t));
    let t = Instant::now();
    verify_banks(&p, &got).unwrap();
    println!("bank steps verified {:.0} ms", ms(t));
}
