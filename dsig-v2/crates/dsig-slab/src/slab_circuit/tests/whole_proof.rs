// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole proofs of a circuit that runs every coprocessor: the bytes the GPU prover makes against
//! the CPU prover's from the same witness and the same randomness, and the receiver's answer when
//! one bit of a proof is changed, in every component of the wire form.

use super::*;
use dsig_binfield::pcs::BinPcsProof;
use dsig_binfield::{BinDigest, ChallengeField, GF2_64};
use dsig_field::rng::SplitMix64;
use std::collections::BTreeMap;

const CONTEXT: &[u8] = b"whole-proof";

/// How many rows of each kind [`circuit`] has.
#[derive(Clone, Copy, Debug)]
struct Shape {
    ands: usize,
    muls: usize,
    /// Reads of the public table (tuples of two) and as many of the witness slice.
    reads: usize,
    /// SHA-256 compressions of one `arx` block.
    sha: usize,
    /// Keccak-f calls.
    keccak: usize,
}

/// Address bits of the public table and of the witness slice.
const ADDR_BITS: usize = 10;

/// A circuit of `s`'s rows, its public words and a witness: `z = (x ^ (y >> 7)) & y`,
/// `a b = lo + 2^64 hi`, `(u, v) = public[addr]`, `t = slice[addr]`, the compressions and the
/// permutations; one output of each kind is public.
fn circuit(s: Shape, seed: u64) -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
    let mut rng = SplitMix64::new(seed);
    let int = |x: usize| (x as u32).to_le_bytes().to_vec();
    let at = |x: usize| word(x as u32);
    let mut w: Vec<u64> = Vec::new();
    let mut public = Vec::new();
    let (mut and_rows, mut mul_rows, mut tables, mut reads) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for i in 0..s.ands {
        let (x, y, b) = (rng.next_u64(), rng.next_u64(), w.len());
        w.extend([x, y, (x ^ (y >> 7)) & y]);
        and_rows.extend([lin(0, &[(b as u32, 0, 0), (b as u32 + 1, 2, 7)]), at(b + 1), at(b + 2)].concat());
        if i == 0 {
            public.push(b + 2);
        }
    }
    for i in 0..s.muls {
        let (x, y, b) = (rng.next_u64(), rng.next_u64(), w.len());
        let p = u128::from(x) * u128::from(y);
        w.extend([x, y, p as u64, (p >> 64) as u64]);
        mul_rows.extend([at(b), at(b + 1), at(b + 2), at(b + 3)].concat());
        if i == 0 {
            public.push(b + 2);
        }
    }
    if s.reads > 0 {
        let entries: Vec<u64> = (0..2 << ADDR_BITS).map(|_| rng.next_u64()).collect();
        tables.extend([int(ADDR_BITS), int(2), vec![0]].concat());
        tables.extend(entries.iter().flat_map(|e| e.to_le_bytes()));
        let slice = w.len();
        w.extend((0..1 << ADDR_BITS).map(|_| rng.next_u64()));
        tables.extend([int(ADDR_BITS), int(1), vec![1], int(slice)].concat());
        for i in 0..s.reads {
            let (a, b) = (rng.next_u64() as usize % (1 << ADDR_BITS), w.len());
            w.extend([a as u64, entries[2 * a], entries[2 * a + 1]]);
            reads.extend([int(0), int(2), at(b), at(b + 1), at(b + 2)].concat());
            if i == 0 {
                public.push(b + 1);
            }
        }
        for _ in 0..s.reads {
            let (a, b) = (rng.next_u64() as usize % (1 << ADDR_BITS), w.len());
            w.extend([a as u64, w[slice + a]]);
            reads.extend([int(1), int(1), at(b), at(b + 1)].concat());
        }
    }
    let sha = w.len();
    for i in 0..s.sha {
        w.extend((0..24).map(|_| rng.next_u64() >> 32));
        w.extend([0; 8]);
        if i == 0 {
            public.push(sha + 24);
        }
    }
    let keccak = w.len();
    for i in 0..s.keccak {
        let mut state: [u64; 25] = core::array::from_fn(|_| rng.next_u64());
        w.extend(state);
        dsig_field::keccak::keccak_f(&mut state);
        w.extend(state);
        if i == 0 {
            public.push(keccak + 25);
        }
    }
    let n_tables = if s.reads > 0 { 2 } else { 0 };
    let mut slbc = b"SLBC".to_vec();
    for v in [1, w.len(), public.len(), s.ands, s.muls, n_tables, 2 * s.reads] {
        slbc.extend(int(v));
    }
    slbc.extend(public.iter().flat_map(|&p| int(p)));
    slbc.extend([and_rows, mul_rows, tables, reads].concat());
    let part = |b: &[u8]| [int(b.len()), b.to_vec()].concat();
    let ports = |first: usize, per: usize| -> Vec<u8> { (0..per).flat_map(|j| [int(first + j), int(per)].concat()).collect() };
    let mut calls = Vec::new();
    if s.sha > 0 {
        let program = include_bytes!("../../../descriptors/sha256_compress.arxp");
        calls.push([part(b"arx"), part(program), int(24), int(8), int(1), int(s.sha), ports(sha, 32)].concat());
    }
    if s.keccak > 0 {
        calls.push([part(b"keccak-f1600"), part(b""), int(25), int(25), int(1), int(s.keccak), ports(keccak, 50)].concat());
    }
    let slcl = [SLCL_MAGIC.to_vec(), int(SLCL_V1), part(&slbc), int(calls.len()), calls.concat()].concat();
    let c = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    c.fill_arx(&mut w);
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    assert_eq!(c.check_witness(&io, &w), Ok(()));
    (c, io, w)
}

/// One value of a proof, to be changed in place.
enum Place<'a> {
    Ext(&'a mut BinExt),
    Gf64(&'a mut GF2_64),
    Digest(&'a mut BinDigest),
    Nonce(&'a mut u64),
}

type Visit<'v> = dyn FnMut(&str, Place<'_>) + 'v;

fn exts<'a>(v: &mut Visit<'_>, name: &str, values: impl IntoIterator<Item = &'a mut BinExt>) {
    values.into_iter().for_each(|x| v(name, Place::Ext(x)));
}

fn visit_word(p: &mut WordAndProof, v: &mut Visit<'_>) {
    exts(v, "word: zerocheck rounds", p.outer.iter_mut().flatten());
    exts(v, "word: A, B, C at the row point", &mut p.finals);
    exts(v, "word: transpose rounds", p.inner.iter_mut().flatten());
    exts(v, "word: segment value", [&mut p.seg_val]);
}

fn visit_mul(p: &mut IntMulProof, v: &mut Visit<'_>) {
    exts(v, "mul: roots", &mut p.roots);
    for l in &mut p.trees.layers {
        exts(v, "mul: tree rounds", l.rounds.iter_mut().flatten());
        exts(v, "mul: tree children", l.children.iter_mut().flatten());
    }
    exts(v, "mul: masked columns", &mut p.columns);
    exts(v, "mul: twist mask", [&mut p.twist_mask]);
    exts(v, "mul: Frobenius rounds", p.twist.iter_mut().flatten());
    exts(v, "mul: base values", &mut p.base_evals);
    exts(v, "mul: b sums", &mut p.b_sums);
    for l in &mut p.base_trees.layers {
        exts(v, "mul: base tree rounds", l.rounds.iter_mut().flatten());
        exts(v, "mul: base tree children", l.children.iter_mut().flatten());
    }
    exts(v, "mul: bit rounds", p.bit_rounds.iter_mut().flatten());
    exts(v, "mul: mask part", [&mut p.mask_part]);
    exts(v, "mul: segment gather rounds", p.gather.iter_mut().flatten());
    exts(v, "mul: segment value", [&mut p.seg_val]);
    exts(v, "mul: mask gather rounds", p.mask_gather.iter_mut().flatten());
    exts(v, "mul: mask value", [&mut p.mask_val]);
}

fn visit_lookup(p: &mut PointerLinkProof, v: &mut Visit<'_>) {
    exts(v, "lookup: read value", [&mut p.rv]);
    exts(v, "lookup: index rounds", p.index_rounds.iter_mut().flatten());
    exts(v, "lookup: table values", &mut p.t_vals);
    exts(v, "lookup: access", [&mut p.access]);
    for b in &mut p.target_batches {
        exts(v, "lookup: target batch rounds", b.rounds.iter_mut().flatten());
        exts(v, "lookup: target batch value", [&mut b.value]);
    }
    for h in &mut p.hosts {
        exts(v, "lookup: host access, read value", [&mut h.access, &mut h.rv]);
        exts(v, "lookup: row rounds", h.row_rounds.iter_mut().flatten());
        exts(v, "lookup: enable, coordinates", [&mut h.en, &mut h.val]);
        exts(v, "lookup: chunks", &mut h.chunk);
        exts(v, "lookup: mirrors", &mut h.mirror);
        exts(v, "lookup: host batch rounds", h.host_batch.rounds.iter_mut().flatten());
        exts(v, "lookup: host batch value", [&mut h.host_batch.value]);
        exts(v, "lookup: pointer batch rounds", h.ptr_batch.rounds.iter_mut().flatten());
        exts(v, "lookup: pointer batch value", [&mut h.ptr_batch.value]);
    }
}

fn visit_arx(p: &mut ArxProof, v: &mut Visit<'_>) {
    exts(v, "arx: skip message", &mut p.skip.skip);
    exts(v, "arx: row rounds", p.skip.rows.iter_mut().flatten());
    exts(v, "arx: A, B, C", p.finals.iter_mut().flatten());
    exts(v, "arx: position rounds", p.positions.iter_mut().flatten());
    exts(v, "arx: sub-slot values", &mut p.values);
}

fn visit_keccak(p: &mut KeccakInPlaceProof, v: &mut Visit<'_>) {
    exts(v, "keccak: boundary values", p.vals.iter_mut().flatten());
    for b in &mut p.batches {
        exts(v, "keccak: batch rounds", b.rounds.iter_mut().flatten());
        exts(v, "keccak: batch value", [&mut b.value]);
    }
}

fn visit_wiring(p: &mut WiringProof, v: &mut Visit<'_>) {
    for part in &mut p.parts {
        exts(v, "wiring: block sums", [&mut part.sum]);
        exts(v, "wiring: rounds", part.rounds.iter_mut().flatten());
        exts(v, "wiring: block values", [&mut part.value]);
    }
}

fn visit_hidden<P>(p: &mut HiddenProof<P>, v: &mut Visit<'_>, inner: impl FnOnce(&mut P, &mut Visit<'_>)) {
    p.tamper_for_test(|x, products, cross, opened| {
        inner(x, v);
        exts(v, "hiding: padded products", products);
        exts(v, "hiding: padded cross terms", cross);
        exts(v, "hiding: opened product checks", opened);
    });
}

fn visit_opening(root: &mut BinDigest, batch: Option<&mut crate::claim_batch::ClaimBatchProof>, p: &mut BinPcsProof, v: &mut Visit<'_>) {
    v("opening: root", Place::Digest(root));
    if let Some(b) = batch {
        exts(v, "claim batch: rounds", b.rounds.iter_mut().flatten());
        exts(v, "claim batch: value", [&mut b.value]);
    }
    exts(v, "opening: lane values", p.lane_evals.iter_mut().flatten());
    exts(v, "opening: sum-check rounds", p.sumcheck.iter_mut().flatten());
    exts(v, "opening: fold terms", p.fold_terms.iter_mut().flatten());
    p.inner_roots.iter_mut().for_each(|d| v("opening: inner roots", Place::Digest(d)));
    exts(v, "opening: final polynomial", &mut p.final_coeffs);
    for (i, o) in p.openings.iter_mut().enumerate() {
        o.base_fibers.iter_mut().for_each(|x| v(&format!("opening: stage {i} fibers"), Place::Gf64(x)));
        exts(v, &format!("opening: stage {i} fibers"), &mut o.ext_fibers);
        o.siblings.iter_mut().for_each(|d| v(&format!("opening: stage {i} siblings"), Place::Digest(d)));
    }
    v("opening: grinding nonce", Place::Nonce(&mut p.pow_nonce));
    p.canopies.iter_mut().flatten().for_each(|d| v("opening: canopies", Place::Digest(d)));
}

/// A whole proof with its values in reach and its wire form.
trait Whole: Clone + Sync {
    fn visit(&mut self, v: &mut Visit<'_>);
    fn wire(&self) -> Vec<u8>;
    /// The wire forms of the Keccak GKR proofs inside, whose fields are another crate's.
    fn gkr(&self) -> Vec<Vec<u8>>;
    fn digest_bytes(&self) -> usize;
}

/// The circuits here call Keccak-f and arx programs only.
const NO_MEM: &str = "no circuit of these tests has a memory call";

fn plain_keccak(p: &mut CallTransparentProof) -> &mut KeccakInPlaceProof {
    match p {
        CallTransparentProof::KeccakF(p) => p,
        CallTransparentProof::Mem(_) => unreachable!("{NO_MEM}"),
    }
}

impl Whole for SlabCircuitTransparentProof {
    fn visit(&mut self, v: &mut Visit<'_>) {
        visit_word(&mut self.word_proof, v);
        self.mul_proofs.iter_mut().for_each(|p| visit_mul(p, v));
        self.shout_proofs.iter_mut().for_each(|p| visit_lookup(p, v));
        self.arx_proofs.iter_mut().for_each(|p| visit_arx(p, v));
        self.call_proofs.iter_mut().for_each(|p| visit_keccak(plain_keccak(p), v));
        visit_wiring(&mut self.wiring_proof, v);
        let o = &mut self.opening;
        visit_opening(&mut o.commitment.root, o.batch.as_mut(), &mut o.pcs, v);
    }
    fn wire(&self) -> Vec<u8> {
        self.to_bytes()
    }
    fn gkr(&self) -> Vec<Vec<u8>> {
        self.call_proofs.iter().map(|p| match p {
            CallTransparentProof::KeccakF(p) => p.gkr.to_bytes(),
            CallTransparentProof::Mem(_) => unreachable!("{NO_MEM}"),
        }).collect()
    }
    fn digest_bytes(&self) -> usize {
        self.opening.pcs.digest_width.bytes()
    }
}

impl Whole for SlabCircuitProof {
    fn visit(&mut self, v: &mut Visit<'_>) {
        visit_hidden(&mut self.and_proof, v, visit_word);
        self.mul_proofs.iter_mut().for_each(|p| visit_hidden(p, v, visit_mul));
        self.shout_proofs.iter_mut().for_each(|p| visit_hidden(p, v, visit_lookup));
        self.arx_proofs.iter_mut().for_each(|p| visit_hidden(p, v, visit_arx));
        self.call_proofs.iter_mut().for_each(|p| match p {
            CallProof::KeccakF(p) => visit_hidden(p, v, visit_keccak),
            CallProof::Mem(_) => unreachable!("{NO_MEM}"),
        });
        visit_hidden(&mut self.wiring_proof, v, visit_wiring);
        let ZkSlabOpening::Uniform(o) = &mut self.opening;
        visit_opening(&mut o.commitment.root, Some(&mut o.batch), &mut o.pcs, v);
    }
    fn wire(&self) -> Vec<u8> {
        self.to_bytes()
    }
    fn gkr(&self) -> Vec<Vec<u8>> {
        self.call_proofs.iter().map(|p| match p {
            CallProof::KeccakF(p) => p.inner().gkr.to_bytes(),
            CallProof::Mem(_) => unreachable!("{NO_MEM}"),
        }).collect()
    }
    fn digest_bytes(&self) -> usize {
        let ZkSlabOpening::Uniform(o) = &self.opening;
        o.pcs.digest_width.bytes()
    }
}

const FRAMING: &str = "tags, counts and lengths";
const GKR: &str = "keccak: GKR proof";

/// The component of every byte of `proof`'s wire form: each value is changed in its lowest bit and
/// the one byte of the wire form that moves is its first.
fn components<P: Whole>(proof: &P) -> Vec<(String, core::ops::Range<usize>)> {
    let wire = proof.wire();
    let digest = proof.digest_bytes();
    let mut values = Vec::new();
    proof.clone().visit(&mut |name, place| {
        let len = match place {
            Place::Ext(_) => BinExt::BYTES,
            Place::Gf64(_) | Place::Nonce(_) => 8,
            Place::Digest(_) => digest,
        };
        values.push((name.to_string(), len));
    });
    let starts = par::map_range(values.len(), 16, |k| {
        let mut changed = proof.clone();
        let mut i = 0;
        changed.visit(&mut |_, place| {
            if i == k {
                match place {
                    Place::Ext(x) => *x += BinExt::ONE,
                    Place::Gf64(x) => x.0 ^= 1,
                    Place::Digest(d) => d[0] ^= 1,
                    Place::Nonce(n) => *n ^= 1,
                }
            }
            i += 1;
        });
        let other = changed.wire();
        assert_eq!(other.len(), wire.len());
        let moved: Vec<usize> = (0..wire.len()).filter(|&b| wire[b] != other[b]).collect();
        assert_eq!(moved.len(), 1, "value {k} moves one byte");
        moved[0]
    });
    let mut out: Vec<(String, core::ops::Range<usize>)> =
        values.into_iter().zip(starts).map(|((name, len), at)| (name, at..at + len)).collect();
    for g in proof.gkr() {
        let at = wire.windows(g.len()).position(|x| x == g).expect("the GKR proof is a part of the wire form");
        out.push((GKR.into(), at..at + g.len()));
    }
    out.sort_by_key(|(_, r)| r.start);
    assert!(out.windows(2).all(|p| p[0].1.end <= p[1].1.start), "the values do not overlap");
    let mut at = 0;
    let mut framing = Vec::new();
    for r in out.iter().map(|(_, r)| r.clone()).chain([wire.len()..wire.len()]) {
        if at < r.start {
            framing.push((FRAMING.to_string(), at..r.start));
        }
        at = r.end;
    }
    out.extend(framing);
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Answer {
    NotAProof,
    Refused,
    Accepted,
}

/// Change one bit of `proof`'s wire form and ask `receive`, at up to `per_component` places of every
/// component, spread evenly over its limbs of eight bytes (the bytes of the tags, counts and
/// lengths), the first and the last included; prints a line a component and asserts that no
/// changed form is accepted.
fn every_changed_component_is_refused<P: Whole>(label: &str, proof: &P, per_component: usize, receive: impl Fn(&[u8]) -> Answer + Sync) {
    let wire = proof.wire();
    assert_eq!(receive(&wire), Answer::Accepted, "{label}: the proof itself");
    let parts = components(proof);
    let mut limbs: BTreeMap<&str, Vec<(usize, usize)>> = BTreeMap::new();
    for (c, (name, r)) in parts.iter().enumerate() {
        limbs.entry(name).or_default().extend(r.clone().step_by(if name == FRAMING { 1 } else { 8 }).map(|at| (c, at)));
    }
    assert!(per_component >= 2);
    let places: Vec<(usize, usize)> = limbs
        .values()
        .flat_map(|all| {
            let n = all.len().min(per_component);
            (0..n).map(move |i| all[if n == 1 { 0 } else { i * (all.len() - 1) / (n - 1) }])
        })
        .collect();
    let bit = |c: usize, at: usize| {
        let room = if parts[c].0 == FRAMING { 8 } else { 8 * (parts[c].1.end - at).min(8) };
        8 * at + (at.wrapping_mul(0x9E37_79B9) >> 7) % room
    };
    let answers = par::map_range(places.len(), 1, |k| {
        let (c, at) = places[k];
        let b = bit(c, at);
        let mut changed = wire.clone();
        changed[b / 8] ^= 1 << (b % 8);
        receive(&changed)
    });
    let mut table: BTreeMap<&str, (usize, usize, [usize; 3])> = BTreeMap::new();
    for (&(c, at), &a) in places.iter().zip(&answers) {
        let row = table.entry(&parts[c].0).or_insert((at, 0, [0; 3]));
        row.0 = row.0.min(at);
        row.1 = row.1.max(parts[c].1.end);
        row.2[a as usize] += 1;
    }
    println!("{label}: {} B, {} values, {} changed bits", wire.len(), parts.len(), places.len());
    println!("| component | bytes | changed bits | not a proof | refused | accepted |");
    for (name, (from, to, [n, r, a])) in &table {
        println!("| {name} | {from}..{to} | {} | {n} | {r} | {a} |", n + r + a);
    }
    let accepted: Vec<(&str, usize)> =
        places.iter().zip(&answers).filter(|(_, a)| **a == Answer::Accepted).map(|(&(c, at), _)| (parts[c].0.as_str(), bit(c, at))).collect();
    assert_eq!(accepted, vec![], "{label}: changed bits (component, bit offset) the receiver accepts");
}

const TARGET: BinTarget = BinTarget::Everyday80;
const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const DEST: Destination = Destination::Offchain;

fn transparent(c: &LoadedSlabCircuit, io: &[u64], w: &[u64], target: BinTarget, dest: Destination, direct: bool) -> SlabCircuitTransparentProof {
    prove_transparent_opened(c, io, w, CONTEXT, target, dest, &mut XofRng::from_seed([0x71; 32]), direct).unwrap()
}

fn hiding(c: &LoadedSlabCircuit, io: &[u64], w: &[u64], profile: BinZkProfile, dest: Destination) -> SlabCircuitProof {
    prove_slab_circuit(c, io, w, CONTEXT, profile, dest, &mut XofRng::from_seed([0x72; 32])).unwrap()
}

/// The receivers of a transparent proof (its claims opened directly or batched) and of a hiding one.
fn receive_transparent(c: &LoadedSlabCircuit, io: &[u64], direct: bool, bytes: &[u8]) -> Answer {
    match SlabCircuitTransparentProof::from_bytes(bytes) {
        None => Answer::NotAProof,
        Some(p) if verify_transparent_opened(c, io, CONTEXT, TARGET, DEST, &p, direct).is_ok() => Answer::Accepted,
        Some(_) => Answer::Refused,
    }
}

fn receive_hiding(c: &LoadedSlabCircuit, io: &[u64], bytes: &[u8]) -> Answer {
    match SlabCircuitProof::from_wire_bytes(bytes) {
        Err(_) => Answer::NotAProof,
        Ok(p) if verify_slab_circuit(c, io, CONTEXT, PROFILE, DEST, &p).is_ok() => Answer::Accepted,
        Ok(_) => Answer::Refused,
    }
}

const SMALL: Shape = Shape { ands: 40, muls: 3, reads: 9, sha: 2, keccak: 1 };
/// Without lookups and Keccak-f calls the receiver up to the opening is the compiled Lean sequence.
const SMALL_COMPILED: Shape = Shape { reads: 0, keccak: 0, ..SMALL };

#[test]
fn a_changed_bit_in_any_component_of_a_transparent_proof_is_refused() {
    for (shape, direct) in [(SMALL, true), (SMALL_COMPILED, true), (SMALL_COMPILED, false)] {
        let (c, io, w) = circuit(shape, 1);
        let proof = transparent(&c, &io, &w, TARGET, DEST, direct);
        every_changed_component_is_refused(&format!("transparent, direct {direct}, {shape:?}"), &proof, 8, |b| receive_transparent(&c, &io, direct, b));
    }
}

#[test]
fn a_changed_bit_in_any_component_of_a_hiding_proof_is_refused() {
    for shape in [SMALL, SMALL_COMPILED] {
        let (c, io, w) = circuit(shape, 2);
        let proof = hiding(&c, &io, &w, PROFILE, DEST);
        every_changed_component_is_refused(&format!("hiding, {shape:?}"), &proof, 8, |b| receive_hiding(&c, &io, b));
    }
}

/// `Common128` is a live profile: hiding and transparent proofs of a circuit with every coprocessor
/// verify at it at both destinations, and a receiver at `Everyday80` refuses them. At `GF(2^192)`
/// (`Target.fieldBits common128 = 192`) a circuit without arx programs or Keccak-f calls proves and
/// verifies hiding and transparent too; a strict profile is refused there.
#[test]
fn common128_proofs_verify_at_both_fields() {
    let (c, io, w) = circuit(SMALL, 6);
    for dest in [Destination::Chain, Destination::Offchain] {
        let h = hiding(&c, &io, &w, BinZkProfile::Common128, dest);
        assert_eq!(verify_slab_circuit(&c, &io, CONTEXT, BinZkProfile::Common128, dest, &h), Ok(()), "{dest:?}");
        assert!(verify_slab_circuit(&c, &io, CONTEXT, BinZkProfile::Everyday80, dest, &h).is_err(), "{dest:?}");
        let t = transparent(&c, &io, &w, BinTarget::Common128, dest, true);
        assert_eq!(verify_transparent_opened(&c, &io, CONTEXT, BinTarget::Common128, dest, &t, true), Ok(()), "{dest:?}");
        assert!(verify_transparent_opened(&c, &io, CONTEXT, BinTarget::Everyday80, dest, &t, true).is_err(), "{dest:?}");
    }
    use dsig_binfield::BinExt192;
    let (c, io, w) = circuit(Shape { sha: 0, keccak: 0, ..SMALL }, 7);
    let rng = || XofRng::from_seed([0x73; 32]);
    let h = prove_slab_circuit_at::<BinExt192>(&c, &io, &w, CONTEXT, BinZkProfile::Common128, DEST, &mut rng()).unwrap();
    assert_eq!(verify_slab_circuit_at(&c, &io, CONTEXT, BinZkProfile::Common128, DEST, &h), Ok(()));
    let t = prove_slab_circuit_transparent_at::<BinExt192>(&c, &io, &w, CONTEXT, BinTarget::Common128, DEST, &mut rng()).unwrap();
    assert_eq!(verify_slab_circuit_transparent_at(&c, &io, CONTEXT, BinTarget::Common128, DEST, &t), Ok(()));
    assert!(prove_slab_circuit_at::<BinExt192>(&c, &io, &w, CONTEXT, BinZkProfile::Standard128, DEST, &mut rng()).is_err());
}

#[cfg(feature = "vulkan")]
mod gpu {
    use super::*;
    use crate::gpu::{GpuClient, GpuPolicy, GpuScopeStats, GpuService, auto_gpu_stats, set_gpu_policy, try_with_gpu};
    use dsig_binfield::BinExt192;

    /// Every device path has its least size here: 2^14 AND rows, 2^17 rows of 128 ARX bits, 2^12
    /// lookup rows, 2^8 permutations, a table of more than 2^20 bits.
    const LARGE: Shape = Shape { ands: 1 << 14, muls: 256, reads: 1 << 13, sha: 512, keccak: 256 };
    const LARGE_COMPILED: Shape = Shape { reads: 0, keccak: 0, ..LARGE };
    /// What runs at `GF(2^192)`.
    const LARGE_192: Shape = Shape { sha: 0, keccak: 0, ..LARGE };

    /// Without a device the test fails, or, with `DSIG_VULKAN_ALLOW_SKIP` set, gets `None`.
    fn service() -> Option<GpuService> {
        match GpuService::start() {
            Ok(s) => {
                let i = s.client();
                println!("device {} ({}), Vulkan {:?}", i.info().name, i.info().device_type, i.info().api_version);
                Some(s)
            }
            Err(e) => {
                assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}");
                eprintln!("skipped: no Vulkan device ({e})");
                None
            }
        }
    }

    /// `prove` on the CPU (no device job) and in a scope of `client`: the wire forms are equal.
    /// Returns the GPU's proof.
    fn same_bytes<P>(client: &GpuClient, label: &str, prove: impl Fn() -> P, wire: impl Fn(&P) -> Vec<u8>) -> (P, GpuScopeStats) {
        set_gpu_policy(GpuPolicy::Off);
        let (auto, jobs) = (auto_gpu_stats(), client.transfer_stats().jobs);
        let cpu = wire(&prove());
        assert_eq!((auto_gpu_stats(), client.transfer_stats().jobs), (auto, jobs), "{label}: the CPU proof ran no device job");
        let (proof, stats) = try_with_gpu(client, prove).expect("a GPU scope");
        let gpu = wire(&proof);
        let first = cpu.iter().zip(&gpu).position(|(a, b)| a != b);
        assert!(gpu == cpu, "{label}: {} B on the CPU, {} B on the GPU, first difference at {first:?}", cpu.len(), gpu.len());
        assert_eq!(stats.cpu_fallbacks, 0, "{label}");
        assert_eq!((stats.binpcs_commits, stats.binpcs_opens), (1, 1), "{label}: the commitment and the opening on the device");
        println!(
            "{label}: {} B, the same on both; {} device jobs, {} dense sessions ({} rounds), {} zerocheck regions, {} skip regions, {} lookup row sessions, {} grinds, {} ranks",
            gpu.len(),
            client.transfer_stats().jobs - jobs,
            stats.dense_sessions_started,
            stats.dense_gpu_rounds,
            stats.zerocheck_regions,
            stats.skip_regions,
            stats.pointer_link_row_sessions,
            stats.pow_grinds,
            stats.gf64_rank_calls,
        );
        (proof, stats)
    }

    fn ran_every_path(label: &str, shape: Shape, stats: &GpuScopeStats) {
        assert!(stats.zerocheck_regions > 0 && stats.dense_sessions_started > 0 && stats.dense_gpu_rounds > 0, "{label}: {stats:?}");
        assert_eq!(stats.skip_regions > 0, shape.sha > 0, "{label}: {stats:?}");
        assert_eq!(stats.pointer_link_row_sessions, if shape.reads > 0 { 2 } else { 0 }, "{label}: {stats:?}");
    }

    #[test]
    #[ignore = "needs a Vulkan GPU"]
    fn a_whole_proof_made_on_the_gpu_has_the_cpu_bytes() {
        let Some(service) = service() else { return };
        let gpu = service.client();
        for shape in [LARGE, LARGE_COMPILED] {
            let (c, io, w) = circuit(shape, 3);
            for (target, dest, direct) in [
                (BinTarget::Everyday80, Destination::Offchain, true),
                (BinTarget::Everyday80, Destination::Offchain, false),
                (BinTarget::Qrom128, Destination::Chain, true),
            ] {
                let label = format!("transparent {target:?} {dest:?} direct {direct} {shape:?}");
                let before = gpu.keccak_gkr_stats().traces;
                let (proof, stats) = same_bytes(&gpu, &label, || transparent(&c, &io, &w, target, dest, direct), Whole::wire);
                ran_every_path(&label, shape, &stats);
                assert_eq!(gpu.keccak_gkr_stats().traces > before, shape.keccak > 0, "{label}: the Keccak GKR on the device");
                assert_eq!(verify_transparent_opened(&c, &io, CONTEXT, target, dest, &proof, direct), Ok(()), "{label}");
            }
            for (profile, dest) in [(BinZkProfile::Everyday80, Destination::Offchain), (BinZkProfile::Standard128, Destination::Chain)] {
                let label = format!("hiding {profile:?} {dest:?} {shape:?}");
                let (proof, stats) = same_bytes(&gpu, &label, || hiding(&c, &io, &w, profile, dest), Whole::wire);
                ran_every_path(&label, shape, &stats);
                assert_eq!(verify_slab_circuit(&c, &io, CONTEXT, profile, dest, &proof), Ok(()), "{label}");
            }
        }
    }

    /// The same at `GF(2^192)`, for the tiers it serves: every session runs on the device.
    #[test]
    #[ignore = "needs a Vulkan GPU"]
    fn a_whole_proof_at_192_made_on_the_gpu_has_the_cpu_bytes() {
        let Some(service) = service() else { return };
        let gpu = service.client();
        let (c, io, w) = circuit(LARGE_192, 4);
        let rng = || XofRng::from_seed([0x73; 32]);
        for dest in [Destination::Offchain, Destination::Chain] {
            for target in [BinTarget::Everyday80, BinTarget::Common128] {
                let label = format!("transparent at 192 {target:?} {dest:?}");
                let (proof, stats) = same_bytes(
                    &gpu,
                    &label,
                    || prove_slab_circuit_transparent_at::<BinExt192>(&c, &io, &w, CONTEXT, target, dest, &mut rng()).unwrap(),
                    SlabCircuitTransparentProof::to_bytes,
                );
                ran_every_path(&label, LARGE_192, &stats);
                assert_eq!(verify_slab_circuit_transparent_at(&c, &io, CONTEXT, target, dest, &proof), Ok(()), "{label}");
            }
            for profile in [BinZkProfile::Everyday80, BinZkProfile::Common128] {
                let label = format!("hiding at 192 {profile:?} {dest:?}");
                let (proof, stats) = same_bytes(
                    &gpu,
                    &label,
                    || prove_slab_circuit_at::<BinExt192>(&c, &io, &w, CONTEXT, profile, dest, &mut rng()).unwrap(),
                    SlabCircuitProof::to_bytes,
                );
                ran_every_path(&label, LARGE_192, &stats);
                assert_eq!(verify_slab_circuit_at(&c, &io, CONTEXT, profile, dest, &proof), Ok(()), "{label}");
            }
        }
    }

    /// Prove times on the CPU and on the device, at both fields and at the tiers `GF(2^192)` serves,
    /// as the circuit grows. A timing: build it with `--profile measure`.
    #[test]
    #[ignore = "a timing, and needs a Vulkan GPU"]
    fn prove_times_by_size_and_field() {
        let Some(service) = service() else { return };
        let gpu = service.client();
        for log in [14usize, 16, 18, 20] {
            let shape = Shape { ands: 1 << log, muls: 1 << (log - 6), reads: 1 << (log - 1), sha: 0, keccak: 0 };
            let (c, io, w) = circuit(shape, 4);
            for (target, profile) in [(BinTarget::Everyday80, BinZkProfile::Everyday80), (BinTarget::Common128, BinZkProfile::Common128)] {
                let at = format!("2^{log} AND rows, {} words, {target:?}", w.len());
                times::<BinExt192>(&gpu, &format!("{at}, 192"), &c, &io, &w, target, profile);
                times::<BinExt>(&gpu, &format!("{at}, 320"), &c, &io, &w, target, profile);
            }
        }
    }

    /// The least and the median of five proofs' times after an untimed one, transparent and hiding,
    /// on the CPU and on `gpu`, whose proof is the CPU's.
    fn times<E: MulField>(gpu: &GpuClient, label: &str, c: &LoadedSlabCircuit, io: &[u64], w: &[u64], target: BinTarget, profile: BinZkProfile) {
        fn run(mut prove: impl FnMut() -> Vec<u8>) -> (Vec<u8>, String) {
            let proof = prove();
            let mut ms: Vec<f64> = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    prove();
                    t.elapsed().as_secs_f64() * 1e3
                })
                .collect();
            ms.sort_by(f64::total_cmp);
            (proof, format!("{:.1} / {:.1}", ms[0], ms[2]))
        }
        let rng = || XofRng::from_seed([0x73; 32]);
        let transparent = || prove_slab_circuit_transparent_at::<E>(c, io, w, CONTEXT, target, DEST, &mut rng()).unwrap().to_bytes();
        let hiding = || prove_slab_circuit_at::<E>(c, io, w, CONTEXT, profile, DEST, &mut rng()).unwrap().to_bytes();
        for (mode, prove) in [("transparent", &transparent as &dyn Fn() -> Vec<u8>), ("hiding", &hiding)] {
            set_gpu_policy(GpuPolicy::Off);
            let (cpu, cpu_ms) = run(prove);
            let (made, gpu_ms) = run(|| try_with_gpu(gpu, prove).expect("a GPU scope").0);
            assert!(made == cpu, "{label} {mode}: the device's proof is the CPU's");
            println!("time {label} {mode}: CPU {cpu_ms} ms, GPU {gpu_ms} ms (least / median), {} B", cpu.len());
        }
    }

    #[test]
    #[ignore = "needs a Vulkan GPU"]
    fn a_changed_bit_in_any_component_of_a_gpu_made_proof_is_refused() {
        let Some(service) = service() else { return };
        let gpu = service.client();
        let (c, io, w) = circuit(LARGE, 5);
        let (t, _) = same_bytes(&gpu, "transparent", || transparent(&c, &io, &w, TARGET, DEST, true), Whole::wire);
        let (h, _) = same_bytes(&gpu, "hiding", || hiding(&c, &io, &w, PROFILE, DEST), Whole::wire);
        drop(gpu);
        drop(service);
        every_changed_component_is_refused("transparent, made on the GPU", &t, 64, |b| receive_transparent(&c, &io, true, b));
        every_changed_component_is_refused("hiding, made on the GPU", &h, 64, |b| receive_hiding(&c, &io, b));
    }

    /// The Solana bank step ([`bank_step`]): a circuit Lean emitted, received by the compiled sequence.
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit, and a Vulkan GPU"]
    fn a_bank_step_proof_made_on_the_gpu_has_the_cpu_bytes() {
        let Some(service) = service() else { return };
        let gpu = service.client();
        let (stem, c, w, io) = bank_step();
        let (t, _) = same_bytes(&gpu, &format!("{stem} transparent"), || transparent(&c, &io, &w, TARGET, DEST, true), Whole::wire);
        assert_eq!(receive_transparent(&c, &io, true, &t.wire()), Answer::Accepted);
        let (h, _) = same_bytes(&gpu, &format!("{stem} hiding"), || hiding(&c, &io, &w, PROFILE, DEST), Whole::wire);
        assert_eq!(receive_hiding(&c, &io, &h.wire()), Answer::Accepted);
    }
}
