//! The receivers of this module against the compiled Lean ones.
//!
//! Most of these run a receiver on random values in place of a proof, in the mode [`Trace`], whose
//! checks pass whatever they are given and are kept: so every draw, every factor of every product,
//! every checked value and the claims are compared on any statement, with nothing decided by a
//! first failed check. The hiding mode runs the same way on a [`Recorder`], whose checks are
//! queries. Then honest proofs, with each of their elements changed in turn, are accepted or refused
//! by both.
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, GF2_64};
use dsig_field::rng::{SplitMix64, XofRng};

use crate::arx::{ArxCo, ArxProgram, lean};
use crate::claim_batch::{ClaimView, Identity};
use crate::claim_batch_lean::{Padded, TilingWeight};
use crate::flat_lean::{FlatRun, Receivers};
use crate::hidden::{Algebra, Coprocessor, Hid, HiddenShape, Plain, PublicHeader, Recorder, Tx, Val};
use crate::intmul::{IntMulCo, IntMulPart, LinShape, MulField, MulShape, ProdShape, SumShape, mask_vars_in};
use crate::intmul_lean::{Arena, GroupRows, GroupWords, Labels, plan_words};
use crate::layout::{Axis, Layout, SegId};
use crate::slab::Bits;

/// The mode whose every check passes, and which keeps the products' factors and the checked
/// values.
#[derive(Default, Debug, PartialEq)]
struct Trace<E> {
    products: Vec<[E; 2]>,
    checks: Vec<E>,
}

impl<E: ChallengeField> Algebra<E> for Trace<E> {
    type V = E;
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<E> {
        t.absorb_ext(label, sent);
        sent.to_vec()
    }
    fn mul(&mut self, a: E, b: E) -> E {
        self.products.push([a, b]);
        a * b
    }
    fn reduce_round(&mut self, _: E, _: &[E], _: usize, _: E) -> Option<E> {
        None
    }
    fn zero(&mut self, x: E) -> bool {
        self.checks.push(x);
        true
    }
}

/// What a run left: whether it failed, the values it received, its draws, its scratch list's last
/// entries (none when it failed) and the transcript's next challenge.
#[derive(Debug, PartialEq)]
struct Left<E, V> {
    failed: bool,
    received: usize,
    draws: Vec<E>,
    tail: Vec<V>,
    next: E,
}

const BY: [Receivers; 2] = [Receivers::Rust, Receivers::Lean];

type Receive<A, E> = crate::flat_lean::Receive<A, E>;
/// A receiver on a recorder of any proof.
type Hiding<E> = for<'x> fn(&mut Arena<'_, Recorder<'x, E>, E>, &[u64], u64, u64) -> u64;

fn run<E: MulField, A: Algebra<E>>(
    by: Receivers,
    receive: Receive<A, E>,
    (alg, mut tx): (&mut A, BinTranscript),
    labels: Labels,
    words: &[u64],
    sent: &[E],
    tail: usize,
) -> Left<E, A::V> {
    let mut arena = match by {
        Receivers::Rust => Arena::new_native(alg, &mut tx, labels, sent),
        Receivers::Lean => Arena::new(alg, &mut tx, labels, sent, words),
    };
    let t = receive(&mut arena, words, 0, 0);
    let failed = arena.failed() || t != arena.scratch().len() as u64;
    let last = if failed { Vec::new() } else { arena.scratch()[t as usize - tail..].to_vec() };
    let tail = last.into_iter().map(|h| arena.carried(h)).collect();
    let (received, draws) = (arena.received(), arena.point().to_vec());
    drop(arena);
    Left { failed, received, draws, tail, next: tx.challenge_field() }
}

fn start() -> BinTranscript {
    BinTranscript::new(b"native-parity")
}

fn rand<E: ChallengeField>(rng: &mut XofRng) -> E {
    E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>())
}

fn rands<E: ChallengeField>(rng: &mut XofRng, n: usize) -> Vec<E> {
    (0..n).map(|_| rand(rng)).collect()
}

/// Both receivers on `words` and random values: traced, on a recorder with its product check, and
/// on too few values. `clear` of the values are public messages.
fn same_run<E: MulField>(
    what: &str,
    (traced, hiding): (Receive<Trace<E>, E>, Hiding<E>),
    labels: Labels,
    words: &[u64],
    (tail, clear): (usize, usize),
    rng: &mut XofRng,
) {
    let mut sent: Vec<E> = rands(rng, 6000);
    let [rust, lean] = BY.map(|by| {
        let mut alg = Trace::default();
        let left = run(by, traced, (&mut alg, start()), labels, words, &sent, tail);
        (left, alg)
    });
    assert!(!lean.0.failed, "{what}: the compiled receiver ran to its end");
    assert_eq!(rust, lean, "{what}");
    let (count, products) = (lean.0.received, lean.1.products.len());
    sent.truncate(count);
    for short in [0, rng.next_u64() as usize % count, count - 1] {
        let [rust, lean] = BY.map(|by| {
            let left = run(by, traced, (&mut Trace::default(), start()), labels, words, &sent[..short], tail);
            (left.failed, left.received, left.draws, left.next)
        });
        assert!(lean.0);
        assert_eq!(rust, lean, "{what}: {short} of {count} values");
    }
    // Products, cross terms and opened values of any value: the checks are queries.
    let [wires, cross, opened]: [Vec<E>; 3] = core::array::from_fn(|_| rands(rng, products));
    let shape = HiddenShape { sends: count - clear, products };
    let hid = BY.map(|by| {
        let mut rec = Recorder::verifier(5, shape, &wires);
        let left = run(by, hiding, (&mut rec, start()), labels, words, &sent, tail);
        let mut tx = BinTranscript::new(b"native-parity/seal");
        let queries = rec.seal_verifier_by(by, &cross, &opened, &mut tx);
        assert!(queries.is_some(), "{what}: the product check ran");
        (left, queries, tx.challenge_field::<E>())
    });
    assert!(!hid[1].0.failed);
    assert_eq!(hid[0], hid[1], "{what}, hiding");
}

/// One of `few`, or a number up to `most`.
fn size(rng: &mut XofRng, few: &[u64], most: u64) -> u64 {
    if rng.next_u64() & 1 == 0 { few[rng.next_u64() as usize % few.len()] } else { 1 + rng.next_u64() % most }
}

fn weight(rng: &mut XofRng, d: usize) -> [u64; 5] {
    let k = rng.next_u64() as usize % (64 * d);
    match rng.next_u64() % 4 {
        0 => [1, 0, 0, 0, 0],
        1 => core::array::from_fn(|i| if i == k / 64 { 1 << (k % 64) } else { 0 }),
        2 => core::array::from_fn(|i| if i < d { rng.next_u64() } else { 0 }),
        _ => [rng.next_u64(), 0, 0, 0, 0],
    }
}

/// The words of a random multiplier statement, with its `m` and columns.
fn multiplier<E: MulField>(rng: &mut XofRng) -> (Vec<u64>, usize, usize) {
    let d = E::WORDS;
    let (n, m) = (rng.next_u64() % 8, 4 + rng.next_u64() % 12);
    let mut cols = 0;
    let mut held: Vec<(u64, Vec<_>, Vec<_>, Vec<u32>, Option<(u64, u64, u64, u64)>)> = Vec::new();
    for _ in 0..1 + rng.next_u64() % 3 {
        let most = 64 * d as u64;
        let prods: Vec<_> = (0..1 + rng.next_u64() % 3)
            .map(|_| (weight(rng, d), size(rng, &[1, 64, 65, 128, most], most), size(rng, &[1, 2, 64, 65, most], most)))
            .collect();
        let lins: Vec<_> = (0..1 + rng.next_u64() % 3).map(|_| (weight(rng, d), size(rng, &[1, 64, 128, 130], 700))).collect();
        cols += prods.iter().map(|p| p.2 as usize).sum::<usize>();
        let runs = prods.iter().flat_map(|p| [p.1, p.2]).chain(lins.iter().map(|l| l.1));
        let row_words = runs.map(|b| b.div_ceil(64)).sum::<u64>();
        let space = 1u64 << m;
        if rng.next_u64() % 3 == 0 {
            let (s, i) = (rng.next_u64() % (m + 1), rng.next_u64() % (n + 1));
            let i = i.min(m - s);
            let (hi, p) = (rng.next_u64() % (1 << (m - s - i)), rng.next_u64() % ((1 << (n - i)) + 1));
            let rows = (0..p * row_words).map(|_| (rng.next_u64() % (1 << s)) as u32).collect();
            held.push((p << i, prods, lins, rows, Some((s, i, hi, p))));
        } else {
            let count = [1 << n, rng.next_u64() % ((1 << n) + 1)][rng.next_u64() as usize % 2];
            // Consecutive words, progressions of any stride with a few words out of place, any words.
            let (kind, stride, base) = (rng.next_u64() % 4, rng.next_u64() % 40, rng.next_u64() % space);
            let mut rows: Vec<u32> = (0..count * row_words)
                .map(|k| {
                    let (x, u) = (k / row_words, k % row_words);
                    let at = match kind {
                        0 => k,
                        1 | 2 => base + x * stride + u,
                        _ => rng.next_u64(),
                    };
                    at.min(if kind == 3 { u64::MAX } else { space - 1 }) as u32 & (space - 1) as u32
                })
                .collect();
            if kind == 2 && !rows.is_empty() {
                let at = rng.next_u64() as usize % rows.len();
                rows[at] = (rng.next_u64() % space) as u32;
            }
            held.push((count, prods, lins, rows, None));
        }
    }
    let groups: Vec<GroupWords<'_>> = held
        .iter()
        .map(|(count, prods, lins, rows, strided)| GroupWords {
            count: *count,
            prods: prods.clone(),
            lins: lins.clone(),
            rows: match *strided {
                None => GroupRows::Listed(rows),
                Some((s, i, hi, p)) => GroupRows::Strided { template: rows, s, i, hi, p },
            },
        })
        .collect();
    (plan_words(d, n as usize, m as usize, &groups), m as usize, cols)
}

fn multipliers<E: MulField>(seed: u8, cases: usize) {
    dsig_field::par::map_range(cases, 1, |case| {
        let mut from = [seed; 32];
        from[0] = case as u8;
        let rng = &mut XofRng::from_seed(from);
        let (words, m, cols) = multiplier::<E>(rng);
        let mm = super::clog((E::WORDS * cols) as u64).max(1) as usize;
        let hiding: Hiding<E> = |arena, words, a, b| crate::intmul_lean::receive_raw(arena, words, a, b);
        same_run(&format!("statement {case}"), (crate::intmul_lean::receive_raw, hiding), crate::intmul::LABELS, &words, (14 + m + mm, cols), rng);
    });
}

#[test]
fn random_multipliers_run_as_the_compiled_lean() {
    multipliers::<BinExt>(0x11, 60);
    multipliers::<BinExt192>(0x12, 60);
}

/// Statements with one word changed are accepted or refused by both.
#[test]
fn changed_multiplier_words_are_taken_or_refused_alike() {
    let mut rng = XofRng::from_seed([0x13; 32]);
    let mut counts = [0; 2];
    for _ in 0..300 {
        let (words, ..) = multiplier::<BinExt>(&mut rng);
        assert!(super::intmul::plan_ok(&words) && crate::intmul_lean::plan_ok(&words));
        for _ in 0..20 {
            let mut w = words.clone();
            // The header, the first records and any word.
            let at = rng.next_u64() as usize % [4, w.len().min(60), w.len()][rng.next_u64() as usize % 3];
            w[at] = match rng.next_u64() % 5 {
                0 => w[at] + 1,
                1 => w[at].saturating_sub(1),
                2 => [0, 1, 5, 6, 40, 41, 320, 321, 1023, 1024, 4096, 4097][rng.next_u64() as usize % 12],
                3 => rng.next_u64() % 64,
                _ => 1 << (rng.next_u64() % 13),
            };
            // The compiled code sums a record's runs before it bounds their count, so a record read
            // from the wrong place is given to it only when that count is small.
            let rd = |i: u64| w.get(i as usize).copied().unwrap_or(0);
            if (0..rd(2).min(1024)).any(|g| [1, 2].iter().any(|k| rd(rd(4 + g).wrapping_add(*k)) >= 1 << 13)) {
                assert!(!super::intmul::plan_ok(&w));
                continue;
            }
            let ok = crate::intmul_lean::plan_ok(&w);
            assert_eq!(super::intmul::plan_ok(&w), ok, "word {at} of {words:?} at {}", w[at]);
            counts[usize::from(ok)] += 1;
        }
    }
    assert!(counts.iter().all(|&c| c > 500), "{counts:?}");
}

/// The bytes of a random `ARXP` program.
fn program(rng: &mut XofRng) -> Vec<u8> {
    let width = if rng.next_u64() & 1 == 0 { 32u32 } else { 64 };
    let word = |rng: &mut XofRng| if width == 64 { rng.next_u64() } else { rng.next_u64() >> 32 };
    let inputs = 1 + rng.next_u64() as usize % 6;
    let len = rng.next_u64() as usize % 40;
    let mut ops: Vec<u8> = Vec::new();
    let mut count = 0;
    // Registers near the end, so that chains are long.
    let pick = |rng: &mut XofRng, regs: usize| if rng.next_u64() & 1 == 0 { rng.next_u64() as usize % regs } else { regs - 1 - rng.next_u64() as usize % regs.min(4) };
    while count < len {
        let regs = inputs + count;
        let tag = [0u8, 0, 1, 2, 2, 2, 3, 3, 6, 7, 8, 9, 10, 4][rng.next_u64() as usize % 14];
        if tag == 4 && width == 32 {
            continue;
        }
        ops.push(tag);
        count += 1;
        let mut regs_of = |rng: &mut XofRng, n: usize| (0..n).for_each(|_| ops.extend((pick(rng, regs) as u32).to_le_bytes()));
        match tag {
            0 | 7 | 8 => regs_of(rng, 2),
            1 | 9 => {
                regs_of(rng, 1);
                ops.extend(word(rng).to_le_bytes());
            }
            2 => {
                ops.extend(word(rng).to_le_bytes());
                let terms = rng.next_u64() as usize % 6;
                ops.extend((terms as u32).to_le_bytes());
                let only_ids = rng.next_u64() % 3 == 0;
                for _ in 0..terms {
                    ops.extend((pick(rng, regs) as u32).to_le_bytes());
                    let tag = if only_ids { 0 } else { rng.next_u64() as u8 % 4 };
                    ops.extend([tag, if tag == 0 { 0 } else { (rng.next_u64() % u64::from(width)) as u8 }]);
                }
            }
            3 => regs_of(rng, 3),
            6 => regs_of(rng, 1),
            10 => {
                regs_of(rng, 1);
                ops.extend((rng.next_u64() as u32 % width).to_le_bytes());
            }
            _ => {
                // A product of inputs and its high word.
                let xy: Vec<u8> = (0..2).flat_map(|_| (rng.next_u64() as u32 % inputs as u32).to_le_bytes()).collect();
                ops.extend(&xy);
                ops.push(5);
                ops.extend(&xy);
                count += 1;
            }
        }
    }
    let outputs = 1 + rng.next_u64() as usize % 5;
    let mut out = b"ARXP".to_vec();
    [1, width, inputs as u32, count as u32, outputs as u32].iter().for_each(|x| out.extend(x.to_le_bytes()));
    out.extend(ops);
    (0..outputs).for_each(|_| out.extend((rng.next_u64() as u32 % (inputs + count) as u32).to_le_bytes()));
    out
}

const HASHES: [&[u8]; 3] = [
    include_bytes!("../../descriptors/blake3_compress.arxp"),
    include_bytes!("../../descriptors/sha256_compress.arxp"),
    include_bytes!("../../descriptors/sha512_compress.arxp"),
];

/// `f` on `ArxCo`'s statement words of the program `bytes` at `rows` 64-bit rows of instances.
fn with_arx<R>(bytes: &[u8], rows: usize, f: impl FnOnce(&ArxCo<'_>, &Layout) -> R) -> R {
    let p = ArxProgram::from_bytes(bytes).expect("a well-formed program");
    let n = rows * 64 / p.width;
    let segments = ArxCo::segments(&p, "arx", n);
    let named: Vec<(&str, usize)> = segments.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    let layout = Layout::new(&named).unwrap();
    f(&ArxCo::in_layout(&p, &layout, "arx", n).unwrap(), &layout)
}

#[test]
fn random_and_hash_programs_run_as_the_compiled_lean() {
    let cases = 160;
    let split = dsig_field::par::map_range(cases, 1, |case| {
        let mut seed = [0x21; 32];
        seed[0] = case as u8;
        let rng = &mut XofRng::from_seed(seed);
        let bytes = HASHES.get(case).map_or_else(|| program(rng), |b| b.to_vec());
        let rows = 1 + rng.next_u64() as usize % 14;
        with_arx(&bytes, rows, |co, _| {
            let words = co.statement_words();
            assert!(super::arx::words_ok(&words) && lean::words_ok(&words), "program {case}");
            // The row point, the positions point and the values.
            let per = 1 + usize::from(words[7] != 0);
            let half = usize::from(words[0] == 32);
            let tail = (words[8] - 1 + words[10]) as usize - half + words[6] as usize + half + per * words[4] as usize;
            let hiding: Hiding<BinExt> = |arena, words, a, b| lean::receive_raw(arena, words, a, b);
            same_run(&format!("program {case}, {} ops", words[2]), (lean::receive_raw, hiding), lean::LABELS, &words, (tail, 0), rng);
            per == 2
        })
    });
    assert!(split.iter().any(|&s| s) && split.iter().any(|&s| !s), "split and unsplit slots");
}

#[test]
fn changed_program_words_are_taken_or_refused_alike() {
    let mut rng = XofRng::from_seed([0x22; 32]);
    let mut counts = [0; 2];
    for _ in 0..300 {
        let words = with_arx(&program(&mut rng), 1 + rng.next_u64() as usize % 6, |co, _| co.statement_words());
        for _ in 0..30 {
            let mut w = words.clone();
            let at = rng.next_u64() as usize % [12, w.len()][rng.next_u64() as usize % 2];
            w[at] = match rng.next_u64() % 6 {
                0 => w[at].wrapping_add(1),
                1 => w[at].saturating_sub(1),
                2 => w[at] ^ 1 << (rng.next_u64() % 12),
                3 => rng.next_u64() % 12,
                4 => 256 * (rng.next_u64() % 5) + rng.next_u64() % 65,
                _ if at >= 10 => rng.next_u64(),
                _ => 1 << (rng.next_u64() % 8),
            };
            let ok = lean::words_ok(&w);
            assert_eq!(super::arx::words_ok(&w), ok, "word {at} of {words:?} at {}", w[at]);
            counts[usize::from(ok)] += 1;
        }
    }
    assert!(counts.iter().all(|&c| c > 300), "{counts:?}");
}

/// The run `honest` after the header bound in `tx`, with every element of its proof changed in turn,
/// by both receivers in the transparent mode: the same verdict, claims and transcript, and a refusal
/// of every change.
fn every_change_is_refused_alike<E: MulField>(what: &str, tx: &BinTranscript, honest: &FlatRun<'_, Plain, E>, tail: usize) {
    let words = honest.statement.words().expect("a run with its words").into_owned();
    let (receive, labels) = (honest.receive, honest.labels);
    let both = |sent: &[E]| {
        let [rust, lean] = BY.map(|by| run(by, receive, (&mut Plain, tx.clone()), labels, &words, sent, tail));
        assert_eq!(rust, lean, "{what}");
        !rust.failed && rust.received == sent.len()
    };
    assert!(both(&honest.sent), "{what}: the proof");
    let sent = &honest.sent;
    let refused = dsig_field::par::map_range(sent.len(), 1, |i| {
        let mut changed = sent.clone();
        changed[i] += E::ONE;
        !both(&changed)
    });
    assert!(refused.iter().all(|&r| r), "{what}: {refused:?}");
    let mut more = sent.clone();
    more.push(E::ONE);
    assert!(!both(&more), "{what}: one value more");
    assert!(!both(&sent[..sent.len() - 1]), "{what}: one value fewer");
}

fn multiplier_proof<E: MulField>(what: &str, strided: bool) {
    let shape = SumShape {
        prods: vec![ProdShape { weight: [1, 0, 0, 0, 0], a_bits: 64, b_bits: 64 }],
        lins: vec![LinShape { weight: [1, 0, 0, 0, 0], bits: 128 }],
    };
    assert_eq!(shape, SumShape::from(MulShape::WORD));
    let rows = if strided { 32usize } else { 24 };
    let layout = Layout::new(&[("w", 6 + 7), ("mask", mask_vars_in::<E>(core::iter::once(&shape)))]).unwrap();
    let part = if strided {
        IntMulPart::strided(shape, vec![0, 1, 2, 3], 0, 4, rows).unwrap()
    } else {
        IntMulPart::listed(shape, (0..4 * rows as u32).collect()).unwrap()
    };
    let co = IntMulCo::<E>::batch(&layout, "w", "mask", vec![part]).unwrap();
    let mut rng = SplitMix64::new(9);
    let mut words = vec![0; layout.words()];
    for row in words[layout.word_range(co.seg)].chunks_mut(4).take(rows) {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let c = u128::from(a) * u128::from(b);
        row.copy_from_slice(&[a, b, c as u64, (c >> 64) as u64]);
    }
    let mut rng = XofRng::from_seed([0x31; 32]);
    co.fill_mask(&layout, &mut words, &mut rng);
    let (proof, _) = co.prove_in(&Bits { layout: &layout, words: &words }, &mut rng, &mut Tx::plain(&mut start())).unwrap();
    let mut tx = start();
    co.bind(&layout, &mut PublicHeader::new(&mut tx)).unwrap();
    every_change_is_refused_alike(what, &tx, &co.flat_run(&layout, &proof).unwrap(), 14);
}

#[test]
fn every_changed_element_of_a_multiplier_proof_is_refused_alike() {
    multiplier_proof::<BinExt>("listed at 320", false);
    multiplier_proof::<BinExt192>("strided at 192", true);
}

/// The claims of a layout as the coprocessors make them: any point, a segment's points lifted, and
/// sub-cubes at Boolean selectors.
fn claim_points<E: ChallengeField>(layout: &Layout, rng: &mut XofRng) -> Vec<Vec<E>> {
    let mut out: Vec<Vec<E>> = (0..2).map(|_| rands(rng, layout.bit_vars())).collect();
    for s in 0..layout.segments().len() {
        let vars = layout.segment(SegId(s)).vars;
        out.push(layout.lift(SegId(s), &rands(rng, vars)));
        if vars > 7 {
            out.push(layout.lift_sub(SegId(s), &rands(rng, vars - 2), rng.next_u64() as usize % 4));
        }
    }
    out
}

fn views() -> Vec<(Layout, Vec<Vec<u64>>)> {
    let plain = Layout::new(&[("a", 10), ("b", 7), ("c", 13), ("d", 6)]).unwrap();
    let tiled = Layout::tiled(&[
        ("lanes", &[Axis::zero(3, 5), Axis::repeat(2, 3)]),
        ("w", &[Axis::whole(4)]),
        ("pad", &[Axis::repeat(4, 11)]),
        ("tail", &[Axis::zero(5, 21), Axis::zero(1, 1)]),
        ("word", &[]),
    ])
    .unwrap();
    let body: &[Axis] = &[Axis::zero(3, 3)];
    let slots: &[Axis] = &[Axis::whole(1), Axis::zero(1, 2), Axis::only(1, 1)];
    let parts = Layout::tiled_parts(&[("lane", &[body, slots]), ("other", &[&[Axis::zero(4, 9)]])]).unwrap();
    [plain, tiled, parts]
        .into_iter()
        .map(|l| {
            let reserved = l.place_with_reserved(l.committed_vars().max(16) + 1, &[(0, 3), (40, 8)], 10, 4).unwrap();
            let words = vec![l.shape_words(), reserved.shape_words()];
            (l, words)
        })
        .collect()
}

fn claim_batches<E: MulField>(rng: &mut XofRng) {
    let mut cases: Vec<(Vec<u64>, Vec<Vec<E>>)> = vec![(Identity(14).shape_words(), (0..5).map(|_| rands(rng, 14)).collect())];
    for (layout, words) in views() {
        for w in words {
            cases.push((w, claim_points(&layout, rng)));
        }
    }
    for (case, (words, points)) in cases.iter().enumerate() {
        let points: Vec<&[E]> = points.iter().map(Vec::as_slice).collect();
        let (k, nc) = (points.len(), words[2] as usize);
        let sent: Vec<E> = rands(rng, 2 * nc + 1);
        let given: Vec<E> = rands(rng, k);
        let values: Vec<E> = rands(rng, k);
        for (deferred, sent) in [(None, &sent[..]), (Some(&given[..]), &sent[..]), (None, &sent[..2 * nc]), (None, &sent[..3])] {
            let [rust, lean] = BY.map(|by| {
                let (mut alg, mut tx) = (Trace::default(), start());
                let r = match by {
                    Receivers::Rust => super::flat::claim_batch(&mut alg, &mut tx, words, &points, values.clone(), deferred, sent),
                    Receivers::Lean => crate::claim_batch_lean::receive(&mut alg, &mut tx, words, &points, values.clone(), deferred, sent),
                };
                let r = r.map(|r| (r.point, r.value, r.weight, r.initial));
                (r.is_some().then_some((r, alg)), tx.challenge_field::<E>())
            });
            assert_eq!(lean.0.is_some(), sent.len() == 2 * nc + 1);
            assert_eq!(rust, lean, "claims {case}");
        }
        let carried: Vec<Hid<E>> = values.iter().enumerate().map(|(i, &v)| Hid::padded(v, 3 * i) * rand::<E>(rng) + Hid::slot(7)).collect();
        let [rust, lean] = BY.map(|by| {
            let (mut alg, mut tx) = (Padded::new(100), start());
            let r = match by {
                Receivers::Rust => super::flat::claim_batch(&mut alg, &mut tx, words, &points, carried.clone(), None, &sent),
                Receivers::Lean => crate::claim_batch_lean::receive(&mut alg, &mut tx, words, &points, carried.clone(), None, &sent),
            }
            .expect("a run whose check is a query");
            (r.point, r.value, r.weight, r.initial, alg.queries, tx.challenge_field::<E>())
        });
        assert_eq!(rust, lean, "claims {case}, hiding");
        let rho: Vec<E> = rands(rng, nc);
        let lean = TilingWeight::new(words.clone()).and_then(|mut w| w.each(&rho, &points));
        assert!(lean.is_some());
        assert_eq!(super::flat::tiling_weights(words, &rho, &points), lean, "claims {case}: each weight");
    }
}

#[test]
fn claim_batches_run_as_the_compiled_lean() {
    let mut rng = XofRng::from_seed([0x41; 32]);
    for _ in 0..4 {
        claim_batches::<BinExt>(&mut rng);
        claim_batches::<BinExt192>(&mut rng);
    }
}

#[test]
fn changed_view_words_are_taken_or_refused_alike() {
    let mut rng = XofRng::from_seed([0x42; 32]);
    let mut counts = [0; 2];
    for words in views().into_iter().flat_map(|v| v.1) {
        for _ in 0..1500 {
            let mut w = words.clone();
            let at = rng.next_u64() as usize % w.len();
            w[at] = match rng.next_u64() % 4 {
                0 => w[at] + 1,
                1 => w[at].saturating_sub(1),
                2 => rng.next_u64() % 70,
                _ => rng.next_u64() % 4,
            };
            let ok = crate::claim_batch_lean::words_ok(&w);
            assert_eq!(super::flat::words_ok(&w), ok, "word {at} of {words:?} at {}", w[at]);
            counts[usize::from(ok)] += 1;
        }
    }
    assert!(counts.iter().all(|&c| c > 500), "{counts:?}");
}

/// The bank fold on random queries of shared slots, on queries that cancel, and on public ones.
#[test]
fn bank_folds_are_the_compiled_lean() {
    let mut rng = XofRng::from_seed([0x43; 32]);
    let both = |queries: &[SparseQuery<BinExt>]| {
        let [rust, lean] = BY.map(|by| {
            let mut tx = start();
            let q = match by {
                Receivers::Rust => super::flat::fold(&mut tx, queries),
                Receivers::Lean => crate::seal_lean::fold(&mut tx, queries),
            };
            (q, tx.challenge_ext())
        });
        assert_eq!(rust, lean);
        rust.0
    };
    assert_eq!(both(&[]), Some(None));
    for n in 1..30usize {
        let queries: Vec<SparseQuery<BinExt>> = (0..n)
            .map(|_| {
                let v = (0..rng.next_u64() % 9).fold(Hid::from(rand::<BinExt>(&mut rng)), |v, _| v + Hid::slot(rng.next_u64() as usize % 12) * rand(&mut rng));
                SparseQuery { value: v.public_part(), terms: v.terms }
            })
            .collect();
        both(&queries);
    }
    let public = |value| SparseQuery { terms: Vec::new(), value };
    assert_eq!(both(&[public(BinExt::ZERO)]), Some(None));
    assert_eq!(both(&[public(BinExt::ZERO), public(BinExt::ONE)]), None);
}

/// Honest arx proofs of two hash programs, one of each register width.
#[test]
fn every_changed_element_of_an_arx_proof_is_refused_alike() {
    for (bytes, rows) in [(HASHES[0], 3), (HASHES[2], 2)] {
        with_arx(bytes, rows, |co, layout| {
            let p = co.program;
            let mut rng = XofRng::from_seed([0x51; 32]);
            let mask = u64::MAX >> (64 - p.width);
            let ins: Vec<Vec<u64>> = (0..co.instances).map(|_| (0..p.inputs).map(|_| rng.next_u64() & mask).collect()).collect();
            let mut words = vec![0; layout.words()];
            co.fill(layout, &ins, &mut words);
            let (proof, _) = co.prove_in(&Bits { layout, words: &words }, &mut rng, &mut Tx::plain(&mut start())).unwrap();
            let mut tx = start();
            co.absorb_header(layout, &mut PublicHeader::new(&mut tx)).unwrap();
            every_change_is_refused_alike("a hash", &tx, &co.flat_run(layout, &proof).unwrap(), proof.values.len());
        });
    }
}
