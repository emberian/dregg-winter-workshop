// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the existing regional lookup with a step permutation and a single state table.
//! Both proofs stop at opening claims. Independently check the claims against the packed
//! data outside the timers. No row proof, PCS commitment or PCS opening is timed.
//!
//! DSIG_THREADS=1 DSIG_HOTWIRE_REPS=10 cargo test --locked --profile measure \
//!     -p dsig-slab --test hotwire_bench -- --nocapture --test-threads=1

use std::time::Instant;

use dsig_binfield::poly::{eq_at_index, mle_eval_bits};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::hotwire_link::{BlockPort, VirtualRead};
use dsig_slab::skew_mosaic::{Memory, PackedBook, Region, SkewMosaicBook, Statement, Step, Tier};
use dsig_slab::virtual_mosaic::{Owner, Segment};
use dsig_slab::{
    Bits, Claim, CoProver, CoVerifier, Layout, LoadedSlabCircuit, PointerLinkCo, SegId,
};

const STATE: usize = 16;
const WIDTH: usize = 64;
const INPUT: usize = WIDTH - 2 * STATE;
const OUTPUT: usize = WIDTH - STATE;

fn fixture(n: usize) -> (SkewMosaicBook, Statement, Vec<u8>) {
    // Empty SLBC bodies isolate link work. Each active lane has 32 local words
    // (including its flags), then disjoint input and output continuation segments.
    let mut header = b"SLBC".to_vec();
    for word in [1, WIDTH as u32, 0, 0, 0, 0, 0] {
        header.extend(word.to_le_bytes());
    }
    let region = |tier| Region {
        tier,
        circuit: LoadedSlabCircuit::from_slbc_bytes(&header).unwrap(),
        segments: [INPUT, STATE, STATE]
            .map(|words| Segment {
                words,
                owner: Owner::Direct,
            })
            .to_vec(),
        active: 0,
        continues: 1,
        entry: (INPUT..OUTPUT).collect(),
        exit: (OUTPUT..WIDTH).collect(),
        ports: vec![],
    };
    let book = SkewMosaicBook {
        continuation_arity: STATE,
        pc: 0,
        clock: 1,
        text: vec![],
        rodata: vec![],
        regions: vec![
            region(Tier::Fast),
            region(Tier::Fast),
            region(Tier::Fallback),
        ],
    };
    // Alternate same-tier regions until the terminal fallback. Packing by
    // region breaks chronological order. At T=252 both fast regions have padding.
    let pc = |t: usize| if t + 1 >= n { 2 } else { t % 2 };
    let state = |t: usize| {
        let mut words = vec![pc(t) as u64, t as u64];
        words.extend(
            (2..STATE).map(|j| ((t * STATE + j) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)),
        );
        words
    };
    let statement = Statement {
        entry: state(0),
        exit: state(n),
        initial: Memory::new(),
        final_memory: Memory::new(),
        tape: vec![],
    };
    let steps: Vec<_> = (0..n)
        .map(|t| {
            let mut direct = vec![1, u64::from(t + 1 < n)];
            direct.extend((2..INPUT).map(|j| (t * INPUT + j) as u64));
            direct.extend(state(t));
            direct.extend(state(t + 1));
            Step {
                region: pc(t),
                direct,
            }
        })
        .collect();
    let bytes = book.witness_bytes(&steps).unwrap();
    (book, statement, bytes)
}

// The same host and pointer geometry as the ordinary regional proof. Counts
// are the exact active counts of the new plan, with one padded lane if empty.
fn regional(book: &SkewMosaicBook, packed: &PackedBook) -> (Layout, PointerLinkCo, Vec<u64>) {
    let vars = [0, 1, 2].map(|i| packed.active[i].next_power_of_two().ilog2() as usize);
    let lane = 6 + WIDTH.ilog2() as usize;
    let layout = Layout::new(&[
        ("a", lane + vars[0]),
        ("b", lane + vars[1]),
        ("c", lane + vars[2]),
        ("pa", 6 + vars[0]),
        ("pb", 6 + vars[1]),
        ("pc", 6 + vars[2]),
    ])
    .unwrap();
    let hosts = [0, 1, 2].map(|i| (SegId(i), SegId(i + 3), vars[i]));
    let link = book.continuation_link(&layout, &hosts).unwrap();
    let mut words = vec![0; layout.words()];
    for (i, rows) in packed.logical.iter().enumerate() {
        let range = layout.word_range(SegId(i));
        words[range.clone()].copy_from_slice(&rows[..range.len()]);
    }
    link.fill_pointers(&layout, &mut words);
    (layout, link, words)
}

// Compute the six requests from independently packed regional lanes. The
// timing assumes they have already been supplied by the regional argument.
fn reads(packed: &PackedBook) -> Vec<VirtualRead> {
    let mut tx = BinTranscript::new(b"hotwire-bench/requests");
    let mut requests = Vec::new();
    for (region, rows) in packed.logical.iter().enumerate() {
        let lanes = packed.active[region].next_power_of_two();
        for (after, base) in [(false, INPUT), (true, OUTPUT)] {
            let words: Vec<_> = rows
                .chunks_exact(WIDTH)
                .take(lanes)
                .flat_map(|row| row[base..base + STATE].iter().copied())
                .collect();
            let z = tx.challenge_fields::<BinExt>(6 + words.len().ilog2() as usize);
            let y = mle_eval_bits(&words, &z);
            requests.push(VirtualRead {
                region,
                after,
                columns: (0..STATE).collect(),
                claim: (z, y),
            });
        }
    }
    requests
}

// Independent requests on full regional tables. The integrated proof splits
// each into one local opening and the two corresponding virtual boundaries.
fn regional_claims(packed: &PackedBook) -> Vec<(usize, Claim)> {
    let mut tx = BinTranscript::new(b"hotwire-bench/regional");
    packed
        .region_layouts
        .iter()
        .enumerate()
        .map(|(i, region)| {
            let mut z =
                tx.challenge_fields::<BinExt>(6 + (WIDTH * region.lanes()).ilog2() as usize);
            z.resize(region.logical().bit_vars(), BinExt::ZERO);
            let y = mle_eval_bits(&packed.logical[i], &z);
            (i, (z, y))
        })
        .collect()
}

fn check_claims(words: &[u64], claims: &[Claim]) {
    assert!(!claims.is_empty());
    for (point, value) in claims {
        assert_eq!(mle_eval_bits(words, point), *value);
    }
}

fn timed<T>(run: impl FnOnce() -> T) -> (T, u128) {
    let start = Instant::now();
    let value = run();
    (value, start.elapsed().as_nanos())
}

fn repetitions() -> usize {
    std::env::var("DSIG_HOTWIRE_REPS").map_or(1, |s| s.parse::<usize>().unwrap().max(1))
}

#[test]
fn regional_and_cycle_links_on_the_same_witness() {
    for n in [1, 9, 252] {
        let (book, statement, bytes) = fixture(n);
        let ordinary = book.prepare(&statement, &bytes).unwrap();
        let requests = reads(&ordinary);
        let regional_reads = regional_claims(&ordinary);
        let verifier = book.hotwire_plan(&statement, n, &ordinary.active).unwrap();
        assert!(book.prepare_hotwire(&statement, &bytes, n + 1).is_err());
        for rep in 0..if n == 252 { repetitions() } else { 1 } {
            let (packed, plain_ns) = timed(|| book.prepare(&statement, &bytes).unwrap());
            let ((layout, link, words), fill_ns) = timed(|| regional(&book, &packed));
            let (hot, hot_ns) = timed(|| book.prepare_hotwire(&statement, &bytes, n).unwrap());
            let (dense, tile_ns) = timed(|| hot.plan.layout.committed_table(&hot.words).unwrap());
            assert_eq!(
                dense.as_deref().unwrap_or(&hot.words).len(),
                verifier.layout.committed_words()
            );
            assert_eq!(hot.plan.layout, verifier.layout);
            // Only the 32 local words and one pointer per step, plus one state per boundary.
            assert_eq!(
                verifier.layout.committed_data_bits(),
                64 * ((INPUT + 1) * n + STATE * (n + 1))
            );
            assert_eq!(hot.logical, packed.logical);
            assert_eq!(hot.memory, packed.memory);
            let tx = || BinTranscript::new(b"hotwire-bench/link");
            let mut rng = XofRng::from_seed([9; 32]);
            let table = Bits {
                layout: &layout,
                words: &words,
            };
            let ((proof, claims), prove_ns) =
                timed(|| link.prove(&table, &mut rng, &mut tx()).unwrap());
            let (verified, verify_ns) = timed(|| link.verify(&layout, &proof, &mut tx()).unwrap());
            assert_eq!(verified, claims);
            let cycle = &hot.plan.link;
            let table = Bits {
                layout: &hot.plan.layout,
                words: &hot.words,
            };
            let ((hproof, hclaims), hprove_ns) =
                timed(|| cycle.prove(&table, &requests, &mut tx()).unwrap());
            let (hverif, hverify_ns) = timed(|| {
                verifier
                    .link
                    .verify(&verifier.layout, &requests, &hproof, &mut tx())
                    .unwrap()
            });
            assert_eq!(hverif, hclaims);
            let ((book_proof, book_claims), book_prove_ns) =
                timed(|| hot.prove_links(&regional_reads, &[], &mut tx()).unwrap());
            let (book_verified, book_verify_ns) = timed(|| {
                verifier
                    .verify_links(&regional_reads, &[], &book_proof, &mut tx())
                    .unwrap()
            });
            assert_eq!(book_verified, book_claims);
            assert!(book_claims.owners.is_empty());
            // Two endpoints and the cycle pointer, plus the local words,
            // two state reads and two flag checks for each nonempty region.
            let live = packed.active.iter().filter(|&&count| count > 0).count();
            assert_eq!(book_claims.table.len(), 3 + 5 * live);
            check_claims(&words, &claims);
            check_claims(&hot.words, &hclaims);
            check_claims(&hot.words, &book_claims.table);
            println!(
                "T={n} rep={rep} active={:?} threads={} cols={STATE} ordinary_data_bits={} hot_data_bits={} \
                 ordinary_table_bits={} hot_table_bits={} ordinary_claims={} hot_claims={} plain_ns={plain_ns} \
                 fill_ns={fill_ns} hot_ns={hot_ns} tile_ns={tile_ns} prove_ns={prove_ns} hprove_ns={hprove_ns} \
                 verify_ns={verify_ns} hverify_ns={hverify_ns} book_claims={} \
                 book_prove_ns={book_prove_ns} book_verify_ns={book_verify_ns}",
                packed.active,
                dsig_field::par::threads(),
                layout.committed_data_bits(),
                table.layout.committed_data_bits(),
                layout.committed_words() * 64,
                table.layout.committed_words() * 64,
                claims.len(),
                hclaims.len(),
                book_claims.table.len(),
            );
        }
    }
}

/// Address preparation and shifted equality only. The one-word comparison
/// explicitly materializes one independent address per word. Both variants
/// use identical RAM geometry and produce identical weights.
#[test]
fn one_base_for_a_block_crossing_three_digits() {
    let mut widths = [4; 16];
    widths[15] = 1;
    let mut tx = BinTranscript::new(b"hotwire-bench/port");
    let point = tx.challenge_fields::<BinExt>(61);
    let base = 0xfff;
    for n in [2, 25] {
        let expected: Vec<_> = (0..n).map(|i| eq_at_index(&point, base + i)).collect();
        for rep in 0..repetitions() {
            let (ports, separate_ns) = timed(|| {
                (0..n)
                    .map(|i| BlockPort::new(8 * (base + i) as u64, 1, 0, &widths).unwrap())
                    .collect::<Vec<_>>()
            });
            let (block, base_ns) =
                timed(|| BlockPort::new(8 * base as u64, n, 0, &widths).unwrap());
            let (single, single_ns) = timed(|| {
                ports
                    .iter()
                    .map(|p| p.shifted(0, &point).unwrap())
                    .collect::<Vec<_>>()
            });
            let (shifted, shifted_ns) = timed(|| {
                (0..n)
                    .map(|i| block.shifted(i, &point).unwrap())
                    .collect::<Vec<_>>()
            });
            assert_eq!(single, expected);
            assert_eq!(shifted, expected);
            let words = block.indicators().len();
            assert_eq!(words, 4);
            println!(
                "block={n} rep={rep} separate_words={} base_words={words} separate_ns={separate_ns} \
                 base_ns={base_ns} single_ns={single_ns} shifted_ns={shifted_ns}",
                n * words,
            );
        }
    }
}
