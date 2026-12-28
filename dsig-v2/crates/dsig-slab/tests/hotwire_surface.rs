// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole proofs of the six calls emitted by SolanaLift.Surface.SkewTick.
//! Both receivers see the same transparent Qrom128 call. Here entry/exit PCs
//! and the remaining ticks determine the exact counts Hotwire publishes.
//! In general those counts disclose more than the ordinary lane capacities.
//!
//! DSIG_THREADS=1 DSIG_SLAB_TRACE=1 cargo test --locked --profile test \
//!     -p dsig-slab --test hotwire_surface -- --nocapture --test-threads=1

use dsig_binfield::wire::Reader;
use dsig_binfield::{BinExt, BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::SlabOpening;
use dsig_slab::skew_mosaic::{
    Error, Memory, SkewMode, SkewMosaicBook, SkewShape, Statement, Step, Tier, prove_public_hotwire_book,
    prove_skew_mosaic_book, verify_hotwire_book, verify_skew_mosaic_book,
};
use std::time::Instant;

const MODE: SkewMode = SkewMode::Transparent(BinTarget::Qrom128);

struct Tick<'a> {
    statement: Statement,
    witness: &'a [u8],
    active: [usize; 3],
    shape: SkewShape,
}

fn capacities(active: [usize; 3]) -> SkewShape {
    SkewShape {
        lanes: active.map(|n| if n == 0 { 0 } else { n.next_power_of_two() }).to_vec(),
    }
}

fn ticks(mut check: impl FnMut(&SkewMosaicBook, &Tick<'_>)) {
    let mut r = Reader::new(include_bytes!("../descriptors/tick.skw"));
    let n = r.count().unwrap();
    let key = r.part(n).unwrap();
    let book = SkewMosaicBook::from_bytes(key).unwrap();
    assert_eq!(book.key_bytes().unwrap(), key);
    assert_eq!((book.continuation_arity, book.pc, book.clock), (7, 0, 1));
    for reg in &book.regions {
        assert!(reg.circuit.is_word_and_only() && reg.circuit.word_system().num_rows() > 0);
    }
    let mut call = |entry: [u64; 7], exit: [u64; 7]| {
        // Receiver inputs come from the public call, independently of the witness.
        let active = [
            usize::from(entry[0] == 0),
            (entry[5] - exit[5]) as usize,
            usize::from(exit[0] == 2),
        ];
        assert_eq!(active.iter().sum::<usize>() as u64, exit[1] - entry[1]);
        assert_eq!(exit[6], entry[6] + 7 * active[1] as u64);
        let n = r.count().unwrap();
        let tick = Tick {
            statement: Statement {
                entry: entry.to_vec(),
                exit: exit.to_vec(),
                initial: Memory::new(),
                final_memory: Memory::new(),
                tape: vec![],
            },
            witness: r.part(n).unwrap(),
            active,
            shape: capacities(active),
        };
        check(&book, &tick);
    };
    for k in [3u64, 250, 0] {
        call([0, 0, 0, 1, 2, k, 1000], [2, k + 2, 0, 1, 2, 0, 1000 + 7 * k]);
    }
    // Carry the entire public tuple across each cut, resetting just its clock.
    let mut entry = [0, 0, 0, 1, 2, 250, 1000];
    for (steps, pc, left, balance) in [(101, 1, 150, 1700), (100, 1, 50, 2400), (51, 2, 0, 2750)] {
        let exit = [pc, steps, 0, 1, 2, left, balance];
        call(entry, exit);
        entry = exit;
        entry[book.clock] = 0;
    }
    r.finish().unwrap();
}

#[derive(Clone, Copy, Debug)]
enum Engine {
    Ordinary,
    Hotwire,
}

impl Engine {
    fn prove(self, book: &SkewMosaicBook, tick: &Tick, witness: &[u8]) -> Result<Vec<u8>, Error> {
        let s = &tick.statement;
        let mut rng = XofRng::from_seed([s.exit[book.clock] as u8; 32]);
        match self {
            Self::Ordinary => prove_skew_mosaic_book(book, s, witness, &tick.shape, MODE, &mut rng),
            Self::Hotwire => prove_public_hotwire_book(book, s, witness, &tick.active, MODE, &mut rng),
        }
    }

    fn verify(self, book: &SkewMosaicBook, tick: &Tick, s: &Statement, mode: SkewMode, proof: &[u8]) -> bool {
        match self {
            Self::Ordinary => verify_skew_mosaic_book(book, s, &tick.shape, mode, proof),
            Self::Hotwire => verify_hotwire_book(book, s, &tick.active, mode, proof),
        }
        .is_ok()
    }

    fn checked(self, book: &SkewMosaicBook, tick: &Tick) -> Vec<u8> {
        let s = &tick.statement;
        let start = Instant::now();
        let proof = self.prove(book, tick, tick.witness).unwrap();
        let middle = Instant::now();
        assert!(self.verify(book, tick, s, MODE, &proof));
        let verify_ns = middle.elapsed().as_nanos();
        let prove_ns = (middle - start).as_nanos();

        // Decode the verified wire outside the timers. Count actual layout
        // segments, including auxiliary tables, and the complete opening frame.
        let steps = tick.active.iter().sum();
        let (magic, layout) = match self {
            Self::Ordinary => (b"SKWMOSP1", book.proof_layout(s, &tick.shape, MODE).unwrap()),
            Self::Hotwire => (b"SKWHOTP1", book.hotwire_plan(s, steps, &tick.active).unwrap().layout),
        };
        let mut r = Reader::new(&proof);
        r.tag(magic).unwrap();
        let opening_bytes = r.count().unwrap();
        let opening = SlabOpening::from_bytes(r.part(opening_bytes).unwrap()).unwrap();
        assert_eq!(opening.byte_len(), opening_bytes);
        assert!(!opening.pcs.lane_evals.is_empty() && r.remaining() > 0);
        assert_eq!(opening.pcs.sumcheck.len() + 6, layout.committed_vars());
        println!(
            "tick engine={self:?} mode=Transparent(Qrom128) steps={steps} public_counts={:?} capacities={:?} \
             witness_bytes={} proof_bytes={} opening_bytes={opening_bytes} pcs_bytes={} pcs_claims={} \
             segments={} pieces={} data_bits={} table_bits={} prove_ns={prove_ns} verify_ns={verify_ns}",
            tick.active,
            tick.shape.lanes,
            tick.witness.len(),
            proof.len(),
            opening.pcs.to_bytes().len(),
            opening.pcs.lane_evals.len(),
            layout.segments().len(),
            layout.pieces(),
            layout.committed_data_bits(),
            layout.committed_words() * 64,
        );
        proof
    }
}

#[test]
fn surface_tick_whole_book_ordinary() {
    ticks(|book, tick| {
        Engine::Ordinary.checked(book, tick);
    });
}

#[test]
fn surface_tick_whole_book_hotwire() {
    ticks(|book, tick| {
        Engine::Hotwire.checked(book, tick);
    });
}

// Reconstruct the direct lanes solely for negative controls. The ordinary
// and Hotwire provers above both consume the original emitted bytes.
fn steps(book: &SkewMosaicBook, tick: &Tick) -> Vec<Step> {
    let packed = book.prepare(&tick.statement, tick.witness).unwrap();
    assert_eq!(packed.active, tick.active);
    let mut steps = Vec::new();
    for (region, &count) in tick.active.iter().enumerate() {
        let width = book.regions[region].circuit.num_words();
        for lane in packed.logical[region].chunks_exact(width).take(count) {
            steps.push(Step {
                region,
                direct: lane.to_vec(),
            });
        }
    }
    assert_eq!(book.witness_bytes(&steps).unwrap(), tick.witness);
    steps
}

fn refusals(book: &SkewMosaicBook, tick: &Tick, engine: Engine) -> Vec<u8> {
    let s = &tick.statement;
    let proof = engine.checked(book, tick);
    let accepts = |other: &Statement, bytes: &[u8]| engine.verify(book, tick, other, MODE, bytes);
    let other = || Statement {
        entry: s.entry.clone(),
        exit: s.exit.clone(),
        initial: s.initial.clone(),
        final_memory: s.final_memory.clone(),
        tape: s.tape.clone(),
    };
    for (entry, i) in [(false, 6), (true, 6), (true, 5), (false, book.pc), (false, book.clock)] {
        let mut other = other();
        if entry {
            other.entry[i] += 1;
        } else {
            other.exit[i] += 1;
        }
        assert!(!accepts(&other, &proof), "{engine:?} entry={entry} column={i}");
    }
    // Change the initial memory and its unchanged final image together.
    // This remains a valid call for the original witness.
    let mut changed = other();
    changed.initial.insert(8, 9);
    changed.final_memory.insert(8, 9);
    assert!(book.prepare(&changed, tick.witness).is_ok());
    assert!(!accepts(&changed, &proof));

    let mut rekeyed = SkewMosaicBook::from_bytes(&book.key_bytes().unwrap()).unwrap();
    rekeyed.text.push(vec![7]);
    assert_ne!(book.digest().unwrap(), rekeyed.digest().unwrap());
    assert!(!engine.verify(&rekeyed, tick, s, MODE, &proof));
    assert!(!engine.verify(book, tick, s, SkewMode::Transparent(BinTarget::Classical128), &proof));

    let mut frame = Reader::new(&proof);
    frame.part(8).unwrap();
    let opening = frame.count().unwrap();
    // The final byte of an opening can belong to a length. Also change a
    // field value while keeping the wire decodable and the root unchanged.
    let mut decoded = SlabOpening::from_bytes(frame.part(opening).unwrap()).unwrap();
    decoded.pcs.lane_evals[0][0] ^= BinExt::ONE;
    let mut changed = proof.clone();
    changed[16..16 + opening].copy_from_slice(&decoded.to_bytes());
    assert_eq!(SlabOpening::from_bytes(&changed[16..16 + opening]).unwrap(), decoded);
    assert!(!accepts(s, &changed));
    changed.clone_from(&proof);
    for at in [16 + opening - 1, proof.len() - 1] {
        changed[at] ^= 1;
        assert!(!accepts(s, &changed));
        changed[at] ^= 1;
    }
    assert!(!accepts(s, &proof[..proof.len() - 1]));
    changed.push(0);
    assert!(!accepts(s, &changed));

    // Charge six instead of seven on the last tick. Keep its successor
    // and the public exit consistent, so the arithmetic row must refuse.
    let mut wrong = other();
    wrong.exit[6] -= 1;
    let mut lanes = steps(book, tick);
    let end = lanes.len() - 1;
    lanes[end - 1].direct[book.regions[1].exit[6]] = wrong.exit[6];
    lanes[end].direct[book.regions[2].entry[6]] = wrong.exit[6];
    lanes[end].direct[book.regions[2].exit[6]] = wrong.exit[6];
    let bad = book.witness_bytes(&lanes).unwrap();
    let call = Tick {
        statement: wrong,
        witness: &bad,
        active: tick.active,
        shape: tick.shape.clone(),
    };
    assert_eq!(engine.prove(book, &call, &bad).unwrap_err(), Error::Circuit);

    let mut bad = tick.witness.to_vec();
    // SKWMOSW1, digest, step count, then the first region index.
    bad[48..56].copy_from_slice(&(book.regions.len() as u64).to_le_bytes());
    assert_eq!(engine.prove(book, tick, &bad).unwrap_err(), Error::Witness);
    let mut lanes = steps(book, tick);
    lanes[0].direct[book.regions[0].exit[book.clock]] = 0;
    let bad = book.witness_bytes(&lanes).unwrap();
    assert_eq!(engine.prove(book, tick, &bad).unwrap_err(), Error::Clock);
    proof
}

#[test]
fn surface_tick_whole_book_controls() {
    let mut tested = false;
    ticks(|book, tick| {
        let s = &tick.statement;
        let packed = book.prepare(s, tick.witness).unwrap();
        assert_eq!(packed.active, tick.active);
        assert_eq!(book.exact_shape(s, tick.witness).unwrap(), tick.shape);
        let hot = book.prepare_hotwire(s, tick.witness, tick.active.iter().sum()).unwrap();
        assert_eq!(hot.logical, packed.logical);
        assert_eq!(hot.memory, packed.memory);

        if tick.active == [1, 3, 1] {
            tested = true;
            let proof = refusals(book, tick, Engine::Ordinary);
            let hot = refusals(book, tick, Engine::Hotwire);
            let hiding = SkewMode::Hiding(BinZkProfile::Everyday80);
            let mut rng = XofRng::from_seed([1; 32]);
            let wide = SkewShape { lanes: vec![1, 8, 1] };
            assert!(verify_skew_mosaic_book(book, s, &wide, MODE, &proof).is_err());
            assert!(prove_public_hotwire_book(book, s, tick.witness, &tick.active, hiding, &mut rng).is_err());
            assert!(verify_hotwire_book(book, s, &tick.active, hiding, &hot).is_err());
            assert!(verify_hotwire_book(book, s, &tick.active, MODE, &proof).is_err());
            assert!(verify_skew_mosaic_book(book, s, &tick.shape, MODE, &hot).is_err());
        }
    });
    assert!(tested);
}

// A separate key for this control only. Keep the actual 100 body rows of the
// middle cut. Alternate two copies in one tier (so packing changes order),
// then take three steps in the fallback tier. These counts are *extra* public
// information and this run is excluded from the Surface timing comparison.
#[test]
fn surface_tick_whole_book_irregular_fallback() {
    let mut tested = false;
    ticks(|book, tick| {
        if tick.active != [0, 100, 0] {
            return;
        }
        tested = true;
        let key = book.key_bytes().unwrap();
        let body = || SkewMosaicBook::from_bytes(&key).unwrap().regions.remove(1);
        let mut irregular = SkewMosaicBook::from_bytes(&key).unwrap();
        irregular.regions = vec![body(), body(), body()];
        irregular.regions[2].tier = Tier::Fallback;
        let mut lanes = steps(book, tick);
        for (i, lane) in lanes.iter_mut().enumerate() {
            lane.region = if i < 97 { i % 2 } else { 2 };
        }
        let s = &tick.statement;
        let bytes = irregular.witness_bytes(&lanes).unwrap();
        let counts = [49, 48, 3];
        let shape = capacities(counts);
        assert_eq!(irregular.prepare(s, &bytes).unwrap().active, counts);
        let mut rng = XofRng::from_seed([7; 32]);
        let proof = prove_skew_mosaic_book(&irregular, s, &bytes, &shape, MODE, &mut rng).unwrap();
        verify_skew_mosaic_book(&irregular, s, &shape, MODE, &proof).unwrap();
        let proof = prove_public_hotwire_book(&irregular, s, &bytes, &counts, MODE, &mut rng).unwrap();
        verify_hotwire_book(&irregular, s, &counts, MODE, &proof).unwrap();

        // Moving the last regular row to fallback preserves every capacity,
        // the public clocks, the statement and even satisfiability.
        let other = [48, 48, 4];
        assert_eq!(shape, capacities(other));
        lanes[96].region = 2;
        let moved = irregular.witness_bytes(&lanes).unwrap();
        assert_eq!(irregular.prepare(s, &moved).unwrap().active, other);
        assert!(verify_hotwire_book(&irregular, s, &other, MODE, &proof).is_err());
        assert!(prove_public_hotwire_book(&irregular, s, &bytes, &other, MODE, &mut rng).is_err());
    });
    assert!(tested);
}
