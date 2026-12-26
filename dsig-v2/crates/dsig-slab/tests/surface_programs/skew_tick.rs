// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transparent proofs for the direct-word Surface tick walk. Lean emits one
//! three-region key and chronological witnesses for three calls and a split run.

use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::skew_mosaic::{
    Error, KEY_MAGIC, Memory, PackedBook, SkewMosaicBook, Statement, WITNESS_MAGIC,
};
use dsig_slab::virtual_mosaic::Owner;
use dsig_slab::{
    Layout, PointerLinkCo, RaggedRegionSpec, RaggedSimdWordAndCo, SegId, SlabProver, SlabVerifier, Wiring,
};

const TARGET: BinTarget = BinTarget::Qrom128;
const DEST: Destination = Destination::Offchain;
const DOMAIN: &[u8] = b"surface/tick-walk/v1";

struct Plan<'a> {
    layout: Layout,
    rows: RaggedSimdWordAndCo<'a>,
    link: PointerLinkCo,
    wiring: Wiring,
    statement: Vec<u8>,
}

// Built entirely from the registered book and public call. Only the number
// of physical lanes depends on the trip count.
fn plan<'a>(book: &'a SkewMosaicBook, call: &Statement, counts: [usize; 3]) -> Plan<'a> {
    assert!(counts[0] <= 1 && counts[2] <= 1);
    let total = counts.iter().sum::<usize>();
    assert!(total > 0);
    let specs = [0usize, 1, 2].map(|i| {
        let vars = counts[i].next_power_of_two().trailing_zeros() as usize;
        RaggedRegionSpec::new(SegId(i), vars, book.regions[i].circuit.word_system())
    });
    let layout = Layout::new(&[
        ("entry", specs[0].segment_vars()),
        ("body", specs[1].segment_vars()),
        ("exit", specs[2].segment_vars()),
        ("entry-ptr", 6),
        ("body-ptr", 6 + specs[1].lane_vars),
        ("exit-ptr", 6),
    ])
    .unwrap();
    let rows = RaggedSimdWordAndCo::new(&layout, &specs).unwrap();
    let hosts = specs.map(|s| (s.seg, SegId(s.seg.0 + 3), s.lane_vars));
    let link = book.continuation_link(&layout, &hosts).unwrap();

    // A forward lookup by itself need not visit every lane. Pin the two
    // clocks of each live row so each edge has exactly one possible target.
    let mut wiring = Wiring::default();
    let mut time = 0;
    for (i, r) in book.regions.iter().enumerate() {
        let stride = r.circuit.num_words().next_power_of_two();
        let bit = |lane: usize, col: usize| layout.position(SegId(i), 64 * (lane * stride + col));
        for lane in 0..counts[i] {
            wiring.fix_word(bit(lane, r.active), 1, 64);
            wiring.fix_word(bit(lane, r.continues), u64::from(time + 1 < total as u64), 64);
            wiring.fix_word(bit(lane, r.entry[book.clock]), time, 64);
            time += 1;
            wiring.fix_word(bit(lane, r.exit[book.clock]), time, 64);
        }
        let padded = specs[i].num_lanes() - counts[i];
        if padded > 0 {
            wiring.fix_zero_strided(bit(counts[i], 0), 64, padded * stride, 64);
        }
    }
    let mut statement = Writer::new();
    statement.part(&book.digest().unwrap());
    for n in counts {
        statement.count(n);
    }
    let first = counts.iter().position(|&n| n > 0).unwrap();
    let last = counts.iter().rposition(|&n| n > 0).unwrap();
    for (i, lane, ports, values) in [
        (first, 0, &book.regions[first].entry, &call.entry),
        (last, counts[last] - 1, &book.regions[last].exit, &call.exit),
    ] {
        assert_eq!(ports.len(), values.len());
        let stride = book.regions[i].circuit.num_words().next_power_of_two();
        for (&col, &value) in ports.iter().zip(values) {
            wiring.fix_word(layout.position(SegId(i), 64 * (lane * stride + col)), value, 64);
            statement.word(value);
        }
    }
    Plan { layout, rows, link, wiring, statement: statement.finish() }
}

fn prove_call(book: &SkewMosaicBook, k: usize, witness: &[u8]) {
    let trips = k as u64;
    let mut call = Statement {
        entry: vec![0, 0, 0, 1, 2, trips, 1000],
        exit: vec![2, trips + 2, 0, 1, 2, 0, 1000 + 7 * trips],
        initial: Memory::new(),
        final_memory: Memory::new(),
        tape: vec![],
    };
    let record_bytes = |i: usize| 8 + 8 * book.regions[i].circuit.num_words();
    assert_eq!(&witness[..8], WITNESS_MAGIC);
    assert_eq!(witness.len(), 48 + record_bytes(0) + k * record_bytes(1) + record_bytes(2));
    let packed = book.prepare(&call, witness).unwrap();
    assert_eq!(packed.active, [1, k, 1]);
    if k > 0 {
        // Charge only six on the last tick. Change its successor and the
        // public output too, so the links and final statement still match.
        let mut bad = witness.to_vec();
        let last_body = 48 + record_bytes(0) + (k - 1) * record_bytes(1) + 8;
        let end = last_body + record_bytes(1);
        call.exit[6] -= 1;
        for offset in [
            last_body + 8 * book.regions[1].exit[6],
            end + 8 * book.regions[2].entry[6],
            end + 8 * book.regions[2].exit[6],
        ] {
            bad[offset..offset + 8].copy_from_slice(&call.exit[6].to_le_bytes());
        }
        assert!(matches!(book.prepare(&call, &bad), Err(Error::Circuit)));
        call.exit[6] += 1;
    } else {
        // The same zero-trip path with one tick left must fail its exit test.
        let mut bad = witness.to_vec();
        call.entry[5] = 1;
        call.exit[5] = 1;
        for (region, offset) in [(0, 56), (2, 56 + record_bytes(0))] {
            let r = &book.regions[region];
            for col in [r.entry[5], r.exit[5]] {
                bad[offset + 8 * col..offset + 8 * col + 8].copy_from_slice(&1u64.to_le_bytes());
            }
        }
        assert!(matches!(book.prepare(&call, &bad), Err(Error::Circuit)));
        call.entry[5] = 0;
        call.exit[5] = 0;
    }

    prove_segment(book, [1, k, 1], &mut call, packed);
}

fn prove_segment(book: &SkewMosaicBook, counts: [usize; 3], call: &mut Statement, packed: PackedBook) {
    assert_eq!(packed.active, counts);
    let p = plan(book, call, counts);
    let mut data = vec![0; p.layout.words()];
    for (i, logical) in packed.logical.iter().enumerate() {
        let range = p.layout.word_range(SegId(i));
        data[range.clone()].copy_from_slice(&logical[..range.len()]);
    }
    p.link.fill_pointers(&p.layout, &mut data);
    let mut tx = BinTranscript::new(DOMAIN);
    let mut rng = XofRng::from_seed([counts[1] as u8; 32]);
    let mut prover = SlabProver::commit(p.layout, data, TARGET, DEST, &p.statement, &mut tx).unwrap();
    let rows = prover.run(&p.rows, &mut rng, &mut tx).unwrap();
    let links = prover.run(&p.link, &mut rng, &mut tx).unwrap();
    let pins = prover.run(&p.wiring, &mut rng, &mut tx).unwrap();
    let opening = prover.open_direct(&mut tx).unwrap();

    // The verifier never sees the witness or the prepared tables.
    let verify = |public: &Statement| -> Result<(), String> {
        let v = plan(book, public, counts);
        let mut tx = BinTranscript::new(DOMAIN);
        let mut verifier = SlabVerifier::new(v.layout, &opening.commitment, TARGET, DEST, &v.statement, &mut tx)
            .map_err(|e| format!("commitment {e:?}"))?;
        verifier.run(&v.rows, &rows, &mut tx).map_err(|e| format!("rows {e:?}"))?;
        verifier.run(&v.link, &links, &mut tx).map_err(|e| format!("links {e:?}"))?;
        verifier.run(&v.wiring, &pins, &mut tx).map_err(|e| format!("wiring {e:?}"))?;
        verifier.finish_direct(&opening, &mut tx).map_err(|e| format!("opening {e:?}"))
    };
    verify(call).unwrap();
    call.exit[6] ^= 1;
    assert!(verify(call).is_err());
    call.exit[6] ^= 1;
    call.entry[6] ^= 1;
    assert!(verify(call).is_err());
    call.entry[6] ^= 1;
}

#[test]
fn surface_tick_walk_proves_under_one_key() {
    let mut r = Reader::new(include_bytes!("../../descriptors/tick.skw"));
    let n = r.count().unwrap();
    let key = r.part(n).unwrap();
    assert_eq!(&key[..8], KEY_MAGIC);
    let book = SkewMosaicBook::from_bytes(key).unwrap();
    assert_eq!(book.key_bytes().unwrap(), key);
    assert_eq!(book.regions.len(), 3);
    assert_eq!((book.continuation_arity, book.pc, book.clock), (7, 0, 1));
    for region in &book.regions {
        assert!(region.circuit.is_word_and_only() && region.ports.is_empty());
        assert!(region.segments.iter().all(|s| s.owner == Owner::Direct));
    }
    for k in [3, 250, 0] {
        let n = r.count().unwrap();
        prove_call(&book, k, r.part(n).unwrap());
    }

    // Reuse the identical key and verify the same 250 ticks in bounded
    // batches. Feed the previous public output to the next verifier,
    // retaining PC, constants and the complete state across clock resets.
    let mut entry = vec![0, 0, 0, 1, 2, 250, 1000];
    for (counts, remaining, balance) in [
        ([1, 100, 0], 150, 1700),
        ([0, 100, 0], 50, 2400),
        ([0, 50, 1], 0, 2750),
    ] {
        let pc = if counts[2] == 0 { 1 } else { 2 };
        let clock = counts.iter().sum::<usize>() as u64;
        let mut call = Statement {
            entry,
            exit: vec![pc, clock, 0, 1, 2, remaining, balance],
            initial: Memory::new(),
            final_memory: Memory::new(),
            tape: vec![],
        };
        let n = r.count().unwrap();
        let packed = book.prepare(&call, r.part(n).unwrap()).unwrap();
        prove_segment(&book, counts, &mut call, packed);
        entry = call.exit;
        entry[book.clock] = 0;
    }
    r.finish().unwrap();
}
