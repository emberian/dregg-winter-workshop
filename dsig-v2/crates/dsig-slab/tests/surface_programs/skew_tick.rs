// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transparent proofs for the direct-word Surface tick walk. Lean emits one
//! three-region key and chronological witnesses for three different calls.

use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::skew_mosaic::{KEY_MAGIC, Memory, SkewMosaicBook, Statement, WITNESS_MAGIC};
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
fn plan<'a>(book: &'a SkewMosaicBook, call: &Statement, k: usize) -> Plan<'a> {
    let counts = [1, k, 1];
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
            wiring.fix_word(bit(lane, r.continues), u64::from(i != 2), 64);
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
    statement.count(k);
    for (seg, ports, values) in [
        (SegId(0), &book.regions[0].entry, &call.entry),
        (SegId(2), &book.regions[2].exit, &call.exit),
    ] {
        assert_eq!(ports.len(), values.len());
        for (&col, &value) in ports.iter().zip(values) {
            wiring.fix_word(layout.position(seg, 64 * col), value, 64);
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
        let mut bad = witness.to_vec();
        let first_body = 48 + record_bytes(0) + 8;
        bad[first_body + 8 * book.regions[1].exit[6]] ^= 1;
        assert!(book.prepare(&call, &bad).is_err());
    }

    let p = plan(book, &call, k);
    let mut data = vec![0; p.layout.words()];
    for (i, logical) in packed.logical.iter().enumerate() {
        let range = p.layout.word_range(SegId(i));
        data[range.clone()].copy_from_slice(&logical[..range.len()]);
    }
    p.link.fill_pointers(&p.layout, &mut data);
    let mut tx = BinTranscript::new(DOMAIN);
    let mut rng = XofRng::from_seed([k as u8; 32]);
    let mut prover = SlabProver::commit(p.layout, data, TARGET, DEST, &p.statement, &mut tx).unwrap();
    let rows = prover.run(&p.rows, &mut rng, &mut tx).unwrap();
    let links = prover.run(&p.link, &mut rng, &mut tx).unwrap();
    let pins = prover.run(&p.wiring, &mut rng, &mut tx).unwrap();
    let opening = prover.open_direct(&mut tx).unwrap();

    // The verifier never sees the witness or the prepared tables.
    let verify = |public: &Statement| -> Result<(), String> {
        let v = plan(book, public, k);
        let mut tx = BinTranscript::new(DOMAIN);
        let mut verifier = SlabVerifier::new(v.layout, &opening.commitment, TARGET, DEST, &v.statement, &mut tx)
            .map_err(|e| format!("commitment {e:?}"))?;
        verifier.run(&v.rows, &rows, &mut tx).map_err(|e| format!("rows {e:?}"))?;
        verifier.run(&v.link, &links, &mut tx).map_err(|e| format!("links {e:?}"))?;
        verifier.run(&v.wiring, &pins, &mut tx).map_err(|e| format!("wiring {e:?}"))?;
        verifier.finish_direct(&opening, &mut tx).map_err(|e| format!("opening {e:?}"))
    };
    verify(&call).unwrap();
    call.exit[6] ^= 1;
    assert!(verify(&call).is_err());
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
    r.finish().unwrap();
}
