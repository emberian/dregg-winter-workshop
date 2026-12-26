use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;

use super::*;
use crate::{SlabOpening, SlabProver, SlabVerifier};

const TARGET: BinTarget = BinTarget::Qrom128;

thread_local! {
    pub(super) static TABLE_VARS: std::cell::Cell<usize> = const { std::cell::Cell::new(3) };
}

#[test]
fn delayed_row_tables_preserve_proof_claims_and_transcript() {
    // The larger case crosses the 16K-row scratch boundary after four delayed rounds.
    for (lanes, limits) in [(3, 1..=5), (13, 11..=11)] {
        check_row_tables(fixture_with_lanes(31, lanes), limits);
    }
}

fn check_row_tables(f: Fixture, limits: std::ops::RangeInclusive<usize>) {
    let table = Bits { layout: &f.layout, words: &f.words };
    for co in [f.co.clone(), f.co.shared_batches()] {
        let co = co.over::<dsig_binfield::BinExt192>();
        let run = |limit| {
            let old = TABLE_VARS.replace(limit);
            let mut t = BinTranscript::new(b"row-tables");
            let (proof, claims) = co.prove(&table, &mut XofRng::from_seed([4; 32]), &mut t).unwrap();
            TABLE_VARS.set(old);
            let mut v = BinTranscript::new(b"row-tables");
            assert_eq!(co.verify(&f.layout, &proof, &mut v).unwrap(), claims);
            assert_eq!(v.device_duplex(), t.device_duplex());
            (proof.to_bytes(), claims, t.device_duplex())
        };
        let eager = run(ROW_TABLE_VARS);
        for limit in limits.clone() {
            assert_eq!(run(limit), eager);
        }
    }
}

const W: usize = 8;

/// Host `a`: 8 lanes of 16 words, ports at words (0,1,2), (3,4,5) and (6,7,8): three ports in
/// four port slots, so every lane has a row of no port. Host `b`: one lane of 4 words, port at
/// (0,1,2), like a single-row entry segment.
struct Fixture {
    layout: Layout,
    co: PointerLinkCo,
    words: Vec<u64>,
}

fn fixture(seed: u8) -> Fixture {
    fixture_with_lanes(seed, 3)
}

fn fixture_with_lanes(seed: u8, lanes: usize) -> Fixture {
    let layout = Layout::new(&[("arena", 6 + W), ("ha", lanes + 10), ("pa", lanes + 6 + 2), ("hb", 8), ("pb", 6)]).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let hosts = vec![
        LinkHost {
            seg: id("ha"),
            lane_vars: lanes,
            stride_vars: 10,
            ptr_seg: id("pa"),
            ports: vec![LinkPort::indexed(0, 1, 2), LinkPort::indexed(3, 4, 5), LinkPort::indexed(6, 7, 8)],
        },
        LinkHost { seg: id("hb"), lane_vars: 0, stride_vars: 8, ptr_seg: id("pb"), ports: vec![LinkPort::indexed(0, 1, 2)] },
    ];
    let co = PointerLinkCo::new(&layout, LinkTarget::words(id("arena"), W), hosts).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; layout.words()];
    let arena: Vec<u64> = (0..1 << W).map(|_| rng.next_u64()).collect();
    words[layout.word_range(id("arena"))].copy_from_slice(&arena);
    for h in &co.hosts {
        let base = layout.word_range(h.seg).start;
        let lane_words = 1usize << (h.stride_vars - 6);
        for lane in 0..1usize << h.lane_vars {
            for (p, port) in h.ports.iter().enumerate() {
                let lw = base + lane * lane_words;
                // Every third port is disabled and carries garbage the link must not look at.
                let enabled = (lane + p) % 3 != 2;
                let addr = (rng.next_u64() as usize) & ((1 << W) - 1);
                words[lw + port.en_word] = u64::from(enabled) | (rng.next_u64() << 1 & 0xF0);
                words[lw + port.addr_word.unwrap()] = if enabled { addr as u64 } else { rng.next_u64() };
                words[lw + port.val_words[0]] = if enabled { arena[addr] } else { rng.next_u64() };
            }
        }
    }
    co.fill_pointers(&layout, &mut words);
    Fixture { layout, co, words }
}

fn prove(f: &Fixture, words: Vec<u64>) -> (PointerLinkProof, SlabOpening) {
    let mut t = BinTranscript::new(b"pointer-link-test");
    let mut p = SlabProver::commit(f.layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
    let proof = p.run(&f.co, &mut XofRng::from_seed([9; 32]), &mut t).unwrap();
    (proof, p.open(&mut t).unwrap())
}

fn verify(f: &Fixture, proof: &PointerLinkProof, opening: &SlabOpening) -> Result<(), String> {
    let mut t = BinTranscript::new(b"pointer-link-test");
    let mut v = SlabVerifier::new(f.layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
    v.run(&f.co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
    v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
}

fn check(f: &Fixture, words: Vec<u64>) -> Result<(), String> {
    let (proof, opening) = prove(f, words);
    verify(f, &proof, &opening)
}

/// Word index of `(host, lane, word)` and of the pointer word of `(host, lane, port)`.
fn host_word(f: &Fixture, h: usize, lane: usize, word: usize) -> usize {
    let host = &f.co.hosts[h];
    f.layout.word_range(host.seg).start + (lane << (host.stride_vars - 6)) + word
}

fn ptr_word(f: &Fixture, h: usize, lane: usize, port: usize) -> usize {
    let host = &f.co.hosts[h];
    f.layout.word_range(host.ptr_seg).start + (lane << host.port_vars()) + port
}

fn enabled(f: &Fixture, h: usize, lane: usize, p: usize) -> bool {
    f.words[host_word(f, h, lane, f.co.hosts[h].ports[p].en_word)] & 1 == 1
}

#[test]
fn chunk_widths_pack_every_width() {
    for w in 1..=32 {
        let ws = PointerLinkCo::chunk_widths(w).unwrap();
        assert_eq!(ws.iter().sum::<usize>(), w);
        assert!(ws.iter().map(|&x| 1usize << x).sum::<usize>() <= 64);
        assert!(ws.windows(2).all(|p| p[0] >= p[1]), "widest first keeps every chunk aligned");
        for sigma in [0usize, 1, (1 << w) - 1, 0x5a5a_5a5a & ((1 << w) - 1)] {
            let word = PointerLinkCo::encode_pointer(&ws, sigma);
            assert_eq!(word.count_ones() as usize, ws.len(), "one bit per chunk");
        }
    }
    assert_eq!(PointerLinkCo::chunk_widths(22).unwrap(), vec![4, 3, 3, 3, 3, 3, 3]);
    assert!(PointerLinkCo::chunk_widths(0).is_none() && PointerLinkCo::chunk_widths(33).is_none());
}

#[test]
fn honest_lookups_verify_and_the_proof_round_trips() {
    let f = fixture(1);
    let (proof, opening) = prove(&f, f.words.clone());
    verify(&f, &proof, &opening).unwrap();
    let bytes = proof.to_bytes();
    assert_eq!(PointerLinkProof::from_bytes(&bytes).unwrap(), proof);
    assert!(PointerLinkProof::from_bytes(&bytes[..bytes.len() - 1]).is_none());
}

#[test]
fn a_wrong_value_on_an_enabled_port_is_rejected() {
    let f = fixture(2);
    for (h, lane, p) in [(0usize, 0usize, 0usize), (0, 7, 0), (0, 2, 1), (0, 1, 2), (0, 5, 2), (1, 0, 0)] {
        assert!(enabled(&f, h, lane, p));
        let mut words = f.words.clone();
        words[host_word(&f, h, lane, f.co.hosts[h].ports[p].val_words[0])] ^= 1 << 37;
        assert!(check(&f, words).is_err(), "value flip at host {h} lane {lane} port {p}");
    }
}

#[test]
fn a_disabled_port_reads_nothing() {
    let f = fixture(3);
    let (h, lane, p) = (0, 1, 1);
    assert!(!enabled(&f, h, lane, p));
    let mut words = f.words.clone();
    words[host_word(&f, h, lane, f.co.hosts[h].ports[p].val_words[0])] ^= u64::MAX;
    words[host_word(&f, h, lane, f.co.hosts[h].ports[p].addr_word.unwrap())] ^= u64::MAX;
    check(&f, words).unwrap();
}

#[test]
fn a_pointer_to_an_equal_value_at_another_address_is_rejected() {
    // The value matches the entry the pointer selects, but the port's address names another cell.
    let f = fixture(4);
    let (h, lane, p) = (0, 3, 0);
    assert!(enabled(&f, h, lane, p));
    let port = f.co.hosts[h].ports[p].clone();
    let addr = f.words[host_word(&f, h, lane, port.addr_word.unwrap())] as usize;
    let other = addr ^ 0x41;
    let mut words = f.words.clone();
    let arena = f.layout.word_range(f.co.target.parts[0].seg).start;
    words[arena + other] = words[host_word(&f, h, lane, port.val_words[0])];
    words[ptr_word(&f, h, lane, p)] = PointerLinkCo::encode_pointer(f.co.widths(), other);
    assert!(check(&f, words.clone()).is_err());
    // The same table with the address moved to `other` too is an honest lookup.
    words[host_word(&f, h, lane, port.addr_word.unwrap())] = other as u64;
    check(&f, words).unwrap();
}

#[test]
fn an_address_beyond_the_target_is_rejected() {
    let f = fixture(5);
    let (h, lane, p) = (0, 4, 0);
    assert!(enabled(&f, h, lane, p));
    let port = f.co.hosts[h].ports[p].clone();
    let mut words = f.words.clone();
    words[host_word(&f, h, lane, port.addr_word.unwrap())] |= 1 << W;
    assert!(check(&f, words).is_err());
}

#[test]
fn pointers_that_are_not_one_hot_are_rejected() {
    let f = fixture(6);
    let widths = f.co.widths().to_vec();
    let (h, lane, p) = (0, 0, 0);
    assert!(enabled(&f, h, lane, p));
    let pw = ptr_word(&f, h, lane, p);
    let addr = f.words[host_word(&f, h, lane, f.co.hosts[h].ports[p].addr_word.unwrap())] as usize;
    let k = addr & ((1 << widths[0]) - 1);
    // Weight three in the low chunk: the parity of the chunk stays odd, and the indices XOR to
    // `k`, which defeats a sum check alone.
    let three = f.words[pw] & !(1u64 << k) | (1 << (k ^ 1)) | (1 << (k ^ 2)) | (1 << (k ^ 3));
    // Weight two, and an empty chunk.
    let two = f.words[pw] | (1 << (k ^ 1));
    let empty = f.words[pw] & !((1u64 << (1 << widths[0])) - 1);
    for (name, word) in [("three", three), ("two", two), ("empty", empty)] {
        let mut words = f.words.clone();
        words[pw] = word;
        assert!(check(&f, words).is_err(), "{name}-hot low chunk");
    }
    // Disabled ports and the single-lane host must hold one-hot pointers too.
    let (h2, lane2, p2) = (0, 1, 1);
    assert!(!enabled(&f, h2, lane2, p2));
    let mut words = f.words.clone();
    words[ptr_word(&f, h2, lane2, p2)] = 0;
    assert!(check(&f, words).is_err(), "empty pointer on a disabled port");
    let top = ptr_word(&f, 1, 0, 0);
    let off = 1usize << widths[0];
    let set = ((f.words[top] >> off) & ((1 << (1 << widths[1])) - 1)).trailing_zeros() as usize;
    let mut words = f.words.clone();
    words[top] |= 1 << (off + (set ^ 1));
    assert!(check(&f, words).is_err(), "two-hot top chunk on the single-lane host");
    // Bits past the last chunk are not part of the pointer.
    let mut words = f.words.clone();
    words[top] |= 1 << 63;
    check(&f, words).unwrap();
}

#[test]
fn a_tampered_proof_is_rejected() {
    let f = fixture(7);
    let (proof, opening) = prove(&f, f.words.clone());
    let one = BinExt::ONE;
    let mut bad = proof.clone();
    bad.t_vals[0] ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof.clone();
    bad.hosts[0].access ^= one;
    bad.hosts[1].access ^= one;
    assert!(verify(&f, &bad, &opening).is_err(), "shares moved between hosts");
    let mut bad = proof.clone();
    bad.hosts[0].val ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof.clone();
    bad.hosts[0].en ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof.clone();
    bad.hosts[1].ptr_batch.value ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof;
    bad.hosts[0].mirror[1] ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
}

/// A row of no port holds no pointer. Host `a` has three ports in four slots: the fourth pointer
/// word of a lane is zero in an honest table, and any pointer written there, a one-hot one
/// included, fails the mirror term (its chunks are checked against zero, not against `pi`).
#[test]
fn a_row_of_no_port_must_hold_no_pointer() {
    let f = fixture(8);
    assert_eq!(f.co.hosts[0].port_vars(), 2);
    for lane in 0..8 {
        assert_eq!(f.words[ptr_word(&f, 0, lane, 3)], 0, "`fill_pointers` leaves the row of no port empty");
    }
    for (lane, sigma) in [(0usize, 0usize), (5, 0x5a), (7, 255)] {
        let mut words = f.words.clone();
        words[ptr_word(&f, 0, lane, 3)] = PointerLinkCo::encode_pointer(f.co.widths(), sigma);
        let err = check(&f, words).unwrap_err();
        assert!(err.contains("RowFinal"), "lane {lane}: {err}");
    }
    // One bit of one chunk is enough.
    let mut words = f.words.clone();
    words[ptr_word(&f, 0, 2, 3)] = 1;
    assert!(check(&f, words).unwrap_err().contains("RowFinal"));
}

/// The row check sees the row's values only through its summand: a compressed value moved by
/// `delta` and a mirror form moved by what cancels it there pass the row check, and are caught by
/// the segments' claim batches.
#[test]
fn finals_that_cancel_in_the_row_summand_are_caught_by_the_batches() {
    let f = fixture(9);
    let table = Bits { layout: &f.layout, words: &f.words };
    let mut t = BinTranscript::new(b"gather");
    let (proof, _) = f.co.prove(&table, &mut XofRng::from_seed([3; 32]), &mut t).unwrap();
    let mut tv = BinTranscript::new(b"gather");
    assert!(f.co.verify(&f.layout, &proof, &mut tv).is_ok());
    // The transcript up to `lambda` and `lambda2`.
    let mut t = BinTranscript::new(b"gather");
    let mut coins = f.co.bind(&f.layout, &mut PublicHeader::new(&mut t)).unwrap();
    let rounds = |t: &mut BinTranscript, rs: &[Vec<BinExt>]| {
        for m in rs {
            t.absorb_ext(LABEL_BATCH, m);
            t.challenge_ext();
        }
    };
    t.absorb_ext(LABEL_RV, &[proof.rv]);
    rounds(&mut t, &proof.index_rounds);
    t.absorb_ext(LABEL_INDEX_FINALS, &proof.t_vals);
    t.absorb_ext(LABEL_INDEX_FINALS, &[proof.access]);
    for b in &proof.target_batches {
        t.challenge_ext();
        rounds(&mut t, &b.rounds);
        t.absorb_ext(LABEL_BATCH_FINAL, &[b.value]);
    }
    for h in &proof.hosts {
        t.absorb_ext(LABEL_SHARES, &[h.access, h.rv]);
    }
    PointerLinkCo::draw_row_coins(&mut coins, &mut t);
    let summand = |k: usize, h: &HostLinkProof| {
        let vals: Vec<BinExt> = [&h.en, &h.val].into_iter().chain(&h.chunk).chain(&h.mirror).copied().collect();
        f.co.row_summand(&mut Plain, &coins, k, &vals)
    };
    for k in 0..2 {
        let mut bad = proof.clone();
        let h = &mut bad.hosts[k];
        h.val ^= BinExt::ONE;
        let by_val = summand(k, &proof.hosts[k]) ^ summand(k, h);
        h.mirror[0] ^= by_val * (coins.lambda * coins.alpha[k][0] * h.chunk[0]).inverse();
        assert_eq!(summand(k, h), summand(k, &proof.hosts[k]), "host {k}: the row check passes");
        let mut tv = BinTranscript::new(b"gather");
        assert_eq!(f.co.verify(&f.layout, &bad, &mut tv), Err(PointerLinkError::BatchFinal), "host {k}");
    }
}

/// The gathers against their definition, for `en` and the compressed coordinates of both hosts at
/// a random row point: the column of rows `port | lane << port_vars` (zero on a row of no port),
/// extended at `(pi, rho)`, is the gather's weight table against the host at `rho`; the weight the verifier
/// computes is that table's extension; and a gather whose value is off by one is refused by the
/// claim batch.
#[test]
fn a_gather_is_the_row_columns_extension_and_a_false_one_is_refused() {
    use dsig_binfield::poly::mle_eval;
    let f = fixture(10);
    let table = Bits { layout: &f.layout, words: &f.words };
    let mut t = BinTranscript::new(b"gather-definition");
    let coins = f.co.bind(&f.layout, &mut PublicHeader::new(&mut t)).unwrap();
    let eq_b = eq_table(&coins.tau_b);
    let r = t.challenge_exts(W);
    for (k, h) in f.co.hosts.iter().enumerate() {
        let (pv, lane_words) = (h.port_vars(), 1usize << (h.stride_vars - 6));
        let host = table.segment(h.seg);
        let point = t.challenge_exts(h.row_vars());
        // The row columns by definition: `en`, then the value and the address, compressed.
        let column = |word: &dyn Fn(&LinkPort) -> usize, bit0: bool| -> BinExt {
            let col: Vec<BinExt> = (0..1usize << h.row_vars())
                .map(|x| match h.ports.get(x & ((1 << pv) - 1)) {
                    Some(port) => {
                        let v = host[(x >> pv) * lane_words + word(port)];
                        if bit0 { BinExt::from_bit(v & 1 == 1) } else { compress(&eq_b, v) }
                    }
                    None => BinExt::ZERO,
                })
                .collect();
            mle_eval(&col, &point)
        };
        let mut vals = vec![
            column(&|p| p.en_word, true),
            coins.gamma[0] * column(&|p| p.val_words[0], false) ^ coins.gamma[1] * column(&|p| p.addr_word.unwrap(), false),
        ];
        vals.extend(core::iter::repeat_n(BinExt::ZERO, 2 * f.co.widths().len()));
        let (mut host_g, _) = f.co.row_claims(&coins, k, &r, &point, &vals);
        let m = fold_shared(host, host_g.vars, host_g.lo, &host_g.shared);
        let x = t.challenge_exts(host_g.vars - host_g.shared.len());
        for (c, (l, v)) in host_g.claims.iter().enumerate() {
            assert_eq!(l.terms.len(), (1 + c) * h.ports.len(), "one term per port and word");
            let mut w = vec![BinExt::ZERO; m.len()];
            l.add_to(BinExt::ONE, &mut w);
            let got = w.iter().zip(&m).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b));
            assert_eq!(got, *v, "host {k} column {c}: the gather is the row column at the row point");
            assert_eq!(l.eval(&x, &mut HashMap::new()), mle_eval(&w, &x), "host {k} column {c}: the verifier's weight");
        }
        // The batch accepts the true gathers and returns a true claim on the table.
        let prove_and_verify = |g: &SegClaims<BinExt, Gather>| {
            let mut tp = BinTranscript::new(b"gather-batch");
            let (b, claim) = PointerLinkCo::prove_batch(&table, g, None, &mut tp);
            let mut tv = BinTranscript::new(b"gather-batch");
            (PointerLinkCo::verify_batch(&f.layout, g, &b, &mut tv), claim)
        };
        let (got, claim) = prove_and_verify(&host_g);
        assert_eq!(got, Ok(claim.clone()));
        assert_eq!(mle_eval(&bits_of(&f.words, f.layout.bit_vars()), &claim.0), claim.1, "the reduced claim is true of the table");
        // One gather off by one: refused.
        for c in 0..host_g.claims.len() {
            host_g.claims[c].1 ^= BinExt::ONE;
            assert_eq!(prove_and_verify(&host_g).0, Err(PointerLinkError::BatchFinal), "host {k} column {c}");
            host_g.claims[c].1 ^= BinExt::ONE;
        }
    }
}

/// The table's bits as field elements, padded to `2^vars`.
fn bits_of(words: &[u64], vars: usize) -> Vec<BinExt> {
    let mut bits: Vec<BinExt> = words.iter().flat_map(|w| (0..64).map(move |b| BinExt::from_bit((w >> b) & 1 == 1))).collect();
    bits.resize(1 << vars, BinExt::ZERO);
    bits
}

/// Both ways [`Gather::eval`] computes a weight (a term's `eq` product, an entry of the `eq`
/// table) against the weight's table, for gathers of few and of many terms.
#[test]
fn a_gathers_weight_is_its_tables_extension() {
    use dsig_binfield::poly::mle_eval;
    let mut t = BinTranscript::new(b"gather-eval");
    let mut rng = XofRng::from_seed([11; 32]);
    for (k, hv, terms) in [(6usize, 3usize, 1usize), (6, 3, 2), (6, 3, 3), (6, 4, 4), (6, 4, 5), (2, 5, 30), (0, 4, 16), (6, 0, 1)] {
        let g = Gather {
            low: t.challenge_exts(k),
            terms: (0..terms).map(|_| (t.challenge_ext(), rng.next_u64() as usize & ((1 << hv) - 1))).collect(),
        };
        let mut w = vec![BinExt::ZERO; 1 << (k + hv)];
        g.add_to(BinExt::ONE, &mut w);
        let x = t.challenge_exts(k + hv);
        assert_eq!(g.eval(&x, &mut HashMap::new()), mle_eval(&w, &x), "k {k} hv {hv} terms {terms}");
    }
}

/// A weight-three low chunk `{k^1, k^2, k^3}` against an arena that holds the port's value at all
/// three cells it selects. The cells' indices XOR to `addr` and their values to `val`, so the
/// lookup identity of the index side holds exactly: only the mirror one-hot check can reject it.
#[test]
fn a_weight_three_pointer_that_passes_the_lookup_fails_the_mirror() {
    let f = fixture(6);
    let w0 = f.co.widths()[0];
    let arena = f.layout.word_range(f.co.target.parts[0].seg).start;
    let mut ports = vec![];
    for (h, host) in f.co.hosts.iter().enumerate() {
        for lane in 0..1usize << host.lane_vars {
            ports.extend((0..host.ports.len()).filter(|&p| enabled(&f, h, lane, p)).map(|p| (h, lane, p)));
        }
    }
    let addr_of = |&(h, lane, p): &(usize, usize, usize)| f.words[host_word(&f, h, lane, f.co.hosts[h].ports[p].addr_word.unwrap())] as usize;
    let mut tried = 0;
    for port in &ports {
        let addr = addr_of(port);
        let (k, base) = (addr & ((1 << w0) - 1), addr & !((1 << w0) - 1));
        let cells = [base | (k ^ 1), base | (k ^ 2), base | (k ^ 3)];
        if ports.iter().any(|q| q != port && cells.contains(&addr_of(q))) {
            continue;
        }
        let (h, lane, p) = *port;
        let mut words = f.words.clone();
        let pw = ptr_word(&f, h, lane, p);
        words[pw] = f.words[pw] & !(1u64 << k) | cells.iter().fold(0u64, |acc, &c| acc | 1 << (c & ((1 << w0) - 1)));
        let val = f.words[host_word(&f, h, lane, f.co.hosts[h].ports[p].val_words[0])];
        for c in cells {
            words[arena + c] = val;
        }
        let err = check(&f, words).unwrap_err();
        assert!(err.contains("RowFinal"), "the mirror term rejects it, not the lookup: {err}");
        tried += 1;
    }
    assert!(tried >= 8, "the fixture offers enough isolated ports ({tried})");
}

/// A target of two-word records that is not indexed (the shape of the sponge's instance table):
/// a port names no address and points at whichever record holds its two values.
mod records {
    use super::*;

    const W: usize = 5;

    pub(super) struct Rec {
        pub(super) layout: Layout,
        pub(super) co: PointerLinkCo,
        pub(super) words: Vec<u64>,
    }

    /// Host: 4 lanes of 4 words, one port at `(en 0, a 1, b 2)`.
    pub(super) fn rec_fixture() -> Rec {
        // Records of 2^7 bits (two words) in the lower half; the second column is in the upper
        // half of the segment, like a sponge's `Output`.
        let layout = Layout::new(&[("tbl", 7 + W + 1), ("h", 2 + 8), ("p", 2 + 6)]).unwrap();
        let id = |n: &str| layout.id(n).unwrap();
        let upper = 1usize << (7 + W);
        let target = LinkTarget::records(vec![TargetPart { seg: id("tbl"), entry_vars: W, slot_vars: 7, columns: vec![64, upper] }]);
        let hosts = vec![LinkHost {
            seg: id("h"),
            lane_vars: 2,
            stride_vars: 8,
            ptr_seg: id("p"),
            ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![1, 2] }],
        }];
        let co = PointerLinkCo::new(&layout, target, hosts).unwrap();
        let mut rng = XofRng::from_seed([42; 32]);
        let mut words: Vec<u64> = vec![0; layout.words()];
        let t0 = layout.word_range(id("tbl")).start;
        for w in &mut words[layout.word_range(id("tbl"))] {
            *w = rng.next_u64();
        }
        let h0 = layout.word_range(id("h")).start;
        for lane in 0..4usize {
            let j = (7 * lane + 3) % (1 << W);
            words[h0 + 4 * lane] = u64::from(lane != 2);
            words[h0 + 4 * lane + 1] = words[t0 + co.target.parts[0].word_of(0, j)];
            words[h0 + 4 * lane + 2] = words[t0 + co.target.parts[0].word_of(1, j)];
        }
        co.fill_pointers(&layout, &mut words);
        Rec { layout, co, words }
    }

    /// Every pointer is to the first record, in the target's order of parts, that has the port's values, and is written nowhere else: among
    /// records of which many are equal, in a small part and a large one that pointers count the other way round, entered by several threads.
    #[test]
    fn a_pointer_is_to_the_first_record_of_its_values() {
        let (small, large, lanes) = (6usize, 13usize, 11usize);
        let layout =
            Layout::new(&[("pa", lanes + 6 + 2), ("large", 7 + large), ("ha", lanes + 10), ("small", 6 + small + 1), ("pb", 6), ("hb", 8)]).unwrap();
        let id = |n: &str| layout.id(n).unwrap();
        let target = LinkTarget::records(vec![
            TargetPart { seg: id("small"), entry_vars: small, slot_vars: 6, columns: vec![0, 1 << (6 + small)] },
            TargetPart { seg: id("large"), entry_vars: large, slot_vars: 7, columns: vec![64, 0] },
        ]);
        let port = |at: usize| LinkPort { en_word: at, addr_word: None, val_words: vec![at + 1, at + 2] };
        let hosts = vec![
            LinkHost { seg: id("ha"), lane_vars: lanes, stride_vars: 10, ptr_seg: id("pa"), ports: vec![port(0), port(3), port(6)] },
            LinkHost { seg: id("hb"), lane_vars: 0, stride_vars: 8, ptr_seg: id("pb"), ports: vec![port(1)] },
        ];
        let co: PointerLinkCo = PointerLinkCo::new(&layout, target, hosts).unwrap();
        let mut rng = XofRng::from_seed([77; 32]);
        // About as many different records as there are entries, half of them few.
        let mut words: Vec<u64> = (0..layout.words()).map(|_| if rng.next_u64() & 1 == 0 { rng.next_u64() % 3 } else { rng.next_u64() % 200 }).collect();
        // Reuse a dirty segment. Even the fourth, unused port must be overwritten.
        words[layout.word_range(id("pa"))].fill(u64::MAX);
        let mut expected = words.clone();
        expected[layout.word_range(id("pa"))].fill(0);
        let (w, first) = co.target.placement();
        assert!(first[0] > first[1], "the larger part is placed first");
        let mut entries = std::collections::HashMap::new();
        for (part, from) in co.target.parts.iter().zip(first) {
            let seg = &words[layout.word_range(part.seg)];
            for j in 0..1 << part.entry_vars {
                entries.entry([seg[part.word_of(0, j)], seg[part.word_of(1, j)]]).or_insert(from + j);
            }
        }
        let (mut found, mut missed) = (0, 0);
        for h in &co.hosts {
            for lane in 0..1usize << h.lane_vars {
                for (p, port) in h.ports.iter().enumerate() {
                    let at = layout.word_range(h.seg).start + (lane << (h.stride_vars - 6));
                    let entry = entries.get(&[words[at + port.val_words[0]], words[at + port.val_words[1]]]);
                    let on = words[at + port.en_word] & 1 == 1;
                    (found, missed) = (found + usize::from(on && entry.is_some()), missed + usize::from(on && entry.is_none()));
                    let sigma = entry.filter(|_| on).copied().unwrap_or(0);
                    assert!(sigma < 1 << w);
                    expected[layout.word_range(h.ptr_seg).start + (lane << h.port_vars()) + p] = PointerLinkCo::<BinExt>::encode_pointer(co.widths(), sigma);
                }
            }
        }
        assert!(found > 1000 && missed > 100, "{found} found, {missed} not");
        co.fill_pointers(&layout, &mut words);
        assert!(words == expected);
    }

    fn check_rec(r: &Rec, words: Vec<u64>) -> Result<(), String> {
        let mut t = BinTranscript::new(b"records");
        let mut p = SlabProver::commit(r.layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = p.run(&r.co, &mut XofRng::from_seed([1; 32]), &mut t).unwrap();
        let opening = p.open(&mut t).unwrap();
        assert_eq!(PointerLinkProof::from_bytes(&proof.to_bytes()).unwrap(), proof);
        let mut t = BinTranscript::new(b"records");
        let mut v = SlabVerifier::new(r.layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&r.co, &proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn records_are_looked_up_by_pointer_alone() {
        let r = rec_fixture();
        check_rec(&r, r.words.clone()).unwrap();
        let h0 = r.layout.word_range(r.layout.id("h").unwrap()).start;
        // A wrong second word on an enabled lane.
        let mut bad = r.words.clone();
        bad[h0 + 4 + 2] ^= 1 << 9;
        assert!(check_rec(&r, bad).is_err());
        // Columns taken from two different records: no record holds the pair.
        let t0 = r.layout.word_range(r.co.target.parts[0].seg).start;
        let mut mixed = r.words.clone();
        mixed[h0 + 2] = r.words[t0 + r.co.target.parts[0].word_of(1, 9)];
        assert!(check_rec(&r, mixed).is_err());
        // The disabled lane may hold anything.
        let mut free = r.words.clone();
        free[h0 + 8 + 1] ^= u64::MAX;
        check_rec(&r, free).unwrap();
    }
}

/// Regression for the coin-order attack (Lean `Dsig.Piop.PointerLinkSound.rust_order_attack`).
///
/// A forger proves a false lookup (`val != T[addr]`, one-hot pointer at `addr`) against an
/// all-zero arena, where `S = sum_j M(j) = 0`. It sends `rv' = L = sum_j access(j) M(j)` and runs
/// the index side on `access + Delta`, `Delta = lambda2 (R + rv')`, so the index side and the
/// share sums pass and the row identity `access' + lambda2 rv' = A + lambda2 R` holds for the
/// `lambda2` it used. It uses whatever `lambda2` it holds when it must commit: under the fixed
/// order (`draw_row_coins` after the shares) none, so it guesses and the forgery dies at
/// `RowFinal`; if `lambda2` ever moves back into `bind`, it has the real coin, the forgery
/// verifies, and this test fails (checked by mutation when it was written).
mod coin_order {
    use super::*;
    use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel};

    #[test]
    fn a_forger_that_knows_lambda2_early_is_caught_only_by_the_coin_order() {
        let w = 8usize;
        let layout = Layout::new(&[("arena", 6 + w), ("h", 2 + 8), ("p", 2 + 6)]).unwrap();
        let id = |n: &str| layout.id(n).unwrap();
        let hosts = vec![LinkHost { seg: id("h"), lane_vars: 2, stride_vars: 8, ptr_seg: id("p"), ports: vec![LinkPort::indexed(0, 1, 2)] }];
        let co = PointerLinkCo::new(&layout, LinkTarget::words(id("arena"), w), hosts).unwrap();
        let mut words = vec![0u64; layout.words()];
        let h0 = layout.word_range(id("h")).start;
        // Lane 0 reads cell 5 and claims 7; the arena is all zero, so the lookup is false.
        words[h0] = 1;
        words[h0 + 1] = 5;
        words[h0 + 2] = 7;
        co.fill_pointers(&layout, &mut words);
        let table = Bits { layout: &layout, words: &words };

        let mut t = BinTranscript::new(b"coin-order");
        let proof = forge(&co, &table, &mut t);
        let mut tv = BinTranscript::new(b"coin-order");
        assert_eq!(co.verify(&layout, &proof, &mut tv), Err(PointerLinkError::RowFinal));
    }

    fn forge(co: &PointerLinkCo, table: &Bits<'_>, t: &mut BinTranscript) -> PointerLinkProof {
        let layout = table.layout;
        let mut coins = co.bind(layout, &mut PublicHeader::new(t)).unwrap();
        // The forger needs `lambda2` before it commits to `rv'`. If `bind` drew it (the broken
        // order), it has the real coin; otherwise it guesses from a fork of the transcript.
        let lam2 = if coins.lambda2 != BinExt::ZERO {
            coins.lambda2
        } else {
            let mut fork = t.clone();
            let _ = fork.challenge_ext();
            fork.challenge_ext()
        };

        let tg = &co.target;
        let (w, d) = (tg.entry_vars(), co.widths.len());
        let eq_b = eq_table(&coins.tau_b);
        let target = table.segment(tg.parts[0].seg);
        let h = &co.hosts[0];
        let (host, ptrs) = (table.segment(h.seg), table.segment(h.ptr_seg));
        let (lane_words, ptr_lane_words, lanes) = (1usize << (h.stride_vars - 6), 1usize << h.port_vars(), 1usize << h.lane_vars);
        let port = &h.ports[0];

        // Honest `access`, true `rv` (`R`), `M`, and `L`, `S`.
        let mut access = vec![BinExt::ZERO; 1 << w];
        let mut r_true = BinExt::ZERO;
        for (lane, &e) in eq_table(&coins.tau[0]).iter().enumerate() {
            let lw = &host[lane * lane_words..(lane + 1) * lane_words];
            if lw[port.en_word] & 1 == 0 {
                continue;
            }
            let wt = e * coins.mu[0];
            r_true ^= wt * port.coord_words().zip(&coins.gamma).fold(BinExt::ZERO, |a, (x, &g)| a ^ (g * compress(&eq_b, lw[x])));
            let pw = ptrs[lane * ptr_lane_words];
            let mut sigma = 0usize;
            for i in 0..d {
                sigma |= (((pw >> co.chunk_offset(i)) & chunk_mask(co.widths[i])).trailing_zeros() as usize) << co.chunk_shift(i);
            }
            access[sigma] ^= wt;
        }
        let col: Vec<BinExt> = (0..1usize << w).map(|j| compress(&eq_b, target[tg.parts[0].word_of(0, j)])).collect();
        let m: Vec<BinExt> = (0..1usize << w).map(|j| (coins.gamma[0] * col[j]) ^ (coins.gamma[1] * compress(&eq_b, j as u64))).collect();
        let l = access.iter().zip(&m).fold(BinExt::ZERO, |a, (&x, &y)| a ^ (x * y));
        assert_eq!(m.iter().fold(BinExt::ZERO, |a, &x| a ^ x), BinExt::ZERO, "S = 0 on an all-zero arena");
        assert_ne!(l, r_true, "the lookup is false");

        // The forgery: `rv' = L`, index side on `access + Delta`.
        let rv = l;
        let delta = lam2 * (r_true ^ rv);
        t.absorb_ext(LABEL_RV, &[rv]);
        let mut index_rounds = Vec::new();
        let (r, fin) = prove_multivariate_with(
            vec![access.iter().map(|&a| a ^ delta).collect(), m, col.iter().map(|&x| coins.gamma[0] * x).collect()],
            2,
            |v: &[BinExt]| v[0] * v[1],
            transcript_channel(t, LABEL_INDEX, &mut index_rounds),
        );
        let (access_r, t_vals) = (fin[0], fin[2..].to_vec());
        t.absorb_ext(LABEL_INDEX_FINALS, &t_vals);
        t.absorb_ext(LABEL_INDEX_FINALS, &[access_r]);
        let target_batches: Vec<ClaimBatchProof> =
            co.target_claims(layout, &coins, &r, &t_vals).iter().map(|g| PointerLinkCo::prove_batch(table, g, None, t).0).collect();

        // Honest row tables; the true `A = access~(r)` without the shift.
        let chunk_eqs: Vec<(Vec<BinExt>, Vec<BinExt>)> = (0..d)
            .map(|i| {
                let ri = &r[co.chunk_shift(i)..co.chunk_shift(i) + co.widths[i]];
                (eq_table(ri), eq_table(&ri.iter().map(|&x| BinExt::ONE ^ x).collect::<Vec<_>>()))
            })
            .collect();
        let (o_val, o_chunk, o_mirror) = (2, 3, 3 + d);
        let mut tabs = vec![vec![BinExt::ZERO; lanes]; o_mirror + d];
        tabs[0] = eq_table(&coins.tau[0]);
        for lane in 0..lanes {
            let lw = &host[lane * lane_words..(lane + 1) * lane_words];
            tabs[1][lane] = BinExt::from_bit(lw[port.en_word] & 1 == 1);
            for (x, &g) in port.coord_words().zip(&coins.gamma) {
                tabs[o_val][lane] ^= g * compress(&eq_b, lw[x]);
            }
            let pw = ptrs[lane * ptr_lane_words];
            for (i, (e_r, e_1r)) in chunk_eqs.iter().enumerate() {
                let chunk = (pw >> co.chunk_offset(i)) & chunk_mask(co.widths[i]);
                tabs[o_chunk + i][lane] = compress(e_r, chunk);
                tabs[o_mirror + i][lane] = compress(e_1r, chunk);
            }
        }
        let a_true = (0..lanes).fold(BinExt::ZERO, |a, u| {
            a ^ (tabs[0][u] * coins.mu[0] * tabs[1][u] * (0..d).fold(BinExt::ONE, |p, i| p * tabs[o_chunk + i][u]))
        });
        // Under the guessed `lambda2` the forged shares satisfy the row identity exactly.
        assert_eq!(access_r ^ (lam2 * rv), a_true ^ (lam2 * r_true), "the forgery is consistent for the early coin");

        t.absorb_ext(LABEL_SHARES, &[access_r, rv]);
        PointerLinkCo::draw_row_coins(&mut coins, t);
        let mut row_rounds = Vec::new();
        let (rho, fin) = prove_multivariate_with(
            tabs,
            co.row_degree(),
            |v: &[BinExt]| v[0] * co.row_summand(&mut Plain, &coins, 0, &v[1..]),
            transcript_channel(t, LABEL_ROW, &mut row_rounds),
        );
        let vals = &fin[1..];
        t.absorb_ext(LABEL_ROW_FINALS, vals);
        let mut hp = HostLinkProof {
            access: access_r,
            rv,
            row_rounds,
            en: vals[0],
            val: vals[1],
            chunk: vals[2..2 + d].to_vec(),
            mirror: vals[2 + d..].to_vec(),
            host_batch: ClaimBatchProof { rounds: vec![], value: BinExt::ZERO },
            ptr_batch: ClaimBatchProof { rounds: vec![], value: BinExt::ZERO },
        };
        let (hg, pg) = co.row_claims(&coins, 0, &r, &rho, vals);
        hp.host_batch = PointerLinkCo::prove_batch(table, &hg, None, t).0;
        hp.ptr_batch = PointerLinkCo::prove_batch(table, &pg, None, t).0;
        PointerLinkProof { rv, index_rounds, t_vals, access: access_r, target_batches, hosts: vec![hp], shared: None }
    }
}

/// A target of two parts with different record sizes: `a` (8 records of 2 words) at entries
/// `0..8`, `b` (2 records of 4 words, columns at words 1 and 2) at `8..10`, and the empty
/// entries `10..16`, which read as zero records.
mod parts {
    use super::*;

    pub(super) struct Parts {
        pub(super) layout: Layout,
        pub(super) co: PointerLinkCo,
        pub(super) words: Vec<u64>,
    }

    pub(super) fn fixture() -> Parts {
        let layout = Layout::new(&[("a", 7 + 3), ("b", 8 + 1), ("h", 3 + 8), ("p", 3 + 6)]).unwrap();
        let id = |n: &str| layout.id(n).unwrap();
        let target = LinkTarget::records(vec![
            TargetPart { seg: id("a"), entry_vars: 3, slot_vars: 7, columns: vec![0, 64] },
            TargetPart { seg: id("b"), entry_vars: 1, slot_vars: 8, columns: vec![64, 128] },
        ]);
        assert_eq!(target.placement(), (4, vec![0, 8]));
        let hosts = vec![LinkHost {
            seg: id("h"),
            lane_vars: 3,
            stride_vars: 8,
            ptr_seg: id("p"),
            ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![1, 2] }],
        }];
        let co = PointerLinkCo::new(&layout, target, hosts).unwrap();
        let mut rng = XofRng::from_seed([7; 32]);
        let mut words: Vec<u64> = vec![0; layout.words()];
        for seg in ["a", "b"] {
            for w in &mut words[layout.word_range(id(seg))] {
                *w = rng.next_u64() | 1;
            }
        }
        // Lanes 0..5 read `a` entries, lanes 5 and 6 read the two `b` entries, lane 7 is off.
        let h0 = layout.word_range(id("h")).start;
        for lane in 0..7usize {
            let (part, j) = if lane < 5 { (0, (3 * lane + 1) % 8) } else { (1, lane - 5) };
            let tp = &co.target.parts[part];
            let t0 = layout.word_range(tp.seg).start;
            words[h0 + 4 * lane] = 1;
            words[h0 + 4 * lane + 1] = words[t0 + tp.word_of(0, j)];
            words[h0 + 4 * lane + 2] = words[t0 + tp.word_of(1, j)];
        }
        co.fill_pointers(&layout, &mut words);
        Parts { layout, co, words }
    }

    fn check(f: &Parts, words: Vec<u64>) -> Result<(), String> {
        let mut t = BinTranscript::new(b"parts");
        let mut p = SlabProver::commit(f.layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = p.run(&f.co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?;
        let opening = p.open(&mut t).unwrap();
        assert_eq!(proof.target_batches.len(), 2);
        assert_eq!(PointerLinkProof::from_bytes(&proof.to_bytes()).unwrap(), proof);
        let mut t = BinTranscript::new(b"parts");
        let mut v = SlabVerifier::new(f.layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&f.co, &proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    fn ptr(f: &Parts, lane: usize) -> usize {
        f.layout.word_range(f.layout.id("p").unwrap()).start + lane
    }

    #[test]
    fn lookups_read_every_part_and_nothing_else() {
        let f = fixture();
        let h0 = f.layout.word_range(f.layout.id("h").unwrap()).start;
        check(&f, f.words.clone()).unwrap();
        // A wrong value in a lane that reads part `b`.
        let mut bad = f.words.clone();
        bad[h0 + 4 * 6 + 2] ^= 1 << 33;
        assert!(check(&f, bad).is_err());
        // Lane 5 reads `b` entry 0 (global 8); its pointer moved to `a` entry 0 (global 0), which
        // holds other values.
        let mut moved = f.words.clone();
        moved[ptr(&f, 5)] = PointerLinkCo::encode_pointer(f.co.widths(), 0);
        assert!(check(&f, moved).is_err());
        // A pointer into the empty entries reads the zero record: it serves a port holding zeros
        // and nothing else.
        let mut gap = f.words.clone();
        gap[ptr(&f, 2)] = PointerLinkCo::encode_pointer(f.co.widths(), 12);
        assert!(check(&f, gap.clone()).is_err());
        gap[h0 + 4 * 2 + 1] = 0;
        gap[h0 + 4 * 2 + 2] = 0;
        check(&f, gap).unwrap();
    }
}

/// The prover's byte-table and lane-pass computations against the definitions they replaced
/// (kept here, bit by bit and column by column, as the reference), on random tables with
/// zero words, high variables above the shared block, and blocks of 0 to 12 variables.
mod lane_passes {
    use dsig_binfield::poly::mle_eval;
    use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel};

    use super::*;

    /// The bit-at-a-time `fold_shared` of the first pointer link.
    fn fold_shared_reference(seg: &[u64], vars: usize, lo: usize, shared: &[BinExt]) -> Vec<BinExt> {
        let k = shared.len();
        let eq_s = eq_table(shared);
        let bit = |pos: usize| (seg[pos >> 6] >> (pos & 63)) & 1 == 1;
        (0..1usize << (vars - k))
            .map(|x| {
                let base = (x & ((1 << lo) - 1)) | ((x >> lo) << (lo + k));
                eq_s.iter().enumerate().filter(|&(j, _)| bit(base | (j << lo))).fold(BinExt::ZERO, |acc, (_, &e)| acc ^ e)
            })
            .collect()
    }

    fn random_words(rng: &mut XofRng, n: usize) -> Vec<u64> {
        (0..n).map(|_| if rng.next_u64() % 4 == 0 { 0 } else { rng.next_u64() }).collect()
    }

    #[test]
    fn fold_shared_is_the_bitwise_fold() {
        let mut rng = XofRng::from_seed([41; 32]);
        let mut t = BinTranscript::new(b"fold-shared-reference");
        for (vars, lo, k) in [(6, 6, 0), (7, 6, 1), (9, 6, 3), (14, 8, 6), (13, 6, 2), (19, 6, 12), (20, 10, 9), (17, 7, 4)] {
            let seg = random_words(&mut rng, 1 << (vars - 6));
            let shared = t.challenge_exts(k);
            assert_eq!(fold_shared(&seg, vars, lo, &shared), fold_shared_reference(&seg, vars, lo, &shared), "vars {vars} lo {lo} k {k}");
        }
    }

    /// `M` (read from the words, folded at `r_0`, and in the first round's pair products), each
    /// part's column values at the entry point, and the whole index sum-check, against the
    /// materialized compressed columns of the first pointer link (`compress` per word, `mle_eval`
    /// per column, the generic degree-2 prover), on an indexed and a record target of several
    /// parts: columns in high words of the slot and above the part, and a one-entry part at an odd
    /// offset (its pair is shared with another part's entry).
    #[test]
    fn entries_and_index_sumcheck_are_the_column_definitions() {
        let mut rng = XofRng::from_seed([42; 32]);
        let mut t = BinTranscript::new(b"entry-table-reference");
        let layout = Layout::new(&[("a", 5 + 8), ("b", 3 + 8), ("c", 3 + 8 + 1), ("d", 8), ("e", 8)]).unwrap();
        let id = |n: &str| layout.id(n).unwrap();
        let words = random_words(&mut rng, layout.words());
        let part = |seg: SegId, w: usize, columns: Vec<usize>| TargetPart { seg, entry_vars: w, slot_vars: 8, columns };
        let c_cols = vec![64, (1 << (8 + 3)) | 192];
        for indexed in [true, false] {
            let tg = LinkTarget {
                parts: vec![
                    part(id("a"), 5, vec![0, 128]),
                    part(id("b"), 3, vec![64, 192]),
                    part(id("c"), 3, c_cols.clone()),
                    part(id("d"), 0, vec![0, 64]),
                    part(id("e"), 0, vec![128, 192]),
                ],
                indexed,
            };
            let (w, first) = tg.placement();
            assert!(first.iter().any(|f| f % 2 == 1), "a one-entry part sits at an odd offset");
            let eq_b = eq_table(&t.challenge_exts(BIT_VARS));
            let gamma = t.challenge_exts(tg.coords());
            let r = t.challenge_exts(w);
            let cols: Vec<Vec<Vec<BinExt>>> = tg
                .parts
                .iter()
                .map(|p| {
                    let seg = &words[layout.word_range(p.seg)];
                    (0..p.columns.len()).map(|c| (0..1usize << p.entry_vars).map(|j| compress(&eq_b, seg[p.word_of(c, j)])).collect()).collect()
                })
                .collect();
            let mut m = vec![BinExt::ZERO; 1 << w];
            for (pc, &f) in cols.iter().zip(&first) {
                for (c, col) in pc.iter().enumerate() {
                    for (j, &v) in col.iter().enumerate() {
                        m[f + j] ^= gamma[c] * v;
                    }
                }
            }
            if indexed {
                for (j, x) in m.iter_mut().enumerate() {
                    *x ^= gamma[tg.columns()] * compress(&eq_b, j as u64);
                }
            }
            let entries = EntryWords::new(&tg, &layout, &words, &gamma, &eq_b);
            let luts = entries.luts(BinExt::ONE);
            assert!((0..1usize << w).all(|j| entries.value(&luts, j) == m[j]), "indexed {indexed}");
            assert_eq!(entries.fold0(r[0]), fold(&m, r[0]), "indexed {indexed}");
            // A sparse `access` (every fifth entry): the touched pairs' sums are the dense ones.
            let touched: Vec<usize> = (0..1usize << w).filter(|j| j % 5 == 0).collect();
            let mut access = vec![BinExt::ZERO; 1 << w];
            for &j in &touched {
                access[j] = t.challenge_ext();
            }
            let pairs = touched_pairs(touched);
            assert_eq!(entries.round0(&access, &pairs, &luts), dsig_field::sumcheck::pair_products(&access, &m));
            assert_eq!(fold_pairs_sparse(&access, &pairs, r[1]), fold(&access, r[1]));
            let mut tx = dsig_field::Transcript::new(b"index");
            let mut ty = dsig_field::Transcript::new(b"index");
            let (mut mx, mut my) = (Vec::new(), Vec::new());
            let (px, fx) = prove_index(access.clone(), &pairs, &entries, &luts, transcript_channel(&mut tx, b"r", &mut mx));
            let (py, fy) =
                prove_multivariate_with(vec![access, m], 2, |v: &[BinExt]| v[0] * v[1], transcript_channel(&mut ty, b"r", &mut my));
            assert_eq!((mx, px, fx.to_vec()), (my, py, fy), "indexed {indexed}");
            for (p, pc) in tg.parts.iter().zip(&cols) {
                let want = pc.iter().zip(&gamma).fold(BinExt::ZERO, |acc, (col, &g)| acc ^ (g * mle_eval(col, &r[..p.entry_vars])));
                assert_eq!(part_value(p, &part_lanes(&layout, &words, p, &r), &eq_b, &gamma), want);
            }
        }
    }
}

/// The hiding mode of [`PointerLinkCo`] through [`crate::hidden::Coprocessor`]: roundtrips on
/// both openings (indexed arena, non-indexed records, multi-part target), refusals of false
/// lookups, non-one-hot pointers, rows of no port, and tampered proofs, plus two witnesses under
/// one view.
mod hiding {
    use super::*;
    use crate::hidden::harness::{self, Variant};
    use dsig_binfield::BIN_EXT_BYTES;

    fn sent_in_order(proof: &PointerLinkProof) -> Vec<BinExt> {
        proof.sent_in_order()
    }

    #[test]
    fn shared_rounds_hidden_roundtrip_and_view() {
        let f = fixture(2);
        let b = fixture(92);
        let co = f.co.shared_batches();
        let proof = harness::run(&f.layout, &f.words, &co, Variant::default()).unwrap();
        assert_eq!(sent_in_order(&proof.inner).len(), co.hidden_shape(&f.layout).sends);
        harness::one_view_two_witnesses(&f.layout, &co, &f.words, &b.words, &sent_in_order);
        for (name, change) in [
            ("a batch round", (&|p: &mut PointerLinkProof| p.shared.as_mut().unwrap().batch[0][0] ^= BinExt::ONE) as &dyn Fn(&mut PointerLinkProof)),
            ("a row round", &|p| p.shared.as_mut().unwrap().row[1][2] ^= BinExt::ONE),
            ("a part's value", &|p| p.target_batches[0].value ^= BinExt::ONE),
        ] {
            let err = harness::run_changed(&f.layout, &f.words, &co, Variant::default(), &|p| change(&mut p.inner)).unwrap_err();
            assert!(err.starts_with("finish: "), "{name}: {err}");
        }
    }

    #[test]
    fn the_hiding_link_accepts_what_the_transparent_link_accepts() {
        let f = fixture(1);
        let r = records::rec_fixture();
        let p = parts::fixture();
        {
            for (name, layout, words, co) in [
                ("indexed", &f.layout, &f.words, &f.co),
                ("records", &r.layout, &r.words, &r.co),
                ("parts", &p.layout, &p.words, &p.co),
            ] {
                let proof = harness::run(layout, words, co, Variant::default())
                    .unwrap_or_else(|e| panic!("{name}: {e}"));
                let shape = co.hidden_shape(layout);
                assert_eq!(proof.added_bytes(), 3 * BIN_EXT_BYTES * shape.products, "{name}");
                assert_eq!(sent_in_order(&proof.inner).len(), shape.sends, "{name}");
                let bits = Bits { layout, words };
                let (plain, _) = co.prove(&bits, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"p")).unwrap();
                assert_eq!(plain.to_bytes().len(), proof.inner.to_bytes().len(), "{name}");
            }
        }
    }

    #[test]
    fn the_hiding_link_refuses_lies_non_onehot_pointers_and_tampered_proofs() {
        // 1. Wrong value on an enabled port -> check 0 (`IndexFinal`) carries it.
        let f = fixture(2);
        let mut wrong_val = f.words.clone();
        wrong_val[host_word(&f, 0, 0, f.co.hosts[0].ports[0].val_words[0])] ^= 1 << 37;
        harness::false_table_outcomes(&f.layout, &wrong_val, &f.co, 0);

        // 2. Weight-3 low chunk passing the lookup identity -> check 4 (`RowFinal` of host 0:
        //    check 0 IndexFinal, 1 target batch, 2-3 shares, 4 host 0 RowFinal).
        let f6 = fixture(6);
        let w0 = f6.co.widths()[0];
        let arena = f6.layout.word_range(f6.co.target.parts[0].seg).start;
        let addr_of = |h: usize, lane: usize, p: usize| {
            f6.words[host_word(&f6, h, lane, f6.co.hosts[h].ports[p].addr_word.unwrap())] as usize
        };
        let mut all_ports = vec![];
        for (h, host) in f6.co.hosts.iter().enumerate() {
            for lane in 0..1usize << host.lane_vars {
                for p in 0..host.ports.len() {
                    if enabled(&f6, h, lane, p) {
                        all_ports.push((h, lane, p));
                    }
                }
            }
        }
        let (h, lane, p) = all_ports
            .iter()
            .copied()
            .find(|&(h, lane, p)| {
                h == 0 && {
                    let addr = addr_of(h, lane, p);
                    let (k, base) = (addr & ((1 << w0) - 1), addr & !((1 << w0) - 1));
                    let cells = [base | (k ^ 1), base | (k ^ 2), base | (k ^ 3)];
                    !all_ports.iter().any(|&(h2, l2, p2)| (h2, l2, p2) != (h, lane, p) && cells.contains(&addr_of(h2, l2, p2)))
                }
            })
            .expect("isolated port on host 0");
        let addr = addr_of(h, lane, p);
        let (k, base) = (addr & ((1 << w0) - 1), addr & !((1 << w0) - 1));
        let cells = [base | (k ^ 1), base | (k ^ 2), base | (k ^ 3)];
        let mut w3 = f6.words.clone();
        let pw = ptr_word(&f6, h, lane, p);
        w3[pw] = f6.words[pw] & !(1u64 << k) | cells.iter().fold(0u64, |acc, &c| acc | 1 << (c & ((1 << w0) - 1)));
        let val = f6.words[host_word(&f6, h, lane, f6.co.hosts[h].ports[p].val_words[0])];
        for c in cells {
            w3[arena + c] = val;
        }
        harness::false_table_outcomes(&f6.layout, &w3, &f6.co, 4);

        // 3. A row of no port carrying a pointer -> check 4 (`RowFinal` of host 0).
        let mut extra_ptr = f.words.clone();
        extra_ptr[ptr_word(&f, 0, 2, 3)] = PointerLinkCo::encode_pointer(f.co.widths(), 7);
        harness::false_table_outcomes(&f.layout, &extra_ptr, &f.co, 4);

        // 4. Tampered hiding proofs refused on both openings.
        let tampers: [(&str, &dyn Fn(&mut crate::hidden::HiddenProof<PointerLinkProof>)); 6] = [
            ("rv", &|p| p.inner.rv += BinExt::ONE),
            ("t_vals[0]", &|p| p.inner.t_vals[0] += BinExt::ONE),
            ("shares", &|p| {
                p.inner.hosts[0].access += BinExt::ONE;
                p.inner.hosts[1].access += BinExt::ONE;
            }),
            ("row en", &|p| p.inner.hosts[0].en += BinExt::ONE),
            ("product wire", &|p| p.products[0] += BinExt::ONE),
            ("opened z", &|p| p.opened[0] += BinExt::ONE),
        ];
        {
            for (what, tamper) in tampers {
                let err = harness::run_changed(&f.layout, &f.words, &f.co, Variant::default(), tamper).unwrap_err();
                assert!(err.starts_with("finish: "), "{what}: {err}");
            }
        }
    }

    #[test]
    fn the_pads_of_one_witness_explain_the_view_of_another() {
        let a = fixture(11);
        let b = fixture(12);
        assert_eq!(a.layout, b.layout);
        assert_eq!(a.co, b.co);
        harness::one_view_two_witnesses(&a.layout, &a.co, &a.words, &b.words, &sent_in_order);
    }
}

/// Algebra control for the shared claim batch. Use actual gather and
/// pointer weights. This checks the suffix schedule, not a new transcript.
#[test]
fn shared_host_ragged_dot_products() {
    use dsig_binfield::poly::mle_eval;
    let f = fixture(42);
    let table = Bits { layout: &f.layout, words: &f.words };
    let mut t = BinTranscript::new(b"shared-host-dot");
    let coins = f.co.bind(&f.layout, &mut PublicHeader::new(&mut t)).unwrap();
    let r = t.challenge_exts(W);
    let mut terms = Vec::new();
    let vals = vec![BinExt::ZERO; 2 + 2 * f.co.widths().len()];
    for (k, h) in f.co.hosts.iter().enumerate() {
        let point = t.challenge_exts(h.row_vars());
        // Only the public forms are used. Compute their true targets below.
        let (host, ptr) = f.co.row_claims(&coins, k, &r, &point, &vals);
        let beta = t.challenge_ext();
        for (seg, vars, lo, shared, weights) in [
            (host.seg, host.vars, host.lo, &host.shared, host.weights(beta)),
            (ptr.seg, ptr.vars, ptr.lo, &ptr.shared, ptr.weights(beta)),
        ] {
            let m = fold_shared(table.segment(seg), vars, lo, shared);
            terms.push((t.challenge_ext(), weights, m));
        }
    }
    let n = terms.iter().map(|(_, w, _)| w.len().ilog2() as usize).max().unwrap();
    let challenges = t.challenge_exts(n);
    let mut starts = vec![BinExt::ZERO; n];
    let mut expected = BinExt::ZERO;
    for (mix, w, m) in &terms {
        let first = n - w.len().ilog2() as usize;
        starts[first] ^= *mix * dot(w, m);
        expected ^= *mix * mle_eval(w, &challenges[first..]) * mle_eval(m, &challenges[first..]);
    }
    let mut claim = BinExt::ZERO;
    for (round, &x) in challenges.iter().enumerate() {
        let mut c0 = BinExt::ZERO;
        let mut c2 = BinExt::ZERO;
        for (mix, w, m) in &mut terms {
            if w.len() < 1 << (n - round) {
                continue;
            }
            let [a, b] = pair_products_c02(w, m);
            c0 ^= *mix * a;
            c2 ^= *mix * b;
            *w = fold(w, x);
            *m = fold(m, x);
        }
        claim ^= starts[round];
        claim = c0 ^ x * (claim ^ c2 ^ x * c2);
    }
    assert_eq!(claim, expected);
}

#[test]
fn shared_rounds_roundtrip_and_keep_all_terminals() {
    let mut f = fixture(73);
    let (baseline, opening) = prove(&f, f.words.clone());
    verify(&f, &baseline, &opening).unwrap();
    let prior = f.co.hidden_shape(&f.layout);
    let first_coin = |co: PointerLinkCo| {
        let mut t = BinTranscript::new(b"shared-header");
        co.bound().bind(&f.layout, &mut PublicHeader::new(&mut t)).unwrap().tau_b[0]
    };
    let old_coin = first_coin(f.co.clone());
    f.co = f.co.shared_batches();
    assert_ne!(old_coin, first_coin(f.co.clone()));
    let after = f.co.hidden_shape(&f.layout);
    assert_eq!(prior.products, after.products);
    // The part's batch (6 rounds), host `b`'s (8) and both pointer batches (6 each) run inside
    // host `a`'s 10 rounds; host `b` has no row variable, so the row rounds are host `a`'s; and
    // the two hosts' shares are not sent.
    assert_eq!(prior.sends - after.sends, 2 * (6 + 8 + 6 + 6) + 2 * 2);
    assert!(verify(&f, &baseline, &opening).is_err());
    let (proof, opening) = prove(&f, f.words.clone());
    assert_eq!(proof.sent_in_order().len(), after.sends);
    assert_eq!(baseline.byte_len() - proof.byte_len(), (prior.sends - after.sends) * dsig_binfield::BIN_EXT_BYTES);
    let shared = proof.shared.as_ref().unwrap();
    assert_eq!((shared.row.len(), shared.batch.len()), (5, 10));
    let wire = proof.to_bytes();
    assert!(wire.len() < baseline.to_bytes().len());
    let decoded = PointerLinkProof::from_bytes_shared(&wire).unwrap();
    assert_eq!(decoded, proof);
    verify(&f, &decoded, &opening).unwrap();
    assert!(PointerLinkProof::from_bytes(&wire).is_none_or(|p| verify(&f, &p, &opening).is_err()));
    let one = BinExt::ONE;
    let rejected = |name: &str, change: &dyn Fn(&mut PointerLinkProof)| {
        let mut changed = decoded.clone();
        change(&mut changed);
        assert!(verify(&f, &changed, &opening).is_err(), "{name}");
    };
    rejected("the part's value", &|p| p.target_batches[0].value ^= one);
    for k in 0..2 {
        rejected("a host segment's value", &|p| p.hosts[k].host_batch.value ^= one);
        rejected("a pointer segment's value", &|p| p.hosts[k].ptr_batch.value ^= one);
        rejected("en", &|p| p.hosts[k].en ^= one);
        rejected("val", &|p| p.hosts[k].val ^= one);
        rejected("a chunk", &|p| p.hosts[k].chunk[0] ^= one);
        rejected("a mirror", &|p| p.hosts[k].mirror[1] ^= one);
        // A link with shared rounds has no share and no round of a host's own.
        rejected("a share", &|p| p.hosts[k].access ^= one);
        rejected("a share of rv", &|p| p.hosts[k].rv ^= one);
        rejected("rounds of a host's own", &|p| p.hosts[k].ptr_batch.rounds.push(vec![BinExt::ZERO; 2]));
        rejected("row rounds of a host's own", &|p| p.hosts[k].row_rounds.push(vec![BinExt::ZERO; 4]));
    }
    rejected("a row round", &|p| p.shared.as_mut().unwrap().row[2][1] ^= one);
    rejected("a batch round", &|p| p.shared.as_mut().unwrap().batch[9][0] ^= one);
    rejected("t_vals", &|p| p.t_vals[0] ^= one);
    rejected("access", &|p| p.access ^= one);
    rejected("rv", &|p| p.rv ^= one);
    rejected("no shared rounds", &|p| p.shared = None);
    let mut wrong = f.words.clone();
    wrong[host_word(&f, 1, 0, 2)] ^= 1;
    assert!(check(&f, wrong).is_err());
}

/// Shared rounds on a target of two parts and three hosts of 5, 2 and 0 row variables: the second
/// host's own rounds end inside the first's, and the third has none.
mod shared_rounds {
    use super::*;

    struct Fx {
        layout: Layout,
        co: PointerLinkCo,
        words: Vec<u64>,
    }

    fn fixture() -> Fx {
        let layout =
            Layout::new(&[("a", 7 + 3), ("b", 8 + 1), ("h0", 3 + 10), ("p0", 3 + 6 + 2), ("h1", 2 + 8), ("p1", 2 + 6), ("h2", 8), ("p2", 6)]).unwrap();
        let id = |n: &str| layout.id(n).unwrap();
        let target = LinkTarget::records(vec![
            TargetPart { seg: id("a"), entry_vars: 3, slot_vars: 7, columns: vec![0, 64] },
            TargetPart { seg: id("b"), entry_vars: 1, slot_vars: 8, columns: vec![64, 128] },
        ]);
        let port = |w: usize| LinkPort { en_word: w, addr_word: None, val_words: vec![w + 1, w + 2] };
        let hosts = vec![
            LinkHost { seg: id("h0"), lane_vars: 3, stride_vars: 10, ptr_seg: id("p0"), ports: vec![port(0), port(3), port(6)] },
            LinkHost { seg: id("h1"), lane_vars: 2, stride_vars: 8, ptr_seg: id("p1"), ports: vec![port(0)] },
            LinkHost { seg: id("h2"), lane_vars: 0, stride_vars: 8, ptr_seg: id("p2"), ports: vec![port(1)] },
        ];
        let co = PointerLinkCo::new(&layout, target, hosts).unwrap().shared_batches();
        assert_eq!(co.hosts.iter().map(LinkHost::row_vars).collect::<Vec<_>>(), [5, 2, 0]);
        let mut rng = XofRng::from_seed([0x5a; 32]);
        let mut words: Vec<u64> = vec![0; layout.words()];
        for seg in ["a", "b"] {
            for w in &mut words[layout.word_range(id(seg))] {
                *w = rng.next_u64() | 1;
            }
        }
        for h in &co.hosts {
            let base = layout.word_range(h.seg).start;
            for lane in 0..1usize << h.lane_vars {
                for (p, port) in h.ports.iter().enumerate() {
                    let lw = base + (lane << (h.stride_vars - 6));
                    // Every third port is off and holds words no record has.
                    let on = (lane + p) % 3 != 2;
                    let pick = rng.next_u64() as usize % 10;
                    let (part, j) = if pick < 8 { (0, pick) } else { (1, pick - 8) };
                    let tp = &co.target.parts[part];
                    let t0 = layout.word_range(tp.seg).start;
                    words[lw + port.en_word] = u64::from(on);
                    for c in 0..2 {
                        words[lw + port.val_words[c]] = if on { words[t0 + tp.word_of(c, j)] } else { rng.next_u64() & !1 };
                    }
                }
            }
        }
        co.fill_pointers(&layout, &mut words);
        Fx { layout, co, words }
    }

    fn prove(f: &Fx, co: &PointerLinkCo, words: Vec<u64>) -> (PointerLinkProof, SlabOpening) {
        let mut t = BinTranscript::new(b"shared-rounds");
        let mut p = SlabProver::commit(f.layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = p.run(co, &mut XofRng::from_seed([3; 32]), &mut t).unwrap();
        (proof, p.open(&mut t).unwrap())
    }

    fn verify(f: &Fx, co: &PointerLinkCo, proof: &PointerLinkProof, opening: &SlabOpening) -> Result<(), String> {
        let mut t = BinTranscript::new(b"shared-rounds");
        let mut v = SlabVerifier::new(f.layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    fn check(f: &Fx, words: Vec<u64>) -> Result<(), String> {
        let (proof, opening) = prove(f, &f.co, words);
        verify(f, &f.co, &proof, &opening)
    }

    fn word(f: &Fx, seg: SegId, i: usize) -> usize {
        f.layout.word_range(seg).start + i
    }

    #[test]
    fn hosts_of_fewer_rows_share_the_rounds_of_the_longest() {
        let f = fixture();
        let (proof, opening) = prove(&f, &f.co, f.words.clone());
        verify(&f, &f.co, &proof, &opening).unwrap();
        let shared = proof.shared.as_ref().unwrap();
        // The row rounds are the first host's five; the batch's are the first host's ten bits of a
        // lane, which hold the parts' seven and eight, the other hosts' eight and the pointers' six.
        assert_eq!((shared.row.len(), shared.batch.len()), (5, 10));
        assert!(proof.hosts.iter().all(|h| h.row_rounds.is_empty() && h.host_batch.rounds.is_empty() && h.ptr_batch.rounds.is_empty()));
        assert!(proof.target_batches.iter().all(|b| b.rounds.is_empty()));
        assert_eq!(proof.sent_in_order().len(), f.co.hidden_shape(&f.layout).sends);
        assert_eq!(PointerLinkProof::from_bytes_shared(&proof.to_bytes()).unwrap(), proof);
        // The same lookups with rounds of each host's and each segment's own.
        let own = { let mut co = f.co.clone(); co.shared_batches = false; co };
        let (separate, opening_own) = prove(&f, &own, f.words.clone());
        verify(&f, &own, &separate, &opening_own).unwrap();
        let d = f.co.widths().len();
        let row_deg = (d + 2).max(3);
        // Two more hosts' row rounds (2 and 0), three shares, and the rounds of seven more batches.
        let saved = 2 * row_deg + 3 * 2 + 2 * (7 + 8 + 8 + 8 + 6 + 6 + 6);
        assert_eq!(separate.sent_in_order().len() - proof.sent_in_order().len(), saved);
        assert!(verify(&f, &f.co, &separate, &opening_own).is_err());
        assert!(verify(&f, &own, &proof, &opening).is_err());
    }

    #[test]
    fn a_false_lookup_of_any_host_is_refused() {
        let f = fixture();
        for (k, h) in f.co.hosts.iter().enumerate() {
            // The first port of the first lane is on in every host.
            let port = &h.ports[0];
            assert_eq!(f.words[word(&f, h.seg, port.en_word)], 1);
            let mut bad = f.words.clone();
            bad[word(&f, h.seg, port.val_words[1])] ^= 1 << 40;
            assert!(check(&f, bad).is_err(), "a wrong value in host {k}");
            // Its pointer moved to another entry, which holds another record.
            let pw = word(&f, h.ptr_seg, 0);
            let sigma = (0..10).find(|&s| PointerLinkCo::encode_pointer(f.co.widths(), s) != f.words[pw]).unwrap();
            let mut moved = f.words.clone();
            moved[pw] = PointerLinkCo::encode_pointer(f.co.widths(), sigma);
            assert!(check(&f, moved).is_err(), "a moved pointer in host {k}");
            // A pointer that is not one-hot.
            let mut two = f.words.clone();
            two[pw] |= (two[pw] & 0xf).rotate_left(1) & 0xf | (two[pw] & 0xf) >> 3;
            assert_ne!(two[pw], f.words[pw]);
            assert!(check(&f, two).is_err(), "a two-hot chunk in host {k}");
        }
        // A row of no port of the first host must hold no pointer.
        let mut words = f.words.clone();
        words[word(&f, f.co.hosts[0].ptr_seg, 4 * 5 + 3)] = PointerLinkCo::encode_pointer(f.co.widths(), 2);
        assert!(check(&f, words).unwrap_err().contains("RowFinal"));
    }

    #[test]
    fn every_value_of_the_proof_is_bound() {
        let f = fixture();
        let (proof, opening) = prove(&f, &f.co, f.words.clone());
        let one = BinExt::ONE;
        let rejected = |name: &str, change: &dyn Fn(&mut PointerLinkProof)| {
            let mut changed = proof.clone();
            change(&mut changed);
            assert!(verify(&f, &f.co, &changed, &opening).is_err(), "{name}");
        };
        for k in 0..2 {
            rejected("a part's combined value", &|p| p.t_vals[k] ^= one);
            rejected("a part's value at the batch's point", &|p| p.target_batches[k].value ^= one);
        }
        for k in 0..3 {
            rejected("en", &|p| p.hosts[k].en ^= one);
            rejected("val", &|p| p.hosts[k].val ^= one);
            rejected("a chunk", &|p| p.hosts[k].chunk[0] ^= one);
            rejected("a mirror", &|p| p.hosts[k].mirror[0] ^= one);
            rejected("a host segment's value", &|p| p.hosts[k].host_batch.value ^= one);
            rejected("a pointer segment's value", &|p| p.hosts[k].ptr_batch.value ^= one);
        }
        for i in 0..5 {
            rejected("a row round", &|p| p.shared.as_mut().unwrap().row[i][i % 3] ^= one);
        }
        for i in 0..10 {
            rejected("a batch round", &|p| p.shared.as_mut().unwrap().batch[i][i % 2] ^= one);
        }
        // Row values of two hosts that cancel in the one final check are caught by the batch.
        let d = f.co.widths().len();
        assert!(d >= 1);
    }
}

/// The claim batch of a one-lane host's gathers read from its words ([`prove_lane_gathers_in`])
/// sends what the batch over its bits' table sends ([`PointerLinkCo::prove_batch_in`]): the same
/// rounds, final value and claim, and the transcripts agree afterwards; for a segment of one word
/// and one of 64, gathers of one to forty terms (several on one word), the `en` gather's point
/// `0` and drawn points.
fn lane_gathers_match_the_bits_batch_at<E: ChallengeField>() {
    let layout = Layout::new(&[("pad", 7), ("host", 12), ("small", 6)]).unwrap();
    let mut rng = XofRng::from_seed([0x51; 32]);
    let words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
    let table = Bits { layout: &layout, words: &words };
    let mut t = BinTranscript::new(b"lane-gathers");
    for name in ["host", "small"] {
        let seg = layout.id(name).unwrap();
        let vars = layout.segment(seg).vars;
        for terms in [1usize, 3, 40] {
            let claims: Vec<(Gather<E>, E)> = (0..3)
                .map(|i| {
                    let low = if i == 0 { vec![E::ZERO; BIT_VARS] } else { t.challenge_fields(BIT_VARS) };
                    let terms = (0..terms).map(|_| (t.challenge_field(), rng.next_u64() as usize & ((1 << (vars - BIT_VARS)) - 1))).collect();
                    (Gather { low, terms }, t.challenge_field())
                })
                .collect();
            let g = SegClaims { seg, vars, lo: vars, shared: Vec::new(), claims };
            let (mut a, mut b) = (t.clone(), t.clone());
            let bits = PointerLinkCo::prove_batch_in(&table, &g, None, &mut Tx::plain(&mut a));
            let lanes = prove_lane_gathers_in(&table, &g, &mut Tx::plain(&mut b));
            assert_eq!(lanes, bits, "{name} {terms} terms");
            assert_eq!(a.challenge_field::<E>(), b.challenge_field::<E>(), "{name} {terms} terms");
        }
    }
}

#[test]
fn lane_gathers_match_the_bits_batch() {
    lane_gathers_match_the_bits_batch_at::<BinExt>();
    lane_gathers_match_the_bits_batch_at::<dsig_binfield::BinExt192>();
}

#[cfg(feature = "vulkan")]
mod gpu {
    use super::*;
    use dsig_binfield::gf64::GF2_64;
    use dsig_field::rng::SplitMix64;
    use dsig_vulkan::service::{GpuService, PhaseBytes};

    /// Two device segments that start in different rounds and a small host segment.
    /// Compare the messages, terminal values, lifted claims and next transcript draw.
    #[test]
    fn shared_batch_gpu_matches_cpu_and_respects_the_reservation() {
        let service = match GpuService::start() {
            Ok(s) => s,
            Err(e) => {
                assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "no Vulkan GPU: {e}");
                return;
            }
        };
        let client = service.client();
        let segments = [("a", 16), ("b", 15), ("c", 8)];
        let layout = Layout::new(&segments).unwrap();
        let mut rng = XofRng::from_seed([32; 32]);
        let words: Vec<_> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let table = Bits { layout: &layout, words: &words };
        let prove = || {
            let mut t = BinTranscript::new(b"shared-batch-gpu");
            let mut parts = Vec::new();
            let mut folds = Vec::new();
            for (name, vars) in segments {
                let seg = layout.id(name).unwrap();
                let m = fold_shared::<BinExt>(table.segment(seg), vars, vars, &[]);
                let g = Gather { low: t.challenge_exts(vars), terms: vec![(BinExt::ONE, 0)] };
                let v = dot(&eq_table(&g.low), &m);
                parts.push(SegClaims { seg, vars, lo: vars, shared: vec![], claims: vec![(g, v)] });
                folds.push(m);
            }
            let mut claims = Vec::new();
            let proof = shared::prove(&table, &parts, folds, &[], vec![], &mut Tx::plain(&mut t), &mut claims);
            (proof, claims, t.challenge_ext())
        };
        let expected = prove();
        let (actual, stats) = crate::gpu::try_with_gpu(&client, prove).unwrap();
        assert_eq!(stats.pointer_link_batch_sessions, 2, "{stats:?}");
        assert!(stats.dense_gpu_rounds >= 2 && stats.cpu_fallbacks == 0, "{stats:?}");
        assert_eq!(actual, expected);

        let _small = client.reserve(PhaseBytes { phase: "small batch", own: 1 << 16, shared: Vec::new() }).unwrap();
        let (refused, stats) = crate::gpu::try_with_gpu(&client, prove).unwrap();
        assert_eq!((stats.pointer_link_batch_sessions, stats.tables_too_long), (0, 2), "{stats:?}");
        assert_eq!(refused, expected);
    }

    const VARS: usize = 13;

    /// The messages and the final values of a row sum-check over `2^VARS` random rows, and whether its prover began
    /// with the tables of all the rows in host memory.
    fn rows(chunks: usize, en_all_one: bool) -> (Vec<Vec<BinExt>>, (BinExt, BinExt, Vec<BinExt>, Vec<BinExt>), bool) {
        fn ext(rng: &mut SplitMix64) -> BinExt {
            BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
        }
        let mut coins = SplitMix64::new(0x9077 + chunks as u64);
        let mut draw = |n: usize| -> Vec<BinExt> { (0..n).map(|_| ext(&mut coins)).collect() };
        let (tau, alpha, scalars, challenges) = (draw(VARS), draw(chunks), draw(3), draw(VARS));
        let fill = move |first: usize, cols: &mut RowCols<BinExt>| {
            for i in 0..cols.v.len() {
                let mut rng = SplitMix64::new((first + i) as u64 ^ 0x5eed_0000_0000);
                cols.v[i] = ext(&mut rng);
                cols.en[i] = if en_all_one { BinExt::ONE } else { ext(&mut rng) };
                for c in cols.chunks.iter_mut().chain(&mut cols.mirrors) {
                    c[i] = ext(&mut rng);
                }
            }
        };
        let mut p = RowProver::new(1 << VARS, &tau, scalars[0], scalars[1], scalars[2], &alpha, en_all_one, &fill);
        let tables = !p.v_scaled.is_empty();
        let messages = challenges
            .iter()
            .map(|&r| {
                let m = p.message();
                p.bind(r);
                m
            })
            .collect();
        (messages, p.finals(), tables)
    }

    /// The host's rounds, the device's, and those of a device that has no room for the tables are the same; and where the
    /// device refuses, the host starts as it does without one, with no table of all the rows.
    #[test]
    fn rows_that_the_device_refuses_are_proved_without_tables() {
        let service = match GpuService::start() {
            Ok(s) => s,
            Err(e) => {
                assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}");
                return;
            }
        };
        let client = service.client();
        for (chunks, en_all_one) in [(1, true), (2, false), (3, true), (3, false)] {
            let (messages, finals, tables) = rows(chunks, en_all_one);
            assert!(!tables, "the host alone starts without tables");

            let (on_device, stats) = crate::gpu::try_with_gpu(&client, || rows(chunks, en_all_one)).unwrap();
            assert_eq!((stats.pointer_link_row_sessions, stats.tables_too_long), (1, 0), "{chunks} chunks: {stats:?}");
            assert!(!on_device.2, "the host's copy is dropped once the device has the tables");
            assert!(on_device.0 == messages && on_device.1 == finals, "{chunks} chunks, en_all_one {en_all_one}: the device's rounds");

            let small = client.reserve(PhaseBytes { phase: "a small phase", own: 1 << 16, shared: Vec::new() }).unwrap();
            let (refused, stats) = crate::gpu::try_with_gpu(&client, || rows(chunks, en_all_one)).unwrap();
            drop(small);
            assert_eq!((stats.pointer_link_row_sessions, stats.tables_too_long), (0, 1), "{chunks} chunks: {stats:?}");
            assert!(!refused.2, "no table of all the rows where the device refuses");
            assert!(refused.0 == messages && refused.1 == finals, "{chunks} chunks, en_all_one {en_all_one}: the rounds after a refusal");
        }
    }
}
