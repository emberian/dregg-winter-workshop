use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;

use super::*;
use crate::pointer_link::{LinkPort, PointerLinkCo, TargetPart};
use crate::zk::{ZkOpening, ZkSlabProver, ZkSlabVerifier};

const W: usize = 8;
const STATEMENT: &[u8] = b"pointer-link-zk-test";

/// The fixture of the transparent tests in hiding shape. Host `a`: 8 lanes of 8 words, ports at
/// words (0,1,2) and (3,4,5), with one more variable on top (a hiding host's own blinding half,
/// which the link never reads). Host `b`: one lane of 4 words, port at (0,1,2).
struct Fixture {
    layout: Layout,
    co: PointerLinkZkCo,
    words: Vec<u64>,
}

fn hosts_of(id: &dyn Fn(&str) -> SegId) -> Vec<LinkHost> {
    vec![
        LinkHost {
            seg: id("ha"),
            lane_vars: 3,
            stride_vars: 9,
            ptr_seg: id("pa"),
            ports: vec![LinkPort::indexed(0, 1, 2), LinkPort::indexed(3, 4, 5)],
        },
        LinkHost { seg: id("hb"), lane_vars: 0, stride_vars: 8, ptr_seg: id("pb"), ports: vec![LinkPort::indexed(0, 1, 2)] },
    ]
}

fn fixture(seed: u8) -> Fixture {
    let probe = hosts_of(&|_| SegId(0));
    let bv = PointerLinkZkCo::blind_seg_vars(&LinkTarget::words(SegId(0), W), &probe).unwrap();
    let layout = Layout::new(&[("arena", 6 + W), ("ha", 3 + 9 + 1), ("pa", 3 + 6 + 1), ("hb", 8), ("pb", 6), ("blind", bv)]).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let co = PointerLinkZkCo::new(&layout, LinkTarget::words(id("arena"), W), hosts_of(&id), id("blind")).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; layout.words()];
    let arena: Vec<u64> = (0..1 << W).map(|_| rng.next_u64()).collect();
    words[layout.word_range(id("arena"))].copy_from_slice(&arena);
    // The host's blinding half (the upper half of `ha`) holds random words the link ignores.
    let ha = layout.word_range(id("ha"));
    let half = ha.len() / 2;
    for w in &mut words[ha.start + half..ha.end] {
        *w = rng.next_u64();
    }
    for h in &co.hosts {
        let base = layout.word_range(h.seg).start;
        let lane_words = 1usize << (h.stride_vars - 6);
        for lane in 0..1usize << h.lane_vars {
            for (p, port) in h.ports.iter().enumerate() {
                let lw = base + lane * lane_words;
                let enabled = (lane + p) % 3 != 2;
                let addr = (rng.next_u64() as usize) & ((1 << W) - 1);
                words[lw + port.en_word] = u64::from(enabled) | (rng.next_u64() << 1 & 0xF0);
                words[lw + port.addr_word.unwrap()] = if enabled { addr as u64 } else { rng.next_u64() };
                words[lw + port.val_words[0]] = if enabled { arena[addr] } else { rng.next_u64() };
            }
        }
    }
    co.fill_pointers(&layout, &mut words);
    co.fill_blind(&layout, &mut words, &mut rng);
    Fixture { layout, co, words }
}

fn shapes(f: &Fixture) -> Vec<Vec<Vec<usize>>> {
    vec![ZkCoProver::mask_degrees(&f.co, &f.layout)]
}

fn prove(f: &Fixture, words: &[u64], seed: u8) -> (PointerLinkZkProof, ZkOpening) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut t = BinTranscript::new(b"pointer-link-zk");
    let mut p = ZkSlabProver::commit(f.layout.clone(), words, &shapes(f), STATEMENT, &mut rng, &mut t).unwrap();
    let proof = p.run(&f.co, &mut rng, &mut t).unwrap();
    (proof, p.open(&mut t).unwrap())
}

fn verify(f: &Fixture, proof: &PointerLinkZkProof, opening: &ZkOpening) -> Result<(), String> {
    let mut t = BinTranscript::new(b"pointer-link-zk");
    let mut v = ZkSlabVerifier::new(f.layout.clone(), &shapes(f), opening, STATEMENT, &mut t).unwrap();
    v.run(&f.co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
    v.finish(opening, &mut t).map_err(|e| format!("{e:?}"))
}

fn check(f: &Fixture, words: &[u64]) -> Result<(), String> {
    let (proof, opening) = prove(f, words, 9);
    verify(f, &proof, &opening)
}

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
fn honest_lookups_verify() {
    let f = fixture(1);
    let (proof, opening) = prove(&f, &f.words, 9);
    verify(&f, &proof, &opening).unwrap();
    assert!(proof.byte_len() > 0);
    // A second blinding of the same witness verifies too and reveals other finals.
    let mut words = f.words.clone();
    f.co.fill_blind(&f.layout, &mut words, &mut XofRng::from_seed([77; 32]));
    let (proof2, opening2) = prove(&f, &words, 9);
    verify(&f, &proof2, &opening2).unwrap();
    assert!(proof.finals.iter().zip(&proof2.finals).all(|(a, b)| a != b));
}

#[test]
fn a_wrong_value_on_an_enabled_port_is_rejected() {
    let f = fixture(2);
    for (h, lane, p) in [(0usize, 0usize, 0usize), (0, 7, 0), (0, 2, 1), (1, 0, 0)] {
        assert!(enabled(&f, h, lane, p));
        let mut words = f.words.clone();
        words[host_word(&f, h, lane, f.co.hosts[h].ports[p].val_words[0])] ^= 1 << 37;
        let err = check(&f, &words).unwrap_err();
        assert!(err.contains("LinkFinal"), "value flip at host {h} lane {lane} port {p}: {err}");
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
    check(&f, &words).unwrap();
}

#[test]
fn a_pointer_to_an_equal_value_at_another_address_is_rejected() {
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
    assert!(check(&f, &words).unwrap_err().contains("LinkFinal"));
    words[host_word(&f, h, lane, port.addr_word.unwrap())] = other as u64;
    check(&f, &words).unwrap();
}

#[test]
fn an_address_beyond_the_target_is_rejected() {
    let f = fixture(5);
    let (h, lane, p) = (0, 4, 0);
    assert!(enabled(&f, h, lane, p));
    let port = f.co.hosts[h].ports[p].clone();
    let mut words = f.words.clone();
    words[host_word(&f, h, lane, port.addr_word.unwrap())] |= 1 << W;
    assert!(check(&f, &words).unwrap_err().contains("LinkFinal"));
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
    let three = f.words[pw] & !(1u64 << k) | (1 << (k ^ 1)) | (1 << (k ^ 2)) | (1 << (k ^ 3));
    let two = f.words[pw] | (1 << (k ^ 1));
    let empty = f.words[pw] & !((1u64 << (1 << widths[0])) - 1);
    for (name, word) in [("three", three), ("two", two), ("empty", empty)] {
        let mut words = f.words.clone();
        words[pw] = word;
        assert!(check(&f, &words).unwrap_err().contains("LinkFinal"), "{name}-hot low chunk");
    }
    let (h2, lane2, p2) = (0, 1, 1);
    assert!(!enabled(&f, h2, lane2, p2));
    let mut words = f.words.clone();
    words[ptr_word(&f, h2, lane2, p2)] = 0;
    assert!(check(&f, &words).is_err(), "empty pointer on a disabled port");
    let top = ptr_word(&f, 1, 0, 0);
    let off = 1usize << widths[0];
    let set = ((f.words[top] >> off) & ((1 << (1 << widths[1])) - 1)).trailing_zeros() as usize;
    let mut words = f.words.clone();
    words[top] |= 1 << (off + (set ^ 1));
    assert!(check(&f, &words).is_err(), "two-hot top chunk on the single-lane host");
    let mut words = f.words.clone();
    words[top] |= 1 << 63;
    check(&f, &words).unwrap();
}

#[test]
fn a_tampered_proof_is_rejected() {
    let f = fixture(7);
    let (proof, opening) = prove(&f, &f.words, 9);
    let one = BinExt::ONE;
    for i in [0usize, 1, 5, proof.finals.len() - 1] {
        let mut bad = proof.clone();
        bad.finals[i] ^= one;
        assert!(verify(&f, &bad, &opening).is_err(), "final {i}");
    }
    let mut bad = proof.clone();
    bad.value ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof.clone();
    bad.link.rounds[3][0] ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof.clone();
    bad.linear.rounds[10][1] ^= one;
    assert!(verify(&f, &bad, &opening).is_err());
    let mut bad = proof.clone();
    bad.link.mask_evals[0] ^= one;
    assert!(verify(&f, &bad, &opening).is_err(), "a mask value the bank's opening must catch");
    let mut bad = proof;
    bad.finals.pop();
    assert!(verify(&f, &bad, &opening).unwrap_err().contains("ProofShape"));
}

/// A weight-three low chunk `{k^1, k^2, k^3}` against an arena holding the port's value at all
/// three cells: the cells' indices XOR to `addr` and their values to `val`, so the lookup part of
/// the link's sum is exactly zero; only the mirror term separates it.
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
    let addr_of =
        |&(h, lane, p): &(usize, usize, usize)| f.words[host_word(&f, h, lane, f.co.hosts[h].ports[p].addr_word.unwrap())] as usize;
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
        assert_eq!(cells.iter().fold(0, |a, &c| a ^ c), addr, "the selected indices XOR to the address");
        let err = check(&f, &words).unwrap_err();
        assert!(err.contains("LinkFinal"), "{err}");
        tried += 1;
        if tried == 4 {
            break;
        }
    }
    assert!(tried >= 4, "the fixture offers enough isolated ports ({tried})");
}

/// A target of two-word records that is not indexed (the shape of the sponge's instance table).
#[test]
fn records_are_looked_up_by_pointer_alone() {
    const RW: usize = 5;
    let upper = 1usize << (7 + RW);
    let mk_target = |seg| LinkTarget::records(vec![TargetPart { seg, entry_vars: RW, slot_vars: 7, columns: vec![64, upper] }]);
    let mk_hosts = |h, p| {
        vec![LinkHost { seg: h, lane_vars: 2, stride_vars: 8, ptr_seg: p, ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![1, 2] }] }]
    };
    let bv = PointerLinkZkCo::blind_seg_vars(&mk_target(SegId(0)), &mk_hosts(SegId(0), SegId(0))).unwrap();
    let layout = Layout::new(&[("tbl", 7 + RW + 1), ("h", 2 + 8), ("p", 2 + 6), ("blind", bv), ("pad", 14)]).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let co = PointerLinkZkCo::new(&layout, mk_target(id("tbl")), mk_hosts(id("h"), id("p")), id("blind")).unwrap();
    let mut rng = XofRng::from_seed([42; 32]);
    let mut words = vec![0u64; layout.words()];
    let t0 = layout.word_range(id("tbl")).start;
    for w in &mut words[layout.word_range(id("tbl"))] {
        *w = rng.next_u64();
    }
    let h0 = layout.word_range(id("h")).start;
    for lane in 0..4usize {
        let j = (7 * lane + 3) % (1 << RW);
        words[h0 + 4 * lane] = u64::from(lane != 2);
        words[h0 + 4 * lane + 1] = words[t0 + co.target.parts[0].word_of(0, j)];
        words[h0 + 4 * lane + 2] = words[t0 + co.target.parts[0].word_of(1, j)];
    }
    co.fill_pointers(&layout, &mut words);
    co.fill_blind(&layout, &mut words, &mut rng);
    let f = Fixture { layout, co, words };
    check(&f, &f.words).unwrap();
    let mut bad = f.words.clone();
    bad[h0 + 4 + 2] ^= 1 << 9;
    assert!(check(&f, &bad).unwrap_err().contains("LinkFinal"));
    let mut mixed = f.words.clone();
    mixed[h0 + 2] = f.words[t0 + f.co.target.parts[0].word_of(1, 9)];
    assert!(check(&f, &mixed).is_err());
    let mut free = f.words.clone();
    free[h0 + 8 + 1] ^= u64::MAX;
    check(&f, &free).unwrap();
}

/// A target of two parts (the transparent `parts` fixture): lookups into both, a moved pointer,
/// and the zero record of the empty entries, in hiding mode.
#[test]
fn lookups_read_every_part_and_nothing_else() {
    let mk_target = |a, b| {
        LinkTarget::records(vec![
            TargetPart { seg: a, entry_vars: 3, slot_vars: 7, columns: vec![0, 64] },
            TargetPart { seg: b, entry_vars: 1, slot_vars: 8, columns: vec![64, 128] },
        ])
    };
    let mk_hosts = |h, p| {
        vec![LinkHost { seg: h, lane_vars: 3, stride_vars: 8, ptr_seg: p, ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![1, 2] }] }]
    };
    let bv = PointerLinkZkCo::blind_seg_vars(&mk_target(SegId(0), SegId(0)), &mk_hosts(SegId(0), SegId(0))).unwrap();
    let layout =
        Layout::new(&[("a", 7 + 3), ("b", 8 + 1), ("h", 3 + 8), ("p", 3 + 6), ("blind", bv), ("pad", 14)]).unwrap();
    let id = |n: &str| layout.id(n).unwrap();
    let co = PointerLinkZkCo::new(&layout, mk_target(id("a"), id("b")), mk_hosts(id("h"), id("p")), id("blind")).unwrap();
    let mut rng = XofRng::from_seed([9; 32]);
    let mut words = vec![0u64; layout.words()];
    for seg in ["a", "b"] {
        for w in &mut words[layout.word_range(id(seg))] {
            *w = rng.next_u64() | 1;
        }
    }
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
    co.fill_blind(&layout, &mut words, &mut rng);
    let p0 = layout.word_range(id("p")).start;
    let widths = co.widths().to_vec();
    let f = Fixture { layout, co, words };
    check(&f, &f.words).unwrap();
    let mut bad = f.words.clone();
    bad[h0 + 4 * 6 + 2] ^= 1 << 33;
    assert!(check(&f, &bad).unwrap_err().contains("LinkFinal"));
    let mut moved = f.words.clone();
    moved[p0 + 5] = PointerLinkCo::encode_pointer(&widths, 0);
    assert!(check(&f, &moved).unwrap_err().contains("LinkFinal"));
    let mut gap = f.words.clone();
    gap[p0 + 2] = PointerLinkCo::encode_pointer(&widths, 12);
    assert!(check(&f, &gap).is_err());
    gap[h0 + 4 * 2 + 1] = 0;
    gap[h0 + 4 * 2 + 2] = 0;
    check(&f, &gap).unwrap();
}

/// The link's sum-check point and finals' data forms of a proof, replayed from the transcript as
/// the verifier sees it (the spine absorbs its run index before the coprocessor).
fn point_of(f: &Fixture, proof: &PointerLinkZkProof, opening: &ZkOpening) -> (Coins, Vec<BinExt>) {
    let mut t = BinTranscript::new(b"pointer-link-zk");
    let _v = ZkSlabVerifier::new_with_profile(f.layout.clone(), &shapes(f), opening, STATEMENT, BinZkProfile::Everyday80, &mut t)
        .unwrap();
    t.absorb(b"dsig-spine/zk/coprocessor", &0u64.to_le_bytes());
    let coins = f.co.bind(&f.layout, &mut t).unwrap();
    let (point, _, _) = zk_sumcheck::verify(f.co.link_claim(&coins), &proof.link, &f.co.link_degrees(), LABEL_LINK, &mut t).unwrap();
    (coins, point)
}

/// The distinguisher an unblinded link would fall to: does every revealed final equal the data part
/// that the candidate witness `words` has at the proof's (public) point?
fn finals_match(f: &Fixture, proof: &PointerLinkZkProof, opening: &ZkOpening, words: &[u64]) -> bool {
    let (coins, point) = point_of(f, proof, opening);
    let (forms, _) = f.co.forms(&f.layout, &coins, &point, &proof.finals, BinExt::ONE);
    proof.finals.iter().enumerate().all(|(i, &fin)| {
        let form = &forms[2 * i];
        let seg = &words[f.layout.word_range(form.seg)];
        fin == form.coeff * mle_eval_bits(seg, &form.local)
    })
}

/// Hiding: two different satisfying witnesses of the same statement (other arena, other addresses,
/// other enables and garbage), each proved with its own blinding. The verifier, holding the
/// public point, can compute each candidate's unblinded finals; with the blinding segment those
/// match neither witness, and the run-time blinding checks pass on both. Control: the same prover
/// with an all-zero blinding segment reveals exactly the data part, and the distinguisher then
/// names the witness.
#[test]
fn two_witnesses_are_not_told_apart_by_their_finals() {
    let (a, b) = (fixture(11), fixture(12));
    assert_eq!(a.layout, b.layout);
    assert_ne!(a.words, b.words);
    for (x, seed) in [(&a, 1u8), (&b, 2)] {
        let (proof, opening) = prove(x, &x.words, seed);
        verify(x, &proof, &opening).unwrap();
        assert!(!finals_match(x, &proof, &opening, &a.words));
        assert!(!finals_match(x, &proof, &opening, &b.words));
    }
    let mut unblinded = a.words.clone();
    unblinded[a.layout.word_range(a.co.blind_seg)].fill(0);
    let (proof, opening) = prove(&a, &unblinded, 3);
    verify(&a, &proof, &opening).unwrap();
    assert!(finals_match(&a, &proof, &opening, &unblinded), "without blinding the finals are the data part");
    assert!(!finals_match(&a, &proof, &opening, &b.words));
}
