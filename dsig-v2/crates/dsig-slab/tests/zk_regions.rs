//! Every region a zero-knowledge coprocessor declares for its claims holds bits its `fill`
//! draws at random: across fills with different seeds every position of every region takes
//! both values. `check_regions` and `Dsig.Crypto.ZkSpine.JointSpans` take this as given. Proving
//! test: run on a build box.

use dsig_binfield::BinTranscript;
use dsig_binfield::zk_sumcheck::Char2Mask;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::twist::{TwistZkCo, params, zk_segments};
use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordLin, WordSystem};
use dsig_slab::zk::{ZkBits, ZkClaim, ZkCoProver, region};
use dsig_twist::{Init, Op, TwistWitness};

const SEEDS: u8 = 40;

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

/// The data-half positions of a claim's region.
fn positions(c: &ZkClaim) -> Vec<usize> {
    let fixed = region(c).expect("bit selectors").expect("a segment-blinded claim");
    let n = c.point.len() - 1;
    let free: Vec<usize> = (0..n).filter(|i| !fixed.iter().any(|(j, _)| j == i)).collect();
    let base: usize = fixed.iter().filter(|&&(j, b)| b && j < n).map(|&(j, _)| 1 << j).sum();
    (0..1usize << free.len()).map(|m| base + free.iter().enumerate().filter(|(k, _)| (m >> k) & 1 == 1).map(|(_, &i)| 1 << i).sum::<usize>()).collect()
}

/// Every position of every region differs between two of the fills.
fn regions_vary(claims: &[ZkClaim], fills: &[Vec<u64>]) {
    let bit = |w: &[u64], p: usize| (w[p / 64] >> (p % 64)) & 1;
    for c in claims {
        for p in positions(c) {
            assert!(fills.iter().any(|f| bit(f, p) != bit(&fills[0], p)), "region position {p} is the same in every fill");
        }
    }
}

fn claims_of(co: &impl ZkCoProver, layout: &Layout, words: &[u64]) -> Vec<ZkClaim> {
    let mut rng = XofRng::from_seed([9; 32]);
    let masks: Vec<Char2Mask> = co.mask_degrees(layout).iter().map(|d| Char2Mask::random(d, || ext(&mut rng))).collect();
    let bits = ZkBits::new(layout, words, &[]);
    let (_, claims, _) = co.prove_zk(&bits, &masks, &mut rng, &mut BinTranscript::new(b"regions")).ok().expect("proves");
    claims
}

#[test]
fn word_and_zk_regions_are_its_random_blinding_half() {
    let mut sys = WordSystem::new(16);
    for lane in 0..4usize {
        let base = lane * 4;
        sys.push_lin(
            &WordLin::word(base),
            &WordLin::word(base + 1),
            &WordLin::word(base + 2).xor_with(&WordLin::shifted(base, ShiftOp::Rotr64(7))),
        );
    }
    let layout = Layout::new(&[("prog", sys.segment_vars()), ("pad", 17)]).unwrap();
    let co = WordAndZkCo::new(&layout, "prog", &sys).unwrap();
    let mut rng = XofRng::from_seed([1; 32]);
    let mut wit = vec![0u64; 16];
    for lane in 0..4usize {
        let base = lane * 4;
        let (a, b) = (rng.next_u64(), rng.next_u64());
        wit[base] = a;
        wit[base + 1] = b;
        wit[base + 2] = (a & b) ^ a.rotate_right(7);
    }
    let fill = |seed: u8| {
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &wit, &mut words, &mut XofRng::from_seed([seed; 32]));
        words
    };
    let fills: Vec<Vec<u64>> = (0..SEEDS).map(fill).collect();
    regions_vary(&claims_of(&co, &layout, &fills[0]), &fills);
}

#[test]
fn twists_regions_are_its_random_blinding_halves() {
    let p = params(4, 10).unwrap();
    let names: Vec<(String, usize)> = zk_segments(&p).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
    let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&specs).unwrap();
    let co = TwistZkCo::new(&layout, "ram", p, Init::Zero).unwrap();
    let ops: Vec<Op> = (0..1024u32).map(|j| if j < 16 { Op::Write(j, j as u64 * 3 + 1) } else { Op::Read(j % 16) }).collect();
    let (w, _) = TwistWitness::execute_ops(&co.params, &co.init, &ops).unwrap();
    let fill = |seed: u8| {
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &w, &mut words, &mut XofRng::from_seed([seed; 32])).unwrap();
        words
    };
    let fills: Vec<Vec<u64>> = (0..SEEDS).map(fill).collect();
    regions_vary(&claims_of(&co, &layout, &fills[0]), &fills);
}
