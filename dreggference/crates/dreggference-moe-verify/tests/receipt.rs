// SPDX-License-Identifier: AGPL-3.0-or-later
//! Receipts of small networks with generated weights, and the screen's. Each refusal stands beside its control.
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::BTreeSet;

use dreggference_moe_verify::net::*;
use dreggference_moe_verify::receipt::*;
use dreggference_moe_verify::screen::{demonstration, demonstration_screen, MoeScreen};
use dreggference_qwen_verify::claim::{evm_address, uint, Ruling, Withdrawal};
use dsig_projection::mxfp4::{Mxfp4, BIAS};
use dsig_projection::release::{BlockSource, Manifest, MatrixId, MatrixShape, TileCommitments, DENSE};
use dsig_projection::{SumcheckVerifyError, WeightFormat};

const CELLS: usize = 11;
const CONTEXT: [u8; 32] = [7; 32];

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

/// Weights that are a function of their place, near `N(0, 1/8)`. Remembers what was read.
#[derive(Default)]
struct Generated(RefCell<BTreeSet<MatrixId>>);

impl BlockSource for Generated {
    type Format = Mxfp4;

    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        self.0.borrow_mut().insert(m.id);
        let mut b = vec![0; Mxfp4::block_bytes(rows, m.cols)];
        for (r, row) in b.chunks_exact_mut(Mxfp4::block_bytes(1, m.cols)).enumerate() {
            let mut s = u64::from(m.id.layer) << 48 ^ u64::from(m.id.expert) << 24 ^ u64::from(m.id.slot) << 20 ^ (start + r) as u64;
            for blk in row.chunks_exact_mut(17) {
                blk[..16].iter_mut().for_each(|x| *x = lcg(&mut s) as u8);
                blk[16] = 122 + (lcg(&mut s) % 3) as u8;
            }
        }
        Ok(Cow::Owned(b))
    }
}

const SHAPE: Shape = Shape { d: 96, h: 64, layers: 3, experts: 8, k: 2, shared: true, outputs: 5, memory: None };

fn requests(n: usize, seed: u64) -> Vec<i16> {
    let mut s = seed;
    (0..n * SHAPE.d).map(|_| (lcg(&mut s) % 1024) as i16 - 512).collect()
}

struct Made {
    release: Release,
    receipt: Receipt,
    outputs: Vec<i64>,
    x: Vec<i16>,
}

fn opened(shape: &Shape, grouping: Grouping, x: Vec<i16>) -> Made {
    let (src, t) = (Generated::default(), Tables::default());
    let groups = Groups::build(shape, grouping, &src, CELLS).unwrap();
    let run = Run::new(shape, &t, &src, &x, CELLS).unwrap();
    let outputs = run.outputs.clone();
    let receipt = run.prove(shape, &t, Prover::Groups(&groups), &src, &CONTEXT, &x).unwrap();
    Made { release: Release { shape: *shape, root: groups.root() }, receipt, outputs, x }
}

fn check(m: &Made, r: &Receipt) -> Result<Vec<i64>, String> {
    verify(&m.release, &Tables::default(), None::<&Generated>, &CONTEXT, &m.x, r)
}

#[test]
fn a_window_is_opened_without_weights_and_its_encoding_is_the_only_one() {
    for grouping in [Grouping::Whole, Grouping::Experts] {
        let m = opened(&SHAPE, grouping, requests(5, 1));
        let bytes = m.receipt.to_bytes().unwrap();
        let back = Receipt::from_bytes(&bytes).unwrap();
        assert_eq!(back, m.receipt);
        assert_eq!(check(&m, &back).unwrap(), m.outputs);
        assert_eq!(choices(&SHAPE, &m.outputs).len(), 5);
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(Receipt::from_bytes(&longer).is_err() && Receipt::from_bytes(&bytes[..bytes.len() - 1]).is_err());
        for i in 0..40 {
            let mut bad = bytes.clone();
            bad[bytes.len() / 40 * i] ^= 1 << (i % 8);
            assert!(Receipt::from_bytes(&bad).and_then(|r| check(&m, &r)).is_err(), "{grouping:?}, byte {}", bytes.len() / 40 * i);
        }
    }
}

/// The tokens of one sequence through blocks with a memory. Order matters, and what a token reads is what the ones before it wrote.
#[test]
fn a_hybrid_network_is_opened_and_its_tokens_are_a_sequence() {
    let shape = Shape { layers: 2, memory: Some(Memory { heads: 2, width: 48 }), ..SHAPE };
    let x = requests(6, 11);
    let m = opened(&shape, Grouping::Experts, x.clone());
    let bytes = m.receipt.to_bytes().unwrap();
    assert_eq!(check(&m, &Receipt::from_bytes(&bytes).unwrap()).unwrap(), m.outputs);
    let run = |x: &[i16]| Run::new(&shape, &Tables::default(), &Generated::default(), x, CELLS).unwrap().outputs;
    let (d, last) = (shape.d, 5 * shape.outputs);
    assert_eq!(run(&x[..5 * d]), m.outputs[..last], "a token does not depend on the later ones");
    let swapped = [&x[d..2 * d], &x[..d], &x[2 * d..]].concat();
    assert_ne!(run(&swapped)[last..], m.outputs[last..], "the last token read the order of the first two");
    assert_ne!(run(&x[5 * d..]), m.outputs[last..]);
    // The products of the memory are proved like the others.
    for i in [0, 1] {
        let mut r = m.receipt.clone();
        r.products[i][3] += 1 << 20;
        assert!(check(&m, &r).is_err(), "product {i}");
    }
    let plain = Release { shape: Shape { memory: None, ..shape }, ..m.release };
    assert!(verify(&plain, &Tables::default(), None::<&Generated>, &CONTEXT, &x, &m.receipt).is_err());
}

/// A network without routing or a shared expert in some block still has a group for its router.
#[test]
fn a_block_without_a_shared_expert_and_with_every_expert_used() {
    let shape = Shape { layers: 1, experts: 3, k: 3, shared: false, ..SHAPE };
    let m = opened(&shape, Grouping::Experts, requests(1, 9));
    assert_eq!(check(&m, &m.receipt).unwrap(), m.outputs);
}

#[test]
fn an_auditor_reads_the_used_experts_and_no_others() {
    let (src, t, x) = (Generated::default(), Tables::default(), requests(2, 3));
    let man = Manifest::build(&src, &SHAPE.matrices(CELLS), TileCommitments::default()).unwrap();
    src.0.borrow_mut().clear();
    let run = Run::new(&SHAPE, &t, &src, &x, CELLS).unwrap();
    let (outputs, used) = (run.outputs.clone(), run.used().into_iter().collect::<BTreeSet<_>>());
    let receipt = run.prove(&SHAPE, &t, Prover::Tiles(&man), &src, &CONTEXT, &x).unwrap();
    assert_eq!(*src.0.borrow(), used);
    let experts = used.iter().filter(|m| m.slot == DOWN && m.expert != DENSE).count();
    assert!((6..=12).contains(&experts), "{experts} of 24");
    let release = Release { shape: SHAPE, root: Root::Tiles(man.root()) };
    let file = Generated::default();
    assert_eq!(verify(&release, &t, Some(&file), &CONTEXT, &x, &receipt).unwrap(), outputs);
    assert_eq!(*file.0.borrow(), used);
    // The proofs of one kind of release do not serve the other, and an auditor needs the weights.
    assert!(verify(&release, &t, None::<&Generated>, &CONTEXT, &x, &receipt).is_err());
    let m = opened(&SHAPE, Grouping::Whole, x.clone());
    assert!(verify(&release, &t, Some(&file), &CONTEXT, &x, &m.receipt).is_err() && check(&m, &receipt).is_err());
}

/// The products of a run in which something was done otherwise.
struct Otherwise<'a, F> {
    source: &'a Generated,
    change: F,
    made: Vec<Vec<i64>>,
}

impl<F: FnMut(MatrixId, &mut Vec<i64>)> Products for Otherwise<'_, F> {
    fn product(&mut self, id: MatrixId, x: &[i16]) -> Result<Vec<i64>, String> {
        let (rows, cols) = SHAPE.matrix(id).unwrap();
        let mut y = multiply(self.source, &MatrixShape::tiled(id, rows, cols, CELLS), x)?;
        (self.change)(id, &mut y);
        self.made.push(y.clone());
        Ok(y)
    }
}

/// Each kind of product changed by one unit, or enough to change a route, the rest of the run carried on from it, and all of it proved
/// as it is. The verifier's own run agrees with the receipt's, so only the proof of that product can refuse it.
#[test]
fn one_changed_product_is_refused_wherever_it_is() {
    let (t, x) = (Tables::default(), requests(3, 5));
    let source = Generated::default();
    let groups = Groups::build(&SHAPE, Grouping::Whole, &source, CELLS).unwrap();
    let release = Release { shape: SHAPE, root: groups.root() };
    let attempt = |slot, by| {
        let mut done = false;
        let change = |id: MatrixId, y: &mut Vec<i64>| {
            if id.slot == slot && !done {
                done = true;
                y[1] += by;
            }
        };
        let mut from = Otherwise { source: &source, change, made: Vec::new() };
        let outputs = forward(&SHAPE, &t, &x, &mut from).unwrap();
        let run = Run::of_products(&SHAPE, &t, &x, &from.made).unwrap();
        assert_eq!(run.outputs, outputs);
        let r = run.prove(&SHAPE, &t, Prover::Groups(&groups), &source, &CONTEXT, &x).unwrap();
        (verify(&release, &t, None::<&Generated>, &CONTEXT, &x, &r), outputs, r)
    };
    let (got, outputs, honest) = attempt(HEAD, 0);
    assert_eq!(got.unwrap(), outputs);
    for (slot, by) in [(ROUTER, 1), (ROUTER, 1 << 40), (GATE, 1), (UP, 1 << 24), (DOWN, 1), (HEAD, 1)] {
        assert_eq!(attempt(slot, by).0.unwrap_err(), "InitialClaimMismatch", "slot {slot}");
    }
    let m = Made { release, receipt: honest, outputs, x };
    // A product as another residue of the same value.
    let mut r = m.receipt.clone();
    r.products[0][0] += dsig_projection::P61 as i64;
    assert_eq!(check(&m, &r).unwrap_err(), "a product's shape or size");
}

#[test]
fn a_receipt_is_for_its_requests_its_context_and_its_release() {
    let m = opened(&SHAPE, Grouping::Experts, requests(3, 5));
    let t = Tables::default();
    let none = None::<&Generated>;
    assert!(verify(&m.release, &t, none, &CONTEXT, &m.x, &m.receipt).is_ok());
    assert!(verify(&m.release, &t, none, &[8; 32], &m.x, &m.receipt).is_err());
    let mut x = m.x.clone();
    x[0] ^= 1;
    assert!(verify(&m.release, &t, none, &CONTEXT, &x, &m.receipt).is_err());
    assert!(verify(&m.release, &t, none, &CONTEXT, &m.x[..2 * SHAPE.d], &m.receipt).is_err());
    let other = Release { shape: Shape { k: 1, ..SHAPE }, ..m.release };
    assert!(verify(&other, &t, none, &CONTEXT, &m.x, &m.receipt).is_err());
    let Root::Groups(g, mut root) = m.release.root else { panic!("groups") };
    root[0] ^= 1;
    let other = Release { root: Root::Groups(g, root), ..m.release };
    assert_eq!(verify(&other, &t, none, &CONTEXT, &m.x, &m.receipt).unwrap_err(), "the weights are not the release's");
}

fn withdrawal(id: u128, amount: u128, new: bool) -> Withdrawal {
    Withdrawal {
        chain: uint(11_155_111),
        gate: evm_address(&[0x5e; 20]),
        id: uint(id),
        recipient: evm_address(&[id as u8; 20]),
        amount,
        free_balance: 1_000,
        new_recipient: new,
    }
}

#[test]
fn the_demonstration_flags_a_tenth_to_the_new_and_half_to_the_old() {
    let (screen, groups, weights) = demonstration_screen().unwrap();
    let window: Vec<_> = [(1, false), (99, true), (100, true), (100, false), (499, false), (500, false), (900, true), (999, false)]
        .iter().enumerate().map(|(i, &(a, new))| withdrawal(i as u128, a, new)).collect();
    use Ruling::{Clean as C, Suspicious as S};
    let (rulings, evidence) = screen.prove(&groups, &weights, &window).unwrap();
    assert_eq!(rulings, [C, C, S, C, C, S, S, S]);
    assert_eq!(screen.rule(&window, &evidence).unwrap(), rulings);
    println!("a window of {}: {} bytes", window.len(), evidence.len());

    // For these withdrawals, in this order, and for this gate.
    let refused = |w: &[Withdrawal]| screen.rule(w, &evidence).is_err();
    let with = |f: &dyn Fn(&mut Vec<Withdrawal>)| { let mut w = window.clone(); f(&mut w); w };
    assert!(refused(&window[1..]));
    assert!(refused(&with(&|w| w.swap(0, 3))));
    assert!(refused(&with(&|w| w[0].recipient[31] ^= 1)), "a recipient the network does not read");
    assert!(refused(&with(&|w| w[0].amount = 2)), "an amount with the same readings");
    assert!(refused(&with(&|w| w[0].gate[31] ^= 1)));

    // Another expert's weight: a release with another name, whose receipts are not this one's.
    let (shape, mut forged) = demonstration();
    *forged.byte_mut(MatrixId { layer: 0, slot: GATE, expert: 1 }, 1).unwrap() = 0;
    assert!(screen.prove(&groups, &forged, &window).map_or(true, |(_, e)| screen.rule(&window, &e).is_err()));
    let other = Groups::build(&shape, Grouping::Whole, &forged, 16).unwrap();
    let theirs = MoeScreen::new(Release { shape, root: other.root() }).unwrap();
    assert_ne!(theirs.model_commitment(), screen.model_commitment());
    let (r, e) = theirs.prove(&other, &forged, &window).unwrap();
    assert_eq!((r[2], theirs.rule(&window, &e).is_ok()), (C, true), "it lets the tenth pass");
    assert!(screen.rule(&window, &e).is_err());
    assert!(BIAS < 127);
}

#[test]
fn zero_width_huge_count_is_refused_without_oom() {
    // 9-byte malicious payload: 1 product, n = u32::MAX, width = 0 (previously bypassed `MAX_WINDOW << 20`).
    let mut bad = Vec::new();
    bad.extend(1u32.to_le_bytes());
    bad.extend(u32::MAX.to_le_bytes());
    bad.push(0u8);
    assert_eq!(Receipt::from_bytes(&bad).unwrap_err(), "a packed width");

    // 5 products of 1<<20 zeros each exceeds the cumulative zero-width receipt budget (1<<22).
    let mut multi = Vec::new();
    multi.extend(5u32.to_le_bytes());
    for _ in 0..5 {
        multi.extend((1u32 << 20).to_le_bytes());
        multi.push(0u8);
    }
    multi.extend(0u32.to_le_bytes());
    multi.extend(0u32.to_le_bytes());
    assert_eq!(Receipt::from_bytes(&multi).unwrap_err(), "a packed width");
}

#[test]
fn product_magnitude_matches_lean_p_half_boundary() {
    let shape = Shape { d: 32, h: 32, layers: 1, experts: 1, k: 1, shared: false, outputs: 1, memory: None };
    let t = Tables::default();
    let x = vec![0i16; 32];
    let make = |v: i64| vec![vec![0; 1], vec![0; 32], vec![0; 32], vec![0; 32], vec![v]];
    // Values strictly between 2^59 and P61/2 (needed for 8192-wide Maverick layers) are accepted; ±MAX_ABS are refused.
    let big = (MAX_ABS - 1) as i64;
    assert!(big > (1i64 << 59));
    assert_eq!(Run::of_products(&shape, &t, &x, &make(big)).unwrap().outputs, [big]);
    assert_eq!(Run::of_products(&shape, &t, &x, &make(-big)).unwrap().outputs, [-big]);
    assert_eq!(Run::of_products(&shape, &t, &x, &make(MAX_ABS as i64)).err().unwrap(), "a product's shape or size");
    assert_eq!(Run::of_products(&shape, &t, &x, &make(-(MAX_ABS as i64))).err().unwrap(), "a product's shape or size");
}
