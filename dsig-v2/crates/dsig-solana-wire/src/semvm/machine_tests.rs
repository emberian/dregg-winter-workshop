// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::keccak::HostKeccak256;
use crate::semvm::graph::{E, ONE, ZERO, add, mul};
use crate::semvm::key::{Check, conjugates, dual_y};

fn rng() -> dsig_field::rng::XofRng {
    dsig_field::rng::XofRng::from_seed([7; 32])
}

/// A key of `limbs` words a value whose program is `ops`, and a check under it whose transcript is done and has drawn `draws`.
fn machine(limbs: usize, ops: &[u16], draws: &[u64], absorbed: &[u64]) -> (alloc::vec::Vec<u64>, alloc::vec::Vec<u64>) {
    let mut key = alloc::vec![0u64; k::LEN];
    (key[k::MAGIC], key[k::LIMBS], key[k::ABSORBED], key[k::DRAWS], key[k::REGS]) = (KEY_MAGIC, limbs as u64, absorbed.len() as u64, draws.len() as u64, 200);
    let mut table = |at: usize, words: alloc::vec::Vec<u64>| {
        key[at] = key.len() as u64;
        key.extend(words);
    };
    table(k::OPS, ops.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(k::FROB_X, conjugates());
    table(k::FROB_Y, dual_y(limbs));
    key[k::OPS + 1] = ops.len() as u64;
    let n = state_words(&key).unwrap();
    let mut check = alloc::vec![0u64; n];
    (check[c::MAGIC], check[c::PHASE], check[c::PROOF]) = (CHECK_MAGIC, PROGRAM, absorbed.len() as u64);
    check[c::LEN..c::LEN + draws.len()].copy_from_slice(draws);
    check.extend(absorbed);
    (key, check)
}

fn made(key: &[u64], check: &mut [u64]) -> E {
    match checks(&HostKeccak256, key, &[], check).unwrap()[..] {
        [Check::Made(x)] => x.map(from_tower),
        ref other => panic!("{other:?}"),
    }
}

/// `sum_k bit_k(x) alpha^k`: the ring switch's map, which takes the basis of the field over `F_2` to the powers of `alpha`.
fn phi(d: usize, alpha: &E, x: &E) -> E {
    let (mut out, mut p) = (ZERO, ONE);
    for k in 0..64 * d {
        if x[k / 64] >> (k % 64) & 1 == 1 {
            out = add(&out, &p);
        }
        p = mul(d, &p, alpha);
    }
    out
}

/// The ring switch's weight is `sum_w eq(r, w) phi(eq(z, w))` over the cube, and its sum `sum_u X^u phi(s_u)`: what the machine makes
/// of either, in pieces of any size, is what the definitions say, in both fields.
#[test]
fn the_ring_switch_is_its_definition() {
    let mut rng = rng();
    for d in [3, 5] {
        let value = |rng: &mut dsig_field::rng::XofRng| -> E { core::array::from_fn(|i| if i < d { rng.next_u64() } else { 0 }) };
        for n in [1usize, 4, 7] {
            // Drawn: alpha, z, r.
            let draws: alloc::vec::Vec<E> = (0..1 + 2 * n).map(|_| value(&mut rng)).collect();
            let words: alloc::vec::Vec<u64> = draws.iter().flat_map(|x| x[..d].to_vec()).collect();
            let mut ops = alloc::vec::Vec::new();
            (0..1 + 2 * n).for_each(|i| ops.extend([op::DRAWN as u16 | 1 << 8, i as u16, (d * i) as u16]));
            ops.extend([op::FROB as u16 | (n as u16) << 8, 150, 0]);
            ops.extend((1..=2 * n).map(|i| i as u16));
            ops.push(op::END as u16);
            let (alpha, z, r) = (&draws[0], &draws[1..1 + n], &draws[1 + n..]);
            let eq = |p: &[E], w: usize| p.iter().enumerate().fold(ONE, |e, (t, x)| mul(d, &e, &if w >> t & 1 == 1 { *x } else { add(x, &ONE) }));
            let want = (0..1usize << n).fold(ZERO, |s, w| add(&s, &mul(d, &eq(r, w), &phi(d, alpha, &eq(z, w)))));
            let (key, mut check) = machine(d, &ops, &words, &[]);
            assert_eq!(made(&key, &mut check), want, "{d} words, {n} variables");
            // The same in calls of any size: the pieces are what the whole is.
            for budget in [700_000, 2_000_000] {
                let (key, mut check) = machine(d, &ops, &words, &[]);
                check[c::AT + DRAWN] = words.len() as u64;
                // The program ends in the openings, of which this key has none.
                while check[c::PHASE] == PROGRAM {
                    let r = crank(&HostKeccak256, &key, &[], &mut check, budget, 0);
                    assert!(r == Ok(false) || check[c::PHASE] == FACTORS, "{r:?}");
                }
                let at = c::LEN + words.len() + d * 150;
                let got: E = core::array::from_fn(|i| if i < d { from_tower(check[at + i]) } else { 0 });
                assert_eq!(got, want, "{d} words, {n} variables, calls of {budget}");
            }
        }
        // The sum: 64 absorbed values, and alpha.
        let lanes: alloc::vec::Vec<E> = (0..64).map(|_| value(&mut rng)).collect();
        let alpha = value(&mut rng);
        let absorbed: alloc::vec::Vec<u64> = lanes.iter().flat_map(|x| x[..d].to_vec()).collect();
        let ops = [op::DRAWN as u16 | 1 << 8, 0, 0, op::RING as u16, 150, 0, 0, op::END as u16];
        let (key, mut check) = machine(d, &ops, &alpha[..d], &absorbed);
        let want = lanes.iter().enumerate().fold(ZERO, |s, (u, x)| add(&s, &mul(d, &[1 << u, 0, 0, 0, 0], &phi(d, &alpha, x))));
        assert_eq!(made(&key, &mut check), want, "{d} words");
    }
}
