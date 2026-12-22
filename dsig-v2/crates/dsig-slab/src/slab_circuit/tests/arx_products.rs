// SPDX-License-Identifier: AGPL-3.0-or-later
//! An `arx` call whose program has products: [`ArxCo`] leaves the registers of `mul` and `mulhi`
//! free, and the circuit's plan proves them with multipliers on the program's own segments.

use super::*;
use crate::slab::{SlabProver, SlabVerifier};
use dsig_field::rng::SplitMix64;

/// `n` calls of the program `lo, hi = x * y; outputs lo, hi` on words `4 i ..`, and one AND row
/// `z = x & y` on the first call's inputs: the circuit and its witness.
fn product_circuit(n: usize) -> (LoadedSlabCircuit, Vec<u64>) {
    let int = |x: usize| (x as u32).to_le_bytes().to_vec();
    let program = [
        b"ARXP".to_vec(),
        [1, 64, 2, 2, 2].into_iter().flat_map(int).collect(),
        [vec![4], int(0), int(1), vec![5], int(0), int(1)].concat(),
        [int(2), int(3)].concat(),
    ]
    .concat();
    let mut rng = SplitMix64::new(17);
    let mut w = Vec::new();
    for _ in 0..n {
        let (x, y) = (rng.next_u64(), rng.next_u64());
        let p = u128::from(x) * u128::from(y);
        w.extend([x, y, p as u64, (p >> 64) as u64]);
    }
    w.push(w[0] & w[1]);
    let mut slbc = b"SLBC".to_vec();
    slbc.extend([1, w.len(), 0, 1, 0, 0, 0].into_iter().flat_map(int));
    slbc.extend([word(0), word(1), word(4 * n as u32)].concat());
    let part = |b: &[u8]| [int(b.len()), b.to_vec()].concat();
    let ports: Vec<u8> = (0..4).flat_map(|j| [int(j), int(4)].concat()).collect();
    let call = [part(b"arx"), part(&program), int(2), int(2), int(1), int(n), ports].concat();
    let slcl = [SLCL_MAGIC.to_vec(), int(SLCL_V1), part(&slbc), int(1), call].concat();
    let c = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    assert_eq!(c.check_witness(&[], &w), Ok(()));
    (c, w)
}

/// Prove and verify the circuit's plan on its table, `change`d; without the multipliers unless
/// `multipliers`. Whether the receiver accepts.
fn accepted(c: &LoadedSlabCircuit, w: &[u64], multipliers: bool, change: impl FnOnce(&SlabCircuitPlan<'_>, &mut [u64])) -> bool {
    let plan = c.build_plan(&[]).unwrap();
    assert_eq!(plan.mul_cos.len(), plan.arx_cos[0].parts.len(), "one multiplier per part");
    let muls = if multipliers { plan.mul_cos.as_slice() } else { &[] };
    let mut rng = XofRng::from_seed([5; 32]);
    let mut table = c.fill_table_words(&plan, w, b"arx products", &mut rng).unwrap();
    change(&plan, &mut table);
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let mut tp = BinTranscript::new(b"arx-products");
    let mut sp = SlabProver::commit(plan.layout.clone(), table, target, dest, b"s", &mut tp).unwrap();
    let (Ok(rows), Ok(arx), Ok(mul), Ok(wires)) = (
        sp.run(&plan.word_co, &mut rng, &mut tp),
        sp.run(&plan.arx_cos[0], &mut rng, &mut tp),
        muls.iter().map(|m| sp.run(m, &mut rng, &mut tp)).collect::<Result<Vec<_>, _>>(),
        sp.run(&plan.wiring, &mut rng, &mut tp),
    ) else {
        return false;
    };
    let opening = sp.open(&mut tp).unwrap();
    let mut tv = BinTranscript::new(b"arx-products");
    let mut sv = SlabVerifier::new(plan.layout.clone(), &opening.commitment, target, dest, b"s", &mut tv).unwrap();
    sv.run(&plan.word_co, &rows, &mut tv).is_ok()
        && sv.run(&plan.arx_cos[0], &arx, &mut tv).is_ok()
        && muls.iter().zip(&mul).all(|(m, p)| sv.run(m, p, &mut tv).is_ok())
        && sv.run(&plan.wiring, &wires, &mut tv).is_ok()
        && sv.finish(&opening, &mut tv).is_ok()
}

/// Call 2's low product is changed everywhere the witness holds it: the register, the program's
/// output and the circuit's word. Everything but the product still holds, so the arx proof, the
/// rows and the wiring accept it; the plan's multipliers do not.
#[test]
fn a_wrong_product_word_is_refused_by_the_plans_multiplier() {
    let (c, w) = product_circuit(8);
    let wrong = |plan: &SlabCircuitPlan<'_>, table: &mut [u64]| {
        let co = &plan.arx_cos[0];
        let at = |word: usize| co.word_position(&plan.layout, 2, word, 0) >> 6;
        for i in [at(2), at(co.output_word(0)), plan.word_co.bit_position(&plan.layout, 4 * 2 + 2, 0) >> 6] {
            assert_eq!(table[i], w[4 * 2 + 2], "the low product");
            table[i] ^= 1 << 17;
        }
    };
    assert!(accepted(&c, &w, true, |_, _| {}));
    assert!(accepted(&c, &w, false, wrong), "nothing else constrains the product");
    assert!(!accepted(&c, &w, true, wrong));
}

/// The circuit's own transparent proof carries the multiplier's proof, and is refused without it.
#[test]
fn a_product_programs_proof_carries_its_multiplier() {
    let (c, w) = product_circuit(8);
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let mut proof = prove_slab_circuit_transparent(&c, &[], &w, b"", target, dest, &mut XofRng::from_seed([3; 32])).unwrap();
    assert_eq!(proof.mul_proofs.len(), 1);
    verify_slab_circuit_transparent(&c, &[], b"", target, dest, &proof).unwrap();
    proof.mul_proofs.clear();
    assert_eq!(verify_slab_circuit_transparent(&c, &[], b"", target, dest, &proof), Err(SlabCircuitError::ProofShape));
}
