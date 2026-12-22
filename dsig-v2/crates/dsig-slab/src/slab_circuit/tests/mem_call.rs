// SPDX-License-Identifier: AGPL-3.0-or-later
//! An `rvmem` call: a run's accesses to one memory, on the circuit's own words.

use super::*;

const DATA: u64 = 0x20_1000;
const STACK: u64 = 0x7fef_ff00;

/// The image: a read-only segment that ends below `DATA`, and a writable one of 32 cells from it whose
/// file bytes fill the first four.
fn image() -> Vec<u8> {
    let segment = |at: u64, len: u64, flags: u32, data: &[u8]| {
        [&at.to_le_bytes()[..], &len.to_le_bytes(), &flags.to_le_bytes(), &(data.len() as u64).to_le_bytes(), data].concat()
    };
    [segment(0x20_0b00, 0x19, 4, &[7; 0x19]), segment(DATA, 256, 6, &(0..32).collect::<Vec<u8>>())].concat()
}

/// A run of `n` accesses to the data and the stack (every third a store), and one AND row
/// `z = x & y` on the first access's words.
fn memory_circuit(n: usize) -> (LoadedSlabCircuit, Vec<u64>) {
    let int = |x: usize| (x as u32).to_le_bytes().to_vec();
    let first = MemImage::from_params(&image()).unwrap();
    let mut cells = std::collections::HashMap::new();
    let mut w = Vec::new();
    for j in 0..n {
        let key = [DATA, STACK][j % 2] + 8 * ((7 * j as u64 + 1) % 8);
        let cell = cells.entry(key).or_insert_with(|| first.cell(key));
        let read = *cell;
        if j % 3 == 1 {
            *cell = (j as u64 + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93);
        }
        w.extend([key, read, *cell]);
    }
    w.push(w[0] & w[1]);
    let mut slbc = b"SLBC".to_vec();
    slbc.extend([1, w.len(), 0, 1, 0, 0, 0].into_iter().flat_map(int));
    slbc.extend([word(0), word(1), word(3 * n as u32)].concat());
    let part = |b: &[u8]| [int(b.len()), b.to_vec()].concat();
    let ports: Vec<u8> = (0..3 * n).flat_map(|j| [int(j), int(0)].concat()).collect();
    let call = [part(b"rvmem"), part(&image()), int(3 * n), int(0), int(1), int(1), ports].concat();
    let slcl = [SLCL_MAGIC.to_vec(), int(SLCL_V1), part(&slbc), int(1), call].concat();
    (LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap(), w)
}

fn transparent(c: &LoadedSlabCircuit, w: &[u64]) -> Result<SlabCircuitTransparentProof, SlabCircuitError> {
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let proof = prove_slab_circuit_transparent(c, &[], w, b"mem", target, dest, &mut XofRng::from_seed([3; 32]))?;
    verify_slab_circuit_transparent(c, &[], b"mem", target, dest, &proof)?;
    Ok(proof)
}

#[test]
fn a_memory_run_is_accepted_in_both_modes() {
    for n in [1, 19] {
        let (c, w) = memory_circuit(n);
        let proof = transparent(&c, &w).unwrap();
        assert_eq!(SlabCircuitTransparentProof::from_bytes(&proof.to_bytes()), Some(proof));
        let (profile, dest) = (BinZkProfile::Everyday80, Destination::Offchain);
        let proof = prove_slab_circuit(&c, &[], &w, b"mem", profile, dest, &mut XofRng::from_seed([4; 32])).unwrap();
        verify_slab_circuit(&c, &[], b"mem", profile, dest, &proof).unwrap();
    }
}

/// A read of another word, a write the next read of its cell does not see, and a key in the read-only
/// segment's page.
#[test]
fn words_that_are_no_memory_run_are_not_accepted() {
    let (c, w) = memory_circuit(19);
    for (at, flip) in [(3 * 6 + 1, 1u64 << 40), (3 * 1 + 2, 1), (3 * 4, 0x20_1000 ^ 0x20_0b00)] {
        let mut bad = w.clone();
        bad[at] ^= flip;
        assert!(transparent(&c, &bad).is_err(), "word {at}");
    }
}

/// The receiver checks the proof's page table against the image itself.
#[test]
fn a_page_table_with_a_read_only_page_is_refused() {
    let (c, w) = memory_circuit(19);
    let map = c.page_map(&w).unwrap().unwrap();
    assert!(c.build_plan_in::<BinExt>(&[], false, Some(&map)).is_ok());
    let elsewhere = PageMap::covering([0x20_0b00, DATA, STACK], |_, _| true).unwrap();
    assert!(matches!(c.build_plan_in::<BinExt>(&[], false, Some(&elsewhere)), Err(SlabCircuitError::ProofShape)));
    assert!(c.build_plan(&[]).is_err(), "no table");
}
