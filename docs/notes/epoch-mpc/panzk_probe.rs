//! Run with ./run_panzk_probe.sh. One ask and one bid, unit lots, two ticks,
//! one close. Slot 0 is always the seller. Only the limits and report pads vary.
//!
//! This measures an in-process proof, including two BLAKE3 ticket commitments.
//! All blinds, seeds and pads here are deterministic fixtures. The prover knows
//! the clear wires. panzk-voleith/src/collab.rs reconstructs w_total even when
//! given three shares. A deployment would need separate custodians, fresh
//! randomness and binding to authorized funded inputs and the finalized book.

use panzk_voleith::{
    Instance, Params, Shape, VoleError,
    collab::{CollabError, CollabProof, PairInput, prove_collab, share_witness, verify_collab},
};
use panzk_xorand::{
    Circuit, Lin, Row,
    blake3::{
        CHUNK_END, CHUNK_START, IV, ROOT, blake3_block_wire, blake3_compress, blake3_hash,
        blake3_inputs, words_from_le_block,
    },
};
use std::time::Instant;

const DIGEST_BITS: usize = 256;
const PRICE: usize = 2 * DIGEST_BITS;

// Byte 17 holds limit + 2 * pad. Bytes 18..50 are a blind.
fn block_bit(byte: usize) -> usize {
    blake3_block_wire(byte / 4, (byte % 4) * 8)
}

fn circuit() -> Circuit {
    let hash = blake3_compress();
    let n = hash.inputs() as u32;
    let mut rows = vec![];
    let mut outputs = vec![];
    for slot in 0..2 {
        // Embed two independent compression circuits with all inputs first.
        let index = |wire: u32| {
            if wire < n {
                slot * n + wire
            } else {
                2 * n + slot * hash.rows().len() as u32 + (wire - n)
            }
        };
        let remap = |form: &Lin| Lin {
            c: form.c,
            ws: form.ws.iter().copied().map(index).collect(),
        };
        rows.extend(hash.rows().iter().map(|r| Row {
            out: index(r.out),
            a: remap(&r.a),
            b: remap(&r.b),
            c: remap(&r.c),
        }));
        outputs.extend(hash.outputs()[..DIGEST_BITS].iter().map(remap));
    }

    let mut gate = |a, b, c| {
        let out = 2 * n + rows.len() as u32;
        rows.push(Row { out, a, b, c });
        Lin::wire(out)
    };
    let ticket = |slot: u32, bit: u32| Lin::wire(slot * n + block_bit(17) as u32 + bit);
    let ask = ticket(0, 0);
    let bid = ticket(1, 0);
    // K = 1. The higher limit sets the price. At equality the seller wins Y.
    let price = gate(ask.clone(), bid.clone(), ask.xor(&bid));
    let fill = gate(ask, Lin::one().xor(&bid), Lin::one());
    let execution = gate(fill.clone(), price.clone(), Lin::zero());
    outputs.extend([
        price,
        fill.xor(&ticket(0, 1)),
        execution.xor(&ticket(0, 2)),
        Lin::one().xor(&fill).xor(&ticket(1, 1)),
        execution.xor(&ticket(1, 2)),
    ]);
    Circuit::from_rows((2 * n) as usize, rows, outputs).unwrap()
}

// Derive public claims independently of the circuit. Check the circuit against
// the sorted allocation for every possible pair of limits and two-bit pads.
fn fixture(circuit: &Circuit, codes: [u8; 2]) -> (Instance<'_>, Vec<bool>) {
    let mut fixed = vec![];
    let mut inputs = vec![];
    let mut expected = vec![];
    for (slot, code) in codes.into_iter().enumerate() {
        let mut block = [0u8; 64];
        block[..16].copy_from_slice(b"PositionCross/v1");
        block[16] = slot as u8;
        block[17] = code;
        block[18..50].fill(0x63 + slot as u8);
        let bits = blake3_inputs(
            &IV,
            &words_from_le_block(&block),
            0,
            64,
            ROOT | CHUNK_START | CHUNK_END,
        );
        for (k, bit) in bits.into_iter().enumerate() {
            if !(block_bit(17)..block_bit(17) + 3).contains(&k)
                && !(block_bit(18)..block_bit(50)).contains(&k)
            {
                fixed.push((inputs.len() as u32, bit));
            }
            inputs.push(bit);
        }
        for byte in blake3_hash(&block) {
            expected.extend((0..8).map(|bit| byte >> bit & 1 == 1));
        }
    }
    let mut queue = [0, 1];
    queue.sort_by_key(|&i| (codes[i] & 1, i));
    let price = codes[queue[1]] & 1;
    expected.push(price == 1);
    for (slot, code) in codes.into_iter().enumerate() {
        let side = u8::from(slot == queue[0]);
        let execution = if side != slot as u8 { price } else { 0 };
        let masked = (side + 2 * execution) ^ (code >> 1);
        expected.extend([masked & 1 == 1, masked & 2 == 2]);
    }
    let wires = circuit.eval(&inputs);
    assert_eq!(circuit.output_bits(&wires), expected);
    let claims = circuit.outputs().iter().cloned().zip(expected).collect();
    (
        Instance {
            circuit,
            fixed,
            claims,
        },
        wires,
    )
}

fn main() {
    let circuit = circuit();
    for a in 0..8 {
        for b in 0..8 {
            fixture(&circuit, [a, b]);
        }
    }
    println!("64 limit and pad cases matched the sorted allocation");
    println!("In-process simulation with deterministic seeds and a clear witness");
    let (inst, wires) = fixture(&circuit, [3, 5]); // both limits 1, pads 1 and 2
    let params = Params::qrom_f();
    let shape = Shape::new(&inst, &params).unwrap();
    println!(
        "wires={} rows={} hash_rows={} committed={} constraints={}",
        circuit.wires(),
        circuit.rows().len(),
        2 * blake3_compress().rows().len(),
        shape.ell,
        shape.constraints(&inst)
    );
    let shares = share_witness(&inst, &params, &wires, [5; 32]).unwrap();
    let mut pairs: [PairInput; 3] = core::array::from_fn(|p| PairInput {
        seed: [13 + p as u8; 32],
        witness_share: shares[p].clone(),
    });
    let seeds = [[8; 32], [9; 32], [10; 32]];
    let start = Instant::now();
    let proof = prove_collab(&inst, &params, &pairs, [4; 16], &seeds).unwrap();
    let prove = start.elapsed();
    let bytes = proof.to_bytes(&shape, &params).unwrap();
    let decoded = CollabProof::from_bytes(&bytes, &shape, &params).unwrap();
    assert_eq!(proof, decoded);
    let start = Instant::now();
    verify_collab(&inst, &params, &decoded).unwrap();
    let verify = start.elapsed();
    println!(
        "{} prove={prove:?} verify={verify:?} bytes={}",
        params.name,
        bytes.len()
    );

    for (i, name) in [
        (0, "ask digest"),
        (DIGEST_BITS, "bid digest"),
        (PRICE, "price"),
        (PRICE + 1, "seller report"),
        (PRICE + 4, "buyer report"),
    ] {
        let mut altered = inst.clone();
        altered.claims[i].1 ^= true;
        assert!(verify_collab(&altered, &params, &decoded).is_err());
        println!("Verifier rejected changed {name}");
    }
    // The current prover checks the reconstructed witness before proving.
    pairs[0].witness_share[block_bit(17)] ^= true;
    assert_eq!(
        prove_collab(&inst, &params, &pairs, [4; 16], &seeds),
        Err(CollabError::Vole(VoleError::Witness))
    );
    println!("Prover rejected an inconsistent limit share");
}
