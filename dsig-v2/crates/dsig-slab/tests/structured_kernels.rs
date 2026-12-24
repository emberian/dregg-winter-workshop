// SPDX-License-Identifier: AGPL-3.0-or-later
//! Programs written as Lean control-flow code and structured regions (`Dsig.Compiler.StructuredKernels`), compiled
//! to slab circuits, run from their inputs and proved in hiding form.

use dsig_binfield::accounting::BinZkProfile;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_slab::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};

struct Kernel {
    circuit: LoadedSlabCircuit,
    order: &'static [u8],
}

macro_rules! kernel {
    ($name:literal) => {
        Kernel {
            circuit: LoadedSlabCircuit::from_slbc_bytes(include_bytes!(concat!("../descriptors/", $name, ".slbc"))).unwrap(),
            order: include_bytes!(concat!("../descriptors/", $name, ".slrn")),
        }
    };
}

impl Kernel {
    /// The witness from the inputs, its public words, and whether it satisfies the circuit.
    fn run(&self, inputs: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let w = self.circuit.run(self.order, inputs).unwrap();
        let io: Vec<u64> = self.circuit.pub_io_words().iter().map(|&i| w[i]).collect();
        self.circuit.check_witness(&io, &w).unwrap();
        (w, io)
    }

    fn prove(&self, inputs: &[u64]) {
        let (w, io) = self.run(inputs);
        let (profile, dest, ctx) = (BinZkProfile::Everyday80, Destination::Offchain, b"structured".as_slice());
        let proof = prove_slab_circuit(&self.circuit, &io, &w, ctx, profile, dest, &mut XofRng::from_seed([5; 32])).unwrap();
        verify_slab_circuit(&self.circuit, &io, ctx, profile, dest, &proof).unwrap();
        for i in 0..io.len() {
            let mut other = io.clone();
            other[i] ^= 1;
            assert!(verify_slab_circuit(&self.circuit, &other, ctx, profile, dest, &proof).is_err());
            assert!(self.circuit.check_witness(&other, &w).is_err());
        }
    }
}

/// The key stays hidden; the message and the tag are public.
#[test]
fn siphash_matches_its_reference_vector_and_proves() {
    let k = kernel!("structured_siphash24");
    let inputs = [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x0706050403020100, 0x0f0e0d0c0b0a0908];
    assert_eq!(k.run(&inputs).1, [inputs[2], inputs[3], 0xa129ca6149be45e5]);
    k.prove(&inputs);
}

const CAP: u64 = 1_000_000;
const FEES: [u64; 5] = [30, 25, 20, 12, 5];

/// What the batch policy says, computed directly.
fn batch(price: u64, tier: u64, orders: &[(u64, u64); 8]) -> [u64; 3] {
    let value = orders.iter().filter(|o| o.1 >= price).fold(0u64, |v, o| v.wrapping_add(o.0.wrapping_mul(price)));
    [value, u64::from(value <= CAP), usize::try_from(tier).ok().and_then(|t| FEES.get(t)).copied().unwrap_or(0)]
}

/// Orders, price and tier stay hidden. One multiplication values the whole batch.
#[test]
fn a_batch_at_one_hidden_price_follows_the_policy_and_proves() {
    let k = kernel!("structured_batch8");
    let mut rng = XofRng::from_seed([9; 32]);
    let mut words = std::iter::repeat_with(|| rng.next_u64());
    let mut inputs = |shift: u32, tier: u64| -> (u64, u64, [(u64, u64); 8]) {
        let mut w = || words.next().unwrap() >> shift;
        (w(), tier, std::array::from_fn(|_| (w(), w())))
    };
    let flat = |(p, t, o): &(u64, u64, [(u64, u64); 8])| -> Vec<u64> {
        [*p, *t].into_iter().chain(o.iter().flat_map(|&(q, l)| [q, l])).collect()
    };
    for (shift, tier) in [(0, 0), (0, 4), (50, 1), (54, 3), (56, 5), (56, u64::MAX), (40, 2)] {
        let x = inputs(shift, tier);
        assert_eq!(k.run(&flat(&x)).1, batch(x.0, x.1, &x.2), "{x:?}");
    }
    let within = inputs(56, 2);
    assert_eq!(batch(within.0, 2, &within.2)[1..], [1, 20]);
    k.prove(&flat(&within));
}

/// A little-endian base-128 integer: the low seven bits of each byte of `x`, up to the first byte whose top bit is clear.
fn leb128(mut x: u64) -> u64 {
    let mut value = 0;
    for at in (0..56).step_by(7) {
        value |= (x & 0x7f) << at;
        if x & 0x80 == 0 {
            break;
        }
        x >>= 8;
    }
    value
}

/// The bytes stay hidden and the integer is public. The loop stops on what it reads; the circuit is the one of the loop
/// driven along its eight exits, and one key serves every length.
#[test]
fn an_integer_of_any_length_is_read_and_proves() {
    let k = kernel!("structured_varint8");
    assert_eq!(k.circuit.pub_io_words().len(), 1);
    assert_eq!(k.run(&[0xAA26_8EE5]).1, [624_485]);
    assert_eq!(k.run(&[u64::MAX]).1, [(1 << 56) - 1]);
    let mut rng = XofRng::from_seed([11; 32]);
    for len in 0..8 {
        for _ in 0..16 {
            // the top bit of the bytes before `len`, none at `len`, and what follows is not read
            let x = (rng.next_u64() | 0x8080_8080_8080_8080) & !(0x80 << (8 * len));
            assert_eq!(k.run(&[x]).1, [leb128(x)], "{x:x}");
            assert!(leb128(x) < 1 << (7 * (len + 1)));
        }
    }
    k.prove(&[0xAA26_8EE5]);
    k.prove(&[u64::MAX]);
}

/// Two integers of any lengths from two hidden words, and their sum public. Both loops stop on what they read; the first
/// has the second after it, and both are driven.
#[test]
fn two_integers_of_any_lengths_are_summed_and_prove() {
    let k = kernel!("structured_lengths8");
    assert_eq!(k.circuit.pub_io_words().len(), 1);
    assert_eq!(k.run(&[0xAA26_8EE5, 0x7f]).1, [624_612]);
    let mut rng = XofRng::from_seed([12; 32]);
    for a in 0..8 {
        for b in 0..8 {
            let x = (rng.next_u64() | 0x8080_8080_8080_8080) & !(0x80 << (8 * a));
            let y = (rng.next_u64() | 0x8080_8080_8080_8080) & !(0x80 << (8 * b));
            assert_eq!(k.run(&[x, y]).1, [leb128(x) + leb128(y)], "{x:x} {y:x}");
        }
    }
    k.prove(&[0xAA26_8EE5, 0x7f]);
    k.prove(&[u64::MAX, u64::MAX]);
}
