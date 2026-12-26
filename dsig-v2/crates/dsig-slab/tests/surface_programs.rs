// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana programs of the surface language (`SolanaLift.Surface`) as slab circuits: the same Lean source as their sBPF
//! files. Each comes with its run order and the public words of some calls (instruction data, state before, state after)
//! that the program's Lean meaning gives; `solana-lift-surface emit-slab` writes them.

use dsig_binfield::accounting::BinZkProfile;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_slab::mosaic_vk::MosaicVkArtifact;
use dsig_slab::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};

#[path = "surface_programs/skew_book.rs"]
mod skew_book;
#[path = "surface_programs/skew_tick.rs"]
mod skew_tick;

struct Surface {
    name: &'static str,
    circuit: LoadedSlabCircuit,
    order: &'static [u8],
    calls: Vec<Vec<u64>>,
}

macro_rules! surface {
    ($name:literal) => {
        Surface {
            name: $name,
            circuit: LoadedSlabCircuit::from_slbc_bytes(include_bytes!(concat!("../descriptors/", $name, ".slbc"))).unwrap(),
            order: include_bytes!(concat!("../descriptors/", $name, ".slrn")),
            calls: include_str!(concat!("../descriptors/", $name, ".calls"))
                .lines()
                .map(|l| l.split(' ').map(|w| w.parse().unwrap()).collect())
                .collect(),
        }
    };
}

/// The words of the state after a call come last; the run is given the others.
fn runs(s: &Surface, state: usize) {
    assert!(!s.calls.is_empty());
    for io in &s.calls {
        let inputs = &io[..io.len() - state];
        let w = s.circuit.run(s.order, inputs).unwrap();
        s.circuit.check_witness(io, &w).unwrap();
        for i in inputs.len()..io.len() {
            let mut other = io.clone();
            other[i] ^= 1;
            assert!(s.circuit.check_witness(&other, &w).is_err());
        }
    }
}

fn proves(s: &Surface, state: usize) {
    let io = &s.calls[0];
    let w = s.circuit.run(s.order, &io[..io.len() - state]).unwrap();
    let (profile, dest, ctx) = (BinZkProfile::Everyday80, Destination::Offchain, b"surface".as_slice());
    let proof = prove_slab_circuit(&s.circuit, io, &w, ctx, profile, dest, &mut XofRng::from_seed([6; 32])).unwrap();
    verify_slab_circuit(&s.circuit, io, ctx, profile, dest, &proof).unwrap();
    let mut other = io.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(verify_slab_circuit(&s.circuit, &other, ctx, profile, dest, &proof).is_err());
}

#[test]
fn surface_programs_run_as_their_meaning_says() {
    runs(&surface!("surface_mul6"), 6);
    runs(&surface!("surface_round61"), 1);
    runs(&surface!("surface_books"), 6);
    runs(&surface!("surface_pay3"), 3);
    runs(&surface!("surface_finance14"), 6);
}

/// A call that the program refuses gives words that the circuit refuses, whatever is claimed to be the state after it.
#[test]
fn surface_refusals_have_no_witness_from_the_run() {
    let pay = surface!("surface_pay3");
    let mut io = pay.calls[0].clone();
    // the second payment, more than the first account holds
    io[4] = 1_000;
    let w = pay.circuit.run(pay.order, &io[..io.len() - 3]).unwrap();
    let own: Vec<u64> = pay.circuit.pub_io_words().iter().map(|&i| w[i]).collect();
    assert!(pay.circuit.check_witness(&own, &w).is_err());
}

#[test]
fn surface_programs_prove() {
    proves(&surface!("surface_mul6"), 6);
    proves(&surface!("surface_pay3"), 3);
    proves(&surface!("surface_finance14"), 6);
}

#[test]
fn surface_programs_register_ssqmosvk1() {
    let all = [
        surface!("surface_mul6"),
        surface!("surface_round61"),
        surface!("surface_books"),
        surface!("surface_pay3"),
        surface!("surface_finance14"),
    ];
    let mut vks = Vec::with_capacity(all.len());
    for s in &all {
        let art = MosaicVkArtifact::from_circuit(&s.circuit);
        assert!(art.desc.valid(), "{}: invalid MosaicSubcubeDesc", s.name);
        assert!(art.desc.all_in_deployable_range(), "{}: subcube outside 2^8..2^22", s.name);
        let bytes = art.to_mosvk_bytes();
        assert_eq!(&bytes[..9], b"SSQMOSVK1");
        assert_eq!(MosaicVkArtifact::from_mosvk_bytes(&bytes).as_ref(), Some(&art));
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("descriptors/{}.mosvk", s.name));
        let emitted = std::fs::read(&path).unwrap_or_else(|e| panic!("missing {}: {e}", path.display()));
        assert_eq!(emitted, bytes, "{}: Lean-emitted .mosvk differs from Rust derivation", s.name);
        assert!(!vks.contains(&art.vk), "{}: duplicate SSQMOSVK1 digest", s.name);
        vks.push(art.vk);
    }
}
