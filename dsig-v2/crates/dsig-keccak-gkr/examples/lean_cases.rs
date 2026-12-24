// SPDX-License-Identifier: AGPL-3.0-or-later
//! `lean_cases OUT`: proofs for the Lean verifier (`dsig-v2/lean/KeccakGkrVerdicts.lean`, which has the format), and the
//! words of them to change: one of each kind of message, at the first, a middle and the last layer.
//! `tests/lean_verdicts.rs` compares what Lean says of them with this crate's verifier.

use std::fmt::Write;

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{GkrField, State, Variant, prove_in, verify_in};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

fn case<E: GkrField>(out: &mut String, name: &str, variant: Variant, log: usize, seed: u64, layers: &[usize]) {
    let mut rng = SplitMix64::new(seed);
    let inputs: Vec<State> = (0..1usize << log).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
    let (context, statement) = (format!("lean-cases/{name}"), format!("the tables of {name}"));
    let (_, proof) = prove_in::<E>(variant, statement.as_bytes(), &inputs, &mut BinTranscript::new(context.as_bytes()));
    verify_in(variant, 1 << log, statement.as_bytes(), &proof, &mut BinTranscript::new(context.as_bytes())).unwrap();
    writeln!(out, "proof {name} {} {} {} {}", E::BITS, hex(context.as_bytes()), hex(statement.as_bytes()), hex(&proof.to_bytes())).unwrap();
    writeln!(out, "change -").unwrap();
    // Two words of header, the top value, the layers, the input reduction, the value below.
    let (words, l) = (E::WORDS, &proof.layers()[0]);
    let (product, packs, positions) = (l.product.len(), l.packs.len(), l.positions.len());
    let layer = product + packs + positions + 3;
    let mut elements = Vec::new();
    for &at in layers {
        let from = 1 + at * layer;
        elements.extend([from, from + product - 1]);
        if packs != 0 {
            elements.extend([from + product, from + product + packs - 1]);
        }
        let p = from + product + packs;
        elements.extend([p, p + 1, p + positions - 1, p + positions, p + positions + 1, p + positions + 2]);
    }
    if !layers.is_empty() {
        let bottom = 1 + proof.layers().len() * layer;
        elements.extend([0, bottom, bottom + 1, bottom + proof.bottom().len() - 1, bottom + proof.bottom().len()]);
    }
    for (i, e) in elements.into_iter().enumerate() {
        writeln!(out, "change {}", 2 + e * words + i % words).unwrap();
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("lean_cases OUT");
    let mut out = String::new();
    // Two packs: every kind of message there is.
    case::<BinExt>(&mut out, "turboshake12-32", Variant::TurboShake12, 5, 0x6B01, &[0, 6, 11]);
    // Part of a pack, one instance, the other round constants, and the field of the proofs that a proof checks.
    case::<BinExt>(&mut out, "turboshake12-1", Variant::TurboShake12, 0, 0x6B02, &[]);
    case::<BinExt>(&mut out, "keccak24-4", Variant::Keccak24, 2, 0x6B03, &[]);
    case::<dsig_binfield::BinExt192>(&mut out, "turboshake12-64-gf192", Variant::TurboShake12, 6, 0x6B04, &[11]);
    std::fs::write(path, out).unwrap();
}
