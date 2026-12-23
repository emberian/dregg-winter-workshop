//! The `dsig-agg` descriptors.
//!
//! `wots_merkle_wiring`: `dsig-agg` never proves this descriptor with the generic prover (its
//! wiring sumcheck reads the gates and eliminates `block` and `prev`), so there is no witness
//! builder to reuse. The fill is the descriptor read literally on the statement of one XMSS
//! verification (`wiring::xmss_calls::append`): the public columns are
//! `wiring::public_witness`, `bit` is the table `xmss::verify_traced` traces (each input followed
//! by its `Keccak-f` output), `prev` is the previous output bit on continuation rows and `block`
//! the constant, the copied digest bit or the free byte. The forgeries are the ones the five
//! Lean-emitted mutants (`wotsMerkleWiringMutants`) were made to miss; a mutant entry has the
//! same cases, and the one its dropped constraint guarded is accepted there.

use std::sync::OnceLock;

use dsig_agg::wiring::xmss_calls::{XmssHint, append};
use dsig_agg::wiring::{self, Call};
use dsig_agg::xmss::{XmssKey, verify_traced};
use dsig_field::Fp;
use dsig_field::keccak::State;
use dsig_field::rng::XofRng;
use dsig_piop::PiopDescriptor;

use crate::{Breaks, Case, Cols, Entry, mutate};

pub fn entries() -> Vec<Entry> {
    let mut v = vec![
        Entry {
            name: "wots_merkle_wiring",
            path: "crates/dsig-piop/descriptors/wots_merkle_wiring.dsig.cbor",
            cbor: wiring::WOTS_MERKLE_CBOR,
            heavy: true,
            descriptor: wiring::wots_merkle_descriptor,
            cases: || wots_cases(wiring::wots_merkle_descriptor(), None),
        },
    ];
    v.extend(MUTANTS.iter().map(|m| Entry {
        name: m.name,
        path: m.path,
        cbor: m.cbor,
        heavy: true,
        descriptor: m.descriptor,
        cases: m.cases,
    }));
    v
}


/// Keccak instances of the descriptor's one call (`2^18 / 2048`).
const INSTANCES: usize = 128;
const BITS: usize = 2048;

/// One XMSS verification (the `wiring` tests' fixture): its call list and its permutation inputs.
fn xmss() -> &'static (Vec<Call>, Vec<State>) {
    static X: OnceLock<(Vec<Call>, Vec<State>)> = OnceLock::new();
    X.get_or_init(|| {
        let key = XmssKey::generate(&[3u8; 32], 5);
        let pk = key.public_key();
        let m = [9u8; 32];
        let sig = key.sign(77, &m);
        let mut trace: Vec<State> = Vec::new();
        assert!(
            verify_traced(&pk, &m, &sig, &mut trace),
            "honest XMSS signature verifies"
        );
        let hint = XmssHint::of(&pk, &m, &sig).expect("honest hint");
        let mut calls = Vec::new();
        append(&mut calls, &pk, &m, &hint).expect("hint lays out a verification");
        assert_eq!(wiring::total_permutations(&calls), trace.len());
        (calls, trace)
    })
}

/// How `block` is filled on a digest-copy row.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CopyBlock {
    /// The copied digest bit (the bus's pushed value): the honest auxiliary.
    Source,
    /// Whatever makes the row's own gate hold (`bit` xor `prev`): a forger's choice.
    OwnGate,
}

/// The descriptor's columns on the statement `calls` over the permutation inputs `inputs`.
fn wots_cols(calls: &[Call], inputs: &[State], copy_block: CopyBlock) -> Cols {
    let w = wiring::descriptor_witness(calls, inputs, INSTANCES).expect("the statement fills the descriptor");
    let mut cols = Cols::from_witness(&w);
    if copy_block == CopyBlock::OwnGate {
        for r in 0..INSTANCES * BITS {
            if kin(&cols, "copy", r) == 1 {
                let own = kin(&cols, "bit", r) ^ kin(&cols, "prev", r);
                cols.set("kin", "block", r, Fp::new(own));
            }
        }
    }
    cols
}

fn kin(c: &Cols, col: &str, r: usize) -> u64 {
    c.get("kin", col, r).value()
}

/// The cases on `desc` (the pinned descriptor or a mutant of it); the case breaking `dropped`
/// (the mutant's missing constraint) is expected to be accepted.
fn wots_cases(desc: &'static PiopDescriptor, dropped: Option<&str>) -> Vec<Case> {
    let (calls, trace) = xmss();
    let honest = wots_cols(calls, trace, CopyBlock::Source);
    let perm_of = |pred: &dyn Fn(usize) -> bool| {
        (2..trace.len())
            .find(|&p| pred(p))
            .expect("a permutation of that kind")
    };
    // One copied bit of the first chain step that copies a
    // digest, flipped, its permutation recomputed; `block` follows the row's own gate.
    let copy_row = (2 * BITS..trace.len() * BITS)
        .find(|&r| kin(&honest, "copy", r) == 1)
        .expect("a digest copy");
    let mut copied = trace.clone();
    let (p, x) = (copy_row / BITS, copy_row % BITS);
    copied[p][x / 64] ^= 1 << (x % 64);
    // `forged_continuation`: a continuation block that another continuation block follows,
    // overwritten.
    let sponge = |p: usize| kin(&honest, "sponge", p * BITS) == 1;
    let p = perm_of(&|p| sponge(p) && p + 1 < trace.len() && sponge(p + 1));
    let mut continued = trace.clone();
    continued[p] = [0x5a5a_5a5a_5a5a_5a5a; 25];
    // The expected root with one bit flipped.
    let mut rooted = calls.clone();
    rooted
        .last_mut()
        .and_then(|c| c.expect.as_mut())
        .expect("the last call expects the root")[0] ^= 1;
    // A free input bit of a first block.
    let free = (0..trace.len() * BITS)
        .find(|&r| {
            r % BITS < 1600
                && kin(&honest, "is_const", r) == 0
                && kin(&honest, "copy", r) == 0
                && kin(&honest, "sponge", r) == 0
        })
        .expect("a free byte");
    let linked = wots_cols(calls, &continued, CopyBlock::Source);
    let unlinked = mutate(&linked, "unlinked_continuation", Breaks::Nothing, |c| {
        // `prev` chosen to satisfy `sponge_xor` instead of copying the previous output.
        for r in 0..INSTANCES * BITS {
            if kin(c, "sponge", r) == 1 {
                let (b, k, pv) = (kin(c, "bit", r), kin(c, "block", r), kin(c, "prev", r));
                if b != pv ^ k {
                    c.set("kin", "prev", r, Fp::new(b ^ k));
                }
            }
        }
    })
    .cols;
    let cases: Vec<(&'static str, &'static str, Cols)> = vec![
        (
            "forged_digest_copy",
            "linmem:digest_copy",
            wots_cols(calls, &copied, CopyBlock::OwnGate),
        ),
        (
            "forged_root",
            "gate:root_bit",
            wots_cols(&rooted, trace, CopyBlock::Source),
        ),
        ("forged_continuation", "gate:sponge_xor", linked),
        ("unlinked_continuation", "linmem:sponge_copy", unlinked),
        // `block = 2` on a free row of a first block. `kin_block_bool` fails, and so does
        // `first_block`: with `bit` and `prev` boolean, `first_block` and `sponge_xor` already
        // force `block` into {0, 1}, so the `no_block_bool` mutant rejects this witness too.
        (
            "non_boolean_block",
            "gate:first_block",
            mutate(&honest, "non_boolean_block", Breaks::Nothing, |c| {
                c.set("kin", "block", free, Fp::new(2))
            })
            .cols,
        ),
    ];
    let on_desc = |c: Cols| {
        if std::ptr::eq(c.descriptor(), desc) {
            c
        } else {
            Cols::from_witness(&c.witness_for(desc))
        }
    };
    let mut out: Vec<Case> = cases
        .into_iter()
        .map(|(name, want, cols)| Case {
            name,
            breaks: if dropped == Some(want) {
                Breaks::Nothing
            } else {
                Breaks::Constraint(want)
            },
            cols: on_desc(cols),
        })
        .collect();
    out.push(Case::honest(on_desc(honest)));
    out
}

struct Mutant {
    name: &'static str,
    path: &'static str,
    cbor: &'static [u8],
    descriptor: fn() -> &'static PiopDescriptor,
    cases: fn() -> Vec<Case>,
}

macro_rules! mutant {
    ($name:literal, $path:literal, $cbor:ident, $pin:ident, $dropped:literal) => {{
        fn descriptor() -> &'static PiopDescriptor {
            static D: OnceLock<PiopDescriptor> = OnceLock::new();
            D.get_or_init(|| {
                PiopDescriptor::from_canonical_dcbor($cbor, &pin($pin))
                    .expect("mutant loads by pin")
            })
        }
        Mutant {
            name: $name,
            path: $path,
            cbor: $cbor,
            descriptor,
            cases: || wots_cases(descriptor(), Some($dropped)),
        }
    }};
}

fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("pin literal"))
}

// The Lean-emitted mutants and their pins (as `dsig-agg`'s wiring tests load them).
const NO_ROOT_BIT: &[u8] = include_bytes!(
    "../../dsig-agg/tests/descriptors/wots_merkle_wiring_no_root_bit.dsig.cbor"
);
const NO_ROOT_BIT_PIN: &str = "734fffaa92a05056199d17adabe27bf3aa243ca6838aaa9ed555b3d6cf8f2015";
const NO_SPONGE_COPY: &[u8] = include_bytes!(
    "../../dsig-agg/tests/descriptors/wots_merkle_wiring_no_sponge_copy.dsig.cbor"
);
const NO_SPONGE_COPY_PIN: &str = "f8322d241072eaae3f080f2d204d1013c286244f3dca6e04eba3812fbd139a09";
const NO_DIGEST_COPY: &[u8] = include_bytes!(
    "../../dsig-agg/tests/descriptors/wots_merkle_wiring_no_digest_copy.dsig.cbor"
);
const NO_DIGEST_COPY_PIN: &str = "ba03f91f552eba0b3392cdb205335b3e5618428df3935253036148399fe7e553";
const NO_SPONGE_XOR: &[u8] = include_bytes!(
    "../../dsig-agg/tests/descriptors/wots_merkle_wiring_no_sponge_xor.dsig.cbor"
);
const NO_SPONGE_XOR_PIN: &str = "42f595045e3ca6062ef73a9366d8ce2a3d75e71928d2c67d6e8a46abd05d4495";
const NO_BLOCK_BOOL: &[u8] = include_bytes!(
    "../../dsig-agg/tests/descriptors/wots_merkle_wiring_no_block_bool.dsig.cbor"
);
const NO_BLOCK_BOOL_PIN: &str = "4eb457ae9a6eee9a2e9bc0625aac986e4a1f64750aee068aabdb801b8be185ad";

/// The mutants of `wotsMerkleWiringMutants`, each with the constraint it drops.
const MUTANTS: [Mutant; 5] = [
    mutant!(
        "wots_merkle_wiring_no_root_bit",
        "crates/dsig-agg/tests/descriptors/wots_merkle_wiring_no_root_bit.dsig.cbor",
        NO_ROOT_BIT,
        NO_ROOT_BIT_PIN,
        "gate:root_bit"
    ),
    mutant!(
        "wots_merkle_wiring_no_sponge_copy",
        "crates/dsig-agg/tests/descriptors/wots_merkle_wiring_no_sponge_copy.dsig.cbor",
        NO_SPONGE_COPY,
        NO_SPONGE_COPY_PIN,
        "linmem:sponge_copy"
    ),
    mutant!(
        "wots_merkle_wiring_no_digest_copy",
        "crates/dsig-agg/tests/descriptors/wots_merkle_wiring_no_digest_copy.dsig.cbor",
        NO_DIGEST_COPY,
        NO_DIGEST_COPY_PIN,
        "linmem:digest_copy"
    ),
    mutant!(
        "wots_merkle_wiring_no_sponge_xor",
        "crates/dsig-agg/tests/descriptors/wots_merkle_wiring_no_sponge_xor.dsig.cbor",
        NO_SPONGE_XOR,
        NO_SPONGE_XOR_PIN,
        "gate:sponge_xor"
    ),
    mutant!(
        "wots_merkle_wiring_no_block_bool",
        "crates/dsig-agg/tests/descriptors/wots_merkle_wiring_no_block_bool.dsig.cbor",
        NO_BLOCK_BOOL,
        NO_BLOCK_BOOL_PIN,
        "gate:kin_block_bool"
    ),
];
