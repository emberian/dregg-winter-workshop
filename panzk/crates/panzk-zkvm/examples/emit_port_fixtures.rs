// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit and record three fixed-transition bound port-program fixtures (`fixed_step_native`,
//! `fixed_step_token`, `two_step_native`) for `panzk-verifier-emit --mosaic-port-leg` and `--descriptor`.
//!
//! IMPORTANT SCOPE BOUNDARY: these circuits fix `(before, after, seq 0 -> 1, gains)` as constants
//! while preserving `pre[0..4] == post[0..4]` and exposing all 14 bound context words to ClosingBook
//! lane 18 (`PanZk.Zkvm.SolanaSquared.MosaicLeg`). They do NOT open Ethereum MPT tries or execute
//! WETH9/USDC/equity bytecode or check receiver credentials in-circuit; they exercise L1 proof-settled
//! port-program transport (`Proof::Proven` + `Signed`/`OneTime` payer + `DRGPOOL5` L1 `Op::Pay`).
//! Settling real WETH9, Base USDC, or receiver-gated EVM tokens on L1 proof still requires emitting
//! call-free 34-pub-word Lean `TokenBlockSound` trie/receiver-credential circuits in `MosaicLeg`
//! layout (no circuit emitter exists for those yet). Because `--mosaic-port-leg` relies on top-level
//! `book.rs` `program_salt` verification for multi-peer transactions (and does not open `tx` inside
//! the child VM), child-ledger multi-peer payments require a two-peer `--mosaic-payment-leg` book.
//!
//! The initial and final roots of `fixed_step_native` and `fixed_step_token` are read from the
//! emitted `.pub` fixtures (`weth9_node.pub`, `usdc_base.pub`), so regenerating those fixtures
//! changes the circuit digests and derived program keys.

use std::{fs, path::Path};

use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};
use dsig_solana_wire::claim_run::dg;
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::evm_vk_account::{Terms, Transfer, Vault};
use panzk_zkvm::solana_squared::step::span::recursive::mosaic::Program;

const USD_ASSET: u64 = 7_777;
const GWEI: u64 = 1_000_000_000;

fn wei(lamports: u64) -> [u8; 32] {
    let n = (u128::from(lamports) * u128::from(GWEI)).to_be_bytes();
    std::array::from_fn(|i| if i < 16 { 0 } else { n[i - 16] })
}

fn read_words(path: &Path) -> Vec<u64> {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert_eq!(bytes.len() % 8, 0, "{}: partial u64 word", path.display());
    bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect()
}

fn push_lin(out: &mut Vec<u8>, constant: u64, terms: &[(u32, [u8; 2])]) {
    out.extend(constant.to_le_bytes());
    out.extend((terms.len() as u32).to_le_bytes());
    for &(wire, shift) in terms {
        out.extend(wire.to_le_bytes());
        out.extend(shift);
    }
}

fn push_row(out: &mut Vec<u8>, a: (u64, &[(u32, [u8; 2])]), b: (u64, &[(u32, [u8; 2])]), c: (u64, &[(u32, [u8; 2])])) {
    push_lin(out, a.0, a.1);
    push_lin(out, b.0, b.1);
    push_lin(out, c.0, c.1);
}

fn push_eq(out: &mut Vec<u8>, dst: u32, src: Option<u32>, value: u64) {
    let id = [0u8, 0];
    let a_terms: Vec<(u32, [u8; 2])> = src.map(|s| vec![(s, id)]).unwrap_or_default();
    push_row(out, (value, &a_terms), (u64::MAX, &[]), (0, &[(dst, id)]));
}

/// Canonical 34-word SLBC v1 + SLRN fixing one 9-word state transition `(before -> after, seq 0 -> 1, lamports, amount)`
/// while preserving `pre[0..4] == post[0..4]` and exposing the 14 bound context words to ClosingBook lane 18.
fn fixed_step_circuit(before: [u64; 4], after: [u64; 4], lamports: u64, amount: u64) -> (Vec<u8>, Vec<u8>) {
    let mut slbc = b"SLBC".to_vec();
    for n in [1u32, 34, 34, 16, 0, 0, 0].into_iter().chain(0..34) {
        slbc.extend(n.to_le_bytes());
    }
    // Rows 0..4: post[0..4] = pre[0..4].
    for i in 0..4 {
        push_eq(&mut slbc, 25 + i, Some(16 + i), 0);
    }
    // Rows 4..9: post[4] = 1, post[5..9] = after[0..4].
    for (i, v) in [1u64].into_iter().chain(after).enumerate() {
        push_eq(&mut slbc, 29 + i as u32, None, v);
    }
    // Rows 9..14: pre[4] = 0, pre[5..9] = before[0..4].
    for (i, v) in [0u64].into_iter().chain(before).enumerate() {
        push_eq(&mut slbc, 20 + i as u32, None, v);
    }
    // Rows 14..16: lamports and token amount gains.
    push_eq(&mut slbc, 14, None, lamports);
    push_eq(&mut slbc, 15, None, amount);

    let mut slrn = b"SLRN".to_vec();
    for n in [1u32, 25].into_iter().chain((0..25).flat_map(|i| [i, i])).chain([9]).chain((0..9).flat_map(|i| [0, 25 + i, i])) {
        slrn.extend(n.to_le_bytes());
    }
    (slbc, slrn)
}

/// Canonical 37-word (34 public) SLBC v1 + SLRN fixing two native-lamport transitions
/// `(lamports = 600, after_600)` or `(lamports = 601, after_601)` at `seq 0 -> 1` while
/// preserving `pre[0..4] == post[0..4]`. Does not execute EVM bytecode or check credentials in-circuit.
fn two_step_native_circuit(before: [u64; 4], after_600: [u64; 4], after_601: [u64; 4]) -> (Vec<u8>, Vec<u8>) {
    let mut slbc = b"SLBC".to_vec();
    for n in [1u32, 37, 34, 19, 0, 0, 0].into_iter().chain(0..34) {
        slbc.extend(n.to_le_bytes());
    }
    let id = [0u8, 0];
    let sll63 = [1u8, 63];
    let sar63 = [3u8, 63];
    // Rows 0..4: post[0..4] = pre[0..4].
    for i in 0..4 {
        push_eq(&mut slbc, 25 + i, Some(16 + i), 0);
    }
    // Row 4: post[4] = 1.
    push_eq(&mut slbc, 29, None, 1);
    // Row 5: wire[34] = (wire[14] ^ 600) & 1.
    push_row(&mut slbc, (600, &[(14, id)]), (1, &[]), (0, &[(34, id)]));
    // Row 6: wire[35] = sll(wire[34], 63) & u64::MAX.
    push_row(&mut slbc, (0, &[(34, sll63)]), (u64::MAX, &[]), (0, &[(35, id)]));
    // Row 7: wire[36] = sar(wire[35], 63) & u64::MAX (0 for 600, u64::MAX for 601).
    push_row(&mut slbc, (0, &[(35, sar63)]), (u64::MAX, &[]), (0, &[(36, id)]));
    // Rows 8..12: wire[36] & (after_601[i] ^ after_600[i]) = wire[30 + i] ^ after_600[i].
    for i in 0..4 {
        push_row(&mut slbc, (0, &[(36, id)]), (after_601[i] ^ after_600[i], &[]), (after_600[i], &[(30 + i as u32, id)]));
    }
    // Row 12: (wire[14] ^ 600) & !1 = 0 (restricts lamports to {600, 601}).
    push_row(&mut slbc, (600, &[(14, id)]), (!1u64, &[]), (0, &[]));
    // Rows 13..18: pre[4] = 0, pre[5..9] = before[0..4].
    for (i, v) in [0u64].into_iter().chain(before).enumerate() {
        push_eq(&mut slbc, 20 + i as u32, None, v);
    }
    // Row 18: amount = 0.
    push_eq(&mut slbc, 15, None, 0);

    let mut slrn = b"SLRN".to_vec();
    let defs: [(u32, u32); 12] = [
        (25, 0), (26, 1), (27, 2), (28, 3), (29, 4),
        (34, 5), (35, 6), (36, 7),
        (30, 8), (31, 9), (32, 10), (33, 11),
    ];
    for n in [1u32, 25].into_iter().chain((0..25).flat_map(|i| [i, i])).chain([defs.len() as u32]) {
        slrn.extend(n.to_le_bytes());
    }
    for (dst, row) in defs {
        for n in [0u32, dst, row] {
            slrn.extend(n.to_le_bytes());
        }
    }
    (slbc, slrn)
}

fn two_step_roots() -> ([u64; 4], [u64; 4], [u64; 4]) {
    let terms = Terms::equity([0x32; 20], [0x10; 20], NATIVE, GWEI, [0; 50]);
    let vault = Vault::new(terms, wei(1_000_000)).unwrap();
    let step = |n: u64| {
        let after = vault.follow(&[Transfer { from: [0x10; 20], to: [0xA1; 20], amount: wei(n) }]).unwrap();
        dg(&after.root())
    };
    (dg(&vault.root()), step(600), step(601))
}

struct Bundle {
    name: &'static str,
    asset: u64,
    slbc: Vec<u8>,
    slrn: Vec<u8>,
    sample_public: Vec<u64>,
}

fn bundles(evm_dir: &Path) -> Vec<Bundle> {
    let weth_pub = read_words(&evm_dir.join("weth9_node.pub"));
    let weth_before: [u64; 4] = weth_pub[0..4].try_into().unwrap();
    let weth_after: [u64; 4] = weth_pub[4..8].try_into().unwrap();
    let (native_slbc, native_slrn) = fixed_step_circuit(weth_before, weth_after, 600, 0);

    let usdc_pub = read_words(&evm_dir.join("usdc_base.pub"));
    let usdc_before: [u64; 4] = usdc_pub[0..4].try_into().unwrap();
    let usdc_after: [u64; 4] = usdc_pub[4..8].try_into().unwrap();
    let (token_slbc, token_slrn) = fixed_step_circuit(usdc_before, usdc_after, 0, 1_250_000);

    let (t_before, t_600, t_601) = two_step_roots();
    let (two_slbc, two_slrn) = two_step_native_circuit(t_before, t_600, t_601);

    let sample = |lamports: u64, amount: u64, before: [u64; 4], after: [u64; 4]| -> Vec<u64> {
        let pre = [1, 2, 3, 4, 0, before[0], before[1], before[2], before[3]];
        let post = [1, 2, 3, 4, 1, after[0], after[1], after[2], after[3]];
        [vec![0; 14], vec![lamports, amount], pre.to_vec(), post.to_vec()].concat()
    };

    for (slbc, slrn, pub_w) in [
        (&native_slbc, &native_slrn, sample(600, 0, weth_before, weth_after)),
        (&token_slbc, &token_slrn, sample(0, 1_250_000, usdc_before, usdc_after)),
        (&two_slbc, &two_slrn, sample(600, 0, t_before, t_600)),
        (&two_slbc, &two_slrn, sample(601, 0, t_before, t_601)),
    ] {
        let c = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
        let w = c.run(slrn, &pub_w[..25]).unwrap();
        c.check_witness(&pub_w, &w).unwrap();
    }
    let tc = LoadedSlabCircuit::from_slbc_bytes(&two_slbc).unwrap();
    let bad_pub = sample(602, 0, t_before, t_600);
    let bad_w = tc.run(&two_slrn, &bad_pub[..25]).unwrap();
    assert!(tc.check_witness(&bad_pub, &bad_w).is_err(), "two_step_native must refuse lamports outside {{600, 601}}");

    vec![
        Bundle { name: "fixed_step_native", asset: NATIVE, slbc: native_slbc, slrn: native_slrn, sample_public: sample(600, 0, weth_before, weth_after) },
        Bundle { name: "fixed_step_token", asset: USD_ASSET, slbc: token_slbc, slrn: token_slrn, sample_public: sample(0, 1_250_000, usdc_before, usdc_after) },
        Bundle { name: "two_step_native", asset: NATIVE, slbc: two_slbc, slrn: two_slrn, sample_public: sample(600, 0, t_before, t_600) },
    ]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    assert_eq!(args.len(), 4, "emit_port_fixtures slbc|record <out_dir> <evm_artifacts_dir>");
    let (mode, out_dir, evm_dir) = (args[1].as_str(), Path::new(&args[2]), Path::new(&args[3]));
    for (idx, b) in bundles(evm_dir).into_iter().enumerate() {
        let dir = out_dir.join(b.name);
        fs::create_dir_all(&dir).unwrap();
        let c = LoadedSlabCircuit::from_slbc_bytes(&b.slbc).unwrap();
        let mosvk = MosaicVkArtifact::from_circuit(&c).to_mosvk_bytes();
        match mode {
            "slbc" => {
                fs::write(dir.join("call.slbc"), &b.slbc).unwrap();
                fs::write(dir.join("call.slrn"), &b.slrn).unwrap();
                fs::write(dir.join("call.mosvk"), &mosvk).unwrap();
            }
            "record" => {
                let book_bytes = fs::read(dir.join("call.semstate")).unwrap();
                let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&book_bytes).unwrap()));
                let program = Program::with_ports(&b.slbc, &mosvk, 9, b.asset, book).unwrap();
                let proof = program.prove(&b.slrn, &b.sample_public, [0x70 + idx as u8; 32]).unwrap();
                for (name, text) in proof.files().unwrap() {
                    fs::write(dir.join(name), text).unwrap();
                }
            }
            other => panic!("unknown mode {other}: expected slbc or record"),
        }
    }
}
