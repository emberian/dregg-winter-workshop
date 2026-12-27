// SPDX-License-Identifier: AGPL-3.0-or-later
//! SPL Token's Transfer as a callee, proved by its circuit.
//!
//! `spl_token_transfer.wprg` is Lean `SolanaLift.Transfer.transferStep`; a satisfied instance is the run
//! of the deployed bytecode on the accounts its words name (`SolanaLift.Cpi.tokenTransfer_discharged`), with
//! that run's 76 units. The proof fixes every word that names an account or the instruction.

use std::sync::OnceLock;

use dsig_binfield::{BinExt, BinTranscript, BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof, WordCircuitBundle};
use dsig_slab::zk::{PlanChoice, ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};

use super::cpi::{Account, CpiError, Instr, Key, Outcome, Txn};
use crate::simd_jit::CompiledWordWitness;

const WPRG: &[u8] = include_bytes!("../../../../../solana-lift/artifacts/spl_token_transfer.wprg");
const TAG: &[u8] = b"panzk-zkvm/sbpf-cpi/spl-token-transfer/zk/v1";

/// Words of one account image, of both images, and of the instruction (Lean `srcW`, `dstW`, `amountW ..`).
const IMAGE: usize = 31;
const STATE: usize = 2 * IMAGE;
const PORTS: usize = STATE + 6;
/// Lean `srcOutW`.
const OUT: usize = 72;
/// The balance in an image: data word 8.
const BALANCE: usize = 9;
/// Units of the deployed bytecode on this path, which allocates no more than the default heap.
pub const UNITS: u64 = 76;

#[derive(Clone, Debug)]
pub struct TokenTransferProof {
    word_proof: HiddenProof<SimdWordAndProof>,
    wiring_proof: HiddenProof<WiringProof>,
    opening: ZkUniformOpening,
}

fn kernel() -> Result<&'static (WordCircuitBundle, CompiledWordWitness), CpiError> {
    static KERNEL: OnceLock<Option<(WordCircuitBundle, CompiledWordWitness)>> = OnceLock::new();
    KERNEL
        .get_or_init(|| {
            let bundle = WordCircuitBundle::from_lean_wprg_bytes(WPRG).ok()?;
            let given: Vec<usize> = (0..PORTS).collect();
            let jit = CompiledWordWitness::compile(&bundle.and_system, &given).ok()?;
            Some((bundle, jit))
        })
        .as_ref()
        .ok_or(CpiError::Callee("the Transfer circuit does not load"))
}

fn words(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks(8).map(|c| {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

/// Lean `AccountWords`.
fn image(k: &Key, a: &Account) -> Vec<u64> {
    let mut w = vec![a.lamports];
    w.extend(words(&a.data));
    w.push(a.executable as u64);
    w.extend(words(&a.owner));
    w.extend(words(k));
    w
}

/// The words of the instruction and its accounts before and after, and what it does if the circuit holds.
fn ports(txn: &Txn, instr: &Instr, units: u64) -> Result<(Vec<u64>, Vec<u64>, Outcome), CpiError> {
    let no = |what| CpiError::Callee(what);
    let [src, dst, auth] = instr.accounts[..] else { return Err(no("not a Transfer of three accounts")) };
    if src.index == dst.index || src.index == auth.index || dst.index == auth.index {
        return Err(no("a Transfer names an account twice"));
    }
    if !auth.signer || !src.writable || !dst.writable {
        return Err(no("a Transfer's authority must sign and its accounts be writable"));
    }
    if instr.data.len() < 9 || instr.data[0] != 3 {
        return Err(no("not a Transfer"));
    }
    let amount = u64::from_le_bytes(instr.data[1..9].try_into().expect("8 bytes"));
    let (a, b) = (&txn.accounts[src.index], &txn.accounts[dst.index]);
    if a.data.len() != 165 || b.data.len() != 165 {
        return Err(no("not token accounts"));
    }
    if units < UNITS {
        return Err(CpiError::OutOfUnits);
    }
    let mut given = image(&txn.keys[src.index], a);
    given.extend(image(&txn.keys[dst.index], b));
    let mut after = given.clone();
    given.push(amount);
    given.extend(words(&txn.keys[auth.index]));
    given.push(txn.accounts[auth.index].data.len() as u64);
    after[BALANCE] = after[BALANCE].wrapping_sub(amount);
    after[IMAGE + BALANCE] = after[IMAGE + BALANCE].wrapping_add(amount);
    let mut out = txn.clone();
    out.accounts[src.index].data[64..72].copy_from_slice(&after[BALANCE].to_le_bytes());
    out.accounts[dst.index].data[64..72].copy_from_slice(&after[IMAGE + BALANCE].to_le_bytes());
    Ok((given, after, (out, UNITS)))
}

struct Parts<'a> {
    layout: Layout,
    word: SimdWordAndCo<'a>,
    wiring: Wiring,
    statement: Vec<u8>,
}

fn parts<'a>(bundle: &'a WordCircuitBundle, given: &[u64], after: &[u64]) -> Result<Parts<'a>, CpiError> {
    let err = CpiError::Callee("the Transfer circuit has no layout");
    let sys = &bundle.and_system;
    let layout = Layout::new(&[("w", SimdWordAndCo::segment_vars(sys, 0))]).map_err(|_| err.clone())?;
    let word = SimdWordAndCo::new(&layout, "w", sys, 0).map_err(|_| err)?;
    let mut wiring = Wiring::default();
    for (i, &w) in given.iter().enumerate() {
        wiring.fix_word(64 * i, w, 64);
    }
    for (i, &w) in after.iter().enumerate() {
        wiring.fix_word(64 * (OUT + i), w, 64);
    }
    let statement = given.iter().chain(after).flat_map(|w| w.to_le_bytes()).collect();
    Ok(Parts { layout, word, wiring, statement })
}

/// The Transfer's effect, when the circuit is satisfied.
pub(super) fn execute(txn: &Txn, instr: &Instr, units: u64) -> Result<Outcome, CpiError> {
    let (given, after, outcome) = ports(txn, instr, units)?;
    solve(&given, &after)?;
    Ok(outcome)
}

/// The circuit's witness from its ports; refused when it does not satisfy the circuit or leaves other
/// accounts than `after`.
fn solve(given: &[u64], after: &[u64]) -> Result<Vec<u64>, CpiError> {
    let (bundle, jit) = kernel()?;
    let sys = &bundle.and_system;
    let layout = Layout::new(&[("w", SimdWordAndCo::segment_vars(sys, 0))])
        .map_err(|_| CpiError::Callee("the Transfer circuit has no layout"))?;
    let mut table = vec![0u64; layout.words()];
    jit.eval_batch(&[given], &mut table);
    if table[OUT..OUT + STATE] != *after || !bundle.eval_check(&table[..bundle.num_words()]) {
        return Err(CpiError::Callee("not a Transfer the token program makes"));
    }
    Ok(table)
}

pub(super) fn prove(
    txn: &Txn, instr: &Instr, units: u64, profile: BinZkProfile, entropy: [u8; 32],
) -> Result<(TokenTransferProof, Outcome), CpiError> {
    let failed = CpiError::Callee("no proof of the Transfer");
    let (given, after, outcome) = ports(txn, instr, units)?;
    let (bundle, _) = kernel()?;
    let p = parts(bundle, &given, &after)?;
    let table = solve(&given, &after)?;
    let shapes = vec![
        p.word.hidden_shape(&p.layout).mask_shape(),
        Coprocessor::<BinExt>::hidden_shape(&p.wiring, &p.layout).mask_shape(),
    ];
    let seed = crate::fresh_zk_seed(TAG, entropy).map_err(|_| failed.clone())?;
    let mut rng = XofRng::from_seed(seed);
    for _ in 0..16 {
        let mut tp = BinTranscript::new(TAG);
        let mut sp = ZkSlabProver::commit_uniform(
            p.layout.clone(), &table, &shapes, &p.statement, profile, &PlanChoice::Table(Destination::Offchain),
            &mut rng, &mut tp,
        )
        .map_err(|_| failed.clone())?;
        let word_proof = sp.run_hidden(&p.word, &mut rng, &mut tp).map_err(|_| failed.clone())?;
        let wiring_proof = sp.run_hidden(&p.wiring, &mut rng, &mut tp).map_err(|_| failed.clone())?;
        match sp.open_uniform(&mut tp) {
            Ok(opening) => return Ok((TokenTransferProof { word_proof, wiring_proof, opening }, outcome)),
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(_) => return Err(failed),
        }
    }
    Err(failed)
}

pub(super) fn verify(
    txn: &Txn, instr: &Instr, units: u64, profile: BinZkProfile, proof: &TokenTransferProof,
) -> Result<Outcome, CpiError> {
    let refused = CpiError::Callee("the Transfer's proof is refused");
    let (given, after, outcome) = ports(txn, instr, units)?;
    let (bundle, _) = kernel()?;
    let p = parts(bundle, &given, &after)?;
    let shapes = vec![
        p.word.hidden_shape(&p.layout).mask_shape(),
        Coprocessor::<BinExt>::hidden_shape(&p.wiring, &p.layout).mask_shape(),
    ];
    let mut tv = BinTranscript::new(TAG);
    let mut sv = ZkSlabVerifier::new_uniform(
        p.layout, &shapes, &proof.opening, &p.statement, profile, &PlanChoice::Table(Destination::Offchain), &mut tv,
    )
    .map_err(|_| refused.clone())?;
    sv.run_hidden(&p.word, &proof.word_proof, &mut tv).map_err(|_| refused.clone())?;
    sv.run_hidden(&p.wiring, &proof.wiring_proof, &mut tv).map_err(|_| refused.clone())?;
    sv.finish_uniform(&proof.opening, &mut tv).map_err(|_| refused)?;
    Ok(outcome)
}
