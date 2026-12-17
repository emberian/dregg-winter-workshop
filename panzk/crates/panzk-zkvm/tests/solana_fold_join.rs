//! The Join program of the Solana bank fold, closing a captured bank.
//!
//! The program is `PanZk.Solana.FoldJoin.joinCircuit`, emitted by `lake exe panzk-solana-emit OUT
//! CHANGES_JSON join` (`panzk/lean/SolanaEmit.lean`) as `descriptors/solana_fold_join.wprg`, in the
//! header convention `Program::join_from_lean_wprg` reads: the left state, then the right state
//! (1294 words each), the joined state at `outputOffset`. `FoldJoin.joinCircuit_jact` says that
//! every application concatenates two runs of changes, closes a bank on a chain, or chains two
//! chains of banks (`Fold.JAct`), on the registers `Fold.dec` reads.
//!
//! The vector `descriptors/solana_fold_join.vec` closes the bank `fill.json` of a private Agave
//! 4.5.0 chain (`consensus/agave/changes.json.gz`): the left state is the chain begun at the parent
//! bank hash, the right state the bank's run of 11 changes with the sum of their lattice
//! contributions, the output the chain of one bank ending at the bank hash Agave froze. Its inputs
//! are those three states, the close selector, the shared adder, the opened parent vector and the
//! message words of the opening and the bank hash; the emitter wrote it only after checking that the
//! states `Fold.dec` reads satisfy the equations of `Fold.JAct.close`. This test solves the rest
//! of the trace from the rows, checks every row and the registered relation, and checks the
//! joined state's bank hash against Agave's.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test solana_fold_join -- --nocapture
//! ```
use dsig_sheetpan::transition::join::prefix::Program;
use dsig_slab::word_ops::WordCircuitBundle;
use panzk_zkvm::simd_jit::CompiledWordWitness;

const WPRG: &[u8] = include_bytes!("../descriptors/solana_fold_join.wprg");
const VEC: &[u8] = include_bytes!("../descriptors/solana_fold_join.vec");
/// `Fold.stateWords`.
const STATE: usize = 1294;
/// `Fold.hAt`: the bank hash a chain reaches, big-endian per word.
const H_AT: usize = 9;

#[test]
fn join_closes_a_captured_bank_at_agaves_frozen_bank_hash() {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(WPRG).unwrap();
    assert_eq!(bundle.input_words, 2 * STATE);
    assert_eq!(bundle.output_offset, 2 * STATE);
    assert_eq!(bundle.output_words, STATE);
    assert!(bundle.mul_rows.is_empty());

    let n = u64::from_le_bytes(VEC[..8].try_into().unwrap()) as usize;
    let words: Vec<u64> = VEC[8..8 + 16 * n]
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let frozen: [u8; 32] = VEC[8 + 16 * n..].try_into().unwrap();
    let index: Vec<usize> = words.iter().step_by(2).map(|&i| i as usize).collect();
    let values: Vec<u64> = words.iter().skip(1).step_by(2).copied().collect();

    let solver = CompiledWordWitness::compile(&bundle.and_system, &index).unwrap();
    let mut witness = solver.eval_1_vec(&values);
    witness.truncate(bundle.and_system.word_count);
    for (&i, &v) in index.iter().zip(&values) {
        assert_eq!(witness[i], v, "input word {i}");
    }
    assert!(bundle.and_system.eval_check(&witness), "a row of the Join program does not hold");

    let program = Program::join_from_lean_wprg(WPRG).unwrap();
    assert_eq!(program.state_words(), 2 * STATE);
    program.check(&witness[..2 * STATE], &witness).unwrap();

    let out = &program.state_of(&witness);
    for j in 0..8 {
        let word = u32::from_be_bytes(frozen[4 * j..4 * j + 4].try_into().unwrap());
        assert_eq!(out[H_AT + j], u64::from(word), "bank hash word {j}");
    }
    println!(
        "fold join: {} words, {} rows; the close reaches Agave's bank hash",
        bundle.and_system.word_count,
        bundle.and_system.num_rows()
    );
}
