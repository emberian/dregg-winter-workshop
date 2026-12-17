//! The Join program of the Solana bank fold, closing a captured bank.
//!
//! The program is `PanZk.Solana.FoldJoin.joinCircuit`, emitted by `solana-consensus-emit`
//! (`solana-lift/lean/SolanaLift/Consensus/Emit.lean`) as `descriptors/solana_fold_join.wprg`, in the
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
//! message words of the opening and the bank hash. This test solves the rest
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

/// The words a vector places and its trailer (`SolanaLift.Consensus.Emit`, "Vector format"):
/// little-endian `u64`s, runs of `count, first word, count values` until a zero count.
fn placed(bytes: &[u8]) -> (Vec<usize>, Vec<u64>, &[u8]) {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let (mut index, mut values, mut at) = (Vec::new(), Vec::new(), 0);
    loop {
        let count = word(at) as usize;
        at += 8;
        if count == 0 {
            return (index, values, &bytes[at..]);
        }
        let first = word(at) as usize;
        for k in 0..count {
            index.push(first + k);
            values.push(word(at + 8 + 8 * k));
        }
        at += 8 + 8 * count;
    }
}

#[test]
fn join_closes_a_captured_bank_at_agaves_frozen_bank_hash() {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(WPRG).unwrap();
    assert_eq!(bundle.input_words, 2 * STATE);
    assert_eq!(bundle.output_offset, 2 * STATE);
    assert_eq!(bundle.output_words, STATE);
    assert!(bundle.mul_rows.is_empty());

    let (index, values, frozen) = placed(VEC);
    let frozen: [u8; 32] = frozen.try_into().unwrap();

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
