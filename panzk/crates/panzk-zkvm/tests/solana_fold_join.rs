//! The Join program of the Solana bank fold, closing a captured bank.
//!
//! The program is `PanZk.Solana.FoldJoin.joinCircuit` with its 68 SHA-256 compressions as one
//! uniform block (`FoldJoin.joinBlocked`, `descriptors/solana_fold_join.slbc` and its word map
//! `.from`, written by `solana-fold-blocks`), registered by `Program::join_from_lean_slbc`: public
//! words the left state, then the right state (1294 words each), then the joined state.
//! `joinBlocked_sound` reads a satisfying witness as one of `joinCircuit`; `FoldJoin.joinCircuit_jact` says that
//! every application concatenates two runs of changes, closes a bank on a chain, or chains two
//! chains of banks (`Fold.JAct`), on the registers `Fold.dec` reads.
//!
//! The vector `descriptors/solana_fold_join.vec` closes the bank `fill.json` of a private Agave
//! 4.5.0 chain (`consensus/agave/changes.json.gz`): the left state is the chain begun at the parent
//! bank hash, the right state the bank's run of 11 changes with the sum of their lattice
//! contributions, the output the chain of one bank ending at the bank hash Agave froze. Its inputs
//! are those three states, the close selector, the shared adder, the opened parent vector and the
//! message words of the opening and the bank hash, as words of `joinCircuit` (placed in the blocked
layout by `solana_blocked`). This test solves the rest
//! of the trace from the rows, checks every row and the registered relation, and checks the
//! joined state's bank hash against Agave's.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test solana_fold_join -- --nocapture
//! ```
use dsig_sheetpan::transition::join::prefix::Program;

const SLBC: &[u8] = include_bytes!("../descriptors/solana_fold_join.slbc");
const FROM: &[u8] = include_bytes!("../descriptors/solana_fold_join.from");
const VEC: &[u8] = include_bytes!("../descriptors/solana_fold_join.vec");
/// `Fold.stateWords`.
const STATE: usize = 1294;
/// `Fold.hAt`: the bank hash a chain reaches, big-endian per word.
const H_AT: usize = 9;

mod solana_blocked;
mod solana_vector;
use solana_blocked::Blocked;
use solana_vector::placed;

#[test]
fn join_closes_a_captured_bank_at_agaves_frozen_bank_hash() {
    let mut blocked = Blocked::new(SLBC, FROM);
    assert_eq!(blocked.io, (0..3 * STATE).collect::<Vec<_>>());

    let (index, values, frozen) = placed(VEC);
    let frozen: [u8; 32] = frozen.try_into().unwrap();
    let witness = blocked.solve(&index, &values);

    let program = Program::join_from_lean_slbc(SLBC, STATE).unwrap();
    assert_eq!(program.state_words(), 2 * STATE);
    program.check(&witness[..2 * STATE], &witness).unwrap();

    let out = &program.state_of(&witness);
    for j in 0..8 {
        let word = u32::from_be_bytes(frozen[4 * j..4 * j + 4].try_into().unwrap());
        assert_eq!(out[H_AT + j], u64::from(word), "bank hash word {j}");
    }
    println!(
        "fold join: {} words, {} rows; the close reaches Agave's bank hash",
        blocked.system.word_count,
        blocked.system.num_rows()
    );
}
