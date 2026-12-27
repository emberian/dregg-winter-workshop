// SPDX-License-Identifier: AGPL-3.0-or-later
//! One fixed room covers funding, paid and unpaid transitions.
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::{
    market_evidence::Seen,
    reverse_order::{Move, ReverseLeg, Terms},
    step::{closing::{Place, reverse_order::{NAME, ReverseOrderLeg, ReverseTerms}}, tx_of},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).ok_or("missing sem_vm directory")?);
    let bytes = std::fs::read(dir.join(format!("{NAME}.semstate")))?;
    let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("{e:?}"))?));
    let terms = Terms {
        chain_id: 8453, delivery: [2; 20], recipient: [3; 20], asset: [0; 20],
        amount: 123, expiry: 456, lamports: 789, fee: 5, notes: [7; 4],
        refund: [8; 32], memo: [9; 32], nonce: [10; 32],
    };
    // The shape does not depend on the fixture's account address.
    let shape = [41, 42, 43, 44];
    let key = ReverseTerms(terms).address(shape);
    let salt = [11; 4];
    let tx = tx_of(&salt, &[], [terms.notes, key].into_iter());
    let place = Place { tx, nonce: 0, slot: 7, inst: [12; 4], key };
    let order = ReverseLeg { terms, action: Move::Fund };
    let leg = ReverseOrderLeg::new(shape, &order, place, &Seen::default(), Some(salt))?;
    let proof = leg.record(book, [13; 32])?;
    let dest = dir.join("verifier").join(NAME);
    std::fs::create_dir_all(&dest)?;
    for (name, text) in proof.files().map_err(|e| format!("{e:?}"))? {
        std::fs::write(dest.join(name), text)?;
    }
    Ok(())
}
