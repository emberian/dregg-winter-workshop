// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use super::*;

include!("../../../panzk-contracts/src/solana_squared/hunt.rs");

/// The network that reads an agent's letters.
#[test]
fn bounty_hunter_on_the_agents_brain() {
    let brain = super::super::agent::brain::Brain::letters();
    let (c, o) = brain.parts();
    let began = std::time::Instant::now();
    let order = Order::decode(o).unwrap();
    if hunt("letters", [c, o], order.inputs.iter().map(|p| p.1 as usize + 1).max().unwrap_or(0)).is_none() {
        let c = Circuit::decode(c).unwrap();
        eprintln!("letters: nothing lighter found, cost {:?}, {} words", c.cost(), c.words);
    }
    eprintln!("letters: {:.1?} with its checks", began.elapsed());
}
