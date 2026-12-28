// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native side of dreggference/web/scripts/reflex-home.test.mjs.

use panzk_zkvm::solana_squared::agent::{Agent, AgentLeg, Letter, Mind, Move, Terms, book};
use panzk_zkvm::solana_squared::step::{Batch, Ledger, closing::Place, wide};
use panzk_zkvm::solana_squared::step::claims::key_of;
use solana_squared_runtime::{agent::home, book::address_of};

#[test]
fn reflex_home_matches_browser() {
    // One shape and one set of terms. Each remaining row is name, number, address, Mind fields.
    let mut rows = include_str!("../../../../dreggference/web/scripts/reflex-home.txt").lines();
    let shape = key_of(&hex::decode(rows.next().unwrap()).unwrap().try_into().unwrap());
    let bytes = hex::decode(rows.next().unwrap().replace(' ', "")).unwrap();
    let terms = Terms::from_bytes(&bytes).unwrap();
    assert_eq!(terms.to_bytes(), bytes);
    let inst = [20, 21, 22, 23];
    let mut batch = Batch::new(inst, &Ledger::default());
    batch.tick();
    let vk = book::key(&terms, shape).bound_vk();
    batch.register(vk).unwrap();
    let mut names = Vec::new();
    for row in rows {
        let mut fields = row.split_ascii_whitespace();
        let name = fields.next().unwrap();
        let number = fields.next().unwrap().parse::<u64>().unwrap();
        let expected = fields.next().unwrap();
        let bytes = hex::decode(fields.collect::<String>()).unwrap();
        let mind = Mind::from_bytes(&bytes).unwrap();
        assert_eq!(mind.to_bytes(), bytes);
        book::provable(&terms, &mind).unwrap();
        let address = home(&terms, &mind, number, Some(shape));
        assert_eq!(hex::encode(address_of(&address)), expected, "{name}");

        // Create exactly the empty account whose address the browser displayed.
        let before = Agent::new(mind);
        assert_eq!(batch.create(vk, None, before.root(), number).unwrap(), address);
        let account = batch.ledger().get(&address).unwrap().as_vk().unwrap();
        assert_eq!(account.commitment, before.commitment());
        assert!(account.floor.is_none() && account.port.is_empty() && account.nonce == 0);

        // Execute its first mail leg in the proof room. Changing only the destination
        // must invalidate the original transaction, even for identical terms and mind.
        let letter = Letter { sender: wide(&[8, 7, 6, 5]), words: vec![1, 42], fee: terms.least };
        let action = Move::Mail(letter.clone());
        let tx = action.asks(&wide(&address), &before, 0).unwrap().tx();
        let place = Place { tx, nonce: account.nonce, slot: batch.ledger().slot, key: address, inst };
        let mut after = before.clone();
        after.inbox.push(letter);
        let leg = AgentLeg { terms: terms.clone(), before, action, number: 0, receiver: None };
        let run = leg.run_in_room(&place).unwrap();
        assert_eq!(run.statement.settled_root, after.root());
        assert_eq!(run.statement.outs[1], terms.least);
        let other = home(&terms, &leg.before.mind, number ^ 1, Some(shape));
        assert!(leg.run(&Place { key: other, ..place }).is_err());
        names.push(name);
    }
    batch.run().unwrap();
    assert_eq!(names, ["grant", "request-send-wake-pay", "write", "write-wide"]);
}
