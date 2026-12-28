// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native side of dreggference/web/scripts/reflex-home.test.mjs.

use panzk_zkvm::solana_squared::agent::{Mind, Terms, book};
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
        names.push(name);
    }
    assert_eq!(names, ["grant", "request-send-wake-pay", "write", "write-wide"]);
}
