// SPDX-License-Identifier: AGPL-3.0-or-later
// Shared by the local network and two-relay wallet tests.

fn record(r: &NoteRecord) -> Value {
    json!({ "commitment": hex::encode(r.cm), "leafIndex": "0", "ciphertext": hex::encode(&r.kem[..]), "body": hex::encode(r.body), "sealed": null })
}

/// Make a wallet's /swap request, including the proof for this ciphertext and the spend bound to it.
#[allow(clippy::too_many_arguments)]
fn wallet_swap(
    m: &NetworkManifest,
    key: &FlowEpochKey,
    ladder: &FlowLadder,
    wallet: &Wallet,
    (at, note): &(u32, Owned),
    tree: &SparsePool5Tree,
    side: FlowSide,
    give: u64,
    limit_tick: u8,
    payees: [u8; 2],
    last: u64,
) -> (Value, DrgPool5Note) {
    let env = PoolEnv::of(m).unwrap().expect("a pool");
    let scope = amm::scope(&m.step_chain().unwrap().instance(), &env.notes);
    let venue = amm::flow_venue(&env.shielded);
    let gives = if side == FlowSide::Sell { env.amm.asset } else { NATIVE };
    let [to, back] = payees.map(|i| wallet.address(&wallet.index(&[i; 8])));
    let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
    let spec = FlowOrderSpec { side, lot_qty: give / collateral_per_lot, limit_tick };
    let (paid, mut payout) = amm::pay_to(&to, gives, give, &[payees[0]; 32]).unwrap();
    let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
    let cap = KeeperFillCap { venue_id: venue, spec, collateral_per_lot, amount: give, owner: paid.owner_root, salt: [payees[0] ^ 0x33; 24], to: payee };
    let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(env.amm.asset));
    payout.cm = escrow.commitment();
    let (left, change) = amm::pay_to(&back, gives, note.note.amount - give, &[payees[1]; 32]).unwrap();
    let mut salt = left.salt;
    salt[0] ^= 1;
    let none = DrgPool5Note::standard(left.asset_id, 0, left.owner_root, salt);
    let (ct, admission) = solana_squared_node::demo_seed::admitted_order(&env, key, &cap, m.bin_profile()).unwrap();
    let spend = Spending::new(scope, flow_order_binding(&scope, &venue, last, &ct), note, *at, tree, [escrow, left, none], 0).unwrap().prove_for(m.bin_profile(), [payees[0]; 32], env.shielded.on_l1()).unwrap();
    let body = json!({
        "venueId": hex::encode(venue), "until": last.to_string(), "spend": hex::encode(spend.to_bytes()), "flowCiphertext": hex::encode(ct), "flowAdmit": admission,
        "payout": record(&payout), "change": record(&change), "keeperCap": hex::encode(cap.to_bytes()),
    });
    (body, left)
}
