// SPDX-License-Identifier: AGPL-3.0-or-later
//! Simulated 1+8 custody trace shared by the two browser readers. Real ledger
//! replay and ZODA rows, no LastProof or on-chain settlement.
use super::reader::{Ledger, stripes};
use dsig_binfield::{GF2_64, TensorZodaPlan, ZodaSecurityTarget, zoda::commit_zoda};
use dsig_solana_wire::{bridge_vault as v, claim_run::dg, keccak::HostKeccak256 as H, ledger_run::{Crossing, EMPTY_DATA, wide}};

pub const ACCOUNT: [u8; 32] = [61; 32];

pub fn frame(bytes: &[u8]) -> Vec<u8> {
    [&(bytes.len() as u32).to_le_bytes()[..], bytes].concat()
}

/// seq 0 then 1..=8. At seq 9 either advance once past the freeze or
/// repeat its exact state. The second trace consumes just one more
/// entry after seq 0 and has no exits.
pub fn trace(instance: [u8; 32], exits: bool, repeat: bool) -> (Ledger, Vec<(v::Header, Vec<u8>)>) {
    let mut ledger = Ledger::default();
    let mut batches = Vec::new();
    let (mut trail, mut inbox_chain) = ([0; 32], [0; 32]);
    let plan = TensorZodaPlan::for_word_table(8, 2, ZodaSecurityTarget::Das128).unwrap();
    let mut frozen = None;
    for seq in 0..10 {
        let prev_state = ledger.commitment();
        let mut tape = ledger.l1_opening()[..96].to_vec();
        let mut words = vec![ledger.vault, ledger.fees, ledger.inbox, ledger.slot, ledger.bond_pool, 0, 0, 0];
        let entries = match seq { 0 | 7 => 1, 1 if exits => 2, 2..=6 if exits => 1, _ => 0 };
        for i in 0..entries {
            let mut deposit = [0; 24];
            deposit[0] = 12;
            deposit[4..8].copy_from_slice(&dg(&ACCOUNT));
            deposit[16] = 100;
            words.extend(deposit);
            inbox_chain = v::deposit_link(&H, &inbox_chain, ledger.inbox + i, 100, &wide(&dg(&ACCOUNT)), 0, &[0; 32]);
        }
        let count = match (exits, seq) { (true, 3) => 1, (true, 8) => 2, _ => 0 };
        // One public account holds every deposit and pays each simulated exit.
        if count != 0 {
            let balance = ledger.vault + entries * 100;
            words.extend([7, 0, 0, 0]);
            words.extend(dg(&ACCOUNT));
            words.extend(EMPTY_DATA);
            words.extend([1, balance, 0, 0]);
            words.extend(EMPTY_DATA);
            words.extend([1, balance - count as u64 * 10, 0, 0]);
            words.extend([0, 1, 0, 0]);
        }
        let mut leaves = vec![[0; 32]; v::MAX_EXITS];
        for (i, leaf) in leaves.iter_mut().take(count).enumerate() {
            let exit = Crossing::value([17; 4], 10);
            let mut item = [0; 20];
            item[0] = 9;
            item[4..8].copy_from_slice(&exit.to);
            item[16] = exit.n;
            words.extend(item);
            *leaf = v::exit_leaf(&H, &instance, seq, i as u32, &exit);
        }
        while leaves.len() > 1 {
            leaves = leaves.chunks_exact(2).map(|p| v::exit_node(&H, &p[0], &p[1])).collect();
        }
        if seq != 9 || !repeat { words.extend([4, 0, 0, 0]); }
        words.extend([3, 0, 0, 0]);
        tape.extend(words.into_iter().flat_map(u64::to_le_bytes));
        ledger.replay(&tape).unwrap();
        if seq == 8 { frozen = Some(ledger.clone()); }
        let mut table = vec![GF2_64(tape.len() as u64)];
        table.extend(tape.as_chunks::<8>().0.iter().map(|b| GF2_64(u64::from_le_bytes(*b))));
        table.resize(256, GF2_64(0));
        let (root, coded) = commit_zoda(&plan, &table).unwrap();
        let header = v::Header {
            instance, epoch: 7, seq, prev_state, post_state: ledger.commitment(), zoda: root.to_bytes(),
            inbox: ledger.inbox, inbox_chain, exits_root: leaves[0], exits_total: count as u64 * 10,
            tip: dsig_solana_wire::samasika::Tip::GENESIS, trail,
        };
        trail = header.leaves(&H);
        batches.push((header, stripes::pack(&coded, 0..plan.rows()).unwrap()));
    }
    let frozen = frozen.unwrap();
    assert_eq!(frozen.inbox, if exits { 9 } else { 2 });
    assert_eq!(frozen.vault, if exits { 870 } else { 200 });
    assert_ne!(batches[1].0.post_state, frozen.commitment());
    assert_eq!(batches[4].0.exits_total, 0);
    assert_eq!(batches[9].0.post_state == frozen.commitment(), repeat);
    (frozen, batches)
}
