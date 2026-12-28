// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record one lane-18 trace per kernel bounty book (`BOOKS`).
//! Fixed room sizes admit any table-free `(SLBC, SLRN)` circuit within the room bounds.

use std::{fs, path::PathBuf};

use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::{
    sem_vm::SemVmProgram,
    solana_squared::{
        bounty::{
            KernelContract, KernelPayout, KernelTerms,
            port::{BOOKS, Entry, Transition, address},
        },
        bounty_hunter::{Circuit, Order, Weights, supercompile_for_bounty},
        step::{claims::key_of, closing::Place, tx_of},
    },
};

const PRICED_SLBC: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slbc");
const PRICED_SLRN: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slrn");

fn main() -> Result<(), String> {
    let root = PathBuf::from(std::env::args_os().nth(1).ok_or("missing output directory")?);
    let c = Circuit::decode(PRICED_SLBC).map_err(|e| format!("slbc: {e:?}"))?;
    let o = Order::decode(PRICED_SLRN).map_err(|e| format!("slrn: {e:?}"))?;
    let terms = KernelTerms {
        owner: [0x55; 32],
        sponsor: [0x56; 32],
        reward: 10_000_000,
        given: 3,
        weights: Weights { mul: 16, and: 0, shifted: 0, shout: 0 },
        max_steps: o.defs.len() as u64,
        max_nodes: c.nodes(&o),
        number: 0,
    };
    let vk = [0x42; 4];
    let inst = [0x99; 4];
    let finder = [0x57; 32];
    let first = KernelContract::new(PRICED_SLBC.to_vec(), PRICED_SLRN.to_vec());
    let key = address(vk, &terms, &first)?;

    let fund_salt = [1; 4];
    let fund_place = Place {
        inst,
        key,
        nonce: 0,
        slot: 5,
        tx: tx_of(&fund_salt, &[], [[2; 4], key].into_iter()),
    };
    let fund = Transition::fund(vk, terms, &first, 20_000_000, 200_000_000, fund_place)?;
    let funded = fund.after().clone();

    let up = supercompile_for_bounty(
        &funded.slbc,
        &funded.slrn,
        &terms.weights,
        terms.given as usize,
        terms.max_steps,
        terms.max_nodes,
    )
    .map_err(|e| format!("supercompile: {e:?}"))?
    .ok_or("expected an improvement on structured_priced_lengths")?;
    let cert = up.certificate(&funded.slbc, &funded.slrn, &finder);
    let imp_salt = [3; 4];
    let prize = 16 * terms.reward;
    let imp_place = Place {
        inst,
        key,
        nonce: 1,
        slot: 8,
        tx: tx_of(&imp_salt, &[Crossing::value(key_of(&finder), prize)], std::iter::once(key)),
    };
    let improve = Transition::improve(
        vk,
        terms,
        &funded,
        up.slbc,
        up.slrn,
        &cert,
        finder,
        imp_salt,
        KernelPayout::Above,
        imp_place,
    )?;

    // A bounty with one lamport over what prizes can still ask.
    let kept = terms.reward * u64::try_from(first.weight(&terms)?).map_err(|e| e.to_string())?;
    let held = KernelContract { principal: 20_000_000, bounty: kept + 1, ..first.clone() };
    let release = |entry, lamports| Transition::release(entry, vk, terms, &held, lamports, [5; 4], [1, 0, 0, 0], [4; 4], inst, key, 1, 8);
    let pay = release(Entry::Pay, 20_000_000)?;
    let refund = release(Entry::Refund, 1)?;

    for (name, t) in BOOKS.into_iter().zip([fund, improve, pay, refund]) {
        let raw = fs::read(root.join(format!("{name}.semstate"))).map_err(|e| e.to_string())?;
        let book = Box::leak(Box::new(
            SemVmProgram::from_lean_state_book_bytes(&raw).map_err(|e| format!("{name}: {e:?}"))?,
        ));
        let proof = t.record(book, [7; 32])?;
        let dir = root.join(name);
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        for (file, contents) in proof.files().map_err(|e| format!("{name}: {e:?}"))? {
            fs::write(dir.join(file), contents).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}
