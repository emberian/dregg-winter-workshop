// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prove the incoming half of a two-asset wallet transaction. This test
//! program is deposit-only. Its public states are inbox totals. Neither
//! blinded openings nor the private withdrawal belong on this tape.

use super::*;
use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact, word_ops::ShiftOp};
use panzk_zkvm::solana_squared::{
    bounty_hunter::{Circuit, Form, Order, Row, run_ok},
    step::{Keys, closing::ProgramCall},
};
use crate::wire::MempoolAction;

pub(crate) const ASSET: u64 = 9;

/// Use the four no-overflow rows and both sum definitions that the
/// SlbcAdmits proof checks. The first fourteen public words belong to
/// Place. Gains must be nonnegative, since a deposit has no debit authority.
fn program() -> (Vec<u8>, Vec<u8>) {
    let mut c = Circuit::decode(include_bytes!("../../../panzk-zkvm/artifacts/slbc_escrow/ports.slbc")).unwrap();
    let mut o = Order::decode(include_bytes!("../../../panzk-zkvm/artifacts/slbc_escrow/ports.slrn")).unwrap();
    assert_eq!(c.public, [0, 1, 2, 3, 4, 5]);
    assert_eq!((c.words, c.rows.len(), o.defs.len()), (6, 4, 2));
    assert_eq!(o.inputs, [(0, 0), (1, 1), (2, 2), (3, 3)]);
    for i in [2, 3] {
        c.rows.push(Row([
            Form { k: 0, terms: vec![(i, ShiftOp::Id)] },
            Form { k: 1 << 63, terms: vec![] },
            Form::default(),
        ]));
    }
    c.words += 14;
    // Place, two live port gains, two prior totals and two new totals.
    c.public = (6..20).chain([2, 3, 0, 1, 4, 5]).collect();
    o.inputs = c.public[..18].iter().enumerate().map(|(i, &w)| (w, i as u32)).collect();
    assert!(run_ok(&c, &o));
    (c.encode(), o.encode(&c))
}

#[test]
fn incoming_totals_are_checked_sums() {
    let (bytes, order) = program();
    let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
    let run = |amounts: [u64; 6]| {
        let mut public = vec![0; 14];
        public.extend(amounts);
        let w = c.run(&order, &public[..18]).unwrap();
        c.check_witness(&public, &w).is_ok()
    };
    assert!(run([7, 2, 1991, 77, 1998, 79]));
    assert!(!run([7, 2, 1991, 77, 1997, 79]));
    assert!(!run([7, 2, 1991, 77, 1998, 78]));
    for a in [0, 1] {
        let mut overflow = [0; 6];
        overflow[a] = 1;
        overflow[2 + a] = u64::MAX;
        assert!(!run(overflow));
        let mut debit = [0; 6];
        debit[a] = u64::MAX;
        debit[4 + a] = u64::MAX;
        assert!(!run(debit));
    }
}

pub(crate) fn deposit(dir: &std::path::Path, inst: Root, slot: u64, vault: [u8; 32],
    payer: Root, prior: Root, owner: &Keys) -> (Root, MempoolAction, MempoolAction) {
    let (bytes, order) = program();
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
    let mosvk = MosaicVkArtifact::from_circuit(&circuit).to_mosvk_bytes();
    let bundle = dir.join("inbox");
    for (ext, data) in [("slbc", bytes), ("slrn", order), ("mosvk", mosvk)] {
        fs::write(bundle.with_extension(ext), data).unwrap();
    }
    let words = dir.join("inbox.words");
    fs::write(&words, format!("{}7 2 0 0 7 2", "0 ".repeat(14))).unwrap();
    let emitter = std::env::var_os("SSQ_PROGRAM_EMITTER").map(PathBuf::from).unwrap_or_else(||
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/panzk-verifier-emit"));
    let input = Input { at: At { network: dir.join("network.toml"), node: None }, bundle, words,
        state_words: 2, asset: Some(ASSET), evm_terms: None, emitter };
    let (mut d, _, _) = input.compile(None).unwrap();
    let vk = root("key", &d.vk_hex).unwrap();
    let before = commitment(&[0, 0]);
    let post = commitment(&[7, 2]);
    let account = home_of(&vk, None, &before, 0);
    d.account_hex = show(&account);
    let author = SigningKey::from_bytes(&[73; 32]);
    let signed = |path: &str, payload| {
        let wire = serde_json::to_vec(&Signed::new(vault, path, payload, &author)).unwrap();
        assert!(wire.len() <= crate::net::MAX_BODY);
        serde_json::from_slice::<Signed>(&wire).unwrap().action(vault, path).unwrap()
    };
    let create = signed("/programs/deploy", serde_json::to_string(&d).unwrap());
    let ctx = Context { account, vk, nonce: 0, slot, inst, payer: Some(payer) };
    let (_, leg, public) = input.compile(Some(&ctx)).unwrap();
    // Reopen the transaction for each proposed post-state so the
    // arithmetic itself must refuse a wrong total with a fresh salt.
    let program = Program::with_ports(&read(&input.bundle.with_extension("slbc")).unwrap(),
        &read(&input.bundle.with_extension("mosvk")).unwrap(), 2, ASSET, leg.proof.program).unwrap();
    let slrn = read(&input.bundle.with_extension("slrn")).unwrap();
    for i in 18..20 {
        let mut wrong = public.clone();
        wrong[i] ^= 1;
        ctx.fill(&mut wrong, 2, ASSET).unwrap();
        assert!(program.prove_payment(&slrn, &wrong, [9; 32], chain(&leg.key.shapes), Some(payer)).is_err());
    }
    assert_eq!(leg.key.bound_vk(), vk);
    let moves = Moves { lamports: 7, asset: ASSET, amount: 2 };
    let salt = crate::below::program_salt(account, vk, before, post, 0, moves);
    let tx = tx_of(&salt, &[], [account, payer].into_iter());
    let claim = Claim::Leg { tx, key: account, commitment: post, moves, before, vk, nonce: 0, slot };
    let bytes = leg.node_bytes().unwrap();
    let block = ProgramCall::from_node_bytes(&bytes).unwrap();
    block.check_node(&inst, &claim).unwrap();
    for i in 0..6 {
        let mut other = claim.clone();
        let Claim::Leg { tx, commitment, moves, before, nonce, slot, .. } = &mut other else { unreachable!() };
        match i {
            0 => tx[0] ^= 1,
            1 => commitment[0] ^= 1,
            2 => moves.amount += 1,
            3 => before[0] ^= 1,
            4 => *nonce += 1,
            _ => *slot += 1,
        }
        assert!(block.check_node(&inst, &other).is_err());
    }
    let mut other = inst;
    other[0] ^= 1;
    assert!(block.check_node(&other, &claim).is_err());
    let pay = Claim::Leg { tx, key: payer, commitment: prior, moves: Moves { lamports: -7, asset: ASSET, amount: -2 },
        before: prior, vk: owner.vk(), nonce: 0, slot };
    let shown = AcrossProof::OneTime(hex::encode(owner.sign(0, &pay.digest(&inst).unwrap()).unwrap().to_bytes()));
    let call = Call {
        account_hex: show(&account), vk_hex: show(&vk), before_hex: show(&before), commitment_hex: show(&post),
        nonce: 0, fee: 0, salt_hex: show(&salt), tx_hex: show(&tx), proof_hex: hex::encode(bytes), asset: ASSET,
        lamports: 7, amount: 2, payer: Some(AcrossLeg {
            account: payer, commitment: prior, lamports: -7, asset: ASSET, amount: -2, shown,
        }), pool_spend: None, evm: None, previous_root_hex: None,
    };
    (account, create, signed("/programs/call", serde_json::to_string(&call).unwrap()))
}
