// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network opened as on a cluster, on an L1 in this process. It needs `solana_squared_sbf.so`, `dsig_solana_sbf.so` and the artifacts of `scripts/emit-all panzk/solana-squared-l1`.

use super::*;
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::config::L1ExecutionKind;
use crate::l1::{InMemoryLiteSvmL1, LiteSvmRpc};

fn so(var: &str) -> Vec<u8> {
    let p = std::env::var_os(var).unwrap_or_else(|| panic!("${var} names a program"));
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// What the bill says is what the funder is asked for, to the lamport, and what everybody has then is enough: whoever settles still has what that takes when the keys and circuits are sealed.
#[test]
fn a_network_costs_what_its_bill_says() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("net");
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, execution: L1ExecutionKind::in_room("open"), custody: false, ..KeygenOptions::new(dir.clone()) }).unwrap();
    let m = made.manifest;
    let key = |k: &str| Arc::new(load_solana_keypair(dir.join("keys").join(k)).unwrap());
    let rpc = Arc::new(LiteSvmRpc::new(&m.program_id().unwrap(), &so("SOLANA_SQUARED_SBF_SO")).unwrap());
    let l1 = InMemoryLiteSvmL1::new(rpc.clone(), &m, Some(key("payer.key")), Some(key("operator.key"))).unwrap();
    let bill = || Bill::of(&l1, &m, &dir, 0, 7_000_000).unwrap();

    // A program that is not there costs the rent of its two accounts, and one that is there nothing.
    let verifier = so("DSIG_SOLANA_SBF_SO");
    let rent = |n| rpc.rent_exempt_minimum(n).unwrap();
    let of_notes = |b: &Bill| b.programs.iter().find(|p| p.name.contains("private notes")).unwrap().lacks.clone();
    assert_eq!(of_notes(&bill()), Ok(rent(36) + rent(45 + verifier.len())));
    assert!(bill().programs[0].there);
    rpc.add_program(&decode_hex_exact("", &m.genesis_pool.as_ref().unwrap().exit_verifier_hex).unwrap(), &verifier).unwrap();
    assert_eq!(of_notes(&bill()), Ok(0));

    let (funder, first) = (Keypair::new(), bill());
    println!("{first}");
    let payer = key("payer.key").pubkey().to_bytes();
    rpc.airdrop(&funder.pubkey().to_bytes(), first.lacks().unwrap() - 1).unwrap();
    let e = open(&l1, &m, &dir, &funder, 0, 7_000_000).unwrap_err();
    assert!(e.contains("nobody was paid"), "{e}");
    assert_eq!(l1.balance(&payer).unwrap(), 0);
    rpc.airdrop(&funder.pubkey().to_bytes(), 1).unwrap();
    open(&l1, &m, &dir, &funder, 0, 7_000_000).unwrap();
    assert!(l1.balance(&payer).unwrap() >= l1.needs_to_settle(&m.execution).unwrap(), "sealing took what settling needs");

    // What is sealed is there, so it is on no bill any more, and what is left to fill up is what the opening took of the purses.
    let after = bill();
    println!("{after}");
    let sealed = |b: &Bill| b.purses.iter().flat_map(|p| &p.parts).filter(|p| p.what.contains("sealed")).map(|p| p.lamports).sum::<u64>();
    assert!(sealed(&first) > 0 && sealed(&after) == 0);
    assert!(after.lacks().unwrap() < 1_000_000_000, "{}", after.lacks().unwrap());
}
