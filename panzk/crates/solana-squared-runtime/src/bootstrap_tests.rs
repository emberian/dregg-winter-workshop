// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network opened as on a cluster, on an L1 in this process. It needs `solana_squared_sbf.so`, `dsig_solana_sbf.so` and the artifacts of `scripts/emit-all panzk/solana-squared-l1`.

use dsig_solana_wire::wire;
use panzk_zkvm::solana_squared::shielded_amm::{l1_clear_key, l1_flow_key, l1_spend_key};

use super::*;
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::config::{L1ExecutionKind, decode_hex_exact};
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
    let bill = || Bill::of(&l1, &m, &dir, None, 0, 7_000_000).unwrap();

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
    let e = open(&l1, &m, &dir, &funder, None, false, 0, 7_000_000, crate::bill::PRODUCER_HOURS).unwrap_err();
    assert!(e.contains("nobody was paid"), "{e}");
    assert_eq!(l1.balance(&payer).unwrap(), 0);
    rpc.airdrop(&funder.pubkey().to_bytes(), 1).unwrap();
    // An attempt that stopped when the circuits were sealed, and before it gave back what was lent for that: the next goes on with it.
    let authority = key("authority.key");
    let of = first.purses.iter().find(|p| p.to == authority.pubkey()).unwrap();
    assert!(of.lent > 0);
    fund(&l1, &funder, &of.to, of.lamports().unwrap()).unwrap();
    VaultClient::new(rpc.clone(), &m, Some(authority.clone()), None).unwrap().seal_circuits(&m, false).unwrap();
    // It costs the fees of that sealing once more, and none of what was lent.
    rpc.airdrop(&funder.pubkey().to_bytes(), 20_000_000).unwrap();
    open(&l1, &m, &dir, &funder, None, false, 0, 7_000_000, crate::bill::PRODUCER_HOURS).unwrap();
    assert!(l1.balance(&of.to.to_bytes()).unwrap() < 200_000_000);
    assert!(l1.balance(&payer).unwrap() >= l1.needs_to_settle(&m.execution).unwrap(), "sealing took what settling needs");

    // What is sealed is there, so it is on no bill any more, and what is left to fill up is what the opening took of the purses.
    let after = bill();
    println!("{after}");
    let sealed = |b: &Bill| b.purses.iter().flat_map(|p| &p.parts).filter(|p| p.what.contains("sealed")).map(|p| p.lamports).sum::<u64>();
    assert!(sealed(&first) > 0 && sealed(&after) == 0);
    assert!(after.lacks().unwrap() < 1_000_000_000, "{}", after.lacks().unwrap());

    // When it is over, whoever sealed closes all of it, a key whose purse is empty by another's fee, and the rent goes the way of the purses. The next network pays for them again.
    let empty = l1.balance(&authority.pubkey().to_bytes()).unwrap();
    l1.send(&[transfer(&authority.pubkey(), &funder.pubkey(), empty - 5_000)], &[&authority], UNITS).unwrap();
    assert_eq!(l1.balance(&authority.pubkey().to_bytes()).unwrap(), 0);
    let to = Pubkey::new_from_array([0x5E; 32]);
    let over = |execute| {
        let o = crate::sweep::Options { dir: dir.clone(), to, execute, although_the_vault_owes: true, although_nodes_answer: false, rpc_url: None };
        let mut said = String::new();
        crate::sweep::sweep(&l1, &o, &[], &mut |line| said += &(line + "\n")).unwrap_or_else(|e| panic!("{e}\n{said}"));
        said
    };
    let looked = over(false);
    assert!(looked.matches("come back when it is closed").count() == 9 && !looked.contains("closed ") && sealed(&bill()) == 0, "{looked}");
    let said = over(true);
    println!("{said}");
    assert_eq!(said.lines().filter(|s| s.starts_with("closed ")).count(), 9, "three circuits, and the keys and rows of a batch's proof, of a root's and of a closing's: {said}");
    assert_eq!((l1.circuits_there(&m).unwrap().len(), sealed(&bill())), (0, sealed(&first)));
    assert!(l1.balance(&to.to_bytes()).unwrap() > sealed(&first), "{said}");
    assert!(!over(false).contains("come back when it is closed"));
}

/// A second network of the same programs and sealer finds what the first one's sealer sealed: it is on no bill of its own, nobody can take it away, and who sealed some other bytes at an address where a
/// circuit is looked for has made nothing that a network would go by.
#[test]
fn a_second_network_goes_by_what_the_first_one_sealed() {
    let tmp = tempfile::tempdir().unwrap();
    let (sealer, funder) = (Arc::new(Keypair::new()), Keypair::new());
    let made = |name: &str, sealer: &Pubkey, like: Option<&NetworkManifest>| {
        let dir = tmp.path().join(name);
        let id = |f: fn(&NetworkManifest) -> [u8; 32]| like.map(f);
        let o = KeygenOptions {
            max_seqs: 2, max_rounds: 1, ticket_bits: 1, execution: L1ExecutionKind::in_room("open"), custody: false, sealer: Some(sealer.to_bytes()),
            program_id: id(|m| m.program_id().unwrap()), exit_verifier: id(|m| decode_hex_exact("", &m.genesis_pool.as_ref().unwrap().exit_verifier_hex).unwrap()),
            ..KeygenOptions::new(dir.clone())
        };
        (generate_cluster_configs(&o).unwrap().manifest, dir)
    };
    let (a, of_a) = made("a", &sealer.pubkey(), None);
    let verifier = decode_hex_exact("", &a.genesis_pool.as_ref().unwrap().exit_verifier_hex).unwrap();
    let rpc = Arc::new(LiteSvmRpc::new(&a.program_id().unwrap(), &so("SOLANA_SQUARED_SBF_SO")).unwrap());
    rpc.add_program(&verifier, &so("DSIG_SOLANA_SBF_SO")).unwrap();
    let client = |m: &NetworkManifest, dir: &Path| {
        let key = |k: &str| Some(Arc::new(load_solana_keypair(dir.join("keys").join(k)).unwrap()));
        InMemoryLiteSvmL1::new(rpc.clone(), m, key("payer.key"), key("operator.key")).unwrap()
    };
    let sealed = |b: &Bill| b.purses.iter().flat_map(|p| &p.parts).filter(|p| p.what.contains("sealed")).map(|p| p.lamports).sum::<u64>();

    let l = client(&a, &of_a);
    let first = Bill::of(&l, &a, &of_a, Some(&sealer), 0, 0).unwrap();
    println!("{first}");
    // To the lamport, where nothing is interrupted.
    rpc.airdrop(&funder.pubkey().to_bytes(), first.lacks().unwrap()).unwrap();
    open(&l, &a, &of_a, &funder, Some(sealer.clone()), true, 0, 0, crate::bill::PRODUCER_HOURS).unwrap();
    let left = l.balance(&sealer.pubkey().to_bytes()).unwrap();

    let (b, of_b) = made("b", &sealer.pubkey(), Some(&a));
    let l = client(&b, &of_b);
    let second = Bill::of(&l, &b, &of_b, None, 0, 0).unwrap();
    println!("{second}");
    assert!(sealed(&first) > 0 && sealed(&second) == 0);
    assert_eq!((second.sealed.len(), second.sealed.iter().filter(|s| s.2.is_some()).count()), (3, 0), "all there, and closed by nobody");
    rpc.airdrop(&funder.pubkey().to_bytes(), second.lacks().unwrap()).unwrap();
    open(&l, &b, &of_b, &funder, None, false, 0, 0, crate::bill::PRODUCER_HOURS).unwrap();
    assert_eq!(l.balance(&sealer.pubkey().to_bytes()).unwrap(), left, "the sealer paid nothing for the second");
    let close = |at: Pubkey, k: &Arc<Keypair>, l: &InMemoryLiteSvmL1| {
        let ix = Instruction { program_id: Pubkey::new_from_array(verifier), accounts: vec![AccountMeta::new(k.pubkey(), true), AccountMeta::new(at, false)], data: vec![wire::OP_CLOSE_VK] };
        l.send(&[ix], &[k], UNITS)
    };
    close(second.sealed[0].1, &sealer, &l).unwrap_err();

    // Somebody froze the circuit of a clearing at the address where one looks for that of a spend.
    let liar = Arc::new(Keypair::new());
    rpc.airdrop(&liar.pubkey().to_bytes(), 1_000_000_000_000).unwrap();
    let (c, of_c) = made("c", &liar.pubkey(), Some(&a));
    let theirs = VaultClient::new(rpc.clone(), &c, Some(liar.clone()), None).unwrap();
    let (spend, clear) = (l1_spend_key(), l1_clear_key());
    assert!(theirs.seal_circuit(&verifier, clear.0, &spend.1).unwrap_err().contains("another digest"));
    let at = Pubkey::find_program_address(&[wire::VK_SEED, liar.pubkey().as_ref(), &spend.1], &Pubkey::new_from_array(verifier)).0;
    assert_eq!(theirs.account(&at).unwrap().unwrap().data[wire::VK_PHASE], wire::PHASE_FROZEN);
    let l = client(&c, &of_c);
    assert!(l.circuit_at(&verifier, &spend.1).unwrap().is_none());
    // What a sealer that kept nothing has sealed is there until it closes it, and then the network's bill has it again.
    let good = theirs.seal_circuit(&verifier, clear.0, &clear.1).unwrap();
    let there = || Bill::of(&l, &c, &of_c, None, 0, 0).unwrap().sealed;
    assert_eq!(there(), [("a clearing", good, Some(liar.pubkey()))]);
    close(good, &liar, &l).unwrap();
    assert_eq!(there(), []);
}

/// The funder is asked for what is lent for the sealing only as far as the keys that are paid after it do not take as much.
#[test]
fn what_is_lent_for_the_sealing_is_asked_for_once() {
    let purse = |lamports, lent, has| crate::bill::Purse { whose: String::new(), to: Pubkey::default(), has, parts: vec![crate::bill::Part { what: String::new(), lamports, back: "" }], lent };
    let takes = |purses| Bill { programs: vec![], purses, sealed: vec![], megabyte: 0 }.takes().unwrap();
    let fees = crate::bill::FEES;
    assert_eq!(takes(vec![purse(100, 30, 0), purse(50, 0, 0)]), (fees + 120, 0));
    assert_eq!(takes(vec![purse(100, 30, 0), purse(20, 0, 0)]), (fees + 90, 10));
    assert_eq!(takes(vec![purse(100, 30, 90), purse(20, 0, 25)]), (fees, 10));
}

/// An account as the slab verifier's program leaves one that `by` sealed over `payload`, before its source goes.
fn sealed_whole(by: &Pubkey, payload: &[u8], digest: &[u8; 32]) -> Vec<u8> {
    let len = (payload.len() as u32).to_le_bytes();
    [&wire::VK_MAGIC[..], by.as_ref(), digest, &[wire::PHASE_FROZEN, 0, 0, 0], &len, &len, payload].concat()
}

/// A sealing that stopped after a circuit was frozen and before its source went goes on there: the rent comes back, and nothing is kept for good that still has its source. An account counts for the
/// program that it is of, and for no other.
#[test]
fn a_circuit_that_was_left_whole_is_slimmed_before_it_is_kept() {
    let tmp = tempfile::tempdir().unwrap();
    let sealer = Arc::new(Keypair::new());
    let o = KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, execution: L1ExecutionKind::in_room("open"), custody: false, sealer: Some(sealer.pubkey().to_bytes()), ..KeygenOptions::new(tmp.path().join("net")) };
    let m = generate_cluster_configs(&o).unwrap().manifest;
    let verifier = decode_hex_exact("", &m.genesis_pool.as_ref().unwrap().exit_verifier_hex).unwrap();
    let rpc = Arc::new(LiteSvmRpc::new(&m.program_id().unwrap(), &so("SOLANA_SQUARED_SBF_SO")).unwrap());
    let (program, another) = (so("DSIG_SOLANA_SBF_SO"), [77; 32]);
    for at in [verifier, another] {
        rpc.add_program(&at, &program).unwrap();
    }
    rpc.airdrop(&sealer.pubkey().to_bytes(), 1_000_000_000).unwrap();
    let client = || VaultClient::new(rpc.clone(), &m, Some(sealer.clone()), None).unwrap();
    let address = |of: &[u8; 32], digest: &[u8; 32]| Pubkey::find_program_address(&[wire::VK_SEED, sealer.pubkey().as_ref(), digest], &Pubkey::new_from_array(*of)).0;
    let circuits = [l1_spend_key(), l1_clear_key(), l1_flow_key()];
    let l = client();

    // What is no key that this program froze under the digest is none, whatever else is right about it.
    let (spend, digest) = circuits[0];
    let (at, whole) = (address(&verifier, &digest), sealed_whole(&sealer.pubkey(), spend, &digest));
    let with = |i: usize, b: u8| { let mut w = whole.clone(); w[i] = b; w };
    let looks = |owner: &[u8; 32], data: Vec<u8>| { rpc.put(&at.to_bytes(), owner, data).unwrap(); l.circuit_at(&verifier, &digest).unwrap().is_some() };
    assert!(looks(&verifier, whole.clone()));
    assert!(!looks(&another, whole.clone()) && !looks(&m.program_id().unwrap(), whole.clone()) && !looks(&[0; 32], whole.clone()));
    assert!((0..=6).filter(|p| *p != wire::PHASE_FROZEN).all(|p| !looks(&verifier, with(wire::VK_PHASE, p))));
    assert!(!looks(&verifier, with(0, b'P')) && !looks(&verifier, with(wire::VK_DIGEST + 31, digest[31] ^ 1)) && !looks(&verifier, whole[..wire::VK_HEADER_BYTES - 1].to_vec()));

    for (k, d) in circuits {
        rpc.put(&address(&verifier, &d).to_bytes(), &verifier, sealed_whole(&sealer.pubkey(), k, &d)).unwrap();
    }
    let had = l.balance(&sealer.pubkey().to_bytes()).unwrap();
    client().seal_circuits(&m, true).unwrap();
    let mut back = 0;
    for (k, d) in circuits {
        let at = address(&verifier, &d);
        let a = l.account(&at).unwrap().unwrap();
        assert!(a.data.len() < wire::VK_HEADER_BYTES + k.len(), "{at} has its source for good");
        assert_eq!(a.data[wire::VK_WRITER..wire::VK_DIGEST], at.to_bytes(), "{at} is not kept");
        assert_eq!(a.lamports, rpc.rent_exempt_minimum(a.data.len()).unwrap());
        back += rpc.rent_exempt_minimum(wire::VK_HEADER_BYTES + k.len()).unwrap() - a.lamports;
    }
    assert!(l.balance(&sealer.pubkey().to_bytes()).unwrap() > had + back - 1_000_000);

    // One client that asks for the same circuit of two programs has an account of each.
    rpc.put(&address(&another, &digest).to_bytes(), &another, sealed_whole(&sealer.pubkey(), spend, &digest)).unwrap();
    assert_eq!([verifier, another].map(|p| l.seal_circuit(&p, spend, &digest).unwrap()), [verifier, another].map(|p| address(&p, &digest)));
}

/// What was lent for the sealing is waited for, and what does not come is said with both sums.
#[test]
fn what_was_lent_is_waited_for() {
    let looks = std::cell::Cell::new(0);
    let has = |all: u64, after: u32| {
        looks.set(0);
        come_home(10, std::time::Duration::ZERO, || {
            looks.set(looks.get() + 1);
            Ok(if looks.get() > after { all } else { 3 })
        })
    };
    assert!(has(10, 0).is_ok() && looks.get() == 1);
    assert!(has(11, 4).is_ok() && looks.get() == 5);
    let e = has(9, 4).unwrap_err();
    assert!(e.contains("10 lamports were lent to it and it has 9"), "{e}");
}
