// SPDX-License-Identifier: AGPL-3.0-or-later
//! An ETH → SOL order of a SolanaSquared vault: what a solver checks and signs, and the payer's book.
//!
//! `the_program_takes_what_the_solver_signs` runs `solana_squared_sbf.so` (`SOLANA_SQUARED_SBF_SO`, or the crate's `target/deploy`).
//! What the program refuses is `panzk-zkvm`'s `solana_squared_e2e`.
use dreggference_sdk::{
    dreggfi_router::ChainDomain,
    payment_intent::{
        solver::{fill_debit, Liquidity, SolverPolicy},
        EscrowRead, Error,
    },
    pool_tab::build_zk_tx_v1,
    vault_order::{Invoice, OrderVault, Outcome, EXPIRED, FILLED, INVOICE},
};
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use dsig_solana_wire::{
    bridge_vault::{DEPOSIT_LEN, D_BACK, D_PAYER, VAULT_SEED, VAULT_SPACE, V_DEPOSITED, V_DEPOSITS, V_FROZEN},
    keccak::HostKeccak256,
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_keypair::Keypair;
use solana_signer::{null_signer::NullSigner, Signer};

#[path = "support/intent_fixture.rs"]
mod intent_fixture;
#[path = "support/named_fixture.rs"]
mod named_fixture;
#[path = "support/capability_directory.rs"]
mod routes;

fn vault() -> OrderVault {
    OrderVault {
        program: Address::new_from_array([31; 32]),
        genesis: [4; 32],
        vault: Address::new_from_array([32; 32]),
    }
}

const GROSS: u64 = 5_000_000;
const EXPIRY: u64 = 1_000;
const PAYOUT: [u8; 20] = [22; 20];

fn order() -> (Terms, [u8; INVOICE]) {
    let mut to = [0; 50];
    to[..32].fill(9);
    let scope = vault().scope();
    let invoice = Invoice { scope, amount: GROSS, to, back: [10; 32] };
    let pin = invoice.pin(&HostKeccak256);
    let terms = Terms {
        origin_chain_scope: policy().origin.pool_scope(),
        target_chain_scope: scope,
        origin_nullifier: [1; 32],
        sell_asset: [0; 32],
        sell_amount: 1_000_007,
        buy_asset: [0; 32],
        min_buy_amount: GROSS.into(),
        receive_precommit: pin,
        owner_root: [[0; 12].as_slice(), &[7; 20]].concat().try_into().unwrap(),
        target_proceeds_cm: pin,
        expiry_timestamp: EXPIRY,
        drglink_bus_commit48: [10; 48],
        nonce: [11; 32],
    };
    (terms, invoice.encode())
}

fn policy() -> SolverPolicy {
    SolverPolicy {
        origin: ChainDomain::Evm { chain_id: 31337, vault_address: [5; 20], pool_id: [6; 32] },
        payout: PAYOUT,
        principal_wei: 1_000_000,
        fee_wei: 7,
        deposit_lamports: GROSS,
        max_debit_lamports: GROSS + 10_000_000,
    }
}

fn funded(t: &Terms) -> EscrowRead {
    let mut word = [0; 32];
    word[31] = 1;
    EscrowRead { origin: policy().origin, intent: t.intent_id(), word }
}

fn bank(payer: Address) -> Liquidity {
    Liquidity { payer, balance: 1_000_000_000, deposit: 3, outcome_exists: false, timestamp: EXPIRY, fee: 5_000 }
}

fn rent(len: usize) -> u64 {
    (len as u64 + 128) * 6960
}

#[test]
fn a_solver_signs_only_the_fill_it_agreed_to_fund() {
    let (terms, invoice) = order();
    let solver = Keypair::new();
    let good = (policy(), funded(&terms), bank(solver.pubkey()));
    routes::with_backup_route(&terms, 7, 100, PAYOUT, |route| {
        let admit = |(p, f, b): (SolverPolicy, EscrowRead, Liquidity)| p.admit(route, vault(), &invoice, f, b, rent);
        let (p, f, b) = good;
        let debit = admit(good).unwrap().debit_lamports();
        assert_eq!(debit, GROSS + rent(Outcome::LEN) + rent(DEPOSIT_LEN) + 5_000);
        assert_eq!(fill_debit(GROSS, 5_000, rent).unwrap(), debit);

        let mut elsewhere = f;
        elsewhere.intent[0] ^= 1;
        assert!(matches!(admit((p, elsewhere, b)), Err(Error::WrongOrigin)));
        let other = ChainDomain::Evm { chain_id: 1, vault_address: [5; 20], pool_id: [6; 32] };
        for (p, f) in [
            (SolverPolicy { origin: other, ..p }, f),
            (p, EscrowRead { origin: other, ..f }),
            (SolverPolicy { origin: other, ..p }, EscrowRead { origin: other, ..f }),
        ] {
            assert!(matches!(admit((p, f, b)), Err(Error::WrongOrigin)));
        }
        // Not funded, closed, or no word of an order.
        for (at, n) in [(31, 0), (31, 2), (31, 3), (0, 1)] {
            let mut f = f;
            f.word[at] = n;
            assert!(matches!(admit((p, f, b)), Err(Error::WrongEscrow)));
        }
        assert!(matches!(admit((SolverPolicy { payout: [1; 20], ..p }, f, b)), Err(Error::WrongRoute)));
        for p in [
            SolverPolicy { principal_wei: p.principal_wei - 1, ..p },
            SolverPolicy { deposit_lamports: GROSS + 1, ..p },
            SolverPolicy { max_debit_lamports: debit - 1, ..p },
        ] {
            assert!(matches!(admit((p, f, b)), Err(Error::OverBudget)));
        }
        assert!(matches!(admit((p, f, Liquidity { balance: debit - 1, ..b })), Err(Error::OverBudget)));
        assert!(matches!(admit((p, f, Liquidity { outcome_exists: true, ..b })), Err(Error::Conflict)));
        assert!(matches!(admit((p, f, Liquidity { timestamp: EXPIRY + 1, ..b })), Err(Error::OutsideWindow)));
        let mut wrong = invoice;
        wrong[98] ^= 1;
        assert!(matches!(p.admit(route, vault(), &wrong, f, b, rent), Err(Error::WrongInvoice)));

        let hash = Default::default();
        assert!(admit(good).unwrap().sign(&Keypair::new(), hash).is_err());
        assert!(admit(good).unwrap().sign(&NullSigner::new(&solver.pubkey()), hash).is_err());
        assert!(admit(good).unwrap().sign(&solver, hash).is_ok());
    });
}

#[test]
fn a_vaults_next_deposit_is_of_its_own_account() {
    let v = vault();
    let mut data = vec![0; VAULT_SPACE];
    data[..8].copy_from_slice(VAULT_SEED);
    data[V_DEPOSITS] = 3;
    assert_eq!(v.next_deposit(v.program, &data), Some(3));
    assert_eq!(v.next_deposit(v.vault, &data), None);
    assert_eq!(v.next_deposit(v.program, &data[1..]), None);
    data[V_FROZEN] = 1;
    assert_eq!(v.next_deposit(v.program, &data), None);
}

#[test]
fn the_program_takes_what_the_solver_signs() {
    let v = vault();
    let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").map_or_else(
        || concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so").into(),
        std::path::PathBuf::from,
    );
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(v.program, so).unwrap();
    // An open vault with three deposits in its ledger.
    let mut data = vec![0; VAULT_SPACE];
    data[..8].copy_from_slice(VAULT_SEED);
    data[V_DEPOSITS] = 3;
    let lamports = vm.minimum_balance_for_rent_exemption(VAULT_SPACE);
    vm.set_account(v.vault, Account { lamports, data, owner: v.program, ..Default::default() }).unwrap();
    let (solver, anybody) = (Keypair::new(), Keypair::new());
    for k in [&solver, &anybody] {
        vm.airdrop(&k.pubkey(), 1_000_000_000).unwrap();
    }
    let at = |vm: &mut LiteSVM, t: u64| {
        let mut clock = vm.get_sysvar::<Clock>();
        clock.unix_timestamp = t as i64;
        vm.set_sysvar(&clock);
    };
    let read = |vm: &LiteSVM, t: &Terms| v.read_outcome(t, |k| vm.get_account(&k).map(|a| (a.owner, a.data)));

    let (terms, invoice) = order();
    at(&mut vm, EXPIRY);
    let account = vm.get_account(&v.vault).unwrap();
    let live = Liquidity {
        balance: vm.get_balance(&solver.pubkey()).unwrap(),
        deposit: v.next_deposit(account.owner, &account.data).unwrap(),
        ..bank(solver.pubkey())
    };
    let fill = routes::with_backup_route(&terms, 7, 100, PAYOUT, |route| {
        policy()
            .admit(route, v, &invoice, funded(&terms), live, |n| vm.minimum_balance_for_rent_exemption(n))
            .unwrap()
    });
    let debit = fill.debit_lamports();
    let tx = fill.sign(&solver, vm.latest_blockhash()).unwrap();
    vm.send_transaction(tx).unwrap();
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(1_000_000_000 - debit));
    assert_eq!(vm.get_balance(&v.vault), Some(lamports + GROSS));
    let filled = Outcome {
        intent_id: terms.intent_id(),
        kind: FILLED,
        timestamp: EXPIRY,
        payer: solver.pubkey().to_bytes(),
        payee: PAYOUT,
    };
    assert_eq!(read(&vm, &terms), Some(filled));
    let after = vm.get_account(&v.vault).unwrap().data;
    assert_eq!((after[V_DEPOSITS], after[V_DEPOSITED..V_DEPOSITED + 8].to_vec()), (4, GROSS.to_le_bytes().to_vec()));
    let deposit = vm.get_account(&v.deposit_record(3)).unwrap().data;
    assert_eq!(deposit[D_BACK..D_PAYER], [10; 32]);

    // Another order for the same invoice, which nobody filled.
    let late = Terms { nonce: [12; 32], ..terms };
    let expire = v.expire_order(anybody.pubkey(), &late).unwrap();
    let mut send = |vm: &mut LiteSVM| {
        vm.expire_blockhash();
        let tx = build_zk_tx_v1(&[expire.clone()], &anybody.pubkey(), &[&anybody], vm.latest_blockhash(), Some(400_000)).unwrap();
        vm.send_transaction(tx).is_ok()
    };
    assert!(!send(&mut vm), "not before its time is over");
    at(&mut vm, EXPIRY + 1);
    assert!(send(&mut vm));
    assert_eq!(read(&vm, &late).unwrap().kind, EXPIRED);
    assert_eq!(read(&vm, &terms), Some(filled));
}
