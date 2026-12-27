// SPDX-License-Identifier: AGPL-3.0-or-later
//! Frozen-vault bearer-rights quote ownership checks (`solana-squared-sbf` `rights::read`, shared
//! by `rights::REDEEM` and `rights::CLOSE`): a `QUOTE_SEED` run account binds both its vault
//! address (`[8..40]`) and its payer (`[40..72]`), so neither a quote from another vault nor a
//! quote opened by another payer may be closed (via `CLOSE -> rights::read`) or redeemed.

use dsig_solana_wire::wind_out::rights::{CLOSE, QUOTE_SEED};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const PROGRAM: Address = Address::new_from_array([0xAA; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
/// Exact quote run account byte length (`QUOTE_SEED[8] + vault[32] + payer[32] + 3 * [u64; 4]` = 168).
const QUOTE_RUN_LEN: usize = 8 + 32 + 32 + 3 * 32;
/// Standard single-signature transaction fee in LiteSVM.
const SINGLE_SIG_FEE: u64 = 5_000;

struct Fixture {
    svm: LiteSVM,
    payer_a: Keypair,
    payer_b: Keypair,
    vault_a: Address,
    vault_b: Address,
    run: Address,
    run_lamports: u64,
}

fn setup() -> Fixture {
    let so = std::env::var("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|_| {
        format!(
            "{}/../solana-squared-sbf/target/deploy/solana_squared_sbf.so",
            env!("CARGO_MANIFEST_DIR")
        )
    });
    let mut svm = LiteSVM::new()
        .with_builtins()
        .with_precompiles()
        .with_sigverify(true);
    svm.add_program(PROGRAM, &std::fs::read(&so).unwrap_or_else(|e| panic!("{so}: {e}")))
        .unwrap();

    let payer_a = Keypair::new_from_array([11; 32]);
    let payer_b = Keypair::new_from_array([22; 32]);
    let vault_a = Address::new_from_array([0x31; 32]);
    let vault_b = Address::new_from_array([0x32; 32]);
    let run = Address::new_from_array([0x44; 32]);
    let run_lamports = 2_500_000u64;

    for kp in [&payer_a, &payer_b] {
        svm.set_account(
            kp.pubkey(),
            Account {
                lamports: 10_000_000_000,
                data: vec![],
                owner: SYSTEM,
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .unwrap();
    }
    let mut data = vec![0u8; QUOTE_RUN_LEN];
    data[..8].copy_from_slice(QUOTE_SEED);
    data[8..40].copy_from_slice(vault_a.as_ref());
    data[40..72].copy_from_slice(payer_a.pubkey().as_ref());
    svm.set_account(
        run,
        Account {
            lamports: run_lamports,
            data,
            owner: PROGRAM,
            executable: false,
            rent_epoch: u64::MAX,
        },
    )
    .unwrap();
    Fixture { svm, payer_a, payer_b, vault_a, vault_b, run, run_lamports }
}

fn send_close(
    svm: &mut LiteSVM,
    payer: &Keypair,
    vault: Address,
    run: Address,
) -> Result<(), String> {
    let ix = Instruction {
        program_id: PROGRAM,
        accounts: vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(vault, false),
            AccountMeta::new(run, false),
        ],
        data: vec![CLOSE],
    };
    let tx = Transaction::new_signed_with_payer(
        &[ix],
        Some(&payer.pubkey()),
        &[payer],
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{e:?}"))
}

fn assert_closed_to_payer(f: &Fixture, payer_before: u64) {
    let closed = f.svm.get_account(&f.run);
    assert!(
        closed.as_ref().is_none_or(|a| a.lamports == 0 && a.data.is_empty()),
        "closed quote run must have zero lamports and cleared data: {closed:?}"
    );
    assert_eq!(
        f.svm.get_balance(&f.payer_a.pubkey()).unwrap(),
        payer_before + f.run_lamports - SINGLE_SIG_FEE,
        "payer must receive the exact quote run rent minus the single-signature fee"
    );
}

/// `rights::read` (via `CLOSE`) must refuse a quote account whose embedded vault (`[8..40]`)
/// differs from the vault account passed in the transaction (`MissingRequiredSignature` / `DENIED`),
/// while accepting the exact same quote account when the bound vault matches.
#[test]
fn rights_close_refuses_quote_bound_to_another_vault() {
    let mut f = setup();
    let err = send_close(&mut f.svm, &f.payer_a, f.vault_b, f.run)
        .expect_err("rights::CLOSE must refuse a quote bound to a different vault");
    assert!(
        err.contains("MissingRequiredSignature"),
        "wrong-vault quote must fail with DENIED (MissingRequiredSignature), got: {err}"
    );
    assert_eq!(f.svm.get_account(&f.run).unwrap().lamports, f.run_lamports);

    // Positive control: changing only the vault account to the bound `vault_a` succeeds.
    let before = f.svm.get_balance(&f.payer_a.pubkey()).unwrap();
    send_close(&mut f.svm, &f.payer_a, f.vault_a, f.run).unwrap();
    assert_closed_to_payer(&f, before);
}

/// `rights::read` (via `CLOSE`) must refuse a quote account whose embedded payer (`[40..72]`)
/// differs from the signing payer in the transaction (`MissingRequiredSignature` / `DENIED`),
/// while accepting the exact same quote account when signed by the bound payer.
#[test]
fn rights_close_refuses_quote_bound_to_another_payer() {
    let mut f = setup();
    let err = send_close(&mut f.svm, &f.payer_b, f.vault_a, f.run)
        .expect_err("rights::CLOSE must refuse a quote bound to a different payer");
    assert!(
        err.contains("MissingRequiredSignature"),
        "wrong-payer quote must fail with DENIED (MissingRequiredSignature), got: {err}"
    );
    assert_eq!(f.svm.get_account(&f.run).unwrap().lamports, f.run_lamports);

    // Positive control: changing only the signing payer to the bound `payer_a` succeeds.
    let before = f.svm.get_balance(&f.payer_a.pubkey()).unwrap();
    send_close(&mut f.svm, &f.payer_a, f.vault_a, f.run).unwrap();
    assert_closed_to_payer(&f, before);
}
