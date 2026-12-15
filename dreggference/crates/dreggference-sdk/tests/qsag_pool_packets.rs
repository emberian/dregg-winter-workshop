// SPDX-License-Identifier: AGPL-3.0-or-later
//! A treasury spend alone and a treasury-funded pool deposit have different packet costs.
//! This measures transport only. The full-system pool_atomic test covers program execution.

use dreggference_sdk::{
    anon_pool_pda, anon_pool_vault_pda, instructions_sysvar_address, ix_compute_unit_limit,
    ix_deposit_anon_pool_leaf_qsag_1tx, ix_qsag_spend_atomic_1tx,
    pool_tab::{build_zk_tx_auto, SOLANA_LEGACY_TX_MAX_BYTES, SOLANA_V1_TX_MAX_BYTES},
};
use dreggference_wire::anon_pool::{
    QSAG_CAT1_SIG_BYTES, QSAG_EV80_SIG_BYTES, QSAG_PROFILE_CAT1_1TX, QSAG_PROFILE_EV80_1TX,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_message::{v0, AddressLookupTableAccount, Hash, Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

fn signed_bytes(tx: VersionedTransaction) -> usize {
    assert_eq!(tx.signatures.len(), 1);
    // Legacy and v0 have a one-byte shortvec count for one signature.
    // V1 omits the count and appends the fixed-size signatures after the message.
    let count = usize::from(!matches!(tx.message, VersionedMessage::V1(_)));
    count + tx.signatures[0].as_ref().len() + tx.message.serialize().len()
}

#[test]
fn qsag_pool_funding_packet_budgets() {
    let payer = Keypair::new();
    let (pool_id, leaf) = ([1; 32], [2; 32]);
    let program = Address::new_from_array([3; 32]);
    let treasury = Address::new_from_array([4; 32]);
    let vault = Address::new_from_array([5; 32]);
    let pool_vault = anon_pool_vault_pda(&program, &pool_id).0;
    let deposit = ix_deposit_anon_pool_leaf_qsag_1tx(&program, &pool_id, &treasury, &vault, leaf);
    // Model one pre-existing lookup table with every eligible non-program account.
    let lut = AddressLookupTableAccount {
        key: Address::new_from_array([6; 32]),
        addresses: vec![
            vault,
            pool_vault,
            anon_pool_pda(&program, &pool_id).0,
            instructions_sysvar_address(),
        ],
    };
    let hash = Hash::default();
    let cu = 1_400_000;
    for (profile, sig_len, legacy_bytes) in [
        (QSAG_PROFILE_EV80_1TX, QSAG_EV80_SIG_BYTES, 1_316),
        (QSAG_PROFILE_CAT1_1TX, QSAG_CAT1_SIG_BYTES, 1_144),
    ] {
        // A size-equivalent signature payload. No treasury authorization is asserted.
        let spend = ix_qsag_spend_atomic_1tx(
            &treasury,
            &vault,
            &pool_vault,
            profile,
            &pool_id,
            &leaf,
            2_000_000,
            &vec![0; sig_len],
        )
        .unwrap();
        let pair = [spend, deposit.clone()];
        let with_limit = [ix_compute_unit_limit(cu), pair[0].clone(), pair[1].clone()];
        for (ixs, extra) in [(&pair[..], 0), (&with_limit[..], 40)] {
            let legacy = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &hash);
            let tx =
                VersionedTransaction::try_new(VersionedMessage::Legacy(legacy), &[&payer]).unwrap();
            let size = signed_bytes(tx);
            assert_eq!(size, legacy_bytes + extra);
            assert_eq!(
                size <= SOLANA_LEGACY_TX_MAX_BYTES,
                profile == QSAG_PROFILE_CAT1_1TX
            );

            let v0 =
                v0::Message::try_compile(&payer.pubkey(), ixs, std::slice::from_ref(&lut), hash)
                    .unwrap();
            let tx = VersionedTransaction::try_new(VersionedMessage::V0(v0), &[&payer]).unwrap();
            let size = signed_bytes(tx);
            assert_eq!(size, legacy_bytes - 88 + extra);
            assert_eq!(
                size <= SOLANA_LEGACY_TX_MAX_BYTES,
                profile == QSAG_PROFILE_CAT1_1TX || extra == 0
            );
        }
        // Where supported, v1 carries the compute limit inline.
        let tx = build_zk_tx_auto(&pair, &payer.pubkey(), &[&payer], hash, Some(cu)).unwrap();
        assert!(matches!(tx.message, VersionedMessage::V1(_)));
        let size = signed_bytes(tx);
        assert_eq!(size, legacy_bytes + 13);
        assert!(size <= SOLANA_V1_TX_MAX_BYTES);
    }
}
