// SPDX-License-Identifier: AGPL-3.0-or-later
//! Starting funds on Solana. Only the wallet can bring them into the ledger.

use super::*;
use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use solana_signer::Signer as _;
use solana_squared_node::l1::{L1Adapter as _, L1Rpc as _, associated_token_address};
use solana_system_interface::instruction::{create_account, transfer};

const TOKEN: Pubkey = Pubkey::new_from_array(SPL_TOKEN_PROGRAM_ID);
const ASSOCIATED: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

pub(super) fn ata(mint: &SigningKey, who: Pubkey) -> Pubkey {
    Pubkey::new_from_array(associated_token_address(&who.to_bytes(), &addr(mint)))
}

/// Transfer SOL, issue the whole supply of a fresh mint into the wallet's associated account,
/// and retire the mint authority in the same transaction. Nobody can mint the balance we expect back.
pub(super) fn fund(n: &Net, mint: &SigningKey, who: Pubkey) -> Pubkey {
    const LAMPORTS: u64 = 25_000_000_000;
    const AMOUNT: u64 = 13_000_000;
    let to = ata(mint, who);
    let key = Keypair::new_from_array(mint.to_bytes());
    let payer = Keypair::new_from_array(n.key("payer.key").to_bytes());
    let (mint, me) = (key.pubkey(), payer.pubkey());
    let before = n.l1.balance(&who.to_bytes()).unwrap();
    assert!(n.l1.rpc.accounts(&[mint, to]).unwrap().iter().all(Option::is_none));
    let rent = n.l1.rpc.rent_exempt_minimum(82).unwrap();
    let authority = AccountMeta::new_readonly(me, true);
    let token = |accounts, data| L1Instruction { program_id: TOKEN, accounts, data };
    let instructions = [
        transfer(&me, &who, LAMPORTS),
        create_account(&me, &mint, rent, 82, &TOKEN),
        // InitializeMint2, six decimals and no freeze authority.
        token(vec![writes(mint)], [&[20, 6][..], me.as_ref(), &[0]].concat()),
        L1Instruction {
            program_id: ASSOCIATED,
            accounts: vec![AccountMeta::new(me, true), writes(to), reads(who), reads(mint), reads(Pubkey::new_from_array(SYSTEM)), reads(TOKEN)],
            data: vec![1],
        },
        // MintTo and SetAuthority(MintTokens, None).
        token(vec![writes(mint), writes(to), authority.clone()], [&[7][..], &AMOUNT.to_le_bytes()].concat()),
        token(vec![writes(mint), authority], vec![6, 0, 0]),
    ];
    n.on_l1(&instructions, &[&payer, &key]).expect("issue the local SPL token");
    assert_eq!(n.l1.balance(&who.to_bytes()).unwrap() - before, LAMPORTS);
    let accounts = n.l1.rpc.accounts(&[mint, to]).unwrap();
    let [Some(issued), Some(held)] = accounts.as_slice() else { panic!("missing mint or wallet token account") };
    assert_eq!((issued.owner, held.owner), (SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_PROGRAM_ID));
    assert_eq!(&issued.data[..4], &[0; 4]);
    assert_eq!(&issued.data[36..44], &AMOUNT.to_le_bytes());
    assert_eq!(&issued.data[44..46], &[6, 1]);
    assert_eq!(&held.data[..32], mint.as_ref());
    assert_eq!(&held.data[32..64], who.as_ref());
    assert_eq!(&held.data[64..72], &AMOUNT.to_le_bytes());
    to
}
