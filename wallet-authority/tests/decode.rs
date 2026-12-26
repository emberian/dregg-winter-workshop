// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the decoders read, and what they refuse to read.

mod common;

use common::*;
use wallet_authority::decode_evm::{Permit2Single, PermitDomain, TokenPermit, permit2_separator};
use wallet_authority::{Asset, Party, Payload, Refusal, SemanticEffect as E};

fn unhex<const N: usize>(s: &str) -> [u8; N] {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

fn read(p: &Payload) -> Result<Vec<E>, Refusal> {
    p.decode(&charter(&[], &[], &[]), &limits(), 1_000)
}

#[test]
fn a_solana_message_is_read_whole_or_not_at_all() {
    let fee = E::Fee { asset: Asset::Sol, amount: 5_000 };
    let one = |ix| read(&solana(&[ix], USER));
    let dst = Party::Solana(SHOP);
    let usdc = Asset::Spl(USDC);
    assert_eq!(one(sol_transfer(WALLET, SHOP, 7)).unwrap(), [fee.clone(), E::Transfer { asset: Asset::Sol, to: dst, amount: 7 }]);
    assert_eq!(
        one(token_ix(12, 9, &[WALLET_USDC, USDC, SHOP, WALLET], Some(6))).unwrap()[1],
        E::Transfer { asset: usdc, to: dst, amount: 9 }
    );
    // The unchecked form names no mint: it is the listed account's.
    assert_eq!(one(token_ix(3, 9, &[WALLET_USDC, SHOP, WALLET], None)).unwrap()[1], E::Transfer { asset: usdc, to: dst, amount: 9 });
    let grant = E::Approve { asset: usdc, source: Party::Solana(WALLET_USDC), spender: dst, amount: 9, redeemable_until: 0 };
    assert_eq!(one(token_ix(4, 9, &[WALLET_USDC, SHOP, WALLET], None)).unwrap()[1], grant);
    assert_eq!(one(token_ix(13, 9, &[WALLET_USDC, USDC, SHOP, WALLET], Some(6))).unwrap()[1], grant);

    let refused = |ix| one(ix).unwrap_err();
    // A thief pays the fee and asks for the wallet's; or the instruction is for somebody else's account.
    assert_eq!(refused(sol_transfer(SHOP, WALLET, 7)), Refusal::Foreign);
    assert_eq!(refused(token_ix(3, 9, &[SHOP_USDC, WALLET_USDC, SHOP], None)), Refusal::Foreign);
    // The wallet's authority over an account nobody listed: it may hold anything.
    assert_eq!(refused(token_ix(3, 9, &[[77; 32], SHOP, WALLET], None)), Refusal::Foreign);
    // Assign, Allocate and both with a seed.
    for tag in [1u32, 8, 9, 10] {
        let data = [&tag.to_le_bytes()[..], &[0x66; 32]].concat();
        assert_eq!(refused(Ix { program: SYSTEM, accounts: vec![WALLET], data }), Refusal::OwnerReassignment);
    }
    for tag in [0u32, 3, 4, 11, 99] {
        assert!(matches!(refused(Ix { program: SYSTEM, accounts: vec![WALLET, SHOP], data: tag.to_le_bytes().to_vec() }), Refusal::Unknown(_)));
    }
    assert_eq!(refused(token_ix(4, u64::MAX, &[WALLET_USDC, SHOP, WALLET], None)), Refusal::UnboundedAllowance);
    // Another mint than the account's, other decimals than the limits', CloseAccount, a multisig's extra signer.
    assert!(matches!(refused(token_ix(12, 9, &[WALLET_USDC, BONK, SHOP, WALLET], Some(6))), Refusal::Malformed(_)));
    assert!(matches!(refused(token_ix(12, 9, &[WALLET_USDC, USDC, SHOP, WALLET], Some(9))), Refusal::Malformed(_)));
    assert!(matches!(refused(Ix { program: TOKEN, accounts: vec![WALLET_USDC, SHOP, WALLET], data: vec![9] }), Refusal::Unknown(_)));
    assert!(matches!(refused(token_ix(3, 9, &[WALLET_USDC, SHOP, WALLET, USER], None)), Refusal::Unknown(_)));
    assert!(matches!(refused(Ix { program: [0xEE; 32], accounts: vec![WALLET], data: vec![1] }), Refusal::Unknown(_)));

    // One good instruction does not carry another, and every cut or longer message is refused.
    let steal = Ix { program: TOKEN, accounts: vec![WALLET_USDC, WALLET], data: [&[6, 2, 1][..], &SHOP].concat() };
    let both = read(&solana(&[sol_transfer(WALLET, SHOP, 1), steal], USER)).unwrap();
    assert_eq!(both[2], E::AuthorityChange { account: Party::Solana(WALLET_USDC), kind: 2, to: Some(dst) });
    let Payload::Solana(message) = solana(&[sol_transfer(WALLET, SHOP, 7)], USER) else { unreachable!() };
    for cut in 0..message.len() {
        assert!(read(&Payload::Solana(message[..cut].to_vec())).is_err(), "{cut}");
    }
    assert!(read(&Payload::Solana([&message[..], &[0]].concat())).is_err());
}

#[test]
fn a_pool_is_pinned_by_every_account_that_matters() {
    let swap = |accounts: Vec<[u8; 32]>, data: Vec<u8>| read(&solana(&[Ix { program: AMM, accounts, data }], USER)).map(|e| e[1].clone());
    let good = vec![WALLET, WALLET_USDC, WALLET_BONK, POOL, [9; 32]];
    let data = amm_data(1_000, 990);
    let tx = solana(&[Ix { program: AMM, accounts: good.clone(), data: data.clone() }], USER);
    let decode = |amms| {
        let mut l = limits();
        l.amms = amms;
        tx.decode(&charter(&[], &[], &[]), &l, 1_000)
    };
    let pool = limits().amms.remove(0);
    let mut flipped = pool.clone();
    flipped.min_out_first = !pool.min_out_first;
    let mut other = pool.clone();
    other.accounts.pop();
    let mut bad_data = pool.clone();
    bad_data.tail.push(0);
    assert_eq!(decode(vec![pool.clone(), flipped]), read(&tx));
    assert_eq!(decode(vec![other.clone(), pool]), read(&tx));
    assert_eq!(decode(vec![other, bad_data]), Err(Refusal::Unknown("a swap with other accounts")));
    assert_eq!(
        swap(good.clone(), data.clone()).unwrap(),
        E::Swap { venue: Party::Solana(AMM), sell: Asset::Spl(USDC), amount_in: 1_000, buy: Asset::Spl(BONK), min_out: 990, through_allowance: false }
    );
    for (at, bad) in [(0, SHOP), (1, WALLET_BONK), (2, SHOP_USDC), (3, [8; 32]), (4, WALLET_USDC)] {
        let mut accounts = good.clone();
        accounts[at] = bad;
        assert!(swap(accounts, data.clone()).is_err(), "account {at}");
    }
    assert!(swap(good[..4].to_vec(), data.clone()).is_err());
    assert!(swap(good.clone(), data[..data.len() - 1].to_vec()).is_err());
    assert!(swap(good, [&data[..], &[1]].concat()).is_err());
}

#[test]
fn an_evm_transaction_is_read_whole_or_not_at_all() {
    let shop = Party::Evm { chain_id: 1, address: EVM_SHOP };
    let native = Asset::EvmNative(1);
    let fee = E::Fee { asset: native, amount: 30_000_000_000 * 100_000 };
    assert_eq!(read(&evm(1, EVM_SHOP, 5, &[])).unwrap(), [fee.clone(), E::Transfer { asset: native, to: shop, amount: 5 }]);
    let erc = |sel, w: &[[u8; 32]]| read(&evm(1, DAI, 0, &call(sel, w)));
    assert!(matches!(erc(TRANSFER, &[]), Err(Refusal::Malformed(_))));
    assert_eq!(erc(TRANSFER, &[addr(EVM_SHOP), num(9)]).unwrap()[1], E::Transfer { asset: dai(), to: shop, amount: 9 });
    let source = Party::Evm { chain_id: 1, address: DAI };
    assert_eq!(erc(APPROVE, &[addr(EVM_SHOP), num(9)]).unwrap()[1], E::Approve { asset: dai(), source, spender: shop, amount: 9, redeemable_until: 0 });
    assert_eq!(erc(APPROVE, &[addr(EVM_SHOP), num(0)]).unwrap()[1], E::Revoke { asset: dai(), source, spender: Some(shop) });

    assert_eq!(erc(APPROVE, &[addr(EVM_SHOP), [0xff; 32]]).unwrap_err(), Refusal::UnboundedAllowance);
    // One bit past 128 is as unbounded as all of them.
    let mut high = [0; 32];
    high[15] = 1;
    assert_eq!(erc(APPROVE, &[addr(EVM_SHOP), high]).unwrap_err(), Refusal::UnboundedAllowance);
    let mut dirty = addr(EVM_SHOP);
    dirty[3] = 1;
    assert!(matches!(erc(TRANSFER, &[dirty, num(9)]), Err(Refusal::Malformed(_))));
    assert!(matches!(erc(TRANSFER, &[addr(EVM_SHOP), num(9), num(0)]), Err(Refusal::Malformed(_))));
    // increaseAllowance, transferFrom; a token nobody listed; coins with a token's call; a contract's creation.
    for sel in [[0x39, 0x50, 0x93, 0x51], [0x23, 0xb8, 0x72, 0xdd]] {
        assert!(matches!(erc(sel, &[addr(EVM_SHOP), num(9)]), Err(Refusal::Unknown(_))));
    }
    assert!(matches!(read(&evm(5, DAI, 0, &call(TRANSFER, &[addr(EVM_SHOP), num(9)]))), Err(Refusal::Unknown(_))));
    assert!(matches!(read(&evm(1, DAI, 1, &call(TRANSFER, &[addr(EVM_SHOP), num(9)]))), Err(Refusal::Unknown(_))));

    // A swap pays the wallet or is refused.
    let swap = |w: [[u8; 32]; 7]| read(&evm(1, ROUTER, 0, &call(SWAP, &w)));
    let good = [addr(DAI), addr(WETH), num(500), addr(EVM_WALLET), num(1_000), num(990), num(0)];
    assert!(matches!(swap(good).unwrap()[1], E::Swap { amount_in: 1_000, min_out: 990, through_allowance: true, .. }));
    let mut away = good;
    away[3] = addr(EVM_SHOP);
    assert!(matches!(swap(away), Err(Refusal::Unknown(_))));

    // One encoding only: a cut, a longer one, a leading zero, a signed transaction's three fields more.
    let Payload::Evm(tx) = evm(1, EVM_SHOP, 5, &[]) else { unreachable!() };
    for cut in 0..tx.len() {
        assert!(read(&Payload::Evm(tx[..cut].to_vec())).is_err(), "{cut}");
    }
    assert!(read(&Payload::Evm([&tx[..], &[0]].concat())).is_err());
    let mut r = rlp::RlpStream::new_list(9);
    for f in [&[1u8][..], &[0, 7], &[1], &[2], &[3], &EVM_SHOP, &[5], &[]] {
        r.append(&f);
    }
    r.begin_list(0);
    assert!(matches!(read(&Payload::Evm([&[2], &r.out()[..]].concat())), Err(Refusal::Malformed(_))));
}

/// Separators as the deployed contracts return them on Ethereum: USDC's `DOMAIN_SEPARATOR()` and Permit2's.
#[test]
fn permits_are_signed_as_the_contracts_check_them_and_are_bounded() {
    let usdc = PermitDomain {
        chain_id: 1,
        token: unhex("a0b86991c6218b36c1d19d4a2e9eb0ce3606eb48"),
        name: "USD Coin".into(),
        version: "2".into(),
    };
    assert_eq!(usdc.separator(), unhex("06c37168a7db5138defc7866392bb87a741f9b3d104deb5094588ce041cae335"));
    let permit2 = unhex("000000000022d473030f116ddee9f6b43ac78ba3");
    assert_eq!(permit2_separator(1, &permit2), unhex("866a5aba21966af95d6c7ab78eb2b2fc913915c28be3b9aa07cc04ff903e3f28"));

    let p = TokenPermit { chain_id: 1, token: DAI, owner: EVM_WALLET, spender: EVM_SHOP, value: num(9), nonce: 0, deadline: 1_500 };
    let of = |p: TokenPermit| read(&Payload::TokenPermit(p));
    assert!(matches!(of(p.clone()).unwrap()[..], [E::Approve { amount: 9, redeemable_until: 1_500, .. }]));
    assert_eq!(of(TokenPermit { value: [0xff; 32], ..p.clone() }).unwrap_err(), Refusal::UnboundedAllowance);
    assert_eq!(of(TokenPermit { deadline: u64::MAX, ..p.clone() }).unwrap_err(), Refusal::PermitDeadline);
    assert_eq!(of(TokenPermit { deadline: 999, ..p.clone() }).unwrap_err(), Refusal::PermitDeadline);
    assert_eq!(of(TokenPermit { owner: EVM_SHOP, ..p }).unwrap_err(), Refusal::Foreign);
    let q = Permit2Single {
        chain_id: 1, permit2: PERMIT2, token: DAI, spender: EVM_SHOP, amount: num(9), expiration: 1_600, nonce: 0, deadline: 1_500,
    };
    let of = |p: Permit2Single| read(&Payload::Permit2(p));
    assert!(of(q.clone()).is_ok());
    assert_eq!(of(Permit2Single { expiration: (1 << 48) - 1, ..q.clone() }).unwrap_err(), Refusal::PermitDeadline);
    assert!(of(Permit2Single { permit2: EVM_SHOP, ..q }).is_err());
}
