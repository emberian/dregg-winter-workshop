//! Local billing agent and payer. The browser supplies a public descriptor.
//! Only the approved order leaves the payer for the bank and solver.
#[path = "named_fixture.rs"]
#[allow(dead_code)]
mod named_fixture;
use super::origin_ipc::decode_hex;
use dreggference_sdk::{
    dreggfi_router::draw_os_bytes,
    named_recipient::*,
    oblivious_naming::{PetnameBook, UnifiedAddressResolver},
};
use dreggference_wire::{
    interchain::{
        drglink_bus_commit48, evm_pool_scope, solana_pool_scope, CrossChainCoReceiptTerms as Terms,
        SolanaOpenOrder,
    },
    protocol::NATIVE_SOL_MINT,
    solana_fill::SolanaFillLane,
};
use named_fixture::{descriptor, Directory, Payer};
use solana_address::Address;
use zeroize::Zeroizing;

pub(super) fn issue(
    maker: Address,
    program: Address,
    genesis: Address,
    fields: &[&str],
) -> ApprovedEthOrder {
    let [wallet, vault, pool, chain, now, lamports, wei, expiry] = fields else {
        panic!("missing order inputs")
    };
    let now = now.parse().unwrap();
    let recipient = descriptor(&decode_hex(wallet));
    let lane = SolanaFillLane {
        program: program.to_bytes(),
        genesis: genesis.to_bytes(),
        origin_pool: draw_os_bytes().unwrap(),
        spine_scope: draw_os_bytes().unwrap(),
        chain_id: chain.parse().unwrap(),
        vault: decode_hex(vault).try_into().unwrap(),
        target_pool: decode_hex(pool).try_into().unwrap(),
    };
    let limits = EthOrderLimits {
        lane,
        maker: maker.to_bytes(),
        max_lamports: lamports.parse().unwrap(),
        min_wei: wei.parse().unwrap(),
        expiry_timestamp: expiry.parse().unwrap(),
    };
    let order = SolanaOpenOrder {
        salt: draw_os_bytes().unwrap(),
    };
    let nonce = order.intent_nonce(lane.scope()).unwrap();
    let words = |b: [u8; 32]| {
        std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
    };
    let terms = Terms {
        origin_chain_scope: solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool),
        target_chain_scope: evm_pool_scope(lane.chain_id, &lane.vault, &lane.target_pool),
        origin_nullifier: draw_os_bytes().unwrap(),
        sell_asset: NATIVE_SOL_MINT,
        sell_amount: limits.max_lamports.into(),
        buy_asset: [0; 32],
        min_buy_amount: limits.min_wei,
        receive_precommit: recipient.owner_root,
        owner_root: limits.maker,
        target_proceeds_cm: [0; 32],
        expiry_timestamp: limits.expiry_timestamp,
        drglink_bus_commit48: drglink_bus_commit48(
            u64::from_le_bytes(*b"SOL-ETH1"),
            words(nonce),
            words(draw_os_bytes().unwrap()),
        ),
        nonce,
    };
    let payer = Payer::new();
    let address = payer.descriptor();
    let issuer = InvoiceIssuer::from_seed(&Zeroizing::new(draw_os_bytes().unwrap()));
    let authority = issuer.authority();
    let mut directory = Directory::enroll(
        &recipient,
        authority,
        address[1728..].try_into().unwrap(),
        |pin| pin,
    );
    let sealed = issuer
        .attest_eth_order(directory.binding, &recipient, limits, &order, &terms, now)
        .unwrap()
        .seal(&descriptor(&address[..1728]))
        .unwrap();
    drop(issuer);
    let reply = payer.open(&sealed);
    let review = directory
        .resolve(|book, pin, mode, pir| {
            UnifiedAddressResolver::review_eth_order(
                book, pin, authority, mode, 20, pir, limits, &order, &terms, now, &reply,
            )
        })
        .unwrap();
    assert_eq!(review.petname(), "Store");
    assert_eq!(review.descriptor(), &recipient);
    assert_eq!(review.order().2, terms);
    let pin = review.pin();
    let saved = review.approve(pin, 20).unwrap().snapshot();
    let (state, head) = directory.book.snapshot().unwrap();
    drop(directory);
    let mut book = PetnameBook::restore(&state, head).unwrap();
    book.confirm_owner_rotation("Store", draw_os_bytes().unwrap(), 1)
        .unwrap();
    let resumed = ApprovedEthOrder::restore(lane, &saved, pin).unwrap();
    assert_eq!(resumed.order().2, terms);
    assert_ne!(
        resumed.descriptor().owner_root,
        book.get_by_petname("Store")
            .unwrap()
            .unwrap()
            .owner_auth_root
    );
    resumed
}

pub(super) fn resume(approved: &ApprovedEthOrder) -> ApprovedEthOrder {
    let saved = approved.snapshot();
    let pin = approved.pin();
    let (lane, _, _) = approved.order();
    let resumed = ApprovedEthOrder::restore(lane, &saved, pin).unwrap();
    assert_eq!(resumed.wire(), approved.wire());
    resumed
}
