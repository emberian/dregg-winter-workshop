//! Local partial fill shared by the SDK lifecycle and funded inference demo.
use super::QUOTE;
use dreggference_sdk::dreggfi_router::{
    AuctionDelivery, ChainDomain, ChainShieldedPool, DreggFiClientWallet, WalletPublicDescriptor,
};
#[cfg(test)]
use dreggference_wire::pool5::DrgPool5Note;
use dreggference_wire::pool5_discovery::TREE_POOL5_L1;
use dsig_dark_coord::dark_fba::{
    clear_ext5_fba,
    funded::{FundedOrder, Holdings, Terms},
    ingest_sealed_order, setup_ext5_committee, DarkFbaClearingCert, Order,
};
use dsig_field::rng::XofRng;
use panzk_passkey_wasm::pool5::{DiscoveredPool5Note, WasmPool5Vault};

pub const GOODS: [u8; 32] = [8; 32];

fn err(e: impl std::fmt::Debug) -> String {
    format!("auction: {e:?}")
}

pub struct Book {
    pub domain: ChainDomain,
    pub salt: [u8; 32],
    pub terms: Terms,
    pub locks: [FundedOrder; 2],
    pub address: [u8; 32],
    pub recipients: [WalletPublicDescriptor; 2],
}

pub fn book() -> Result<Book, String> {
    book_for_buyer(42)
}

/// Explicit fixture identity; clearing still receives only public descriptors.
pub fn book_for_buyer(buyer: u8) -> Result<Book, String> {
    if !matches!(buyer, 42 | 44) {
        return Err("unsupported local fixture buyer".into());
    }
    let domain = ChainDomain::Solana {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        pool_id: [3; 32],
    };
    // Simulated WebAuthn outputs. Only the two descriptors go to clearing.
    let descriptor = |id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .map(|wallet| wallet.descriptor())
            .map_err(err)
    };
    let recipients = [descriptor(41)?, descriptor(buyer)?];
    let locks = [0, 1].map(|i| {
        let buy = i == 1;
        FundedOrder {
            order: Order {
                buy,
                tick: if buy { 5 } else { 2 },
                quantity: if buy { 2 } else { 1 },
            },
            held: Holdings {
                key: [10 + i as u8; 32],
                owner: recipients[i].owner_root,
                goods: if buy { 0 } else { 10 },
                quote: if buy { 250 } else { 0 },
            },
            expiry: 8,
        }
    });
    Ok(Book {
        domain,
        address: [4; 32],
        salt: [5; 32],
        terms: Terms {
            lot: 10,
            base: 100,
            step: 5,
        },
        locks,
        recipients,
    })
}

impl Book {
    pub fn clear(&self) -> Result<DarkFbaClearingCert, String> {
        let mut rng = XofRng::from_seed([6; 32]);
        let mut committee = setup_ext5_committee([3, 7], &mut rng);
        for lock in &self.locks {
            ingest_sealed_order(&mut committee, lock.order, &mut rng).map_err(err)?;
        }
        let cert = clear_ext5_fba(&committee, self.address, self.salt)
            .map_err(err)?
            .cert;
        if (cert.price, cert.dual) != (2, 5) {
            return Err("unexpected auction clearing".into());
        }
        Ok(cert)
    }
}

/// Return both public delivery records in order of admission, seller then buyer.
pub fn auction() -> Result<(ChainShieldedPool, [AuctionDelivery; 2]), String> {
    auction_for_buyer(42)
}

pub fn auction_for_buyer(buyer: u8) -> Result<(ChainShieldedPool, [AuctionDelivery; 2]), String> {
    let book = book_for_buyer(buyer)?;
    let cert = book.clear()?;
    let Book {
        domain,
        salt,
        terms,
        locks,
        recipients,
        ..
    } = book;
    let settle = |host: &mut ChainShieldedPool| {
        host.settle_funded_auction(salt, terms, &locks, &cert, 7, [GOODS, QUOTE], &recipients)
    };
    let mut host = ChainShieldedPool::new(domain, 12).map_err(err)?;
    #[cfg(test)]
    let snapshot = |host: &ChainShieldedPool| {
        (
            host.current_root(),
            host.tree().len(),
            host.vault_balances().clone(),
            host.known_roots().to_vec(),
            host.spent_nullifier_count(),
            host.published_memos().to_vec(),
        )
    };
    #[cfg(test)]
    {
        // Three available slots cannot fit two complete pairs.
        let mut small = ChainShieldedPool::new(domain, 1).unwrap();
        small
            .deposit_note(DrgPool5Note::standard(
                GOODS,
                1,
                recipients[0].owner_root,
                [22; 24],
            ))
            .unwrap();
        let before = snapshot(&small);
        assert!(settle(&mut small).is_err());
        assert_eq!(snapshot(&small), before);

        // The first pair seals successfully, but the second descriptor
        // belongs to the wrong owner. Even the first pair must remain hidden.
        let before = snapshot(&host);
        let wrong = [recipients[0].clone(), recipients[0].clone()];
        assert!(host
            .settle_funded_auction(salt, terms, &locks, &cert, 7, [GOODS, QUOTE], &wrong)
            .is_err());
        assert_eq!(snapshot(&host), before);
    }
    let issued = settle(&mut host).map_err(err)?;
    #[cfg(test)]
    {
        assert_eq!(issued.len(), 2);
        assert_eq!(host.published_memos().len(), 4);
        assert_eq!(host.tree().len(), 4);
        assert_eq!(
            (host.vault_balance(&GOODS), host.vault_balance(&QUOTE)),
            (10, 250)
        );
        let after = snapshot(&host);
        assert!(settle(&mut host).is_err());
        assert_eq!(snapshot(&host), after);
    }
    Ok((
        host,
        issued
            .try_into()
            .map_err(|_| "expected two auction deliveries")?,
    ))
}

pub fn scan_pair(
    host: &ChainShieldedPool,
    delivery: AuctionDelivery,
    wallet: &WasmPool5Vault,
) -> Result<Vec<DiscoveredPool5Note>, String> {
    let frames = host
        .published_memos()
        .get(delivery.first_memo..)
        .and_then(|tail| tail.get(..2))
        .ok_or("missing discovery envelopes")?;
    let first = delivery.first_leaf;
    let second = first.checked_add(1).ok_or("leaf index overflow")?;
    let opening = |idx: u32| host.tree().opening(idx).ok_or("missing inclusion path");
    let commitment = |idx: u32| host.leaf_commitment(idx.into()).ok_or("missing commitment");
    wallet.scan_pool5_joinsplit_memos(
        &host.pool_scope(),
        TREE_POOL5_L1,
        &host.current_root(),
        first.into(),
        &[commitment(first)?, commitment(second)?],
        [&opening(first)?.0, &opening(second)?.0],
        &delivery.memo_hash,
        [&frames[0], &frames[1]],
    )
}
