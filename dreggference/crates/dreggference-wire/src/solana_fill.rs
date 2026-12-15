// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Export open Solana payouts from the Lean vault. A parsed log yields a
//! candidate leaf only. Destination consensus must authenticate the chain,
//! emitter code, inclusion and finality before a Spine outbox accepts it.
use crate::anon_pool::keccak256_hash;
use crate::interchain::{
    evm_pool_scope, solana_pool_scope, CrossChainCoReceiptTerms, EvmDreggFiNote,
    EvmOutboxPayoutClaim, InterchainError, SolanaOpenFill, SolanaOpenOrder, SolanaToEvmScope,
};

type Word = [u8; 32];
const FILL_SELECTOR: [u8; 4] = [0xc7, 0x9b, 0x6b, 0x83];
const EVENT: &[u8] =
    b"SolanaIntentFilledOnTarget(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint64)";

/// Independently configured lane. Never derive it from the submitted log.
#[derive(Clone, Copy)]
pub struct SolanaFillLane {
    pub program: Word,
    pub genesis: Word,
    pub origin_pool: Word,
    pub chain_id: u64,
    pub vault: [u8; 20],
    pub target_pool: Word,
    pub spine_scope: Word,
}

impl SolanaFillLane {
    pub fn scope(&self) -> SolanaToEvmScope {
        SolanaToEvmScope::new(
            &self.program,
            &self.genesis,
            &self.origin_pool,
            self.chain_id,
            &self.vault,
            &self.target_pool,
        )
    }

    /// The last ABI word holds all 32 bytes, including the high 12.
    pub fn calldata(
        &self,
        order: &SolanaOpenOrder,
        terms: &CrossChainCoReceiptTerms,
        delivered: u128,
        payout: Word,
    ) -> Result<([u8; 516], EvmDreggFiNote), InterchainError> {
        if terms.origin_chain_scope
            != solana_pool_scope(&self.program, &self.genesis, &self.origin_pool)
            || terms.nonce != order.intent_nonce(self.scope())?
        {
            return Err(InterchainError::ScopeMismatch);
        }
        if payout == [0; 32] {
            return Err(InterchainError::InvalidTerms);
        }
        u64::try_from(terms.sell_amount).map_err(|_| InterchainError::Overflow)?;
        let target = evm_pool_scope(self.chain_id, &self.vault, &self.target_pool);
        let (mut call, note) = terms.evm_target_fill(&target, delivered, &[0; 20])?;
        call[..4].copy_from_slice(&FILL_SELECTOR);
        call[484..].copy_from_slice(&payout);
        Ok((call, note))
    }

    /// Read the actual received amount, which for ETH may exceed the calldata
    /// floor. Only the origin escrow pays the solver. Spine transfers zero.
    pub fn candidate(
        &self,
        order: &SolanaOpenOrder,
        terms: &CrossChainCoReceiptTerms,
        emitter: [u8; 20],
        topics: &[Word],
        data: &[u8],
    ) -> Result<(SolanaOpenFill, EvmDreggFiNote), InterchainError> {
        let id = terms.intent_id();
        let key = terms.fill_key();
        if emitter != self.vault
            || topics != [keccak256_hash(EVENT), id, key, terms.origin_chain_scope]
        {
            return Err(InterchainError::ScopeMismatch);
        }
        if data.len() != 128 || data[32..48] != [0; 16] || data[96..120] != [0; 24] {
            return Err(InterchainError::InvalidTerms);
        }
        let payout_account = data[..32].try_into().unwrap();
        let delivered = u128::from_be_bytes(data[48..64].try_into().unwrap());
        let fill_timestamp = u64::from_be_bytes(data[120..].try_into().unwrap());
        if fill_timestamp > terms.expiry_timestamp {
            return Err(InterchainError::FillAfterExpiry);
        }
        let (_, note) = self.calldata(order, terms, delivered, payout_account)?;
        if data[64..96] != note.commitment() {
            return Err(InterchainError::ProceedsCommitmentMismatch);
        }
        let claim = EvmOutboxPayoutClaim {
            outbox_root: [0; 32],
            spine_scope: self.spine_scope,
            target_chain_scope: terms.target_chain_scope,
            intent_id: id,
            fill_key: key,
            asset: terms.sell_asset,
            recipient: [0; 20],
            amount: 0,
            payout_nonce: key,
            fill_timestamp,
            drglink_bus_commit48: terms.drglink_bus_commit48,
        };
        Ok((
            SolanaOpenFill {
                claim,
                payout_account,
            },
            note,
        ))
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::interchain::{InterchainSettlementVerifier, SolanaOriginPayout};

    #[test]
    fn lean_target_log_to_open_origin() {
        let lane = SolanaFillLane {
            program: [1; 32],
            genesis: [2; 32],
            origin_pool: [3; 32],
            chain_id: 11155111,
            vault: [4; 20],
            target_pool: [5; 32],
            spine_scope: [6; 32],
        };
        let order = SolanaOpenOrder { salt: [7; 32] };
        let terms = CrossChainCoReceiptTerms {
            origin_chain_scope: solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool),
            target_chain_scope: evm_pool_scope(lane.chain_id, &lane.vault, &lane.target_pool),
            origin_nullifier: [8; 32],
            sell_asset: [9; 32],
            sell_amount: 73,
            buy_asset: [0; 32],
            min_buy_amount: 19,
            receive_precommit: [10; 32],
            owner_root: [11; 32],
            target_proceeds_cm: [0; 32],
            expiry_timestamp: 100,
            drglink_bus_commit48: core::array::from_fn(|i| i as u8),
            nonce: order.intent_nonce(lane.scope()).unwrap(),
        };
        let payout = core::array::from_fn(|i| (255 - i) as u8);
        let (call, _) = lane.calldata(&order, &terms, 19, payout).unwrap();
        assert_eq!(&call[484..], &payout);
        let topics = [
            keccak256_hash(EVENT),
            terms.intent_id(),
            terms.fill_key(),
            terms.origin_chain_scope,
        ];
        let mut data = [0u8; 128];
        data[..32].copy_from_slice(&payout);
        data[63] = 21;
        data[64..96].copy_from_slice(&terms.expected_evm_target_proceeds_cm(21));
        data[127] = 99;
        let (mut fill, _) = lane
            .candidate(&order, &terms, lane.vault, &topics, &data)
            .unwrap();
        let event = [topics.as_flattened(), &data].concat();
        // Digests independently checked on the emitted vault in SolanaFill.t.sol.
        for (value, expected) in [
            (
                keccak256_hash(&call),
                "09488458a73ed5a244e6a166cb56f23beff5c8d1ec831d63fd102c857f60766e",
            ),
            (
                keccak256_hash(&event),
                "b64577029434a258f291c20c048479ff245ef60495457f8ecc6c3c2754caf2ef",
            ),
            (
                fill.leaf_hash(),
                "cd5be8943cf9706ca9f7cb00c13d904a8af996d32304d975433c6e04aad869c9",
            ),
        ] {
            let digest: Word = core::array::from_fn(|i| {
                u8::from_str_radix(&expected[2 * i..2 * i + 2], 16).unwrap()
            });
            assert_eq!(value, digest);
        }
        for i in [32, 63, 64, 96, 127] {
            let mut bad = data;
            bad[i] ^= 128;
            assert!(lane
                .candidate(&order, &terms, lane.vault, &topics, &bad)
                .is_err());
        }
        let mut legacy = topics;
        legacy[0] = keccak256_hash(b"CrossChainIntentFilledOnTarget(bytes32,bytes32,bytes32,address,uint128,bytes32,uint64)");
        assert!(lane
            .candidate(&order, &terms, lane.vault, &legacy, &data)
            .is_err());
        assert!(lane
            .candidate(&order, &terms, [44; 20], &topics, &data)
            .is_err());
        let mut origin = InterchainSettlementVerifier::new(lane.spine_scope, 10);
        let id = origin
            .escrow_open_solana_origin(lane.scope(), &order, terms, 1)
            .unwrap();
        assert_eq!(origin.request_refund_by_id(&id, 111), Ok(121));
        fill.claim.outbox_root = fill.leaf_hash();
        let settle = |v: &mut InterchainSettlementVerifier, f: &SolanaOpenFill| {
            v.settle_open_solana_origin_and_apply(lane.scope(), &order, &terms, f, 0, &[], |_| {
                Ok(())
            })
        };
        assert_eq!(
            settle(&mut origin, &fill),
            Err(InterchainError::UnknownOutboxRoot)
        );
        // Only this model test supplies a synthetic finalized single-leaf root.
        origin.finalized_outbox_roots.insert(fill.claim.outbox_root);
        let mut changed = fill;
        changed.payout_account[0] ^= 1;
        assert_eq!(
            settle(&mut origin, &changed),
            Err(InterchainError::InvalidMerkleProof)
        );
        assert_eq!(
            settle(&mut origin, &fill),
            Ok(SolanaOriginPayout {
                account: payout,
                asset: terms.sell_asset,
                amount: 73
            })
        );
        assert_eq!(
            origin.finalize_origin_refund(&terms, 122),
            Err(InterchainError::IntentNotOpen)
        );
    }
}
