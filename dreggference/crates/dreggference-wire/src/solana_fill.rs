// SPDX-License-Identifier: AGPL-3.0-or-later
//! Export open Solana payouts from the Lean vault. A parsed log yields a
//! candidate leaf only. Destination consensus must authenticate the chain,
//! emitter code, inclusion and finality before a Spine outbox accepts it.
use crate::anon_pool::keccak256_hash;
use crate::interchain::{
    evm_pool_scope, solana_pool_scope, CrossChainCoReceiptTerms, EvmDreggFiNote,
    EvmOutboxPayoutClaim, InterchainError, SolanaOpenFill, SolanaOpenOrder, SolanaToEvmScope,
};

pub mod origin;
#[cfg(any(feature = "alloc", feature = "fill-evidence"))]
pub mod evidence;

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
        Ok((origin::open_fill(terms, self.spine_scope, payout_account, fill_timestamp), note))
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::interchain::{InterchainSettlementVerifier, SolanaOriginPayout};

    fn open_order() -> (SolanaFillLane, SolanaOpenOrder, CrossChainCoReceiptTerms) {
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
        (lane, order, terms)
    }

    /// Same expiry, grace and clocks as InterchainRefund.Challenge.inclusion_deadline.
    /// A root can exist before a refund without a claim having been included.
    #[test]
    fn challenge_inclusion_deadline() {
        use crate::interchain::EscrowLifecycle;
        use crate::protocol::NATIVE_SOL_MINT;
        use origin::{open_fill, Reservation, ROOT_TAG};

        let (lane, order, mut terms) = open_order();
        terms.sell_asset = NATIVE_SOL_MINT;
        let maker = [9; 32];
        let payout = [7; 32];
        let mut body = [0; 604];
        body[..376].copy_from_slice(&terms.encode());
        body[376..408].copy_from_slice(&order.salt);
        body[408..440].copy_from_slice(&lane.genesis);
        body[440..472].copy_from_slice(&lane.origin_pool);
        body[472..480].copy_from_slice(&lane.chain_id.to_be_bytes());
        body[480..500].copy_from_slice(&lane.vault);
        body[500..532].copy_from_slice(&lane.target_pool);
        body[532..564].copy_from_slice(&lane.spine_scope);
        body[564..596].fill(12);
        body[596..].copy_from_slice(&10u64.to_be_bytes());
        let mut r = Reservation::reserve(lane.program, maker, &body, 1).unwrap();
        assert_eq!(r.request(110), None);
        assert_eq!(r.request(111), Some(()));
        let mut packed = [0; Reservation::LEN];
        r.pack(&mut packed).unwrap();
        let mut pending = Reservation::unpack(&packed).unwrap();
        assert_eq!(pending.status, EscrowLifecycle::RefundRequested {
            requested_at: 111,
            challenge_deadline: 121,
        });
        let mut proof = [0; 16];
        proof[..8].copy_from_slice(&100u64.to_be_bytes());
        let mut record = [0; 104];
        record[..8].copy_from_slice(ROOT_TAG);
        record[8..40].copy_from_slice(&lane.spine_scope);
        record[40..72].copy_from_slice(&terms.target_chain_scope);
        let root = open_fill(&terms, lane.spine_scope, payout, 100).leaf_hash();
        record[72..].copy_from_slice(&root);
        assert_eq!(pending.refund(121, maker, None), None);
        assert_eq!(pending.refund(122, payout, None), None);
        assert_eq!(pending.refund(122, maker, Some(&record)), None);
        // A different recipient fails authentication, leaving the request intact.
        assert_eq!(pending.claim(maker, &proof, &record), None);
        let mut paid = pending;
        assert_eq!(paid.claim(payout, &proof, &record), Some(()));
        assert_eq!(paid.status, EscrowLifecycle::SettledOpenSolana { payout_account: payout });
        assert_eq!(paid.refund(122, maker, None), None);
        assert_eq!(pending.refund(122, maker, None), Some(()));
        assert_eq!(pending.status, EscrowLifecycle::RefundedToMaker);
        assert_eq!(pending.claim(payout, &proof, &record), None);

        // Zero selects the authenticated-absence rule. Neither timer transition applies.
        body[596..].fill(0);
        let mut strict = Reservation::reserve(lane.program, maker, &body, 1).unwrap();
        assert_eq!(strict.request(111), None);
        assert_eq!(strict.refund(122, maker, None), None);
    }

    #[test]
    fn lean_target_log_to_open_origin() {
        let (lane, order, terms) = open_order();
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
