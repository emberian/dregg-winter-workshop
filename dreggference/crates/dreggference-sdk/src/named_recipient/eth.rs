//! Recipient confirmation for a maker-proposed, open SOL → native ETH
//! order. The maker already has the 596-byte proposal. Return its signed
//! Keccak pin privately, so the ML-DSA-44 reply fits a single DRGDISC2.
use super::*;
use crate::spine_vault::origin::order_bytes;
use dreggference_wire::{
    interchain::{
        evm_pool_scope, solana_pool_scope, CrossChainCoReceiptTerms as Terms, SolanaOpenOrder,
    },
    protocol::NATIVE_SOL_MINT,
    solana_fill::SolanaFillLane,
};

const ORDER_MAGIC: &[u8; 8] = b"DRGNAM02";
const ORDER_LEN: usize = 220 + Terms::LEN;
pub const ETH_ORDER_CONTEXT: &[u8] = b"dreggference/named-sol-eth/v1";
pub type IncomingEthOrder = SignedInvoice<32>;
pub type EthOrderReview = Reviewed<SolanaFillLane, ORDER_LEN>;
pub type ApprovedEthOrder = Approved<SolanaFillLane, ORDER_LEN>;

/// Independent wallet policy. The approval pins the exact accepted price
/// within the source cap. The target vault may deliver more than the floor.
#[derive(Clone, Copy)]
pub struct EthOrderLimits {
    pub lane: SolanaFillLane,
    pub maker: Hash,
    pub max_lamports: u64,
    pub min_wei: u128,
    pub expiry_timestamp: u64,
}

impl EthOrderLimits {
    fn check(
        &self,
        order: &SolanaOpenOrder,
        terms: &Terms,
        owner: &Hash,
        now: u64,
    ) -> Result<(), InvoiceError> {
        let lane = &self.lane;
        terms.validate().map_err(|_| InvoiceError::InvalidInvoice)?;
        let nonce = order
            .intent_nonce(lane.scope())
            .map_err(|_| InvoiceError::InvalidInvoice)?;
        if lane.chain_id == 0
            || lane.vault == [0; 20]
            || lane.spine_scope == [0; 32]
            || terms.nonce != nonce
            || terms.origin_chain_scope
                != solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool)
            || terms.target_chain_scope
                != evm_pool_scope(lane.chain_id, &lane.vault, &lane.target_pool)
            || terms.owner_root != self.maker
            || terms.receive_precommit != *owner
            || terms.sell_asset != NATIVE_SOL_MINT
            || terms.sell_amount > u128::from(self.max_lamports)
            || terms.buy_asset != [0; 32]
            || terms.min_buy_amount != self.min_wei
            || terms.target_proceeds_cm != [0; 32]
            || terms.drglink_bus_commit48 == [0; 48]
            || terms.expiry_timestamp != self.expiry_timestamp
            || terms.expiry_timestamp <= now
            || terms.expiry_timestamp >= i64::MAX as u64
        {
            return Err(InvoiceError::InvalidInvoice);
        }
        Ok(())
    }
}

impl InvoiceBinding {
    /// Input to an external ML-DSA-44 signer under ETH_ORDER_CONTEXT.
    pub fn eth_order_message(&self, wire: &[u8; ORDER_LEN]) -> Hash {
        self.digest(ETH_ORDER_CONTEXT, wire)
    }
}

impl InvoiceIssuer {
    pub fn attest_eth_order(
        &self,
        binding: InvoiceBinding,
        recipient: &WalletPublicDescriptor,
        limits: EthOrderLimits,
        order: &SolanaOpenOrder,
        terms: &Terms,
        now: u64,
    ) -> Result<IncomingEthOrder, InvoiceError> {
        if recipient.verify().is_err() || recipient.dir_id != binding.dir_id {
            return Err(InvoiceError::Contact(ContactError::WrongKey));
        }
        limits.check(order, terms, &recipient.owner_root, now)?;
        let raw = order_bytes(&limits.lane, order, terms);
        Ok(IncomingEthOrder {
            invoice: HostKeccak256.keccak256(&raw),
            attestation: self.sign(binding, ETH_ORDER_CONTEXT, &raw),
        })
    }
}

impl UnifiedAddressResolver {
    /// Check independent pins, local price policy, the scoped issuer and
    /// the exact proposed order before advancing the contact cursor.
    pub fn review_eth_order(
        book: &mut PetnameBook,
        contact: ContactPin<'_>,
        issuer: Hash,
        mode: &NamingScopeMode,
        current_era: u64,
        pir: OnlinePirResolution<'_>,
        limits: EthOrderLimits,
        order: &SolanaOpenOrder,
        terms: &Terms,
        now: u64,
        reply: &IncomingEthOrder,
    ) -> Result<EthOrderReview, InvoiceError> {
        let raw = order_bytes(&limits.lane, order, terms);
        if reply.invoice != HostKeccak256.keccak256(&raw) {
            return Err(InvoiceError::InvalidInvoice);
        }
        Self::review_signed(
            book,
            contact,
            issuer,
            mode,
            current_era,
            pir,
            &raw,
            &reply.attestation,
            limits.lane,
            ORDER_MAGIC,
            ETH_ORDER_CONTEXT,
            |_, owner| limits.check(order, terms, owner, now),
        )
    }
}

impl EthOrderReview {
    pub fn order(&self) -> (SolanaFillLane, SolanaOpenOrder, Terms) {
        let salt = self.raw[188..220].try_into().unwrap();
        (
            self.vault,
            SolanaOpenOrder { salt },
            Terms::decode(&self.raw[220..]).unwrap(),
        )
    }
}

impl ApprovedEthOrder {
    pub fn wire(&self) -> &[u8; ORDER_LEN] {
        &self.raw
    }

    /// Reopen the same order, even after alias rotation or expiry. Supply
    /// the original authenticated approval pin separately. This never
    /// authorizes new funding. The origin enforces expiry on reservation.
    pub fn restore(
        lane: SolanaFillLane,
        bytes: &[u8],
        approved_pin: Hash,
    ) -> Result<Self, InvoiceError> {
        let result = Self::decode(lane, ORDER_MAGIC, bytes, approved_pin, |raw| {
            Terms::decode(&raw[220..]).unwrap().receive_precommit
        })?;
        let (_, order, terms) = result.order();
        if result.raw != order_bytes(&lane, &order, &terms) {
            return Err(InvoiceError::InvalidSnapshot);
        }
        Ok(result)
    }
}
