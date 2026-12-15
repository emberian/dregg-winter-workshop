//! Native SOL open Powercall and permissionless responses.
use super::{system_program, AccountMeta, Address, Instruction};
use dreggference_wire::{
    interchain::{
        CrossChainCoReceiptTerms, EscrowLifecycle, EvmDreggFiNote, InterchainSettlementVerifier,
        SolanaOpenOrder,
    },
    solana_fill::{origin::*, SolanaFillLane},
};

pub fn reservation(program: Address, id: [u8; 32]) -> Address {
    Address::find_program_address(&[SEED, &id], &program).0
}

pub fn reserve(
    lane: &SolanaFillLane,
    order: SolanaOpenOrder,
    terms: &CrossChainCoReceiptTerms,
    maker: Address,
    adapter: Address,
    grace: u64,
) -> Instruction {
    let program_id = Address::new_from_array(lane.program);
    let mut data = vec![RESERVE];
    for part in [
        &terms.encode()[..],
        &order.salt,
        &lane.genesis,
        &lane.origin_pool,
        &lane.chain_id.to_be_bytes(),
        &lane.vault,
        &lane.target_pool,
        &lane.spine_scope,
        adapter.as_ref(),
        &grace.to_be_bytes(),
    ] {
        data.extend_from_slice(part);
    }
    Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(reservation(program_id, terms.intent_id()), false),
            AccountMeta::new(maker, true),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

pub fn claim(
    program_id: Address,
    id: [u8; 32],
    winner: Address,
    observation: Address,
    timestamp: u64,
    index: u64,
    path: &[[u8; 32]],
) -> Instruction {
    let mut data = vec![CLAIM];
    data.extend_from_slice(&timestamp.to_be_bytes());
    data.extend_from_slice(&index.to_be_bytes());
    for s in path {
        data.extend_from_slice(s)
    }
    Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(reservation(program_id, id), false),
            AccountMeta::new(winner, false),
            AccountMeta::new_readonly(observation, false),
        ],
        data,
    }
}
pub fn request(program_id: Address, id: [u8; 32]) -> Instruction {
    Instruction {
        program_id,
        accounts: vec![AccountMeta::new(reservation(program_id, id), false)],
        data: vec![REQUEST],
    }
}
pub fn refund(program_id: Address, id: [u8; 32], maker: Address) -> Instruction {
    Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(reservation(program_id, id), false),
            AccountMeta::new(maker, false),
        ],
        data: vec![REFUND],
    }
}

/// Solver-selected policy, supplied independently of the maker and log.
pub struct OriginPolicy {
    pub adapter: Address,
    pub spine: [u8; 32],
    pub grace: u64,
}

impl OriginPolicy {
    /// Supply fields from an authenticated origin account read.
    pub fn read(
        &self,
        program: Address,
        id: [u8; 32],
        address: Address,
        owner: Address,
        data: &[u8],
    ) -> Option<Reservation> {
        let r = Reservation::unpack(data)?;
        if address != reservation(program, id)
            || owner != program
            || r.terms.intent_id() != id
            || r.adapter != self.adapter.to_bytes()
            || r.spine != self.spine
            || r.grace != self.grace
        {
            return None;
        }
        Some(r)
    }

    /// Projection for Lair watch_escrow/poll_escrow. Never infer success
    /// from a timer. This snapshot has no authority to execute settlements.
    pub fn observe(
        &self,
        program: Address,
        id: [u8; 32],
        address: Address,
        owner: Address,
        data: &[u8],
    ) -> Option<InterchainSettlementVerifier> {
        let r = self.read(program, id, address, owner, data)?;
        let mut view = InterchainSettlementVerifier::new(r.spine, r.grace);
        view.escrows.insert(id, (r.terms, r.status));
        Some(view)
    }
}

/// Build the target call from a funded account returned by OriginPolicy::read.
/// Caller supplies destination time and chooses a safety margin for inclusion.
pub fn funded_call(
    r: &Reservation,
    lane: &SolanaFillLane,
    order: &SolanaOpenOrder,
    now: u64,
    delivered: u128,
    winner: Address,
) -> Option<([u8; 516], EvmDreggFiNote)> {
    if r.status != EscrowLifecycle::Open
        || r.spine != lane.spine_scope
        || now >= r.terms.expiry_timestamp
    {
        return None;
    }
    lane.calldata(order, &r.terms, delivered, winner.to_bytes())
        .ok()
}

pub mod recovery;

pub mod adapter;
