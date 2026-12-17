//! Native Agave program for a private cluster with a genesis-enrolled Ethereum
//! lane. The SBF adapter reads only ETH_HEAD. No operator signs a verdict.
//! This requires installation by the runtime. The CU charge is a local model.
use checkpoint_relay::ethereum::finalized;
pub use checkpoint_relay::ethereum::{historical_mainnet, Anchor};
pub use dreggference_wire::solana_fill::evidence::{
    ETH_FINAL, ETH_HEAD, ETH_HEAD_BYTES, ETH_WRITER,
};
use solana_program_runtime::__private::InstructionError as Error;

const PENDING: &[u8; 8] = b"DRGXIN02";

/// Genesis provisioning only. No instruction enrolls an anchor or resets a
/// head. The update cannot select or change the vault, code, scope or chain.
pub fn genesis(
    pin: Anchor,
    spine: [u8; 32],
    chain: u64,
    vault: [u8; 20],
    code: [u8; 32],
) -> [u8; ETH_HEAD_BYTES] {
    let mut b = [0; ETH_HEAD_BYTES];
    b[..8].copy_from_slice(PENDING);
    b[8..40].copy_from_slice(&spine);
    b[72..80].copy_from_slice(&chain.to_be_bytes());
    b[80..100].copy_from_slice(&vault);
    b[100..132].copy_from_slice(&code);
    b[132..164].copy_from_slice(&pin.beacon);
    b[164..172].copy_from_slice(&pin.slot.to_be_bytes());
    b[172..204].copy_from_slice(&pin.genesis);
    b[204..].copy_from_slice(&pin.observed.to_be_bytes());
    b
}

fn advance(head: &mut [u8], evidence: &[u8], expected: &[u8]) -> Result<(), Error> {
    if head.len() != ETH_HEAD_BYTES || (&head[..8] != PENDING && &head[..8] != ETH_FINAL) {
        return Err(Error::InvalidAccountData);
    }
    let pin = Anchor {
        beacon: head[132..164].try_into().unwrap(),
        slot: u64::from_be_bytes(head[164..172].try_into().unwrap()),
        genesis: head[172..204].try_into().unwrap(),
        observed: u64::from_be_bytes(head[204..].try_into().unwrap()),
    };
    let accepted = finalized(pin, evidence).map_err(|_| Error::Custom(1))?;
    // Do not accept a caller's optimistic header even when it has a valid
    // aggregate from the correct committee. Only the finalized leaf counts.
    if expected != accepted.block {
        return Err(Error::Custom(2));
    }
    head[..8].copy_from_slice(ETH_FINAL);
    head[40..72].copy_from_slice(&accepted.block);
    head[132..164].copy_from_slice(&accepted.beacon);
    head[164..172].copy_from_slice(&accepted.slot.to_be_bytes());
    Ok(())
}

solana_program_runtime::declare_process_instruction!(EthereumCheckpoint, 100_000, |context| {
    let ix = context
        .transaction_context
        .get_current_instruction_context()?;
    if ix.get_number_of_instruction_accounts() != 2 {
        return Err(Error::InvalidInstructionData);
    }
    let expected = ix.get_instruction_data();
    if expected.len() != 32 {
        return Err(Error::InvalidInstructionData);
    }
    let mut head = ix.try_borrow_instruction_account(0)?;
    if head.get_key().to_bytes() != ETH_HEAD || !head.is_owned_by_current_program() {
        return Err(Error::InvalidAccountData);
    }
    // Arbitrary read-only transport. Even an adversarial storage program
    // has no authority to choose the trusted checkpoint or lane.
    let proof = ix.try_borrow_instruction_account(1)?;
    if proof.is_writable() {
        return Err(Error::InvalidAccountData);
    }
    advance(head.get_data_mut()?, proof.get_data(), expected)
});
