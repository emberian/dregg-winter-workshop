//! Native Agave program for a private cluster with a genesis-enrolled Ethereum
//! lane. The SBF adapter reads only ETH_HEAD. No operator signs a verdict.
//! This requires installation by the runtime. The CU charge is a local model.
use checkpoint_relay::ethereum::{finalized, UPDATE_LIMIT};
pub use checkpoint_relay::ethereum::{historical_mainnet, Anchor};
pub use dreggference_wire::solana_fill::evidence::{
    ETH_FINAL, ETH_HEAD, ETH_HEAD_BYTES, ETH_WRITER,
};
use dreggference_wire::solana_fill::origin::STAGING_TAG;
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
    let count = ix.get_number_of_instruction_accounts();
    if !(2..=5).contains(&count) {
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
    let mut evidence = Vec::new();
    for index in 1..count {
        let proof = ix.try_borrow_instruction_account(index)?;
        let data = proof.get_data();
        if proof.is_writable() {
            return Err(Error::InvalidAccountData);
        }
        if count == 2 && !data.starts_with(STAGING_TAG) {
            return advance(head.get_data_mut()?, data, expected);
        }
        // The SBF adapter's upload format includes a signed append cursor.
        // Authenticate the assembled bytes independently of all upload keys.
        let (prefix, part) = data
            .split_first_chunk::<12>()
            .ok_or(Error::InvalidAccountData)?;
        if &prefix[..8] != STAGING_TAG
            || part.is_empty()
            || part.len() > 65_535
            || prefix[8..] != (part.len() as u32).to_le_bytes()
            || evidence.len() + part.len() > UPDATE_LIMIT
        {
            return Err(Error::InvalidAccountData);
        }
        evidence.extend_from_slice(part);
    }
    advance(head.get_data_mut()?, &evidence, expected)
});

#[cfg(test)]
mod tests {
    use super::*;

    const MAINNET: &[u8] = include_bytes!("../../../../consensus/research/eth/mainnet.json");

    #[test]
    fn only_a_verified_leaf_may_replace_the_block() {
        let anchor = historical_mainnet();
        let leaf = finalized(anchor, MAINNET).unwrap();
        let mut head = genesis(anchor, [7; 32], 1, [2; 20], [3; 32]);
        let initial = head;
        assert_eq!(advance(&mut head, MAINNET, &[0; 32]), Err(Error::Custom(2)));
        assert_eq!(head, initial);
        advance(&mut head, MAINNET, &leaf.block).unwrap();
        assert_eq!(&head[..8], ETH_FINAL);
        assert_eq!(&head[40..72], leaf.block);
        assert_eq!(&head[132..164], leaf.beacon);
        assert_eq!(&head[164..172], 15_876_128u64.to_be_bytes());
        assert_eq!(head[8..40], initial[8..40]);
        assert_eq!(head[72..132], initial[72..132]);
        assert_eq!(head[172..], initial[172..]);
        let prior = head;
        assert_eq!(
            advance(&mut head, MAINNET, &leaf.block),
            Err(Error::Custom(1))
        );
        assert_eq!(head, prior);
    }

    #[test]
    fn independent_bootstrap_domain_and_time_are_required() {
        let pin = historical_mainnet();
        for anchor in [
            Anchor {
                beacon: [5; 32],
                ..pin
            },
            Anchor {
                genesis: [6; 32],
                ..pin
            },
            Anchor {
                observed: 15_876_205,
                ..pin
            },
        ] {
            let mut head = genesis(anchor, [7; 32], 1, [2; 20], [3; 32]);
            let before = head;
            assert_eq!(advance(&mut head, MAINNET, &[0; 32]), Err(Error::Custom(1)));
            assert_eq!(head, before);
        }
    }
}
