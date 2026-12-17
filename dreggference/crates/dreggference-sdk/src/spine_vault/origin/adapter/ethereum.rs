//! Submit a Fulu bootstrap and finality update through existing adapter
//! staging accounts. Pages may be closed independently after publication.
use super::{ix_create_scan_evidence_account, AccountMeta, Address, Instruction, Relay};
use dreggference_wire::solana_fill::evidence::{ETH_HEAD, ETH_WRITER};

/// One keypair per part. Each upload packet needs its part signer and payer.
/// Only the payer signs publication. Closing in a later transaction keeps
/// the proof read-only during verification.
pub struct Page {
    pub signer: Address,
    pub upload: Vec<Vec<Instruction>>,
    pub close: Instruction,
}

pub fn page_count(size: usize) -> Result<usize, &'static str> {
    if !(92..=192 * 1024).contains(&size) {
        return Err("Ethereum evidence size");
    }
    Ok(size.div_ceil(65_535))
}

pub fn stage(
    adapter: Address,
    payer: Address,
    pages: &[Address],
    evidence: &[u8],
    expected: [u8; 32],
    rent: impl Fn(usize) -> u64,
) -> Result<(Vec<Page>, Instruction), &'static str> {
    if pages.len() != page_count(evidence.len())? {
        return Err("Ethereum page count");
    }
    let mut output = Vec::new();
    let mut accounts = vec![AccountMeta::new(ETH_HEAD.into(), false)];
    let width = evidence.len().div_ceil(pages.len());
    for (i, part) in evidence.chunks(width).enumerate() {
        let key = pages[i];
        if key == payer
            || key == adapter
            || key.to_bytes() == ETH_HEAD
            || key.to_bytes() == ETH_WRITER
            || pages[..i].contains(&key)
        {
            return Err("distinct upload keys");
        }
        let size = 12 + part.len();
        let relay = Relay {
            payer,
            checkpoint: ETH_HEAD.into(),
            result: key,
            rent: rent(size),
        };
        let mut upload = Vec::new();
        for (j, chunk) in part.chunks(Relay::PAGE).enumerate() {
            let mut packet = Vec::new();
            if j == 0 {
                packet.push(ix_create_scan_evidence_account(
                    &adapter, &payer, &key, relay.rent, size,
                ));
            }
            packet.push(relay.chunk(adapter, 4, j * Relay::PAGE, chunk));
            upload.push(packet);
        }
        output.push(Page {
            signer: key,
            upload,
            close: relay.close(adapter),
        });
        accounts.push(AccountMeta::new_readonly(key, false));
    }
    Ok((
        output,
        Instruction {
            program_id: ETH_WRITER.into(),
            accounts,
            data: expected.to_vec(),
        },
    ))
}
