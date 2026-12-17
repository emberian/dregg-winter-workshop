//! Instructions for the fill adapter's checked Ethereum head
//! (dreggference/crates/dreggference-fill-adapter/src/light.rs): create and
//! anchor a head (the adapter's upgrade authority, op 9), upload and seal a
//! sync committee (anyone, ops 4 and 10), and stage a light-client step
//! and advance the head with it (anyone, ops 4 and 12). The encoding of a
//! step and its committees comes from `checkpoint_relay::ethereum::onchain`.
use super::{ix_create_scan_evidence_account, AccountMeta, Address, Instruction, Relay};
use dreggference_wire::solana_fill::evidence::HEAD_ACCOUNT_BYTES;

/// Staging prefix, 512 affine keys and the aggregate key, sealed root.
pub const COMMITTEE_KEYS: usize = 512 * 96 + 48;
pub const COMMITTEE_BYTES: usize = 12 + COMMITTEE_KEYS + 32;

/// One keypair per uploaded account. Each upload packet needs its signer
/// and the payer. Closing in a later transaction returns the rent.
pub struct Page {
    pub signer: Address,
    pub upload: Vec<Vec<Instruction>>,
    pub close: Instruction,
}

fn upload(
    adapter: Address,
    payer: Address,
    key: Address,
    bytes: &[u8],
    size: usize,
    rent: u64,
) -> Page {
    let relay = Relay {
        payer,
        checkpoint: key,
        result: key,
        rent,
    };
    let mut packets = Vec::new();
    for (j, chunk) in bytes.chunks(Relay::PAGE).enumerate() {
        let mut packet = Vec::new();
        if j == 0 {
            packet.push(ix_create_scan_evidence_account(&adapter, &payer, &key, rent, size));
        }
        packet.push(relay.chunk(adapter, 4, j * Relay::PAGE, chunk));
        packets.push(packet);
    }
    Page {
        signer: key,
        upload: packets,
        close: relay.close(adapter),
    }
}

/// Create a head account and anchor it. The authority is the adapter's
/// upgrade authority; `data` is `onchain::anchor`'s output.
pub fn anchor(
    adapter: Address,
    authority: Address,
    head: Address,
    data: &[u8],
    rent: impl Fn(usize) -> u64,
) -> [Instruction; 2] {
    let (programdata, _) = Address::find_program_address(&[adapter.as_ref()], &crate::loader_program_address());
    [
        ix_create_scan_evidence_account(
            &adapter,
            &authority,
            &head,
            rent(HEAD_ACCOUNT_BYTES),
            HEAD_ACCOUNT_BYTES,
        ),
        Instruction {
            program_id: adapter,
            accounts: vec![
                AccountMeta::new_readonly(authority, true),
                AccountMeta::new(head, false),
                AccountMeta::new_readonly(adapter, false),
                AccountMeta::new_readonly(programdata, false),
            ],
            data: [&[9][..], data].concat(),
        },
    ]
}

/// Upload one committee (`onchain::committee`, 49,200 bytes) under a
/// fresh key and seal it. Anyone may seal; the account is named by the
/// root of its keys.
pub fn committee(
    adapter: Address,
    payer: Address,
    key: Address,
    keys: &[u8],
    rent: impl Fn(usize) -> u64,
) -> Result<(Page, Instruction), &'static str> {
    if keys.len() != COMMITTEE_KEYS {
        return Err("committee size");
    }
    let page = upload(adapter, payer, key, keys, COMMITTEE_BYTES, rent(COMMITTEE_BYTES));
    let seal = Instruction {
        program_id: adapter,
        accounts: vec![AccountMeta::new(key, true)],
        data: vec![10],
    };
    Ok((page, seal))
}

pub fn page_count(size: usize) -> Result<usize, &'static str> {
    if !(9..=65_535).contains(&size) {
        return Err("light-client step size");
    }
    Ok(size.div_ceil(65_535))
}

/// Stage a step (`onchain::advance`'s update bytes) and advance `head`
/// with it. `committees` are the sealed current committee and, for a
/// handoff, the next one. `expected` is the execution block the step must
/// finalize.
pub fn stage(
    adapter: Address,
    payer: Address,
    head: Address,
    committees: &[Address],
    pages: &[Address],
    update: &[u8],
    expected: [u8; 32],
    rent: impl Fn(usize) -> u64,
) -> Result<(Vec<Page>, Instruction), &'static str> {
    if pages.len() != page_count(update.len())? || !(1..=2).contains(&committees.len()) {
        return Err("light-client step accounts");
    }
    let mut output = Vec::new();
    let mut accounts = vec![AccountMeta::new(head, false)];
    accounts.extend(committees.iter().map(|c| AccountMeta::new_readonly(*c, false)));
    let width = update.len().div_ceil(pages.len());
    for (i, part) in update.chunks(width).enumerate() {
        let key = pages[i];
        if key == payer
            || key == adapter
            || key == head
            || committees.contains(&key)
            || pages[..i].contains(&key)
        {
            return Err("distinct upload keys");
        }
        let size = 12 + part.len();
        output.push(upload(adapter, payer, key, part, size, rent(size)));
        accounts.push(AccountMeta::new_readonly(key, false));
    }
    let mut data = vec![12, committees.len() as u8];
    data.extend(expected);
    Ok((
        output,
        Instruction {
            program_id: adapter,
            accounts,
            data,
        },
    ))
}
