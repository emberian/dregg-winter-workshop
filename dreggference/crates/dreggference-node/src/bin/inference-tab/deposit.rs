//! Direct public deposit of a native Devnet channel through
//! [`dreggference_node::inference_funding::deposit`]. Its note preimage,
//! depositor and amount are public on chain. The seed, channel secret,
//! payee / refund credentials and prompts never enter the transaction.
use super::*;
use dreggference_node::inference_funding::deposit;
pub(super) use deposit::{check, state};

#[allow(clippy::too_many_arguments)]
pub(super) fn fund(
    dir: &Path,
    pool: &FundingPool,
    vk: Address,
    rpc: &mut RpcChainClient,
    worker: [u8; 32],
    buyer: &WalletPublicDescriptor,
    payer_path: &Path,
    ticks: u64,
) -> Result<()> {
    if !valid_ticks(ticks) {
        return Err("unsupported lease size".into());
    }
    if dir.join("seed").try_exists()? || dir.join("grant.json").try_exists()? {
        return Err("reservation already exists, refusing another deposit".into());
    }
    deposit::check(pool, vk, rpc)?;
    let raw: Zeroizing<Vec<u8>> = Zeroizing::new(private_json(payer_path)?);
    let payer =
        solana_keypair::Keypair::try_from(raw.as_slice()).map_err(|_| "invalid local fee payer")?;
    let seed = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "entropy")?);
    let slot = rpc.get_slot()?;
    let terms = Terms::open_registered(
        &seed,
        ticks,
        PRICE,
        slot.checked_add(LEASE_SLOTS).ok_or("slot overflow")?,
        worker,
        buyer.owner_root,
    )
    .map_err(|_| "invalid terms")?;
    let amount = terms.registered_amount().map_err(|_| "invalid lease")?;
    if amount != PRICE * ticks {
        return Err("reservation did not commit the requested number of ticks".into());
    }
    let secret = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "entropy")?);
    let salt = Zeroizing::new(draw_os_bytes::<24>().map_err(|_| "entropy")?);
    // Retain the payer seed and the slot floor before the deposit; the
    // library retains the exact opening before it sends.
    save(dir, "seed", &*seed, false)?;
    save(dir, "slot", &slot.to_le_bytes(), false)?;
    let funded = deposit::deposit(
        dir, pool, rpc, &payer, terms, amount, &secret, &salt, buyer, None,
    )?;
    eprintln!(
        "Devnet deposit {} at slot {}, {} lamports reserved through slot {}",
        funded.signature, funded.slot, amount, terms.expiry_slot
    );
    save(dir, "slot", &funded.slot.to_le_bytes(), true)?;
    Ok(())
}
