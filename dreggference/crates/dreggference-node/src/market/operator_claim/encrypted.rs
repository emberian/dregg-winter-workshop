//! Recover an R1 operator's own paid lease. The ordered host independently
//! checks the final buyer-authorized voucher before disclosing a witness.
use super::{
    escrow, read, Payment, ReservationRequest, Result, ShieldedPayWordVerifier, Source,
    TabTickFrame, Terms, Word, LEAF_LIMIT, MLDSA44_SIG_LEN, quote, TAB_TICK_WIRE_BYTES,
};
use dreggference_node::{derive_operator_keys, paid_service::r1};
use dreggference_wire::receipt::sha256;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use std::{
    fs::{File, OpenOptions},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};
use zeroize::Zeroizing;

pub(in crate::market) fn encrypted_job(root: &Path, leaf: Word) -> PathBuf {
    root.join(leaf.iter().map(|b| format!("{b:02x}")).collect::<String>())
}

fn directory(path: &Path) -> Result<File> {
    let dir = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(path)?;
    if dir.metadata()?.mode() & 0o077 != 0 {
        return Err("expected a private encrypted operator directory".into());
    }
    Ok(dir)
}

fn voucher(
    job: &Path,
    leaf: Word,
    terms: Terms,
    scope: Word,
    expected: u32,
) -> Result<TabTickFrame> {
    let capacity = read(&job.join("ticks"), 1, true)?;
    if capacity.as_slice() != [u8::try_from(terms.max_ticks)?]
        || !(1..=4).contains(&expected)
        || u64::from(expected) > terms.max_ticks
    {
        return Err("wrong encrypted capacity or requested tick".into());
    }
    let earned = read(&job.join("earned"), TAB_TICK_WIRE_BYTES, true)?;
    let mut verifier =
        ShieldedPayWordVerifier::new(terms, scope, 5).map_err(|_| "invalid encrypted terms")?;
    verifier
        .verify_wire_tick(&earned)
        .map_err(|_| "invalid earned encrypted voucher")?;
    let frame = TabTickFrame::from_wire_bytes(&earned).map_err(|_| "wrong encrypted frame")?;
    // Credit alone grants computation, never payment. An interrupted mailbox
    // publication must finish an exact redelivery before we can close it.
    let credit = read(&job.join("credit"), 33, true)?;
    if frame.tick != expected
        || credit.len() != 33
        || credit[..32] != leaf
        || u32::from(credit[32]) != expected
    {
        return Err("encrypted voucher and retained credit disagree".into());
    }
    Ok(frame)
}

pub(in crate::market) fn recover_encrypted(
    root: &Path,
    leaf: Word,
    expected: u32,
) -> Result<Payment> {
    if super::super::tier() != SolanaSecurityTier::Everyday80 {
        return Err("encrypted R1 leases require Everyday80".into());
    }
    // Signer::open uses this exact directory lock, including while it
    // commits the voucher and credit as separate durable records.
    let signer = directory(root)?;
    signer
        .try_lock()
        .map_err(|_| "stop the encrypted signer before collecting")?;
    let job = encrypted_job(root, leaf);
    let _grant = directory(&job)?;
    let master = read(&root.join("master"), 33, true)?;
    if master.len() != 33 || !matches!(master[0], 43 | 45) {
        return Err("wrong encrypted operator identity or wallet".into());
    }
    let wallet = escrow::operator_wallet::for_payout(master[0])?;
    let keys = derive_operator_keys(master[1..].try_into()?);
    if read(&root.join("key"), 57, true)?.as_slice() != keys.ed448.as_seed() {
        return Err("worker identity differs from signer".into());
    }
    let mut public = [0; 89];
    public[..57].copy_from_slice(&keys.ed448_verifying_key().0);
    public[57..].copy_from_slice(&keys.mldsa44.pk_hash());

    let body = read(&job.join("reservation"), ReservationRequest::MAX_LEN, true)?;
    let request = ReservationRequest::from_bytes(&body)?;
    let acceptance = read(&job.join("acceptance"), MLDSA44_SIG_LEN, true)?;
    r1::check(&request, &public, acceptance.as_slice().try_into()?)?;
    let terms = request.terms;
    if request.leaf != leaf
        || (terms.max_ticks == 5 && master[0] != 43)
        || request.offer.attestation.pk != *keys.mldsa44.pk()
        || terms.payee_owner_root != escrow::descriptor(*wallet)?.owner_root
    {
        return Err("encrypted award differs from selected operator or leaf".into());
    }

    let channel = read(&job.join("channel"), 92, true)?;
    if channel.len() != 92 {
        return Err("wrong encrypted channel record size".into());
    }
    let secret = Zeroizing::new(Word::try_from(&channel[..32])?);
    let salt = Zeroizing::new(<[u8; 24]>::try_from(&channel[32..56])?);
    let funding: Word = channel[56..88].try_into()?;
    let index = u32::from_le_bytes(channel[88..].try_into()?);
    let amount = terms
        .registered_amount()
        .map_err(|_| "invalid encrypted reserve")?;
    if funding == [0; 32]
        || index >= LEAF_LIMIT
        || terms
            .channel_note(quote(), amount, &secret, *salt)
            .commitment()
            != leaf
    {
        return Err("encrypted opening differs from funded reservation".into());
    }
    let frame = voucher(&job, leaf, terms, request.plan.request.scope, expected)?;
    // Bind the cache key to this signer and original funding checkpoint.
    // The common claim context also authenticates the refreshed head,
    // reservation digest, exact payment, recipient and proof tier.
    let mut cache = blake3::Hasher::new_derive_key("dreggference/r1/claim-cache-key/v1");
    cache.update(&master);
    cache.update(&funding);
    cache.update(&index.to_le_bytes());
    cache.update(&leaf);
    Ok(Payment {
        request,
        reservation: sha256(&[&body]),
        frame,
        key: keys.mldsa44,
        cache_key: Zeroizing::new(*cache.finalize().as_bytes()),
        secret,
        salt,
        source: Source::Encrypted {
            _signer: signer,
            wallet,
            job,
            funding,
            index,
        },
    })
}

#[path = "../../../../dreggference-sdk/examples/private_purchase/tender/seat_record.rs"]
#[allow(dead_code)]
mod seat_record;

impl Payment {
    /// Called only after compact::collect confirms the exact signed effects.
    /// The operator lock in Source::Encrypted remains live until after sync.
    /// Leave the active pointer to Signer::open. A late replay must never
    /// overwrite a second job which has meanwhile acquired that pointer.
    pub(in crate::market) fn retire_paid_seat(&self) -> Result<()> {
        let Source::Encrypted { job, .. } = &self.source else {
            return Err("expected an encrypted lease".into());
        };
        let seat = job.parent().ok_or("missing signer state")?.join("seat");
        // Historical wallets without a seat can still prove their earnings.
        // Signer::open separately refuses new work on a missing journal.
        if !seat.try_exists()? {
            return Ok(());
        }
        let record = seat_record::for_hold(&self.request, true)?;
        if !job.join("released").try_exists()?
            && read(&seat, record.len(), true)?.as_slice() != record
        {
            return Err("payment confirmed but capacity belongs to a different lease".into());
        }
        super::immutable(job, "released", &record)
    }
}

#[cfg(test)]
mod tests {
    use super::super::close::retain;
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    #[test]
    fn encrypted_mailbox_authenticates_relative_earnings_and_never_pays_tick_five() -> Result<()> {
        let scope = [8; 32];
        for (capacity, earned) in [(5, 1), (5, 4), (1, 1), (2, 2), (3, 3)] {
            let dir = tempfile::tempdir()?;
            let job = dir.path();
            let mut payer =
                ShieldedPayWordPayer::new([1; 32], scope, capacity, 2, 500, [2; 32], [3; 32])
                    .map_err(|e| format!("{e:?}"))?;
            let terms = *payer.terms();
            let leaf = terms
                .channel_note(quote(), capacity * 2, &[5; 32], [6; 24])
                .commitment();
            let frame = payer.issue_tick(earned).map_err(|e| format!("{e:?}"))?;
            let credit = |tick| [leaf.as_slice(), &[tick]].concat();
            retain(job, "ticks", &[capacity as u8])?;
            retain(job, "credit", &credit(earned as u8))?;
            assert!(voucher(job, leaf, terms, scope, earned).is_err());
            retain(job, "earned", &frame.to_wire_bytes())?;
            assert!(voucher(job, leaf, terms, scope, earned)? == frame);
            assert!(voucher(job, leaf, terms, [7; 32], earned).is_err());
            assert!(voucher(job, leaf, terms, scope, earned - 1).is_err());
            std::fs::write(job.join("credit"), credit(earned as u8 - 1))?;
            assert!(voucher(job, leaf, terms, scope, earned).is_err());
            if capacity == 5 {
                let fifth = payer.issue_tick(5).map_err(|e| format!("{e:?}"))?;
                std::fs::write(job.join("earned"), fifth.to_wire_bytes())?;
                std::fs::write(job.join("credit"), credit(5))?;
                assert!(voucher(job, leaf, terms, scope, 5).is_err());
            }
        }
        Ok(())
    }
}
