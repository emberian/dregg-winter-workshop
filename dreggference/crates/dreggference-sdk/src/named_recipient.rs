//! Strict online delivery when a user explicitly chose an existing contact.
//! No missing-name fallback. The caller authenticates the directory snapshot,
//! current era, and the recipient's delivery key and guardian policy separately.
use crate::{
    dreggfi_router::WalletPublicDescriptor,
    oblivious_naming::{
        NamingScopeMode, ObliviousLookupResult, OnlinePirResolution, PetnameBook,
        ResolvedNameRecord,
    },
};
mod invoice;
pub use invoice::*;

/// Values pinned at enrolment. A name and an owner alone do not bind a
/// particular ML-KEM encryption key. Reconfirm changes before retrying.
#[derive(Clone, Copy)]
pub struct ContactPin<'a> {
    pub petname: &'a str,
    pub directory_scope: [u8; 32],
    pub dir_id: [u8; 32],
    pub guardian_policy_root: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactError {
    WrongScope,
    UnknownContact,
    WrongName,
    LookupFailed,
    Missing,
    Expired,
    WrongKey,
    PinRejected,
}
impl std::fmt::Display for ContactError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "named recipient refused ({self:?})")
    }
}
impl std::error::Error for ContactError {}

/// Resolution of a contact whom the user approved before: against the pins they keep, and never by a fallback.
pub struct ContactResolver;

impl ContactResolver {
    /// Resolve a pre-approved wallet for a JoinSplit output, watcher handoff
    /// or other descriptor consumer. Preserve the updated book before sending.
    /// The local policy treats the directory lease end as exclusive. This
    /// establishes the destination only. Spending requires separate authority.
    pub fn resolve_pinned_wallet(
        book: &mut PetnameBook,
        pin: ContactPin<'_>,
        mode: &NamingScopeMode,
        current_era: u64,
        pir: OnlinePirResolution<'_>,
    ) -> Result<WalletPublicDescriptor, ContactError> {
        Self::resolve_pinned_record(book, pin, mode, current_era, pir).map(|(wallet, _)| wallet)
    }

    /// Retain policy evidence from the same authenticated opening. Consumers
    /// with additional checks can stage the cursor updates on a book clone.
    pub(crate) fn resolve_pinned_record(
        book: &mut PetnameBook,
        pin: ContactPin<'_>,
        mode: &NamingScopeMode,
        current_era: u64,
        pir: OnlinePirResolution<'_>,
    ) -> Result<(WalletPublicDescriptor, ResolvedNameRecord), ContactError> {
        use ContactError::*;
        if pin.directory_scope == [0; 32] || pin.directory_scope != pir.trusted_root.directory_scope
        {
            return Err(WrongScope);
        }
        let entry = book
            .get_by_petname(pin.petname)
            .map_err(|_| UnknownContact)?
            .ok_or(UnknownContact)?;
        // The skeleton is for collision detection. Require exact local choice.
        if entry.display_petname != pin.petname
            || entry.pinned_name_key != mode.derive_name_key().map_err(|_| WrongName)?
        {
            return Err(WrongName);
        }
        let result = pir
            .client
            .lookup_mode(
                pir.mirror,
                pir.prestaged_gap,
                pir.prestaged_record,
                pir.trusted_root,
                mode,
                pir.scoped_public_reader,
            )
            .map_err(|_| LookupFailed)?;
        let ObliviousLookupResult::Found(resolved) = result else {
            return Err(Missing);
        };
        if resolved.record.lease_era <= current_era {
            return Err(Expired);
        }
        if resolved.record.dir_id() != pin.dir_id {
            return Err(WrongKey);
        }
        let recipient = WalletPublicDescriptor {
            owner_root: resolved.owner_auth_root,
            guardian_policy_root: pin.guardian_policy_root,
            pk_prf: resolved.record.pk_prf,
            dir_id: pin.dir_id,
            ek_1024: resolved.record.ek_mlkem1024,
        };
        recipient.verify().map_err(|_| WrongKey)?;
        book.verify_resolved_mode_and_advance(mode, &resolved, pir.trusted_root.epoch)
            .map_err(|_| PinRejected)?
            .ok_or(UnknownContact)?;
        Ok((recipient, resolved))
    }
}
