//! Route a private cross-chain order to a named solver. A solver's
//! scoped-secret name resolves to its Authmesh principal: the record's
//! owner_cap_commit pins its ML-DSA-44 key, and the principal id is the
//! holder whose capability slot carries the endorsement grant. The solver's
//! profile (slot, payout, introduction tick) is an untrusted proposal until
//! the solver signs a reply over it with the pinned key. The wallet separately
//! trusts the current directory checkpoint, petnames, Bushel deployment,
//! service, clocks and order. Use a dedicated object and zero-budget operation
//! for endorsements. No grant authorizes a transfer.
//!
//! Send only the encrypted request. A reply is a signature by the named key.
//! Select before reserving an order, and persist the selected pin with the
//! payment. Never fail over an already dispatched payment to a second solver.

use crate::{
    named_recipient::{ContactError, ContactPin},
    oblivious_naming::{
        principal_pin, DirectoryRoot, NamingScopeMode, OnlinePirResolution, PetnameBook,
        PrincipalPin, UnifiedAddressResolver,
    },
};
use dregg_authmesh::{AuthCtx, Mldsa44Keyring};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dregg_onion::hornet::{AffineBackwardPacket, AffineSurbEnvelope, SURB_E2E_TAG_LEN};
use dreggference_wire::{interchain::CrossChainCoReceiptTerms as Terms, receipt::sha256};
use dsig_field::rng::XofRng;
use panzk_passkey::prf_custody::{seal_note_discovery, FaceIdPrfCustody, NoteDiscoveryEnvelope};
use panzk_zkvm::bushel_host::{
    cap_digest, BushelHost, CallAuthenticator, Digest50, FloorChecker, HostId, PrincipalId,
    Target,
};

type Digest = [u8; 32];
pub const ENDORSE_ORDER: u32 = 0;
const MAGIC: &[u8; 8] = b"DRGSOL01";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SolverService {
    pub host_id: HostId,
    pub issuer: PrincipalId,
    pub target: Target,
}

/// What a solver proposes alongside its contact, untrusted until the solver
/// signs a reply over its commitment. A slot number can be reused. Bind each
/// request separately to the current derivation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SolverProfile {
    pub service: SolverService,
    pub slot: u32,
    pub payout: [u8; 20],
    /// Tick for the record's one-use onion introduction.
    pub intro_tick: u64,
}

impl SolverProfile {
    /// The digest of the profile as proposed by `holder`, the principal the
    /// solver's name resolves to.
    pub fn commitment(&self, holder: PrincipalId) -> Digest {
        sha256(&[
            b"dreggference/evm-origin-solver/v2",
            &self.service.host_id,
            &self.service.issuer.to_le_bytes(),
            &self.service.target.0.to_le_bytes(),
            &self.service.target.1.to_le_bytes(),
            &holder.to_le_bytes(),
            &self.slot.to_le_bytes(),
            &self.payout,
            &self.intro_tick.to_le_bytes(),
        ])
    }

    /// The digest of `holder`'s capability in the profile's slot when it lets
    /// the holder endorse orders on the service object for the service's
    /// issuer at `era`, with no budget. The issuer and the clock are the
    /// wallet's; the decision is Authmesh's (`AuthCtx::acts_for`), on the grant
    /// the host's capability table holds for the holder.
    fn credential<A: CallAuthenticator, F: FloorChecker>(
        &self,
        host: &BushelHost<A, F>,
        service: SolverService,
        holder: PrincipalId,
        era: u64,
    ) -> Option<Digest50> {
        if self.service != service
            || service.host_id == [0; 32]
            || host.host_id() != &service.host_id
            || service.issuer == holder
            || self.payout == [0; 20]
        {
            return None;
        }
        let cap = host.caps().slot(holder, self.slot)?;
        if cap.grant.holder != holder || cap.grant.cap != 0 {
            return None;
        }
        let ctx = AuthCtx::of_grant(cap.grant.clone(), service.target, era)?;
        (ctx.acts_for(ENDORSE_ORDER) == service.issuer).then(|| cap_digest(cap))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RouteError {
    Contact(ContactError),
    WrongProfile,
    NoDelegation,
    InvalidOrder,
    BadEnvelope,
    IntroductionUnavailable,
    NoEligibleReply,
}

#[derive(Clone, Copy)]
pub struct RoutePolicy<'a> {
    pub service: SolverService,
    /// All terms are exact except sell_amount, the upper bound on the
    /// source charge. Each solver endorses principal + its proposed fee.
    pub terms: &'a Terms,
    pub principal: u128,
    /// Trusted wall clock in the same units as the order deadline.
    pub timestamp: u64,
    /// Trusted directory lease and delegation clock.
    pub era: u64,
}

fn response_message(plain: &[u8], dir_id: &Digest) -> Digest {
    sha256(&[b"dreggference/endorse-order/v1", dir_id, plain])
}

/// Retain locally while waiting. Absence of a reply conveys no authority.
pub struct Solicitation {
    encrypted: Vec<u8>,
    introduction: Option<AffineSurbEnvelope>,
    issued_at: u64,
    issued_era: u64,
    profile: SolverProfile,
    holder: PrincipalId,
    holder_pin: PrincipalPin,
    credential: Digest50,
    terms: Terms,
    fee: u64,
    directory: DirectoryRoot,
    lease_era: u64,
    petname: String,
    name_key: Digest50,
    owner: Digest,
    dir_id: Digest,
    guardian: Digest,
    sequence: u64,
    message: Digest,
    pin: Digest,
}

impl Solicitation {
    /// The inner DRGDISC2 frame, also usable on an established channel.
    pub fn encrypted(&self) -> &[u8] {
        &self.encrypted
    }

    /// Route the encrypted request through the intro SURB in this very
    /// directory record. The caller must atomically reserve the ticket digest
    /// across lookups and restarts before returning true. Don't retry a used
    /// ticket. A different reader may already have spent it at the relays.
    pub fn introduce(
        &mut self,
        reserve: impl FnOnce(Digest) -> bool,
    ) -> Result<AffineBackwardPacket, RouteError> {
        let intro = self
            .introduction
            .take()
            .ok_or(RouteError::IntroductionUnavailable)?;
        if !reserve(sha256(&[
            b"dreggference/solver-introduction/v1",
            &intro.to_bytes(),
        ])) {
            return Err(RouteError::IntroductionUnavailable);
        }
        intro
            .try_seal_reply(
                self.profile.intro_tick,
                self.encrypted.len() + SURB_E2E_TAG_LEN,
                &self.encrypted,
            )
            .map_err(|_| RouteError::BadEnvelope)
    }
}

impl RoutePolicy<'_> {
    /// Construct the exact order without changing the principal, destination
    /// or any other field. The separate wallet limits still apply on funding.
    pub fn offer(&self, fee: u64) -> Result<Terms, RouteError> {
        let sell_amount = self
            .principal
            .checked_add(u128::from(fee))
            .ok_or(RouteError::InvalidOrder)?;
        if self.principal == 0
            || sell_amount > self.terms.sell_amount
            || self.terms.validate().is_err()
            || self.terms.target_proceeds_cm == [0; 32]
            || self.terms.drglink_bus_commit48 == [0; 48]
            || self.terms.expiry_timestamp == u64::MAX
            || self.timestamp >= self.terms.expiry_timestamp
        {
            return Err(RouteError::InvalidOrder);
        }
        Ok(Terms {
            sell_amount,
            ..*self.terms
        })
    }

    /// Resolve and check authority before disclosing the proposed order. Save
    /// the updated PetnameBook even when the participant never responds.
    pub fn solicit<A: CallAuthenticator, F: FloorChecker>(
        &self,
        host: &BushelHost<A, F>,
        book: &mut PetnameBook,
        pin: ContactPin<'_>,
        mode: &NamingScopeMode,
        pir: OnlinePirResolution<'_>,
        profile: SolverProfile,
        fee: u64,
    ) -> Result<Solicitation, RouteError> {
        if !matches!(mode, NamingScopeMode::ScopedSecret { .. }) {
            return Err(RouteError::WrongProfile);
        }
        let terms = self.offer(fee)?;
        let petname = pin.petname.to_owned();
        let directory = *pir.trusted_root;
        let (wallet, resolved) =
            UnifiedAddressResolver::resolve_pinned_record(book, pin, mode, self.era, pir)
                .map_err(RouteError::Contact)?;
        let holder = resolved.principal_id().ok_or(RouteError::WrongProfile)?;
        let credential = profile
            .credential(host, self.service, holder, self.era)
            .ok_or(RouteError::NoDelegation)?;
        let intro = AffineSurbEnvelope::from_bytes(
            resolved.record.onion_surb_mode,
            &resolved.record.onion_intro_surb,
        )
        .map_err(|_| RouteError::BadEnvelope)?;

        // 506 bytes fit in the standard 512-byte plaintext bucket including
        // its length prefix. The nonce prevents reusing a previous reply.
        let mut nonce = [0; 32];
        XofRng::from_os()
            .map_err(|_| RouteError::BadEnvelope)?
            .fill(&mut nonce);
        let plain = [
            &MAGIC[..],
            &profile.commitment(holder),
            &terms.encode(),
            &fee.to_le_bytes(),
            &credential,
            &nonce,
        ]
        .concat();
        let encrypted = seal_note_discovery(&wallet.ek_1024, &wallet.dir_id, &plain)
            .and_then(|e| e.encode())
            .map_err(|_| RouteError::BadEnvelope)?;
        // Stable across new challenges to the same unchanged participant.
        // No private local label, salt or fresh response nonce goes on chain.
        let pin = sha256(&[
            b"dreggference/solver-route/v1",
            &directory.directory_scope,
            &resolved.name_key,
            &resolved.record.record_seq.to_le_bytes(),
            &wallet.owner_root,
            &wallet.dir_id,
            &profile.commitment(holder),
            &credential,
            &terms.encode(),
            &fee.to_le_bytes(),
        ]);
        Ok(Solicitation {
            encrypted,
            introduction: Some(intro),
            issued_at: self.timestamp,
            issued_era: self.era,
            profile,
            holder,
            holder_pin: resolved.record.owner_cap_commit,
            credential,
            terms,
            fee,
            directory,
            lease_era: resolved.record.lease_era,
            petname,
            name_key: resolved.name_key,
            owner: wallet.owner_root,
            dir_id: wallet.dir_id,
            guardian: wallet.guardian_policy_root,
            sequence: resolved.record.record_seq,
            message: response_message(&plain, &wallet.dir_id),
            pin,
        })
    }

    /// Choose the lowest fee among live, authorized responses in preference
    /// order. Supply a fresh policy, current authenticated root and book.
    /// Pass the wallet's current contact pins alongside each reply, and the
    /// verifying key and signature of each reply. The key must be the one the
    /// solver's name pins. Names and owners alone cannot detect a local change
    /// of the delivery-key pin.
    pub fn select<'a, 'b, A: CallAuthenticator, F: FloorChecker>(
        &self,
        host: &BushelHost<A, F>,
        book: &'a PetnameBook,
        directory: &'a DirectoryRoot,
        replies: impl IntoIterator<Item = (&'b Solicitation, ContactPin<'b>, Option<Reply<'b>>)>,
    ) -> Result<ApprovedRoute<'a>, RouteError> {
        let chosen = replies
            .into_iter()
            .filter_map(|(q, pin, reply)| {
                let reply = reply?;
                let mut named = Mldsa44Keyring::new();
                if principal_pin(reply.key) != q.holder_pin
                    || named.enroll_key(*reply.key) != Some(q.holder)
                {
                    return None;
                }
                let entry = book.get_by_petname(&q.petname).ok()??;
                if q.terms != self.offer(q.fee).ok()?
                    || q.directory != *directory
                    || pin.directory_scope != directory.directory_scope
                    || pin.petname != q.petname
                    || pin.guardian_policy_root != q.guardian
                    || pin.dir_id != q.dir_id
                    || self.timestamp < q.issued_at
                    || self.era < q.issued_era
                    || self.era >= q.lease_era
                    || entry.display_petname != q.petname
                    || entry.pinned_name_key != q.name_key
                    || entry.owner_auth_root != q.owner
                    || entry.min_record_seq != q.sequence
                    || entry.last_verified_epoch != directory.epoch
                    || q.profile.credential(host, self.service, q.holder, self.era)?
                        != q.credential
                    || !named.verify(q.holder, &q.message, reply.signature)
                {
                    return None;
                }
                Some(q)
            })
            .min_by_key(|q| q.fee)
            .ok_or(RouteError::NoEligibleReply)?;
        Ok(ApprovedRoute {
            terms: chosen.terms,
            fee: chosen.fee,
            payout: chosen.profile.payout,
            pin: chosen.pin,
            _checkpoint: directory,
        })
    }
}

/// A solver's answer to a solicitation: its ML-DSA-44 verifying key and its
/// signature, under `MLDSA44_AUTH_CONTEXT`, over [`Endorsement::message`].
#[derive(Clone, Copy)]
pub struct Reply<'a> {
    pub key: &'a [u8; MLDSA44_PK_LEN],
    pub signature: &'a [u8],
}

/// The solver inspects all fields and its own live grant before signing
/// message(). A request alone is neither a paid order nor proof of funding.
pub struct Endorsement {
    terms: Terms,
    fee: u64,
    credential: Digest50,
    message: Digest,
}

impl Endorsement {
    /// Independently check the solver's expected terms and live delegation.
    /// `holder` is the solver's own principal, the one its name pins. The
    /// solver must also review the exact fee before signing.
    pub fn open<A: CallAuthenticator, F: FloorChecker>(
        custody: &FaceIdPrfCustody,
        profile: SolverProfile,
        holder: PrincipalId,
        encrypted: &[u8],
        host: &BushelHost<A, F>,
        policy: RoutePolicy<'_>,
    ) -> Result<Self, RouteError> {
        use RouteError::BadEnvelope;
        let env = NoteDiscoveryEnvelope::decode(encrypted).map_err(|_| BadEnvelope)?;
        let bytes = custody.open_note_discovery(&env).map_err(|_| BadEnvelope)?;
        const END: usize = 40 + Terms::LEN;
        if bytes.len() != END + 8 + 50 + 32
            || &bytes[..8] != MAGIC
            || bytes[8..40] != profile.commitment(holder)
        {
            return Err(BadEnvelope);
        }
        let terms = Terms::decode(&bytes[40..END]).ok_or(BadEnvelope)?;
        let fee = u64::from_le_bytes(bytes[END..END + 8].try_into().unwrap());
        if terms != policy.offer(fee)? {
            return Err(RouteError::InvalidOrder);
        }
        let credential = profile
            .credential(host, policy.service, holder, policy.era)
            .ok_or(RouteError::NoDelegation)?;
        if credential != bytes[END + 8..END + 58] {
            return Err(RouteError::NoDelegation);
        }
        Ok(Self {
            terms,
            fee,
            credential,
            message: response_message(&bytes, &custody.dir_id()),
        })
    }
    pub fn terms(&self) -> &Terms {
        &self.terms
    }
    pub fn fee(&self) -> u64 {
        self.fee
    }
    pub fn credential(&self) -> Digest50 {
        self.credential
    }
    pub fn message(&self) -> Digest {
        self.message
    }
}

/// Local approval only. The controller must still authorize and record the
/// exact invoice and source charge. No revocation can recall a sent order.
pub struct ApprovedRoute<'a> {
    _checkpoint: &'a DirectoryRoot,
    terms: Terms,
    fee: u64,
    payout: [u8; 20],
    pin: Digest,
}

impl ApprovedRoute<'_> {
    pub fn terms(&self) -> &Terms {
        &self.terms
    }
    pub fn pin(&self) -> Digest {
        self.pin
    }
    pub fn invoice(&self) -> Digest {
        self.terms.target_proceeds_cm
    }
    pub fn fee(&self) -> u64 {
        self.fee
    }
    pub fn charge(&self) -> u128 {
        self.terms.sell_amount
    }
    pub fn valid_until(&self) -> u64 {
        self.terms.expiry_timestamp + 1
    }
    pub fn source_scope(&self) -> Digest {
        self.terms.origin_chain_scope
    }
    pub fn source_asset(&self) -> Digest {
        self.terms.sell_asset
    }
    pub fn payout(&self) -> [u8; 20] {
        self.payout
    }
    pub fn matches(&self, terms: &Terms) -> bool {
        self.terms == *terms
    }
}
