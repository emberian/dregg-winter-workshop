//! A delegation chain as bytes, carrying the verifying key of every principal that tagged one of
//! its links, so a host that has never seen those principals can walk it.
//!
//! A [`GrantRecord`] is what one host hands another: the links from a root to a holder, and for
//! each link the `ML-DSA-44` key of the principal that tagged it (the root for the first link,
//! the holder of the previous grant for every later one). The verifier pins only the root, by
//! the 32-byte [`PrincipalGenesis::pin`] a name record or a network description carries; every
//! other key is enrolled as the principal its own bytes name ([`Mldsa44Keyring::enroll_key`]),
//! so a carried key can only tag for the principal it is, and [`Verifier::walk_chain`] checks
//! each tag and each attenuation as it would for a chain presented in a call.
//!
//! [`GrantRecord::grant_to`] answers "does this chain give the principal of `holder_key`
//! operation `op` on `target` for the pinned root at `era`" for a holder whose own signature the
//! consumer has already checked under its own message format (a signed offer).
//! [`GrantRecord::authorize`] is the same question for a holder that tags an Authmesh
//! presentation of one action ([`Presentation::message`]).

#[allow(unused_imports)]
use crate::prelude::*;
use dregg_mldsa44::MLDSA44_PK_LEN;

use crate::ctx::{AuthCtx, AuthFailure};
use crate::grant::{
    AuthGrant, CallEvidence, DelegationLink, Digest50, GrantScope, digest50, HostId, PrincipalGenesis, PrincipalId, SignedDischarge, Target,
    ThirdPartyCaveat, host_bound_message, link_message,
};
use crate::keyring::Mldsa44Keyring;
use crate::verify::{CallAuthority, ConsumedDischarges, PolicyGate, Presentation, Verifier};

/// Wire magic and version of a [`GrantRecord`].
pub const RECORD_MAGIC: &[u8; 8] = b"AMGRANT2";
/// Most links a record carries.
pub const MAX_LINKS: usize = 8;
/// Most caveats one grant of a record carries.
pub const MAX_CAVEATS: usize = 16;
const TAG_MAX: usize = 4096;

/// A 32-byte pin of a principal: the first 32 bytes of its [`PrincipalGenesis::commit`], whose
/// first eight are its [`PrincipalId`]. A scoped name record carries one as its
/// `owner_cap_commit`.
pub type PrincipalPin = [u8; 32];

impl PrincipalGenesis {
    /// The principal's 32-byte pin.
    pub fn pin(&self) -> PrincipalPin {
        self.commit()[..32].try_into().expect("32 of 50 bytes")
    }
}

/// Why a record was not read or did not verify.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordError {
    Malformed(&'static str),
    /// The first key is not the pinned root's.
    WrongRoot,
    /// Two carried keys name one principal index.
    KeyCollision,
    /// The chain ends with another holder than the one asked about.
    WrongHolder,
    /// The chain or the presentation did not verify.
    Auth(AuthFailure),
    /// The verified context does not do the operation on the target for the root.
    NotGranted,
}

impl From<AuthFailure> for RecordError {
    fn from(e: AuthFailure) -> Self {
        Self::Auth(e)
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], RecordError> {
        let (head, rest) = self.0.split_at_checked(n).ok_or(RecordError::Malformed("truncated"))?;
        self.0 = rest;
        Ok(head)
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N], RecordError> {
        Ok(self.take(N)?.try_into().expect("length checked"))
    }
    fn u64(&mut self) -> Result<u64, RecordError> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    fn u16(&mut self) -> Result<u16, RecordError> {
        Ok(u16::from_le_bytes(self.array()?))
    }
}

impl AuthGrant {
    /// Read the bytes of [`AuthGrant::bytes`]; trailing bytes are an error.
    pub fn from_bytes(src: &[u8]) -> Result<Self, RecordError> {
        let mut r = Reader(src);
        let g = Self::read(&mut r)?;
        if !r.0.is_empty() {
            return Err(RecordError::Malformed("trailing grant bytes"));
        }
        Ok(g)
    }

    fn read(r: &mut Reader<'_>) -> Result<Self, RecordError> {
        let (root, holder, ops_mask, offset, cap, expiry_era) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?);
        let scope = GrantScope::from_bytes(&r.array()?).ok_or(RecordError::Malformed("grant scope"))?;
        let n = r.u64()?;
        if n > MAX_CAVEATS as u64 {
            return Err(RecordError::Malformed("too many caveats"));
        }
        let caveats = (0..n).map(|_| Ok(ThirdPartyCaveat { verifier: r.u64()?, caveat_id: r.u64()? })).collect::<Result<_, RecordError>>()?;
        Ok(Self { root, holder, scope, ops_mask, offset, cap, expiry_era, caveats })
    }
}

/// The action of a call whose caller signed `signed` under its own message format
/// ([`GrantRecord::grant_to`]).
pub fn signed_action(signed: &[u8]) -> Digest50 {
    digest50(b"authmesh.record.signed.v1", &[signed])
}

/// The mask of one operation; empty, which no gate admits, for an operation no word has a bit for.
fn op_mask(op: u32) -> u64 {
    1u64.checked_shl(op).unwrap_or(0)
}

/// A chain of delegation links from a root, with the key that tagged each link.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct GrantRecord {
    /// `keys[i]` tagged `links[i]`.
    pub keys: Vec<[u8; MLDSA44_PK_LEN]>,
    pub links: Vec<DelegationLink>,
}

impl GrantRecord {
    /// The principal the chain starts from: that of the first key.
    pub fn root(&self) -> Option<PrincipalId> {
        self.keys.first().map(|k| PrincipalGenesis::of_key(k).id())
    }

    /// The grant the chain ends in, before any check; the root's own grant for an empty chain.
    pub fn tip(&self, root: PrincipalId) -> AuthGrant {
        self.links.last().map_or_else(|| AuthGrant::own(root), |l| l.grant.clone())
    }

    /// The 50 bytes the holder of [`Self::tip`] signs, under [`crate::MLDSA44_AUTH_CONTEXT`], to
    /// delegate `child` to its holder for the deployment `host_id`.
    pub fn delegation_message(&self, host_id: &HostId, root: PrincipalId, child: &AuthGrant) -> Digest50 {
        host_bound_message(host_id, &link_message(&self.tip(root), child))
    }

    /// Append the link `child` that `issuer_key` tagged with `tag` over
    /// [`Self::delegation_message`].
    pub fn push(&mut self, issuer_key: [u8; MLDSA44_PK_LEN], child: AuthGrant, tag: Vec<u8>) {
        self.keys.push(issuer_key);
        self.links.push(DelegationLink { grant: child, tag });
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut v = RECORD_MAGIC.to_vec();
        v.push(self.links.len() as u8);
        for (key, link) in self.keys.iter().zip(&self.links) {
            v.extend_from_slice(key);
            let g = link.grant.bytes();
            v.extend_from_slice(&(g.len() as u16).to_le_bytes());
            v.extend_from_slice(&g);
            v.extend_from_slice(&(link.tag.len() as u16).to_le_bytes());
            v.extend_from_slice(&link.tag);
        }
        v
    }

    pub fn from_bytes(src: &[u8]) -> Result<Self, RecordError> {
        let mut r = Reader(src);
        if r.take(8)? != RECORD_MAGIC {
            return Err(RecordError::Malformed("not an AMGRANT2 record"));
        }
        let n = r.take(1)?[0] as usize;
        if n == 0 || n > MAX_LINKS {
            return Err(RecordError::Malformed("link count"));
        }
        let mut record = Self::default();
        for _ in 0..n {
            let key = r.array()?;
            let len = r.u16()? as usize;
            let grant = AuthGrant::from_bytes(r.take(len)?)?;
            let len = r.u16()? as usize;
            if len > TAG_MAX {
                return Err(RecordError::Malformed("tag length"));
            }
            let tag = r.take(len)?.to_vec();
            record.push(key, grant, tag);
        }
        if !r.0.is_empty() {
            return Err(RecordError::Malformed("trailing record bytes"));
        }
        Ok(record)
    }

    /// Every carried key, and `extra`, enrolled as the principal its bytes name.
    pub fn keyring(&self, extra: &[&[u8; MLDSA44_PK_LEN]]) -> Result<Mldsa44Keyring, RecordError> {
        let mut ring = Mldsa44Keyring::new();
        for key in self.keys.iter().chain(extra.iter().copied()) {
            ring.enroll_key(*key).ok_or(RecordError::KeyCollision)?;
        }
        Ok(ring)
    }

    fn rooted(&self, root: &PrincipalPin) -> Result<PrincipalId, RecordError> {
        let first = self.keys.first().ok_or(RecordError::Malformed("empty record"))?;
        let genesis = PrincipalGenesis::of_key(first);
        if genesis.pin() != *root {
            return Err(RecordError::WrongRoot);
        }
        Ok(genesis.id())
    }

    fn gate(root: PrincipalId, ctx: &AuthCtx, target: Target, required_ops_mask: u64) -> Result<(), RecordError> {
        let gate = PolicyGate { root, scope: GrantScope::on(target), required_ops_mask, max_era: u64::MAX };
        // A gate that requires no operation admits a grant for any object.
        if !gate.requires_ops() || !gate.admits(ctx, target) {
            return Err(RecordError::NotGranted);
        }
        Ok(())
    }

    /// The verified context of the principal of `holder_key` under this chain from the root
    /// pinned by `root` on deployment `host_id`, when the chain confers operation `op` on
    /// `target` for the root at `era`. The holder tags nothing here: the consumer has checked
    /// the holder's signature on `signed`, the bytes of what it is doing, under its own message
    /// format. The call's action is [`signed_action`] of them, which a call-bound discharge
    /// would name.
    #[allow(clippy::too_many_arguments)]
    pub fn grant_to(
        &self,
        host_id: &HostId,
        root: &PrincipalPin,
        holder_key: &[u8; MLDSA44_PK_LEN],
        target: Target,
        op: u32,
        signed: &[u8],
        era: u64,
    ) -> Result<AuthCtx, RecordError> {
        let action = signed_action(signed);
        let root_id = self.rooted(root)?;
        let caller = PrincipalGenesis::of_key(holder_key).id();
        if self.links.last().map(|l| l.grant.holder) != Some(caller) {
            return Err(RecordError::WrongHolder);
        }
        let ring = self.keyring(&[])?;
        let authority = CallAuthority::<core::convert::Infallible>::Chain(self.links.clone());
        let evidence: CallEvidence = CallEvidence::default();
        let p = Presentation { caller, root: root_id, target, action, authority: &authority, evidence: &evidence };
        let ctx = Verifier { auth: &ring, host_id }.context(&ConsumedDischarges::default(), &p, &p.message(), era)?;
        Self::gate(root_id, &ctx, target, op_mask(op))?;
        Ok(ctx)
    }

    /// The 50 bytes the holder signs, under [`crate::MLDSA44_AUTH_CONTEXT`], to present this chain
    /// for `action` on `target` to a verifier of deployment `host_id` ([`Self::authorize`]).
    pub fn presentation_message(&self, host_id: &HostId, holder_key: &[u8; MLDSA44_PK_LEN], target: Target, action: Digest50) -> Option<Digest50> {
        self.presentation_message_discharged(host_id, holder_key, target, action, &[])
    }

    /// [`Self::presentation_message`] of a presentation that carries `discharges` for the grant's
    /// third-party caveats ([`Self::authorize_ops_discharged`]).
    pub fn presentation_message_discharged(
        &self,
        host_id: &HostId,
        holder_key: &[u8; MLDSA44_PK_LEN],
        target: Target,
        action: Digest50,
        discharges: &[SignedDischarge],
    ) -> Option<Digest50> {
        let root = self.root()?;
        let holder = PrincipalGenesis::of_key(holder_key).id();
        let authority = CallAuthority::<core::convert::Infallible>::Chain(self.links.clone());
        let evidence: CallEvidence = CallEvidence { amplifier: None, discharges: discharges.to_vec() };
        Some(host_bound_message(host_id, &Presentation { caller: holder, root, target, action, authority: &authority, evidence: &evidence }.message()))
    }

    /// [`Verifier::authorize`] of the holder's presentation of this chain for `action` on
    /// `target`, tagged `tag` by `holder_key`, then the gate: the chain from the root pinned by
    /// `root` confers every operation of `required_ops_mask` on `target` for that root at `era`.
    #[allow(clippy::too_many_arguments)]
    pub fn authorize_ops(
        &self,
        host_id: &HostId,
        root: &PrincipalPin,
        holder_key: &[u8; MLDSA44_PK_LEN],
        target: Target,
        required_ops_mask: u64,
        action: Digest50,
        tag: &[u8],
        era: u64,
    ) -> Result<AuthCtx, RecordError> {
        self.authorize_ops_discharged(host_id, root, holder_key, target, required_ops_mask, action, tag, era, &[], &[], &ConsumedDischarges::default())
    }

    /// [`Self::authorize_ops`] of a presentation that carries `discharges` for the grant's
    /// third-party caveats (its tag covers them, [`Self::presentation_message_discharged`]). Each
    /// discharge is tagged by its verifier, whose ML-DSA-44 key is among `verifier_keys` (enrolled
    /// as the principal its bytes name), live at `era`, presented once and not in `consumed`; the
    /// gate counts the caveats they discharge. The caller consumes the keys a call used
    /// ([`ConsumedDischarges::admit`]).
    #[allow(clippy::too_many_arguments)]
    pub fn authorize_ops_discharged(
        &self,
        host_id: &HostId,
        root: &PrincipalPin,
        holder_key: &[u8; MLDSA44_PK_LEN],
        target: Target,
        required_ops_mask: u64,
        action: Digest50,
        tag: &[u8],
        era: u64,
        discharges: &[SignedDischarge],
        verifier_keys: &[&[u8; MLDSA44_PK_LEN]],
        consumed: &ConsumedDischarges,
    ) -> Result<AuthCtx, RecordError> {
        let root_id = self.rooted(root)?;
        let caller = PrincipalGenesis::of_key(holder_key).id();
        if self.links.last().map(|l| l.grant.holder) != Some(caller) {
            return Err(RecordError::WrongHolder);
        }
        let mut keys = vec![holder_key];
        keys.extend_from_slice(verifier_keys);
        let ring = self.keyring(&keys)?;
        let authority = CallAuthority::<core::convert::Infallible>::Chain(self.links.clone());
        let evidence: CallEvidence = CallEvidence { amplifier: None, discharges: discharges.to_vec() };
        let p = Presentation { caller, root: root_id, target, action, authority: &authority, evidence: &evidence };
        let ctx = Verifier { auth: &ring, host_id }.authorize(consumed, &p, &p.message(), tag, era)?;
        Self::gate(root_id, &ctx, target, required_ops_mask)?;
        Ok(ctx)
    }

    /// [`Self::authorize_ops`] for the one operation `op`.
    #[allow(clippy::too_many_arguments)]
    pub fn authorize(
        &self,
        host_id: &HostId,
        root: &PrincipalPin,
        holder_key: &[u8; MLDSA44_PK_LEN],
        target: Target,
        op: u32,
        action: Digest50,
        tag: &[u8],
        era: u64,
    ) -> Result<AuthCtx, RecordError> {
        self.authorize_ops(host_id, root, holder_key, target, op_mask(op), action, tag, era)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word::ObjectName;

    #[test]
    fn a_gate_that_names_no_operation_admits_nothing() {
        let target = Target::index(5, 6);
        let elsewhere = AuthGrant { scope: GrantScope::on(Target::index(5, 7)), ..AuthGrant::own(11) };
        let ctx = AuthCtx::of_grant(elsewhere, target, 0).unwrap();
        assert_eq!(GrantRecord::gate(11, &ctx, target, 0), Err(RecordError::NotGranted));
        assert_eq!(GrantRecord::gate(11, &AuthCtx::of_grant(AuthGrant::own(11), target, 0).unwrap(), target, op_mask(64)), Err(RecordError::NotGranted));
        assert_eq!(GrantRecord::gate(11, &AuthCtx::of_grant(AuthGrant::own(11), target, 0).unwrap(), target, op_mask(63)), Ok(()));
    }

    #[test]
    fn a_record_reads_back_as_written_and_refuses_other_bytes() {
        let grant = AuthGrant {
            root: 11,
            holder: 12,
            scope: GrantScope::Object(5, ObjectName::from_bytes(&[6; 32]).expect("32 bytes")),
            ops_mask: 0b101,
            offset: 3,
            cap: 40,
            expiry_era: 1_800_000_000,
            caveats: vec![ThirdPartyCaveat { verifier: 9, caveat_id: 4 }],
        };
        assert_eq!(AuthGrant::from_bytes(&grant.bytes()), Ok(grant.clone()));
        let mut record = GrantRecord::default();
        record.push([7; MLDSA44_PK_LEN], grant.clone(), vec![1, 2, 3]);
        record.push([8; MLDSA44_PK_LEN], AuthGrant { holder: 13, scope: GrantScope::Bushel(5), ..grant }, vec![4]);
        let bytes = record.to_bytes();
        assert_eq!(GrantRecord::from_bytes(&bytes), Ok(record));
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(GrantRecord::from_bytes(&longer).is_err());
        assert!(GrantRecord::from_bytes(&bytes[..bytes.len() - 1]).is_err());
        let mut scope = GrantScope::Bushel(5).bytes();
        scope[9] = 1;
        assert_eq!(GrantScope::from_bytes(&scope), None);
        let mut tag = GrantScope::Any.bytes();
        tag[0] = 3;
        assert_eq!(GrantScope::from_bytes(&tag), None);
    }
}
