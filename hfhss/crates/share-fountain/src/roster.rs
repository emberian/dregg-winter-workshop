// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Indexed Ed448 committee rosters bound to a `dregg_id` [`EpochDirectory`].
//!
//! Protocols address holders and Kings by index `0..N`. A [`HolderRoster`] maps each index to the
//! [`OperatorId`], Ed448 key, PQ root and role mask of a directory entry. Every in-protocol signature is a
//! canonical [`FraudStatement`] signed by the member under `dregg_id::slash::SIGN_CONTEXT`, so the bytes that
//! authenticate a protocol message are exactly the bytes a [`FraudProofEnvelope`] carries to a slashing
//! verifier.

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, SECRET_KEY_LEN};
use dregg_id::mlkem768::MlKem768DecapsKey;
use dregg_id::node::{sign_descriptor, DirectoryEntry, EpochDirectory, ExecutionDomain, OperatorId};
use dregg_id::slash::{verify_signed_statement, FraudKind, FraudProofEnvelope, FraudStatement};
use dregg_id::x448::{X448Secret, X448_LEN};
use dregg_id::IdError;
use zeroize::Zeroize;

/// One indexed committee member, copied from its verified directory descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RosterMember {
    pub operator: OperatorId,
    pub pk: Ed448VerifyingKey,
    pub pq_root: [u8; 32],
    pub roles_mask: u16,
}

/// Index-ordered committee drawn from one [`EpochDirectory`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HolderRoster {
    epoch: u64,
    directory_root: [u8; 32],
    members: Vec<RosterMember>,
}

impl HolderRoster {
    /// Member `i` is `order[i]`. Every operator must be in `directory` (whose descriptors were verified on
    /// construction), appear once, and advertise every role bit in `required_roles`.
    pub fn from_directory(directory: &EpochDirectory, order: &[OperatorId], required_roles: u16) -> Result<Self, IdError> {
        let mut seen = std::collections::BTreeSet::new();
        let mut members = Vec::with_capacity(order.len());
        for id in order {
            if !seen.insert(*id) {
                return Err(IdError::DuplicateOperator);
            }
            let d = &directory.get(id).ok_or(IdError::UnknownOperator)?.descriptor;
            if d.roles_mask & required_roles != required_roles {
                return Err(IdError::MissingRequiredRole);
            }
            members.push(RosterMember {
                operator: d.operator_id,
                pk: d.ed448_pk,
                pq_root: d.pq_root,
                roles_mask: d.roles_mask,
            });
        }
        Ok(Self {
            epoch: directory.epoch,
            directory_root: directory.root(),
            members,
        })
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Merkle root of the directory the roster was drawn from.
    pub fn directory_root(&self) -> &[u8; 32] {
        &self.directory_root
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }

    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    pub fn member(&self, index: usize) -> Option<&RosterMember> {
        self.members.get(index)
    }

    pub fn members(&self) -> &[RosterMember] {
        &self.members
    }

    /// The statement member `index` signs for `payload_digest` at `round_or_step` (`None` if out of range).
    pub fn statement(
        &self,
        index: usize,
        kind: FraudKind,
        session_id: &[u8; 32],
        round_or_step: u64,
        payload_digest: [u8; 32],
    ) -> Option<FraudStatement> {
        let m = self.members.get(index)?;
        Some(FraudStatement {
            kind,
            epoch: self.epoch,
            session_id: *session_id,
            round_or_step,
            accused_operator: m.operator,
            payload_digest,
        })
    }

    /// Strict check that `stmt` names member `index` under this roster's epoch, that the member holds every bit
    /// of `role`, and that `sig` is its signature on `stmt`.
    pub fn verify_member(&self, index: usize, role: u16, stmt: &FraudStatement, sig: &Ed448Signature) -> bool {
        let Some(m) = self.members.get(index) else {
            return false;
        };
        m.roles_mask & role == role
            && stmt.accused_operator == m.operator
            && stmt.epoch == self.epoch
            && verify_signed_statement(&m.pk, stmt, sig).is_ok()
    }

    /// Envelope accusing member `index` (`None` if out of range).
    pub fn envelope(
        &self,
        index: usize,
        stmt_a: FraudStatement,
        sig_a: Ed448Signature,
        equivocation_b: Option<(FraudStatement, Ed448Signature)>,
        aux_evidence: Vec<u8>,
    ) -> Option<FraudProofEnvelope> {
        let m = self.members.get(index)?;
        Some(FraudProofEnvelope {
            accused_pk: m.pk,
            pq_root: m.pq_root,
            stmt_a,
            sig_a,
            equivocation_b,
            aux_evidence,
        })
    }
}

/// Deterministic simulation committee: Ed448, X448 and ML-KEM-768 keys derived from 57-byte seeds, one
/// signed descriptor per member, all bound into one [`EpochDirectory`]. A deployment builds the directory from
/// the members' own signed descriptors and uses [`HolderRoster::from_directory`] instead.
pub struct SimulatedCommittee {
    pub keys: Vec<Ed448SigningKey>,
    pub directory: EpochDirectory,
    pub roster: HolderRoster,
}

impl SimulatedCommittee {
    /// Member `i` gets signing seed `seeds[i]`, bare-metal ASN `asn_of(i)` and role mask `roles_mask`. The seeds
    /// are zeroized once the keys are built.
    pub fn derive(
        epoch: u64,
        mut seeds: Vec<[u8; SECRET_KEY_LEN]>,
        asn_of: impl Fn(usize) -> u32,
        roles_mask: u16,
    ) -> Result<Self, IdError> {
        let mut keys = Vec::with_capacity(seeds.len());
        let mut entries = Vec::with_capacity(seeds.len());
        let mut order = Vec::with_capacity(seeds.len());
        for (i, seed) in seeds.iter_mut().enumerate() {
            let sub = |label: &str| blake3::derive_key(label, &seed[..]);
            let mut x448_raw = [0u8; X448_LEN];
            blake3::Hasher::new_derive_key("DRG-SF-roster/x448/v1").update(&seed[..]).finalize_xof().fill(&mut x448_raw);
            let x448_pk = X448Secret::from_bytes(x448_raw).public_key();
            let kem = MlKem768DecapsKey::keygen_from_seed(&sub("DRG-SF-roster/mlkem-d/v1"), &sub("DRG-SF-roster/mlkem-z/v1"));
            let mut operator_tag = [0u8; 16];
            operator_tag.copy_from_slice(&sub("DRG-SF-roster/operator-tag/v1")[..16]);
            let pq_root = sub("DRG-SF-roster/pq-root/v1");
            let sk = Ed448SigningKey::from_seed(*seed);
            seed.zeroize();
            let descriptor = sign_descriptor(
                &sk,
                x448_pk,
                kem.encapsulation_key_hash(),
                pq_root,
                ExecutionDomain::BareMetal {
                    asn: asn_of(i),
                    operator_tag,
                },
                roles_mask,
                epoch,
            );
            order.push(descriptor.operator_id);
            entries.push(DirectoryEntry {
                descriptor,
                bonded_dregg: 1,
                mlkem768_ek: Some(kem.encapsulation_key().to_vec()),
            });
            keys.push(sk);
        }
        let directory = EpochDirectory::new(epoch, entries)?;
        let roster = HolderRoster::from_directory(&directory, &order, roles_mask)?;
        Ok(Self { keys, directory, roster })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_id::node::{ROLE_FOUNTAIN_HOLDER, ROLE_FOUNTAIN_KING};

    fn committee(n: usize, roles: u16) -> SimulatedCommittee {
        let seeds = (0..n).map(|i| [i as u8 + 1; SECRET_KEY_LEN]).collect();
        SimulatedCommittee::derive(7, seeds, |i| 64_500 + i as u32, roles).unwrap()
    }

    #[test]
    fn roster_binds_directory_roles_and_statement_signatures() {
        let c = committee(4, ROLE_FOUNTAIN_HOLDER);
        assert_eq!(c.roster.len(), 4);
        assert_eq!(c.roster.directory_root(), &c.directory.root());
        let order: Vec<OperatorId> = c.roster.members().iter().map(|m| m.operator).collect();
        assert_eq!(
            HolderRoster::from_directory(&c.directory, &order, ROLE_FOUNTAIN_KING),
            Err(IdError::MissingRequiredRole)
        );
        assert_eq!(
            HolderRoster::from_directory(&c.directory, &[order[0], order[0]], ROLE_FOUNTAIN_HOLDER),
            Err(IdError::DuplicateOperator)
        );
        assert_eq!(
            HolderRoster::from_directory(&c.directory, &[OperatorId([9; 32])], ROLE_FOUNTAIN_HOLDER),
            Err(IdError::UnknownOperator)
        );

        let sid = [3u8; 32];
        let stmt = c.roster.statement(2, FraudKind::OffCodewordShare, &sid, 11, [5; 32]).unwrap();
        let sig = stmt.sign(&c.keys[2]);
        assert!(c.roster.verify_member(2, ROLE_FOUNTAIN_HOLDER, &stmt, &sig));
        assert!(!c.roster.verify_member(1, ROLE_FOUNTAIN_HOLDER, &stmt, &sig), "wrong member");
        assert!(!c.roster.verify_member(2, ROLE_FOUNTAIN_KING, &stmt, &sig), "role not held");
        assert!(!c.roster.verify_member(9, ROLE_FOUNTAIN_HOLDER, &stmt, &sig), "out of range");
        for tamper in [
            FraudStatement { round_or_step: 12, ..stmt },
            FraudStatement { payload_digest: [6; 32], ..stmt },
            FraudStatement { epoch: 8, ..stmt },
            FraudStatement { kind: FraudKind::ForgedKingRoot, ..stmt },
        ] {
            assert!(!c.roster.verify_member(2, ROLE_FOUNTAIN_HOLDER, &tamper, &sig), "{tamper:?}");
        }
        let env = c.roster.envelope(2, stmt, sig, None, Vec::new()).unwrap();
        assert!(env.verify().is_ok());
        let wrong_pk = FraudProofEnvelope {
            accused_pk: c.roster.member(1).unwrap().pk,
            ..env
        };
        assert!(wrong_pk.verify().is_err());
    }
}
