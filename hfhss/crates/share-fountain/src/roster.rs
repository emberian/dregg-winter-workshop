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
use dregg_id::node::{
    sign_descriptor, DirectoryEntry, EpochDirectory, ExecutionDomain, OperatorId,
    ROLE_FOUNTAIN_HOLDER, ROLE_FOUNTAIN_KING,
};
use dregg_id::slash::{
    verify_accused_signed_statement, verify_signed_statement, FraudKind, FraudProofEnvelope,
    FraudStatement,
};
use dregg_id::x448::{X448Secret, X448_LEN};
use dregg_id::IdError;
use dreggference_wire::ed448_slash::{
    encode_fountain_scrape_witness, fountain_scrape_payload_digest, fountain_scrape_shares_root,
    AttestedCompFaultProof, MAX_COMP_FAULT_WITNESS_LEN,
};
pub use dreggference_wire::pq_receipt::{FraudStatementPqKey, PqAttestation};
use zeroize::Zeroize;

use crate::packed_pss::{m61_add, m61_inv, m61_mul, m61_sub, M61};

/// Maximum evaluation points supported by `DRGCFLT1/M61` (`FOUNTAIN_SCRAPE_PARITY`) commitments.
pub const MAX_SCRAPE_COMMIT_POINTS: usize = dreggference_wire::ed448_slash::comp_fault::MAX_SCRAPE_POINTS;
/// Maximum Merkle tree depth supported by `DRGCFLT1/M61` (`FOUNTAIN_SCRAPE_PARITY`) witnesses.
pub const MAX_SCRAPE_TREE_DEPTH: u8 =
    dreggference_wire::ed448_slash::comp_fault::MAX_SCRAPE_TREE_DEPTH as u8;
/// Maximum serialized byte length of a single-transaction on-chain `DRGCFLT1` fault witness.
pub const MAX_ONCHAIN_SCRAPE_WITNESS_LEN: usize = MAX_COMP_FAULT_WITNESS_LEN;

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

/// Evaluate the `SCRAPE` dual Reed-Solomon syndrome `sum_{j=0}^{m-1} v_j * y_j mod M61` where
/// `v_j = 1 / prod_{k != j} (x_j - x_k)` over `m = degree_d + 2` distinct evaluation points.
/// Returns `Some(true)` iff the syndrome is non-zero (strictly off any degree-`<= d` polynomial).
fn scrape_subset_syndrome_nonzero(xs: &[u64], ys: &[u64]) -> Option<bool> {
    let m = xs.len();
    if m < 3 || m > MAX_SCRAPE_COMMIT_POINTS || ys.len() != m {
        return None;
    }
    let mut den = Vec::with_capacity(m);
    let mut prefix = Vec::with_capacity(m);
    for j in 0..m {
        let mut p = 1u64;
        for k in 0..m {
            if j != k {
                if xs[j] == xs[k] {
                    return None;
                }
                p = m61_mul(p, m61_sub(xs[j], xs[k]));
            }
        }
        if p == 0 {
            return None;
        }
        den.push(p);
        prefix.push(if j == 0 { p } else { m61_mul(prefix[j - 1], p) });
    }
    let mut inv_acc = m61_inv(prefix[m - 1]);
    if inv_acc == 0 {
        return None;
    }
    let mut syndrome = 0u64;
    for rev in (0..m).rev() {
        let inv_j = if rev == 0 {
            inv_acc
        } else {
            m61_mul(inv_acc, prefix[rev - 1])
        };
        if m61_mul(den[rev], inv_j) != 1 {
            return None;
        }
        inv_acc = m61_mul(inv_acc, den[rev]);
        syndrome = m61_add(syndrome, m61_mul(inv_j, ys[rev]));
    }
    Some(syndrome != 0)
}

/// Committee-member-signed `DRGCFLT1/M61/PAYLOAD/v1` (`FOUNTAIN_SCRAPE_PARITY`) share commitment
/// over `F_{M61}` for either a holder dealing (`FraudKind::OffCodewordShare`) or a King broadcast
/// (`FraudKind::ForgedKingRoot`).
///
/// Matches the on-chain `verify_fountain_scrape` verifier byte-for-byte:
/// - Any honest degree-`<= degree_d` codeword has identically zero `SCRAPE` syndrome on every
///   `(degree_d + 2)`-subset, so [`Self::to_onchain_comp_fault_witness`] returns `None` and no
///   adversarial witness can ever convict an honest member.
/// - Any off-codeword commitment yields a compact (`<= 600 B`) self-verifying `DRGCFLT1`
///   (`variant = 3`) witness directly admissible to `OPEN_ED448_FRAUD_SLASH`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedScrapeShareCommitment {
    pub kind: FraudKind,
    pub signer: usize,
    pub session_id: [u8; 32],
    pub round: u64,
    pub degree_d: u8,
    pub depth: u8,
    pub specs_digest: [u8; 32],
    pub shares: Vec<(u64, u64)>,
    pub shares_root: [u8; 32],
    pub sig: Ed448Signature,
    pub pq: PqAttestation,
}

impl SignedScrapeShareCommitment {
    /// Compute the canonical flat or binary-Merkle `shares_root` with the shared wire rules.
    pub fn compute_shares_root(depth: u8, shares: &[(u64, u64)]) -> Option<[u8; 32]> {
        fountain_scrape_shares_root(depth, shares)
    }

    /// Sign a `DRGCFLT1/M61/PAYLOAD/v1` share commitment for member `signer`.
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        kind: FraudKind,
        signer: usize,
        session_id: [u8; 32],
        round: u64,
        degree_d: u8,
        depth: u8,
        specs_digest: [u8; 32],
        shares: Vec<(u64, u64)>,
        roster: &HolderRoster,
        pq_key: &FraudStatementPqKey,
        sk: &Ed448SigningKey,
    ) -> Option<Self> {
        if !matches!(kind, FraudKind::OffCodewordShare | FraudKind::ForgedKingRoot) {
            return None;
        }
        let m = (degree_d as usize) + 2;
        if degree_d == 0 || m > MAX_SCRAPE_COMMIT_POINTS || shares.len() < m {
            return None;
        }
        let m_info = roster.member(signer)?;
        if m_info.pk != sk.verifying_key() {
            return None;
        }
        let shares_root = Self::compute_shares_root(depth, &shares)?;
        let mut out = Self {
            kind,
            signer,
            session_id,
            round,
            degree_d,
            depth,
            specs_digest,
            shares,
            shares_root,
            sig: Ed448Signature([0u8; dregg_id::ed448::SIGNATURE_LEN]),
            pq: PqAttestation::UNSIGNED,
        };
        let stmt = out.statement(roster)?;
        out.sig = stmt.sign(sk);
        out.pq = pq_key.attest(&stmt);
        Some(out)
    }

    /// Canonical `DRGCFLT1/M61/PAYLOAD/v1` payload digest bound into the signed `FraudStatement`.
    pub fn payload_digest(&self) -> Option<[u8; 32]> {
        fountain_scrape_payload_digest(
            &self.session_id,
            self.round,
            self.degree_d,
            self.depth,
            &self.specs_digest,
            self.shares.len(),
            &self.shares_root,
        )
    }

    /// Reconstruct the canonical `DRGSLSH1` [`FraudStatement`] signed by this commitment.
    pub fn statement(&self, roster: &HolderRoster) -> Option<FraudStatement> {
        if !matches!(
            self.kind,
            FraudKind::OffCodewordShare | FraudKind::ForgedKingRoot
        ) {
            return None;
        }
        roster.statement(
            self.signer,
            self.kind,
            &self.session_id,
            self.round,
            self.payload_digest()?,
        )
    }

    /// Strictly verify member role, canonical `< M61` coordinates, distinct abscissae, root
    /// integrity, and the conjunctive Ed448 + `DRGMLJF1` signatures.
    pub fn verify_signature(&self, roster: &HolderRoster) -> bool {
        let required_role = match self.kind {
            FraudKind::OffCodewordShare => ROLE_FOUNTAIN_HOLDER,
            FraudKind::ForgedKingRoot => ROLE_FOUNTAIN_KING,
            _ => return false,
        };
        let m = (self.degree_d as usize) + 2;
        if self.degree_d == 0 || m > MAX_SCRAPE_COMMIT_POINTS || self.shares.len() < m {
            return false;
        }
        let mut xs_seen = std::collections::BTreeSet::new();
        if !self.shares.iter().all(|&(x, _)| xs_seen.insert(x)) {
            return false;
        }
        if Self::compute_shares_root(self.depth, &self.shares) != Some(self.shares_root) {
            return false;
        }
        self.statement(roster).is_some_and(|st| {
            roster.member(self.signer).is_some_and(|member| {
                member.roles_mask & required_role == required_role
                    && verify_accused_signed_statement(
                        &member.pk,
                        &member.pq_root,
                        &st,
                        &self.sig,
                        &self.pq,
                    )
                    .is_ok()
            })
        })
    }

    /// Deterministically find a strictly sorted `(degree_d + 2)`-index subset whose `SCRAPE` dual
    /// Reed-Solomon syndrome is non-zero mod `M61`.
    ///
    /// Testing `{0, ..., degree_d, r}` for every `r in (degree_d + 1)..shares.len()` is both
    /// necessary and sufficient: if all points lie on a single degree-`<= degree_d` polynomial `P`,
    /// every syndrome is zero; otherwise some `r` violates the unique interpolant through `0..=d`
    /// and yields a non-zero syndrome.
    pub fn find_fault_subset(&self) -> Option<Vec<u16>> {
        let d = self.degree_d as usize;
        let m = d + 2;
        if self.degree_d == 0 || m > MAX_SCRAPE_COMMIT_POINTS || self.shares.len() < m {
            return None;
        }
        if self.shares.iter().any(|&(x, y)| x >= M61 || y >= M61) {
            return None;
        }
        let mut xs = Vec::with_capacity(m);
        let mut ys = Vec::with_capacity(m);
        for r in (d + 1)..self.shares.len() {
            xs.clear();
            ys.clear();
            for &(x, y) in &self.shares[..=d] {
                xs.push(x);
                ys.push(y);
            }
            xs.push(self.shares[r].0);
            ys.push(self.shares[r].1);
            if scrape_subset_syndrome_nonzero(&xs, &ys) == Some(true) {
                let mut indices: Vec<u16> = (0..=d).map(|i| i as u16).collect();
                indices.push(r as u16);
                return Some(indices);
            }
        }
        None
    }

    /// Returns `true` iff the committed shares lie on a single degree-`<= degree_d` polynomial
    /// over `F_{M61}`.
    pub fn verify_codeword(&self) -> bool {
        let m = (self.degree_d as usize) + 2;
        if self.degree_d == 0
            || m > MAX_SCRAPE_COMMIT_POINTS
            || self.shares.len() < m
            || self.shares.iter().any(|&(x, y)| x >= M61 || y >= M61)
        {
            return false;
        }
        let mut xs_seen = std::collections::BTreeSet::new();
        if !self.shares.iter().all(|&(x, _)| xs_seen.insert(x)) {
            return false;
        }
        self.find_fault_subset().is_none()
    }

    /// Encode a `DRGCFLT1` (`variant = 3`, `FOUNTAIN_SCRAPE_PARITY`) witness for the strictly
    /// increasing `selected_indices` (`selected_indices.len() == degree_d + 2`), checking that it
    /// fits within [`MAX_ONCHAIN_SCRAPE_WITNESS_LEN`].
    pub fn encode_onchain_witness(&self, selected_indices: &[u16]) -> Option<Vec<u8>> {
        let (witness, root) = encode_fountain_scrape_witness(
            self.degree_d,
            self.depth,
            &self.specs_digest,
            &self.shares,
            selected_indices,
        )?;
        (root == self.shares_root).then_some(witness)
    }

    /// Export the conjunctively signed statement, `DRGMLJF1` attestation, and canonical
    /// `DRGCFLT1` witness iff the committed shares violate the degree-`degree_d` codeword.
    pub fn to_onchain_comp_fault_witness(
        &self,
        roster: &HolderRoster,
    ) -> Option<AttestedCompFaultProof> {
        if !self.verify_signature(roster) {
            return None;
        }
        let subset = self.find_fault_subset()?;
        let witness = self.encode_onchain_witness(&subset)?;
        let stmt = self.statement(roster)?;
        Some(AttestedCompFaultProof {
            stmt,
            sig: self.sig,
            pq: self.pq,
            witness,
        })
    }

    /// Export as a `dregg_id` [`FraudProofEnvelope`] carrying the `DRGCFLT1` witness in
    /// `aux_evidence` iff this commitment is demonstrably off-codeword.
    pub fn to_fraud_envelope(&self, roster: &HolderRoster) -> Option<FraudProofEnvelope> {
        let proof = self.to_onchain_comp_fault_witness(roster)?;
        roster.envelope(self.signer, proof.stmt, proof.sig, None, proof.witness)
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

    #[test]
    fn signed_scrape_commitment_convicts_off_codeword_and_never_frames_honest() {
        let c = committee(6, ROLE_FOUNTAIN_HOLDER | ROLE_FOUNTAIN_KING);
        let pq_keys: Vec<FraudStatementPqKey> =
            c.keys.iter().map(FraudStatementPqKey::from_ed448).collect();
        let sid = [0xC1; 32];
        let specs = [0xD2; 32];
        let eval_deg2 = |x: u64| {
            let x2 = m61_mul(x, x);
            m61_add(13, m61_add(m61_mul(29, x), m61_mul(47, x2)))
        };
        let honest_shares: Vec<(u64, u64)> = (1..=6u64).map(|x| (x, eval_deg2(x))).collect();
        for (kind, depth) in [
            (FraudKind::OffCodewordShare, 0u8),
            (FraudKind::OffCodewordShare, 3u8),
            (FraudKind::ForgedKingRoot, 0u8),
            (FraudKind::ForgedKingRoot, 3u8),
        ] {
            let honest = SignedScrapeShareCommitment::sign(
                kind,
                1,
                sid,
                5,
                2,
                depth,
                specs,
                honest_shares.clone(),
                &c.roster,
                &pq_keys[1],
                &c.keys[1],
            )
            .unwrap();
            assert!(honest.verify_signature(&c.roster));
            assert!(honest.verify_codeword());
            assert!(honest.find_fault_subset().is_none());
            assert!(honest.to_onchain_comp_fault_witness(&c.roster).is_none());

            let mut lying_shares = honest_shares.clone();
            lying_shares[4].1 = m61_add(lying_shares[4].1, 1);
            let liar = SignedScrapeShareCommitment::sign(
                kind,
                2,
                sid,
                5,
                2,
                depth,
                specs,
                lying_shares,
                &c.roster,
                &pq_keys[2],
                &c.keys[2],
            )
            .unwrap();
            assert!(liar.verify_signature(&c.roster));
            assert!(!liar.verify_codeword());
            let proof = liar.to_onchain_comp_fault_witness(&c.roster).unwrap();
            assert_eq!(proof.stmt.kind, kind);
            assert_eq!(&proof.witness[..9], b"DRGCFLT1\x03");
            assert!(proof.witness.len() <= MAX_ONCHAIN_SCRAPE_WITNESS_LEN);
            let member = c.roster.member(2).unwrap();
            proof.verify(&member.pk, &member.pq_root).unwrap();
            assert!(c.roster.verify_member(
                2,
                if kind == FraudKind::OffCodewordShare {
                    ROLE_FOUNTAIN_HOLDER
                } else {
                    ROLE_FOUNTAIN_KING
                },
                &proof.stmt,
                &proof.sig,
            ));
            let mut bad_pq = liar.clone();
            bad_pq.pq.signature[0] ^= 1;
            assert!(!bad_pq.verify_signature(&c.roster));
            assert!(bad_pq.to_onchain_comp_fault_witness(&c.roster).is_none());
            let env = liar.to_fraud_envelope(&c.roster).unwrap();
            env.verify().unwrap();
        }
    }
}
