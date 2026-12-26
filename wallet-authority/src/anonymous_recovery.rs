// SPDX-License-Identifier: AGPL-3.0-or-later
//! Social-graph-free anonymous guardian recovery (`PanZk.Bushel.AnonymousGuardianRecovery`).
//!
//! Replaces cleartext `Charter.recovery.guardians` (`Vec<pqtr_sched::Commitment>`, which exposes
//! the owner's real-world trust circle and correlates wallets guarded by the same friends) with a
//! salted 50-byte hiding commitment `guardian_policy_root` opened via `pqtr_sched::Release` seeds
//! and request-scoped per-guardian nullifiers `nf_i = H32("WA/GNF/v1" || charter_digest || lane || commitment)`.
//!
//! The charter and the public statement omit guardian schedules. The verifier in this
//! prototype receives the private opening, including schedules, salts and releases.
//! Keep it local. Only the statement and a witness digest enter the turn transcript.

// The proof path uses the fixed PQTR16 statement. The explicit opening below
// retains its variable-width tree and release checks for local use.
mod pqtr16;
pub use pqtr16::Pqtr16Proof;

use std::collections::BTreeSet;

use dsig_field::keccak::turboshake256;
use panzk_zkvm::solana_squared::guarded_wallet::event;
use pqtr_sched::{Commitment, FraudProof, Release};

use crate::floor::State;
use crate::policy::Charter;
use crate::quorum::{Gate, MAX_SIGNERS};
use crate::wire::Wire;
use crate::{Digest, Refusal};

/// Exact wire byte length of a `pqtr_sched::Commitment` (`4 + 8 + 8 + 4 + 32 = 56 B`).
pub const GUARDIAN_COMMITMENT_BYTES: usize = 56;

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`) shared with `ObliviousNamingCircuits.lean`.
const WA_TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Single-block (`11 + 32 + 4 + 56 = 103 B <= 135 B`) salted guardian leaf domain tag.
pub const WA_GUARDIAN_LEAF_TAG: &[u8; 11] = b"WA/GLEAF/v1";
/// Single-block (`11 + 50 + 50 = 111 B <= 135 B`) guardian Merkle internal node domain tag.
pub const WA_GUARDIAN_NODE_TAG: &[u8; 11] = b"WA/GNODE/v1";
/// Salted 50-byte guardian policy root domain tag (`WA/GPROOT/v1`).
pub const WA_GUARDIAN_POLICY_ROOT_TAG: &[u8; 12] = b"WA/GPROOT/v1";
/// Single-block (`9 + 50 + 8 + 56 = 123 B <= 135 B`) request-scoped guardian nullifier domain tag.
pub const WA_GUARDIAN_NULLIFIER_TAG: &[u8; 9] = b"WA/GNF/v1";
const WA_DEFAULT_LEAF_SALT_TAG: &[u8] = b"WA/GLEAF-SALT/v1";

fn ts256<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; N];
    turboshake256(&buf, WA_TURBOSHAKE_DOMAIN, &mut out);
    out
}

/// Canonical 56-byte serialization of a guardian's `pqtr_sched::Commitment`.
pub fn encode_guardian_commitment(c: &Commitment) -> [u8; GUARDIAN_COMMITMENT_BYTES] {
    let mut out = [0u8; GUARDIAN_COMMITMENT_BYTES];
    out[0..4].copy_from_slice(&c.member.to_le_bytes());
    out[4..12].copy_from_slice(&c.chain_id.to_le_bytes());
    out[12..20].copy_from_slice(&c.epoch.to_le_bytes());
    out[20..24].copy_from_slice(&c.count.to_le_bytes());
    out[24..56].copy_from_slice(&c.root);
    out
}

/// Decode a 56-byte `pqtr_sched::Commitment`.
pub fn decode_guardian_commitment(bytes: &[u8; GUARDIAN_COMMITMENT_BYTES]) -> Commitment {
    Commitment {
        member: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        chain_id: u64::from_le_bytes(bytes[4..12].try_into().unwrap()),
        epoch: u64::from_le_bytes(bytes[12..20].try_into().unwrap()),
        count: u32::from_le_bytes(bytes[20..24].try_into().unwrap()),
        root: bytes[24..56].try_into().unwrap(),
    }
}

/// Single-block (`103 B <= 135 B`) 50-byte salted guardian leaf digest matching
/// `ObliviousNamingCircuits.leafHash` (`WA/GLEAF/v1 || leaf_salt32 || u32_le(seat_idx) || commitment56B`).
pub fn salted_guardian_leaf_digest(
    leaf_salt: &[u8; 32],
    seat_idx: u32,
    commitment_bytes: &[u8; GUARDIAN_COMMITMENT_BYTES],
) -> Digest {
    let idx_le = seat_idx.to_le_bytes();
    debug_assert_eq!(
        WA_GUARDIAN_LEAF_TAG.len() + leaf_salt.len() + idx_le.len() + commitment_bytes.len(),
        103
    );
    ts256::<50>(&[WA_GUARDIAN_LEAF_TAG, leaf_salt, &idx_le, commitment_bytes])
}

/// Single-block (`111 B <= 135 B`) 50-byte guardian Merkle internal node digest matching
/// `ObliviousNamingCircuits.nodeHash` (`WA/GNODE/v1 || left50 || right50`).
pub fn guardian_merkle_node_digest(left: &Digest, right: &Digest) -> Digest {
    debug_assert_eq!(WA_GUARDIAN_NODE_TAG.len() + left.len() + right.len(), 111);
    ts256::<50>(&[WA_GUARDIAN_NODE_TAG, left, right])
}

/// Canonical digest of a monotone [`Gate`] bound inside `guardian_policy_root`.
pub fn gate_formula_digest(gate: &Gate) -> Digest {
    let mut w = Wire::default();
    gate.write(&mut w);
    w.digest(b"wallet-authority.anon-gate/v1")
}

/// Compute the salted 50-byte `guardian_policy_root`:
/// `H50("WA/GPROOT/v1" || charter_salt32 || gate_formula_digest50 || guardian_merkle_root50)`
/// (`12 + 32 + 50 + 50` -> domain-separated `TurboSHAKE256` 50-byte commitment).
pub fn compute_guardian_policy_root(
    charter_salt: &[u8; 32],
    recovery_gate: &Gate,
    guardian_merkle_root: &Digest,
) -> Digest {
    let gate_dig = gate_formula_digest(recovery_gate);
    ts256::<50>(&[
        WA_GUARDIAN_POLICY_ROOT_TAG,
        charter_salt,
        &gate_dig,
        guardian_merkle_root,
    ])
}

/// Single-block (`9 + 50 + 8 + 56 = 123 B <= 135 B`) request-scoped 32-byte per-guardian nullifier:
/// `nf_i = TurboSHAKE256("WA/GNF/v1" || charter_digest50 || u64_le(lane) || commitment56B, 0x1F)[0..32]`.
///
/// Unlinkable across distinct wallets (`charter_digest`) and distinct recovery attempts (`lane`),
/// while deterministically rejecting duplicate openings of the same guardian schedule within a claim!
pub fn derive_guardian_nullifier(
    charter_digest: &Digest,
    lane: u64,
    commitment: &Commitment,
) -> [u8; 32] {
    let lane_le = lane.to_le_bytes();
    let commit_bytes = encode_guardian_commitment(commitment);
    debug_assert_eq!(
        WA_GUARDIAN_NULLIFIER_TAG.len()
            + charter_digest.len()
            + lane_le.len()
            + commit_bytes.len(),
        123
    );
    ts256::<32>(&[
        WA_GUARDIAN_NULLIFIER_TAG,
        charter_digest,
        &lane_le,
        &commit_bytes,
    ])
}

/// Salted Merkle tree of 56-byte `pqtr_sched::Commitment`s kept off-chain by the wallet owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SaltedGuardianTree {
    leaf_salts: Vec<[u8; 32]>,
    commitments: Vec<[u8; GUARDIAN_COMMITMENT_BYTES]>,
    levels: Vec<Vec<Digest>>,
}

impl SaltedGuardianTree {
    /// Build a salted binary Merkle tree from `commitments` (`1..=16` guardians) and explicit `leaf_salts`.
    pub fn build_with_salts(
        commitments: &[[u8; GUARDIAN_COMMITMENT_BYTES]],
        leaf_salts: &[[u8; 32]],
    ) -> Result<Self, Refusal> {
        if commitments.is_empty() || commitments.len() > MAX_SIGNERS {
            return Err(Refusal::Charter("1 to 16 anonymous guardians required"));
        }
        if commitments.len() != leaf_salts.len() {
            return Err(Refusal::Charter("leaf salts length mismatch"));
        }
        let distinct_roots: BTreeSet<[u8; 32]> = commitments
            .iter()
            .map(|b| decode_guardian_commitment(b).root)
            .collect();
        if distinct_roots.len() != commitments.len() {
            return Err(Refusal::Charter("a guardian twice"));
        }
        Ok(Self::build_unchecked(commitments, leaf_salts))
    }

    /// Unchecked tree builder (also used in adversarial negative tests to prove that even a
    /// tree constructed with duplicate guardian leaves cannot pass [`AnonymousRecoveryVerifier`]
    /// because `nf_i` hashes the guardian's `Commitment`!).
    pub fn build_unchecked(
        commitments: &[[u8; GUARDIAN_COMMITMENT_BYTES]],
        leaf_salts: &[[u8; 32]],
    ) -> Self {
        let leaves: Vec<Digest> = commitments
            .iter()
            .enumerate()
            .map(|(i, c)| salted_guardian_leaf_digest(&leaf_salts[i], i as u32, c))
            .collect();
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let cur = levels.last().unwrap();
            let next: Vec<Digest> = cur
                .chunks(2)
                .map(|pair| {
                    let right = pair.get(1).unwrap_or(&pair[0]);
                    guardian_merkle_node_digest(&pair[0], right)
                })
                .collect();
            levels.push(next);
        }
        Self {
            leaf_salts: leaf_salts.to_vec(),
            commitments: commitments.to_vec(),
            levels,
        }
    }

    pub fn count(&self) -> u32 {
        self.commitments.len() as u32
    }

    pub fn root(&self) -> Digest {
        self.levels.last().unwrap()[0]
    }

    pub fn leaf_salt(&self, seat_idx: u32) -> Result<[u8; 32], Refusal> {
        self.leaf_salts
            .get(seat_idx as usize)
            .copied()
            .ok_or(Refusal::Recovery("guardian seat index out of range"))
    }

    pub fn commitment(&self, seat_idx: u32) -> Result<Commitment, Refusal> {
        let raw = self
            .commitments
            .get(seat_idx as usize)
            .ok_or(Refusal::Recovery("guardian seat index out of range"))?;
        Ok(decode_guardian_commitment(raw))
    }

    pub fn merkle_path(&self, seat_idx: u32) -> Result<Vec<Digest>, Refusal> {
        let mut idx = seat_idx as usize;
        if idx >= self.commitments.len() {
            return Err(Refusal::Recovery("guardian seat index out of range"));
        }
        let mut siblings = Vec::with_capacity(self.levels.len().saturating_sub(1));
        for level in &self.levels[..self.levels.len() - 1] {
            let sib = level.get(idx ^ 1).unwrap_or(&level[idx]);
            siblings.push(*sib);
            idx >>= 1;
        }
        Ok(siblings)
    }

    /// Construct a [`GuardianOpeningWitness`] for `seat_idx` from its `pqtr_sched::Release`.
    pub fn opening_witness(
        &self,
        seat_idx: u32,
        release: Release,
    ) -> Result<GuardianOpeningWitness, Refusal> {
        Ok(GuardianOpeningWitness {
            seat_idx,
            leaf_salt: self.leaf_salt(seat_idx)?,
            commitment: self.commitment(seat_idx)?,
            merkle_path: self.merkle_path(seat_idx)?,
            release,
        })
    }
}

/// Climb a salted guardian Merkle path of `tree_width` leaves and check equality against `expected_root`
/// (exact counterpart of Lean `GuardedWallet.climb`).
pub fn verify_salted_guardian_merkle_path(
    expected_root: &Digest,
    tree_width: u32,
    seat_idx: u32,
    leaf_salt: &[u8; 32],
    commitment: &Commitment,
    merkle_path: &[Digest],
) -> bool {
    if tree_width == 0 || tree_width as usize > MAX_SIGNERS || seat_idx >= tree_width {
        return false;
    }
    let commit_bytes = encode_guardian_commitment(commitment);
    let mut cur = salted_guardian_leaf_digest(leaf_salt, seat_idx, &commit_bytes);
    let mut width = tree_width;
    let mut idx = seat_idx;
    for sib in merkle_path {
        if width <= 1 || (idx.is_multiple_of(2) && idx + 1 >= width && sib != &cur) {
            return false;
        }
        cur = if idx.is_multiple_of(2) {
            guardian_merkle_node_digest(&cur, sib)
        } else {
            guardian_merkle_node_digest(sib, &cur)
        };
        idx >>= 1;
        width = width.div_ceil(2);
    }
    width <= 1 && &cur == expected_root
}

/// Social-graph-free anonymous guardian configuration stored on [`Charter`].
///
/// Contains **zero** cleartext `pqtr_sched::Commitment`s: only the salted 50-byte
/// `guardian_policy_root` (committing `(charter_salt, recovery_gate, guardian_merkle_root)`)
/// and the monotone [`Gate`] structure over leaf indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousGuardianCharter {
    pub guardian_policy_root: [u8; 50],
    pub recovery_gate: Gate,
}

impl AnonymousGuardianCharter {
    /// Deterministically derive per-leaf 32-byte salts and build a [`SaltedGuardianTree`] from
    /// 56-byte `pqtr_sched::Commitment` encodings using a deterministic salt seed `[0xA5; 32]`.
    /// For production wallets with high-entropy secret salts, prefer [`Self::new_with_salt`].
    pub fn build_salted_guardian_tree(
        guardian_commitments: &[[u8; GUARDIAN_COMMITMENT_BYTES]],
    ) -> Result<SaltedGuardianTree, Refusal> {
        Self::build_salted_guardian_tree_from_seed(&[0xA5; 32], guardian_commitments)
    }

    /// Derive per-leaf 32-byte salts from `charter_salt` and build the [`SaltedGuardianTree`].
    pub fn build_salted_guardian_tree_from_seed(
        charter_salt: &[u8; 32],
        guardian_commitments: &[[u8; GUARDIAN_COMMITMENT_BYTES]],
    ) -> Result<SaltedGuardianTree, Refusal> {
        let salts: Vec<[u8; 32]> = (0..guardian_commitments.len())
            .map(|i| ts256::<32>(&[WA_DEFAULT_LEAF_SALT_TAG, charter_salt, &(i as u32).to_le_bytes()]))
            .collect();
        SaltedGuardianTree::build_with_salts(guardian_commitments, &salts)
    }

    /// Build both the on-chain [`AnonymousGuardianCharter`] (holding **zero** guardian keys) and
    /// the off-chain [`SaltedGuardianTree`] from `charter_salt`, `recovery_gate`, and 56-byte
    /// guardian schedule commitments.
    pub fn new_with_salt(
        charter_salt: [u8; 32],
        recovery_gate: Gate,
        guardian_commitments: &[[u8; GUARDIAN_COMMITMENT_BYTES]],
    ) -> Result<(Self, SaltedGuardianTree), Refusal> {
        let n = guardian_commitments.len();
        if !(1..=MAX_SIGNERS).contains(&n) {
            return Err(Refusal::Charter("1 to 16 anonymous guardians required"));
        }
        if !recovery_gate.within(n) {
            return Err(Refusal::Charter("recovery gate names a guardian past the last"));
        }
        let all_mask = ((1u32 << n) - 1) as u16;
        if recovery_gate.open(0) || !recovery_gate.open(all_mask) {
            return Err(Refusal::Charter("recovery gate must close to nobody and open to all"));
        }
        let tree = Self::build_salted_guardian_tree_from_seed(&charter_salt, guardian_commitments)?;
        let guardian_policy_root =
            compute_guardian_policy_root(&charter_salt, &recovery_gate, &tree.root());
        Ok((
            Self {
                guardian_policy_root,
                recovery_gate,
            },
            tree,
        ))
    }

    pub fn validate(&self) -> Result<(), Refusal> {
        if self.recovery_gate.open(0) || !self.recovery_gate.open(u16::MAX) {
            return Err(Refusal::Charter(
                "anonymous recovery gate must close to nobody and open to all",
            ));
        }
        Ok(())
    }

    pub(crate) fn write(&self, w: &mut Wire) {
        w.raw(&self.guardian_policy_root);
        self.recovery_gate.write(w);
    }

    pub fn digest(&self) -> Digest {
        let mut w = Wire::default();
        self.write(&mut w);
        w.digest(b"wallet-authority.anon-guardian-charter/v1")
    }
}

/// Secret per-guardian opening witness verified inside [`AnonymousRecoveryVerifier`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardianOpeningWitness {
    pub seat_idx: u32,
    pub leaf_salt: [u8; 32],
    pub commitment: Commitment,
    pub merkle_path: Vec<Digest>,
    pub release: Release,
}

impl GuardianOpeningWitness {
    pub(crate) fn write(&self, w: &mut Wire) -> Result<(), Refusal> {
        w.u64(self.seat_idx as u64)
            .raw(&self.leaf_salt)
            .raw(&encode_guardian_commitment(&self.commitment))
            .list(&self.merkle_path, |w, sib| {
                w.raw(sib);
            })
            .bytes(
                &self
                    .release
                    .encode()
                    .map_err(|_| Refusal::Recovery("a release that has no encoding"))?,
            );
        Ok(())
    }
}

/// Public statement checked by the ledger for `Turn::OpenAnonymous` (zero guardian commitments!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousRecoveryStatement {
    pub charter_digest: Digest,
    pub guardian_policy_root: [u8; 50],
    pub lane: u64,
    pub nullifiers: Vec<[u8; 32]>,
}

/// Anonymous recovery opening bundle carrying the public [`AnonymousRecoveryStatement`] and the
/// circuit witness `(charter_salt, tree_width, guardian_merkle_root, openings)` verified by
/// [`AnonymousRecoveryVerifier`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousRecoveryOpening {
    pub statement: AnonymousRecoveryStatement,
    pub charter_salt: [u8; 32],
    pub tree_width: u32,
    pub guardian_merkle_root: Digest,
    pub openings: Vec<GuardianOpeningWitness>,
}

impl AnonymousRecoveryOpening {
    /// Assemble an [`AnonymousRecoveryOpening`] for `(charter, lane)` from responding guardians.
    pub fn build(
        charter: &Charter,
        charter_salt: [u8; 32],
        tree: &SaltedGuardianTree,
        lane: u64,
        openings: Vec<GuardianOpeningWitness>,
    ) -> Result<Self, Refusal> {
        let anon = charter
            .anonymous_guardians
            .as_ref()
            .ok_or(Refusal::Recovery("charter has no anonymous guardian policy"))?;
        let charter_digest = charter.digest();
        let nullifiers: Vec<[u8; 32]> = openings
            .iter()
            .map(|w| derive_guardian_nullifier(&charter_digest, lane, &w.commitment))
            .collect();
        Ok(Self {
            statement: AnonymousRecoveryStatement {
                charter_digest,
                guardian_policy_root: anon.guardian_policy_root,
                lane,
                nullifiers,
            },
            charter_salt,
            tree_width: tree.count(),
            guardian_merkle_root: tree.root(),
            openings,
        })
    }

    pub(crate) fn write(&self, w: &mut Wire) -> Result<(), Refusal> {
        w.raw(&self.statement.charter_digest)
            .raw(&self.statement.guardian_policy_root)
            .u64(self.statement.lane)
            .list(&self.statement.nullifiers, |w, nf| {
                w.raw(nf);
            });
        // Bind witness digest into the turn's transcript without leaking raw openings into turn hashes.
        let mut ww = Wire::default();
        ww.raw(&self.charter_salt)
            .u64(self.tree_width as u64)
            .raw(&self.guardian_merkle_root)
            .u64(self.openings.len() as u64);
        for op in &self.openings {
            op.write(&mut ww)?;
        }
        w.raw(&ww.digest(b"wallet-authority.anon-opening-wit/v1"));
        Ok(())
    }
}

/// Verifier for `R_anon_rec` (`PanZk.Bushel.AnonymousGuardianRecovery.verifyAnonRecoveryRelation`).
pub struct AnonymousRecoveryVerifier;

impl AnonymousRecoveryVerifier {
    /// Verify:
    /// 1. `guardian_policy_root == H50("WA/GPROOT/v1" || charter_salt || recovery_gate || guardian_merkle_root)`
    ///    and `recovery_gate.within(tree_width)`;
    /// 2. Non-empty openings, distinct `seat_idx`, and distinct request-scoped nullifiers
    ///    `nf_i = H32("WA/GNF/v1" || charter_digest || lane || commitment_i)` (rejecting both duplicate
    ///    leaf positions AND duplicate guardian schedules placed at multiple leaves!);
    /// 3. Salted Merkle inclusion of each `(leaf_salt_i, seat_idx_i, commitment_i)` into `guardian_merkle_root`;
    /// 4. Valid `pqtr_sched::Release::verify(&commitment_i, event(&commitment_i, lane))` AND absence
    ///    of `pqtr_sched::FraudProof` seed mismatch;
    /// 5. `recovery_gate.open(responding_bitmap) == true`.
    pub fn verify(
        anon_charter: &AnonymousGuardianCharter,
        expected_charter_digest: &Digest,
        expected_lane: u64,
        opening: &AnonymousRecoveryOpening,
    ) -> Result<(), Refusal> {
        let stmt = &opening.statement;
        if stmt.charter_digest != *expected_charter_digest {
            return Err(Refusal::Recovery("anonymous recovery names another charter"));
        }
        if stmt.guardian_policy_root != anon_charter.guardian_policy_root {
            return Err(Refusal::Recovery("guardian policy root mismatch"));
        }
        if stmt.lane != expected_lane {
            return Err(Refusal::Recovery("anonymous recovery names another lane"));
        }
        let n = opening.tree_width as usize;
        if n == 0 || n > MAX_SIGNERS || !anon_charter.recovery_gate.within(n) {
            return Err(Refusal::Recovery("invalid guardian tree width for recovery gate"));
        }
        let expected_root = compute_guardian_policy_root(
            &opening.charter_salt,
            &anon_charter.recovery_gate,
            &opening.guardian_merkle_root,
        );
        if expected_root != anon_charter.guardian_policy_root {
            return Err(Refusal::Recovery(
                "charter salt, gate or Merkle root does not open guardian_policy_root",
            ));
        }
        if opening.openings.is_empty() || stmt.nullifiers.len() != opening.openings.len() {
            return Err(Refusal::Recovery("empty or mismatched guardian nullifier list"));
        }

        let mut seen_seats = 0u16;
        let mut seen_nfs = BTreeSet::new();
        for (w, claimed_nf) in opening.openings.iter().zip(stmt.nullifiers.iter()) {
            if w.seat_idx >= opening.tree_width {
                return Err(Refusal::Recovery("guardian seat index out of range"));
            }
            let seat_bit = 1u16 << w.seat_idx;
            if seen_seats & seat_bit != 0 {
                return Err(Refusal::Recovery("duplicate guardian leaf index"));
            }
            seen_seats |= seat_bit;

            let expected_nf =
                derive_guardian_nullifier(expected_charter_digest, expected_lane, &w.commitment);
            if *claimed_nf != expected_nf {
                return Err(Refusal::Recovery("guardian nullifier mismatch"));
            }
            if !seen_nfs.insert(expected_nf) {
                return Err(Refusal::Recovery(
                    "duplicate guardian schedule nullifier across leaves",
                ));
            }

            if !verify_salted_guardian_merkle_path(
                &opening.guardian_merkle_root,
                opening.tree_width,
                w.seat_idx,
                &w.leaf_salt,
                &w.commitment,
                &w.merkle_path,
            ) {
                return Err(Refusal::Recovery("guardian Merkle path does not verify"));
            }

            let ev = event(&w.commitment, expected_lane);
            if w.release.verify(&w.commitment, ev).is_err()
                || FraudProof(w.release.clone()).verify(&w.commitment).is_ok()
            {
                return Err(Refusal::Recovery("guardian pqtr_sched release does not verify"));
            }
        }

        if !anon_charter.recovery_gate.open(seen_seats) {
            return Err(Refusal::Recovery(
                "anonymous guardian openings do not satisfy recovery gate",
            ));
        }
        Ok(())
    }
}

impl State {
    /// Open the pending recovery request at `seat` via a social-graph-free [`AnonymousRecoveryOpening`],
    /// starting the `timelock` (`ready = Some(self.clock + charter.timelock())`) and recording the
    /// request-scoped `(lane, nf_i)` nullifiers.
    pub fn open_anonymous(
        &mut self,
        charter: &Charter,
        seat: u32,
        opening: &AnonymousRecoveryOpening,
    ) -> Result<(), Refusal> {
        let anon = charter
            .anonymous_guardians
            .as_ref()
            .ok_or(Refusal::Recovery("charter uses cleartext guardians, not anonymous recovery"))?;
        let c = self.claim(seat)?.clone();
        if c.ready.is_some() {
            return Err(Refusal::Recovery("it is open already"));
        }
        let charter_digest = charter.digest();
        AnonymousRecoveryVerifier::verify(anon, &charter_digest, c.lane, opening)?;
        self.start_anonymous_timelock(charter, seat, c, &opening.statement.nullifiers)
    }

    fn start_anonymous_timelock(
        &mut self,
        charter: &Charter,
        seat: u32,
        c: crate::recovery::Claim,
        nullifiers: &[[u8; 32]],
    ) -> Result<(), Refusal> {
        let ready = self
            .clock
            .checked_add(charter.timelock())
            .ok_or(Refusal::Overflow)?;
        if nullifiers
            .iter()
            .any(|nf| self.spent_recovery_nullifiers.contains(&(c.lane, *nf)))
        {
            return Err(Refusal::Recovery("anonymous guardian nullifier already spent"));
        }
        for nf in nullifiers {
            self.spent_recovery_nullifiers.insert((c.lane, *nf));
        }
        self.seats[seat as usize].claim = Some(crate::recovery::Claim {
            ready: Some(ready),
            ..c
        });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Authority, Envelope, Keys, Limits, Party, Turn};
    use panzk_zkvm::solana_squared::guarded_wallet::{Formula, Policy};
    use panzk_zkvm::solana_squared::pq_wallet::DeviceKeys;
    use pqtr_sched::Master;

    const SALT: [u8; 32] = [0xa7; 32];

    fn guardian(member: u32) -> (Commitment, Release) {
        let master = Master::from_secret([member as u8; 32].into());
        let blank = Commitment { member, chain_id: 7, epoch: 12, count: 0, root: [0; 32] };
        let tag = event(&blank, 0);
        let epoch = master.commit(member, &[tag]).unwrap();
        (epoch.commitment(), master.release(&epoch, tag).unwrap())
    }

    fn fixture() -> (Charter, State, AnonymousRecoveryOpening) {
        let guardians = [guardian(1), guardian(2), guardian(3)];
        let commitments = guardians.each_ref().map(|(c, _)| encode_guardian_commitment(c));
        let (policy, tree) = AnonymousGuardianCharter::new_with_salt(
            SALT, Gate::threshold(2, 3).unwrap(), &commitments,
        ).unwrap();
        let charter = Charter {
            name: [1; 32],
            solana: Some([2; 32]),
            evm: None,
            window: 100,
            freeze_for: 10,
            vetoes: 1,
            witnesses: vec![Authority::MlDsa65([3; 50])],
            need_witnesses: 1,
            clocks: vec![guardian(4).0],
            need_clocks: 1,
            tick: 1,
            recovery: Policy {
                guardians: Vec::new(),
                posters: vec![[4; 50]],
                recovery: Formula::Guardian(0),
                delay: 20,
            },
            anonymous_guardians: Some(policy),
            haven: vec![Party::Solana([5; 32])],
        };
        let keys = Keys::thresholds(vec![Authority::MlDsa65([6; 50])], [1; 3]).unwrap();
        let limits = Limits {
            assets: vec![], pinned: vec![], token_accounts: vec![], amms: vec![],
            calls: vec![], permits: vec![], permit2: vec![], max_permit: 0,
            max_slippage_bps: 0, max_drawdown_bps: 0,
        };
        let mut state = State::genesis(&charter, keys, limits, 100).unwrap();
        let next = Keys::thresholds(vec![Authority::MlDsa65([7; 50])], [1; 3]).unwrap();
        state.post(0, &next).unwrap();
        let witnesses = [0, 2].into_iter().map(|idx| {
            tree.opening_witness(idx, guardians[idx as usize].1.clone()).unwrap()
        }).collect();
        let opening = AnonymousRecoveryOpening::build(&charter, SALT, &tree, 0, witnesses).unwrap();
        (charter, state, opening)
    }

    #[test]
    fn pqtr16_proof_round_trip_and_mutations() {
        let guardians: [(Commitment, Release); 8] = std::array::from_fn(|i| {
            let member = i as u32 + 10;
            let master = Master::from_secret([member as u8; 32].into());
            let blank = Commitment { member, chain_id: 7, epoch: 12, count: 0, root: [0; 32] };
            let tags: Vec<_> = (0..16).map(|lane| event(&blank, lane)).collect();
            let epoch = master.commit(member, &tags).unwrap();
            (epoch.commitment(), master.release(&epoch, tags[13]).unwrap())
        });
        let commitments = guardians.each_ref().map(|(c, _)| *c);
        let mut repeated = commitments;
        repeated[1] = repeated[0];
        assert!(AnonymousGuardianCharter::new_pqtr16(SALT, Gate::threshold(2, 2).unwrap(), &repeated).is_err());
        let (policy, tree) = AnonymousGuardianCharter::new_pqtr16(SALT, Gate::threshold(3, 8).unwrap(), &commitments).unwrap();
        let (mut charter, fixture, _) = fixture();
        charter.anonymous_guardians = Some(policy.clone());
        let digest = charter.digest();
        let mut state = State::genesis(&charter, fixture.keys.clone(), fixture.limits.clone(), 100).unwrap();
        state.seats[0].count = 13;
        state.post(0, &fixture.claim(0).unwrap().keys).unwrap();
        assert_eq!(state.claim(0).unwrap().lane, 13);
        let releases = [0u8, 2, 7].map(|i| (i, guardians[i as usize].1.clone()));
        assert!(Pqtr16Proof::prove(&policy, &digest, 13, &SALT, &tree, &releases[..2]).is_err());
        let mut bad = releases.clone();
        bad[0].1.path.index ^= 1;
        assert!(Pqtr16Proof::prove(&policy, &digest, 13, &SALT, &tree, &bad).is_err());
        let proof = Pqtr16Proof::prove(&policy, &digest, 13, &SALT, &tree, &releases).unwrap();
        assert_eq!(proof.active_mask, 0x85);
        assert_eq!(proof.nullifiers[1], [0; 32]);
        proof.verify(&policy, &digest, 13).unwrap();
        assert!(proof.verify(&policy, &digest, 12).is_err());
        let mut changed = digest;
        changed[49] ^= 1;
        assert!(proof.verify(&policy, &changed, 13).is_err());
        let before = state.clone();
        for change in 0..5 {
            let mut altered = proof.clone();
            match change {
                0 => altered.active_mask ^= 2,
                1 => altered.nullifiers[7][0] ^= 1,
                2 => altered.nullifiers[1][0] ^= 1,
                3 => altered.proof[100] ^= 1,
                _ => altered.proof.push(0),
            }
            assert!(state.open_pqtr16(&charter, 0, &altered).is_err(), "mutation {change}");
            assert_eq!(before, state);
        }
        let mut replay = state.clone();
        replay.spent_recovery_nullifiers.insert((13, proof.nullifiers[7]));
        let before = replay.clone();
        assert!(replay.open_pqtr16(&charter, 0, &proof).is_err());
        assert_eq!(before, replay);
        state.open_pqtr16(&charter, 0, &proof).unwrap();
        assert_eq!(state.claim(0).unwrap().ready, Some(120));
        assert_eq!(state.spent_recovery_nullifiers.len(), 3);
        assert!(state.open_pqtr16(&charter, 0, &proof).is_err());

        // Two paired coalitions in the Lean clause encoding, with the same schedules.
        use crate::quorum::Node::{AtLeast, Signer};
        let paired = Gate::new(vec![
            Signer(0), Signer(1), Signer(2), Signer(3),
            AtLeast(2, vec![0, 1]), AtLeast(2, vec![2, 3]), AtLeast(1, vec![4, 5]),
        ]).unwrap();
        let (pairs, tree) = AnonymousGuardianCharter::new_pqtr16(SALT, paired, &commitments).unwrap();
        charter.anonymous_guardians = Some(pairs.clone());
        let digest = charter.digest();
        assert!(Pqtr16Proof::prove(&pairs, &digest, 13, &SALT, &tree, &releases[..2]).is_err());
        let second_pair = [2u8, 3].map(|i| (i, guardians[i as usize].1.clone()));
        let p = Pqtr16Proof::prove(&pairs, &digest, 13, &SALT, &tree, &second_pair).unwrap();
        p.verify(&pairs, &digest, 13).unwrap();
        assert!(p.verify(&policy, &digest, 13).is_err());
    }

    #[test]
    fn anonymous_recovery_checks_width_before_building_a_signer_mask() {
        let commitments: Vec<_> = (0..32u8)
            .map(|i| [i; GUARDIAN_COMMITMENT_BYTES])
            .collect();
        let single = Gate::threshold(1, 1).unwrap();
        for n in [0, MAX_SIGNERS + 1, 32] {
            assert_eq!(
                AnonymousGuardianCharter::new_with_salt(SALT, single.clone(), &commitments[..n]),
                Err(Refusal::Charter("1 to 16 anonymous guardians required")),
            );
        }
        let gate = Gate::threshold(1, MAX_SIGNERS as u8).unwrap();
        let (_, tree) = AnonymousGuardianCharter::new_with_salt(SALT, gate, &commitments[..MAX_SIGNERS]).unwrap();
        assert_eq!(tree.count() as usize, MAX_SIGNERS);
    }

    #[test]
    fn anonymous_recovery_binds_policy_starts_timelock_and_records_spends() {
        let (charter, state, opening) = fixture();
        let mut other = charter.clone();
        other.anonymous_guardians.as_mut().unwrap().guardian_policy_root[0] ^= 1;
        assert_ne!(charter.digest(), other.digest());
        assert_ne!(charter.ledger_key(), other.ledger_key());
        let mut cleartext = charter.clone();
        cleartext.anonymous_guardians = None;
        cleartext.recovery.guardians.push(opening.openings[0].commitment);
        cleartext.validate().unwrap();
        let mut public_state = State::genesis(&cleartext, state.keys.clone(), state.limits.clone(), state.clock).unwrap();
        public_state.post(0, &state.claim(0).unwrap().keys).unwrap();
        assert!(public_state.open_anonymous(&cleartext, 0, &opening).is_err());
        public_state.open(&cleartext, 0, &vec![(0, opening.openings[0].release.clone())]).unwrap();
        assert_eq!(public_state.claim(0).unwrap().ready, Some(120));
        assert!(public_state.spent_recovery_nullifiers.is_empty());

        let mut mixed = charter.clone();
        mixed.recovery.guardians.push(opening.openings[0].commitment);
        assert!(mixed.validate().is_err());

        let env = Envelope {
            turn: Turn::OpenAnonymous { seat: 0, opening: Box::new(opening.clone()) },
            approval: vec![],
            witnesses: vec![],
        };
        let admission = state.admit(&charter, &DeviceKeys::default(), &env).unwrap();
        assert!(admission.claims().is_empty());
        let mut opened = admission.provisional().clone();
        assert_eq!(opened.claim(0).unwrap().ready, Some(120));
        assert_eq!(opened.spent_recovery_nullifiers.len(), 2);
        assert!(opened.mature(0).is_err());
        assert!(opened.open_anonymous(&charter, 0, &opening).is_err());
        let mut cleared = opened.clone();
        cleared.spent_recovery_nullifiers.clear();
        assert_ne!(opened.commitment(), cleared.commitment());
        let mut vetoed = opened.clone();
        vetoed.veto_claim(&charter, 0, 0).unwrap();
        assert_eq!(vetoed.vetoed, vec![1]);
        let keys = opened.claim(0).unwrap().keys.clone();
        vetoed.post(0, &keys).unwrap();
        assert_eq!(vetoed.claim(0).unwrap().lane, 1);
        assert!(vetoed.open_anonymous(&charter, 0, &opening).is_err());
        opened.clock = 120;
        assert_eq!(opened.mature(0).unwrap(), &keys);
    }

    #[test]
    fn anonymous_recovery_rejects_invalid_openings_without_mutation() {
        let (mut charter, mut state, opening) = fixture();
        let original = state.clone();
        for change in 0..8 {
            let mut bad = opening.clone();
            match change {
                0 => bad.statement.charter_digest[0] ^= 1,
                1 => bad.statement.lane += 1,
                2 => bad.openings[0].merkle_path[0][0] ^= 1,
                3 => bad.openings[1].release.seed[0] ^= 1,
                4 => bad.statement.nullifiers[1][0] ^= 1,
                5 => bad.charter_salt[0] ^= 1,
                6 => {
                    bad.openings.pop();
                    bad.statement.nullifiers.pop();
                }
                _ => {
                    bad.openings[1] = bad.openings[0].clone();
                    bad.statement.nullifiers[1] = bad.statement.nullifiers[0];
                }
            }
            assert!(state.open_anonymous(&charter, 0, &bad).is_err(), "change {change}");
            assert_eq!(state, original);
        }
        state.spent_recovery_nullifiers.insert((0, opening.statement.nullifiers[1]));
        let before = state.clone();
        assert_eq!(state.open_anonymous(&charter, 0, &opening),
            Err(Refusal::Recovery("anonymous guardian nullifier already spent")));
        assert_eq!(state, before);
        charter.recovery.recovery = Formula::After(0);
        assert!(state.open(&charter, 0, &vec![]).is_err());
        assert_eq!(state, before);
    }

    #[test]
    fn anonymous_recovery_nullifiers_are_scoped_and_detect_duplicate_schedules() {
        let (mut charter, _, opening) = fixture();
        let witness = &opening.openings[0];
        let bytes = encode_guardian_commitment(&witness.commitment);
        assert_eq!(decode_guardian_commitment(&bytes), witness.commitment);
        let nf = derive_guardian_nullifier(&charter.digest(), 0, &witness.commitment);
        assert_eq!(nf, opening.statement.nullifiers[0]);
        assert_ne!(nf, derive_guardian_nullifier(&charter.digest(), 1, &witness.commitment));
        assert_ne!(nf, derive_guardian_nullifier(&[0; 50], 0, &witness.commitment));

        let leaves = [bytes, bytes];
        let salts = [[1; 32], [2; 32]];
        assert!(SaltedGuardianTree::build_with_salts(&leaves, &salts).is_err());
        let tree = SaltedGuardianTree::build_unchecked(&leaves, &salts);
        let gate = Gate::threshold(2, 2).unwrap();
        charter.anonymous_guardians = Some(AnonymousGuardianCharter {
            guardian_policy_root: compute_guardian_policy_root(&SALT, &gate, &tree.root()),
            recovery_gate: gate,
        });
        let openings = (0..2).map(|idx| tree.opening_witness(idx, witness.release.clone()).unwrap()).collect();
        let duplicate = AnonymousRecoveryOpening::build(&charter, SALT, &tree, 0, openings).unwrap();
        assert_eq!(
            AnonymousRecoveryVerifier::verify(charter.anonymous_guardians.as_ref().unwrap(), &charter.digest(), 0, &duplicate),
            Err(Refusal::Recovery("duplicate guardian schedule nullifier across leaves")),
        );
    }
}
