// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixed eight-position, 16-event PQTR relation in ObliviousNamingCircuits.
//! It uses a packed gate, distinct from the variable-width native tree format.
//! The mask, positions and nullifiers are public. Releases and tree openings are private.
use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::{keccak::digest50_to_words, rng::XofRng};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use std::sync::OnceLock;
use zeroize::Zeroizing;

const CIRCUIT: &[u8] =
    include_bytes!("../../../dreggference/crates/oblivious-naming/artifacts/pqtr16_guardian_recovery_v1.slbc");
const RUN: &[u8] = include_bytes!("../../../dreggference/crates/oblivious-naming/artifacts/pqtr16_guardian_recovery_v1.slrn");
const CIRCUIT_SHA: [u8; 32] = [
    0xc0, 0x1a, 0xcc, 0xb5, 0xe4, 0xef, 0xca, 0xc5, 0xa6, 0xeb, 0xbf, 0xd1, 0xb9, 0xef, 0x43, 0xe1, 0x73, 0xe2, 0xdc, 0x56,
    0x4c, 0xd0, 0xd2, 0x5f, 0x3a, 0x72, 0x5b, 0x11, 0x59, 0xa7, 0x5f, 0x20,
];
const RUN_SHA: [u8; 32] = [
    0x92, 0xd3, 0xaa, 0x24, 0xa2, 0x00, 0x33, 0x35, 0x6a, 0x90, 0x9a, 0x0e, 0x2f, 0x7a, 0x1c, 0x58, 0xe1, 0xda, 0x31, 0x1f,
    0x2a, 0x01, 0x64, 0xda, 0x28, 0x59, 0xb2, 0x09, 0x29, 0xb8, 0x58, 0x92,
];
const INVALID: Refusal = Refusal::Recovery("invalid PQTR16 guardian proof");

fn circuit() -> Result<&'static LoadedSlabCircuit, Refusal> {
    static LOADED: OnceLock<Option<LoadedSlabCircuit>> = OnceLock::new();
    LOADED
        .get_or_init(|| {
            if sha256(CIRCUIT) != CIRCUIT_SHA || sha256(RUN) != RUN_SHA {
                return None;
            }
            let c = LoadedSlabCircuit::from_slbc_bytes(CIRCUIT).ok()?;
            (c.mosaic_cost_counts() == (39015, 38867, 0, 0, 0) && c.pub_io_words().iter().copied().eq(0..46)).then_some(c)
        })
        .as_ref()
        .ok_or(Refusal::Recovery("PQTR16 artifact mismatch"))
}

/// The direct-seed descriptor has a separate verification key. Check its pin
/// without accepting it in the PQTR16 verifier.
#[test]
fn direct_guardian_descriptor_pin() {
    let bytes = include_bytes!("../../../dreggference/crates/oblivious-naming/artifacts/anon_guardian_recovery_v1.slbc");
    let pin: [u8; 32] = [
        0xfa, 0xb1, 0x8f, 0x81, 0xfa, 0x87, 0x2e, 0xe0, 0x0d, 0x5d, 0x2d, 0x29, 0xbe, 0x1d, 0x29, 0xdc, 0xfe, 0x2b, 0x2f, 0x0d,
        0xe8, 0xc9, 0x6d, 0x34, 0x51, 0x6d, 0x69, 0x7c, 0xfa, 0x45, 0xfb, 0xfb,
    ];
    assert_eq!(sha256(bytes), pin);
    let c = LoadedSlabCircuit::from_slbc_bytes(bytes).unwrap();
    assert_eq!(c.mosaic_cost_counts(), (11007, 11027, 0, 0, 0));
    assert!(c.pub_io_words().iter().copied().eq(0..46));
}

// First try a threshold over all eight positions, otherwise encode the minimal
// winning coalitions of this monotone gate as at most seven conjunctive clauses.
// Reject gates we cannot represent. Never silently truncate a policy.
fn packed(gate: &Gate) -> Result<u64, Refusal> {
    if !gate.within(8) || gate.open(0) || !gate.open(255) {
        return Err(Refusal::Charter("invalid PQTR16 gate"));
    }
    let wins: [bool; 256] = std::array::from_fn(|m| gate.open(m as u16));
    let minimum = (1u8..=255).filter(|&m| wins[m as usize]).map(u8::count_ones).min().ok_or(INVALID)?;
    if (0u8..=255).all(|m| wins[m as usize] == (m.count_ones() >= minimum)) {
        return Ok(minimum.into());
    }
    let mut bytes = [0u8; 8];
    let mut at = 1;
    for m in 1usize..=255 {
        if wins[m] && (0..8).all(|i| m & (1 << i) == 0 || !wins[m ^ (1 << i)]) {
            *bytes.get_mut(at).ok_or(Refusal::Charter("PQTR16 gate needs more than seven clauses"))? = m as u8;
            at += 1;
        }
    }
    Ok(u64::from_le_bytes(bytes))
}

fn policy_root(salt: &[u8; 32], spec: u64, tree: &SaltedGuardianTree) -> Digest {
    ts256(&[WA_GUARDIAN_POLICY_ROOT_TAG, salt, &spec.to_le_bytes(), &tree.root()])
}

impl AnonymousGuardianCharter {
    /// Enroll exactly eight distinct PQTR16 schedules. Retain the returned tree
    /// and the private charter salt for the prover, including inactive seats.
    pub fn new_pqtr16(
        salt: [u8; 32],
        recovery_gate: Gate,
        guardians: &[Commitment; 8],
    ) -> Result<(Self, SaltedGuardianTree), Refusal> {
        let spec = packed(&recovery_gate)?;
        if guardians.iter().any(|c| c.count != 16) {
            return Err(Refusal::Charter("PQTR16 requires 16-event schedules"));
        }
        let entries = guardians.each_ref().map(encode_guardian_commitment);
        let tree = Self::build_salted_guardian_tree_from_seed(&salt, &entries)?;
        let guardian_policy_root = policy_root(&salt, spec, &tree);
        Ok((Self { guardian_policy_root, recovery_gate }, tree))
    }
}

/// Network form of a PQTR16 opening. The receiver supplies the expected charter
/// and lane from its own state. No signer, path, seed or salt is serialized.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pqtr16Proof {
    pub active_mask: u8,
    pub nullifiers: [[u8; 32]; 8],
    pub proof: Vec<u8>,
}

fn words(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks_exact(8).map(|v| u64::from_le_bytes(v.try_into().unwrap()))
}

fn context(charter: &Digest) -> Vec<u8> {
    [b"wallet-authority/pqtr16/v1".as_slice(), charter].concat()
}

impl Pqtr16Proof {
    // Lean takes four charter words. The transcript additionally binds all 50 bytes.
    fn public(&self, policy: &AnonymousGuardianCharter, charter: &Digest, lane: u64) -> Result<Vec<u64>, Refusal> {
        let mut public = digest50_to_words(&policy.guardian_policy_root).to_vec();
        public.push(packed(&policy.recovery_gate)?);
        public.extend(words(&charter[..32]));
        public.extend([lane, self.active_mask.into()]);
        for nf in &self.nullifiers {
            public.extend(words(nf));
        }
        Ok(public)
    }

    /// Check release semantics locally before proving the hash openings. As in
    /// pqtr_sched, the seed-to-key fraud check is separate from path inclusion.
    pub fn prove(
        policy: &AnonymousGuardianCharter,
        charter: &Digest,
        lane: u64,
        salt: &[u8; 32],
        tree: &SaltedGuardianTree,
        releases: &[(u8, Release)],
    ) -> Result<Self, Refusal> {
        if tree.count() != 8 || policy_root(salt, packed(&policy.recovery_gate)?, tree) != policy.guardian_policy_root {
            return Err(INVALID);
        }
        let mut out = Self { active_mask: 0, nullifiers: [[0; 32]; 8], proof: vec![] };
        for (i, r) in releases {
            if *i >= 8 || out.active_mask & (1 << *i) != 0 {
                return Err(INVALID);
            }
            let c = tree.commitment((*i).into())?;
            r.verify(&c, event(&c, lane)).map_err(|_| INVALID)?;
            if FraudProof(r.clone()).verify(&c).is_ok() {
                return Err(INVALID);
            }
            out.active_mask |= 1 << *i;
            out.nullifiers[*i as usize] = ts256(&[WA_GUARDIAN_NULLIFIER_TAG, &charter[..32], &lane.to_le_bytes(), &c.root]);
        }
        if !policy.recovery_gate.open(out.active_mask.into()) {
            return Err(Refusal::GateClosed);
        }
        let public = out.public(policy, charter, lane)?;
        let mut inputs = Zeroizing::new(Vec::with_capacity(370));
        inputs.extend_from_slice(&public);
        inputs.extend(words(salt));
        for i in 0..8 {
            let c = tree.commitment(i)?;
            if c.count != 16 {
                return Err(INVALID);
            }
            inputs.extend(words(&tree.leaf_salt(i)?));
            inputs.extend(words(&c.root));
            inputs.extend([u64::from(c.member), c.chain_id, c.epoch]);
            if let Some((_, r)) = releases.iter().find(|(seat, _)| u32::from(*seat) == i) {
                if r.path.siblings.len() != 4 {
                    return Err(INVALID);
                }
                inputs.extend(words(&r.seed));
                inputs.extend(words(&r.key_hash));
                inputs.push(r.path.index.into());
                for sibling in &r.path.siblings {
                    inputs.extend(words(sibling));
                }
            } else {
                inputs.extend([0; 29]);
            }
        }
        let c = circuit()?;
        let witness = Zeroizing::new(c.run(RUN, &inputs).map_err(|_| INVALID)?);
        let mut rng = XofRng::from_os().map_err(|_| Refusal::Recovery("guardian proof entropy unavailable"))?;
        out.proof = prove_slab_circuit(
            c,
            &public,
            &witness,
            &context(charter),
            BinZkProfile::Standard128,
            Destination::Offchain,
            &mut rng,
        )
        .map_err(|_| INVALID)?
        .to_wire_bytes();
        Ok(out)
    }

    pub fn verify(&self, policy: &AnonymousGuardianCharter, charter: &Digest, lane: u64) -> Result<(), Refusal> {
        let public = self.public(policy, charter, lane)?;
        let proof = SlabCircuitProof::from_wire_bytes(&self.proof).map_err(|_| INVALID)?;
        verify_slab_circuit(circuit()?, &public, &context(charter), BinZkProfile::Standard128, Destination::Offchain, &proof)
            .map_err(|_| INVALID)
    }
}

impl State {
    pub fn open_pqtr16(&mut self, charter: &Charter, seat: u32, proof: &Pqtr16Proof) -> Result<(), Refusal> {
        let policy = charter.anonymous_guardians.as_ref().ok_or(INVALID)?;
        let claim = self.claim(seat)?.clone();
        if claim.ready.is_some() {
            return Err(Refusal::Recovery("it is open already"));
        }
        proof.verify(policy, &charter.digest(), claim.lane)?;
        let active: Vec<_> = proof
            .nullifiers
            .iter()
            .enumerate()
            .filter(|(i, _)| proof.active_mask & (1 << *i) != 0)
            .map(|(_, nf)| *nf)
            .collect();
        self.start_anonymous_timelock(charter, seat, claim, &active)
    }
}

#[test]
fn packed_gate_keeps_exact_positions_and_refuses_truncation() {
    use crate::quorum::Node::{AtLeast, Signer};
    let paired = Gate::new(vec![
        Signer(0),
        Signer(1),
        Signer(2),
        Signer(3),
        AtLeast(2, vec![0, 1]),
        AtLeast(2, vec![2, 3]),
        AtLeast(1, vec![4, 5]),
    ])
    .unwrap();
    assert_eq!(packed(&paired), Ok(0x0c0300));
    assert_eq!(packed(&Gate::threshold(3, 8).unwrap()), Ok(3));
    assert_eq!(packed(&Gate::threshold(2, 3).unwrap()), Ok(0x06050300));
    assert!(packed(&Gate::threshold(1, 9).unwrap()).is_err());
    assert!(packed(&Gate::threshold(3, 7).unwrap()).is_err());
}
