// SPDX-License-Identifier: AGPL-3.0-or-later
//! The PQTR16 verifier has one descriptor and exactly 15 public words.
use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::digest50_to_words;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use std::sync::OnceLock;

const CIRCUIT: &[u8] =
    include_bytes!("../../../dreggference/crates/oblivious-naming/artifacts/pqtr16_guardian_recovery_v1.slbc");
const RUN: &[u8] = include_bytes!("../../../dreggference/crates/oblivious-naming/artifacts/pqtr16_guardian_recovery_v1.slrn");
const CIRCUIT_SHA: [u8; 32] = [
    0xe5, 0x4f, 0xde, 0x5a, 0x19, 0x83, 0xd3, 0x18, 0x69, 0x40, 0xd7, 0x6e, 0xff, 0x8c, 0xab, 0x65,
    0x3f, 0x1c, 0x28, 0x02, 0xd6, 0x97, 0x09, 0x61, 0x30, 0x08, 0xc4, 0xc8, 0x08, 0x90, 0xcb, 0xd3,
];
const RUN_SHA: [u8; 32] = [
    0xe6, 0x00, 0xbc, 0xa3, 0x14, 0xe0, 0x63, 0x83, 0xa7, 0x7f, 0xa4, 0x9f, 0xec, 0x7d, 0x5e, 0xd3,
    0x67, 0xb7, 0xae, 0x93, 0xf8, 0x8c, 0x3e, 0x25, 0x51, 0x8e, 0x48, 0xe7, 0xed, 0x27, 0x9b, 0x57,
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
            (c.mosaic_cost_counts() == (37688, 37522, 0, 0, 0) && c.pub_io_words().iter().copied().eq(0..15)).then_some(c)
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
        0x7a, 0x4b, 0xc8, 0xda, 0x57, 0xea, 0xc4, 0x2c, 0xfb, 0xda, 0x53, 0xc3, 0x6c, 0xcf, 0x5f, 0x66,
        0x7d, 0x13, 0x03, 0xd6, 0x3a, 0x59, 0x9d, 0x56, 0x9f, 0x59, 0x50, 0x3a, 0x94, 0x38, 0x3e, 0x04,
    ];
    assert_eq!(sha256(bytes), pin);
    let c = LoadedSlabCircuit::from_slbc_bytes(bytes).unwrap();
    assert_eq!(c.mosaic_cost_counts(), (9696, 9682, 0, 0, 0));
    assert!(c.pub_io_words().iter().copied().eq(0..15));
}

// First try a threshold over all eight positions, otherwise encode the minimal
// winning coalitions of this monotone gate as at most seven conjunctive clauses.
// Reject gates we cannot represent. Never silently truncate a policy.
pub(super) fn packed(gate: &Gate) -> Result<u64, Refusal> {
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

/// The wire form is one canonical SlabCircuitProof. The receiver constructs
/// the statement from the wallet and the seat's next lane, including all 50
/// charter bytes, and the transcript's context from the seat and the new keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pqtr16Proof {
    pub proof: Vec<u8>,
}

fn words(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks_exact(8).map(|v| u64::from_le_bytes(v.try_into().unwrap()))
}

fn public(charter: &Charter, lane: u64) -> Result<[u64; 15], Refusal> {
    let policy = charter.anonymous_guardians.as_ref().ok_or(INVALID)?;
    let mut public = [0; 15];
    public[..7].copy_from_slice(&digest50_to_words(&policy.guardian_policy_root));
    public[7..14].copy_from_slice(&digest50_to_words(&charter.digest()));
    public[14] = lane;
    Ok(public)
}

/// A proof is for one seat and one set of new devices. Another request in
/// the same lane, with other keys, needs another proof.
fn context(seat: u32, keys: &Keys) -> Vec<u8> {
    [b"wallet-authority/pqtr16/v3".as_slice(), &seat.to_le_bytes(), &keys.digest()].concat()
}

fn gate_open(spec: u64, mask: u8) -> bool {
    let bytes = spec.to_le_bytes();
    spec != 0 && mask.count_ones() >= u32::from(bytes[0])
        && (spec >> 8 == 0 || bytes[1..].iter().any(|&c| c != 0 && c & !mask == 0))
}

fn inputs(
    public: &[u64; 15],
    address: &[u8; 32],
    tree: &SaltedGuardianTree,
    releases: &[(u8, Release)],
) -> Result<Zeroizing<Vec<u64>>, Refusal> {
    let enrollment = &tree.enrollment;
    let schedule = enrollment.schedule();
    let mut mask: u8 = 0;
    for (i, r) in releases {
        let c = tree.guardians.get(usize::from(*i)).ok_or(INVALID)?;
        if mask & (1 << *i) != 0 || r.path.siblings.len() != 4 {
            return Err(INVALID);
        }
        r.verify(c, schedule.event(public[14])).map_err(|_| INVALID)?;
        // Seed-to-key consistency is the separate PQTR fraud check. The
        // circuit authenticates the two committed hashes and the path.
        if FraudProof(r.clone()).verify(c).is_ok() {
            return Err(INVALID);
        }
        mask |= 1 << *i;
    }
    if !gate_open(enrollment.spec, mask) {
        return Err(Refusal::GateClosed);
    }
    let mut inputs = Zeroizing::new(Vec::with_capacity(32 + 38 * WIDTH));
    inputs.extend_from_slice(public);
    inputs.extend([enrollment.spec, mask.into()]);
    inputs.extend(digest50_to_words(&enrollment.home));
    inputs.extend(words(address));
    inputs.extend(words(&*enrollment.salt));
    for (i, c) in tree.guardians.iter().enumerate() {
        inputs.extend(words(&tree.salts[i]));
        inputs.extend(words(&c.root));
        inputs.push(u64::from(c.member));
        if let Some((_, r)) = releases.iter().find(|(seat, _)| usize::from(*seat) == i) {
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
    Ok(inputs)
}

impl Pqtr16Proof {
    /// The claimant runs this locally. Only the returned proof leaves the prover.
    pub fn prove(
        charter: &Charter,
        seat: u32,
        lane: u64,
        keys: &Keys,
        tree: &SaltedGuardianTree,
        releases: &[(u8, Release)],
    ) -> Result<Self, Refusal> {
        let public = public(charter, lane)?;
        if tree.enrollment.home != charter.guardian_home()
            || tree.policy_root() != charter.anonymous_guardians.as_ref().ok_or(INVALID)?.guardian_policy_root
        {
            return Err(INVALID);
        }
        let inputs = inputs(&public, &charter.solana.unwrap_or_default(), tree, releases)?;
        let c = circuit()?;
        let witness = Zeroizing::new(c.run(RUN, &inputs).map_err(|_| INVALID)?);
        let mut rng = XofRng::from_os().map_err(|_| Refusal::Recovery("guardian proof entropy unavailable"))?;
        let proof = prove_slab_circuit(
            c, &public, &witness, &context(seat, keys), BinZkProfile::Standard128, Destination::Offchain, &mut rng,
        ).map_err(|_| INVALID)?.to_wire_bytes();
        Ok(Self { proof })
    }

    pub fn verify(&self, charter: &Charter, seat: u32, lane: u64, keys: &Keys) -> Result<(), Refusal> {
        let public = public(charter, lane)?;
        let proof = SlabCircuitProof::from_wire_bytes(&self.proof).map_err(|_| INVALID)?;
        let context = context(seat, keys);
        verify_slab_circuit(circuit()?, &public, &context, BinZkProfile::Standard128, Destination::Offchain, &proof)
            .map_err(|_| INVALID)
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
    for gate in [&paired, &Gate::threshold(2, 3).unwrap(), &Gate::threshold(3, 8).unwrap()] {
        let spec = packed(gate).unwrap();
        for mask in 0..=255 {
            assert_eq!(gate_open(spec, mask), gate.open(mask.into()));
        }
    }
    assert_eq!(packed(&Gate::threshold(3, 8).unwrap()), Ok(3));
    assert_eq!(packed(&Gate::threshold(2, 3).unwrap()), Ok(0x06050300));
    assert!(packed(&Gate::threshold(1, 9).unwrap()).is_err());
    assert!(packed(&Gate::threshold(3, 7).unwrap()).is_err());
}

#[cfg(test)]
mod tests {
    use super::*;
    use pqtr_sched::Master;

    const ADDRESS: [u8; 32] = [0x53; 32];

    fn enrollment(home: Digest) -> Enrollment {
        Enrollment { home, salt: Zeroizing::new([0xa7; 32]), spec: 0x0c0300 }
    }

    fn statement(tree: &SaltedGuardianTree, width: u64, lane: u64) -> [u64; 15] {
        let e = &tree.enrollment;
        let root = compute_guardian_policy_root(&e.salt, width, e.spec, &tree.root());
        let policy = AnonymousGuardianCharter { guardian_policy_root: root };
        let mut public = [0; 15];
        public[..7].copy_from_slice(&digest50_to_words(&root));
        public[7..14].copy_from_slice(&digest50_to_words(&policy.bind(&e.home, &ADDRESS)));
        public[14] = lane;
        public
    }

    /// Run the emitted schedule and check every row, bypassing all prover
    /// prechecks for the mutations. Recompute even the outer charter digest.
    #[test]
    fn private_quorum_rows_bind_width_scope_and_all_eight_roots() {
        let c = circuit().unwrap();
        let valid = |v: &[u64]| {
            let witness = c.run(RUN, v).unwrap();
            c.check_witness(&v[..15], &witness).is_ok()
        };
        let home = [0x28; 50];
        let mut other = home;
        other[49] ^= 1;
        let invitation = enrollment(home);
        let schedule = invitation.schedule();
        let second = enrollment(other).schedule();
        assert!(!schedule.tags().contains(&schedule.event(16)));
        let guardians: [_; WIDTH] = std::array::from_fn(|i| {
            let master = Master::from_secret([i as u8 + 11; 32].into());
            let epoch = master.commit(i as u32, &schedule.tags()).unwrap();
            let release = master.release(&epoch, schedule.event(0)).unwrap();
            let commitment = epoch.commitment();
            assert_eq!(decode_guardian_commitment(&encode_guardian_commitment(&commitment)), commitment);
            assert!(release.verify(&commitment, second.event(0)).is_err());
            assert!(release.verify(&commitment, schedule.event(1)).is_err());
            (commitment, release)
        });
        let mut tree = SaltedGuardianTree {
            enrollment: invitation,
            guardians: guardians.each_ref().map(|g| g.0),
            salts: Zeroizing::new(std::array::from_fn(|i| [i as u8; 32])),
        };
        let public = statement(&tree, 8, 0);
        let releases = [0u8, 1, 2, 3].map(|i| (i, guardians[i as usize].1.clone()));
        let v = inputs(&public, &ADDRESS, &tree, &releases[..2]).unwrap();
        assert_eq!(v.len(), 336);
        assert!(valid(&v));
        let alternate = inputs(&public, &ADDRESS, &tree, &releases[2..]).unwrap();
        assert!(valid(&alternate));
        assert_eq!(v[..15], alternate[..15]);
        assert!(inputs(&public, &ADDRESS, &tree, &releases[..1]).is_err());
        assert!(inputs(&public, &ADDRESS, &tree, &[releases[0].clone(), releases[0].clone()]).is_err());

        // Gate, bitmap, upper unused mask bits, both digest tails, lane,
        // address, salt, release seed, sorted index, sibling and private leaf.
        for (at, bit) in [(15, 0), (16, 1), (16, 8), (6, 15), (13, 15), (13, 16),
            (14, 0), (27, 63), (28, 0), (41, 0), (53, 0), (54, 0), (32, 0)] {
            let mut bad = v.clone();
            bad[at] ^= 1 << bit;
            assert!(!valid(&bad), "input {at}, bit {bit}");
        }
        let mut bad = v.clone();
        bad[..15].copy_from_slice(&statement(&tree, 7, 0));
        assert!(!valid(&bad));

        // Reuse the actual seed, key hash, path, and root at lane zero.
        // Even recomputing every salted leaf for the other wallet cannot
        // authenticate that path under the other wallet's event tag.
        tree.enrollment.home = other;
        for g in &mut tree.guardians {
            g.chain_id = second.chain_id;
            g.epoch = second.epoch;
        }
        let mut bad = v.clone();
        bad[17..24].copy_from_slice(&digest50_to_words(&other));
        bad[..15].copy_from_slice(&statement(&tree, 8, 0));
        assert!(!valid(&bad));
        tree.enrollment.home = home;
        tree.guardians = guardians.each_ref().map(|g| g.0);

        // Two active slots with the very same valid response, under their
        // own index and salt. Only pairwise inequality can reject this.
        tree.guardians[1] = tree.guardians[0];
        let duplicate = [(0, releases[0].1.clone()), (1, releases[0].1.clone())];
        let bad = inputs(&statement(&tree, 8, 0), &ADDRESS, &tree, &duplicate).unwrap();
        assert!(!valid(&bad));
        // Even an inactive repeated root violates the policy relation.
        tree.guardians[1] = guardians[1].0;
        tree.guardians[7] = tree.guardians[6];
        let bad = inputs(&statement(&tree, 8, 0), &ADDRESS, &tree, &releases[..2]).unwrap();
        assert!(!valid(&bad));
    }
}
