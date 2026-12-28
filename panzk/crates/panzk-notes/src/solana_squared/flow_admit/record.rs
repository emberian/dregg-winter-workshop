// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public Flow admission replay on the full-wire Chain receiver.

use super::*;
use dsig_field::duplex::DuplexTap;
use dsig_slab::slab_circuit::recording;

/// The verifier's public statement, flat receiver inputs and exact transcript.
/// The caller supplies the expected profile. This data is for replay, not a
/// substitute for checking the proof against the caller's market and key.
#[derive(Clone, Debug)]
pub struct Recording {
    pub profile: BinZkProfile,
    pub public: [u64; 12],
    pub context: Hash,
    pub flat: recording::Flat,
    pub tap: DuplexTap,
}

impl Recording {
    pub const RECEIVERS: Receivers = recording::Flat::RECEIVERS;
    pub const DESTINATION: Destination = Destination::Chain;
    pub const WIRE: dsig_binfield::pcs::FiberWire = recording::Flat::WIRE;
}

/// Run the compiled check even if the native admission is cached.
/// No recording leaves this function on failure, including at the opening.
pub fn admission(
    st: &AdmitStatement,
    cm: &Hash,
    key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    admit: &FlowAdmissionProof,
    profile: BinZkProfile,
) -> Result<Recording, String> {
    let stmt = statement(st, cm, key, ct, admit)?;
    let circuit = stmt.circuit(st, key, ct)?;
    let (flat, tap) = recording::compiled(
        &circuit, &stmt.public, &stmt.binding, profile, Recording::DESTINATION, &admit.proof,
    ).map_err(|e| format!("flow admission recording: {e:?}"))?;
    Ok(Recording { profile, public: stmt.public, context: stmt.binding, flat, tap })
}

#[cfg(test)]
pub(super) fn check_fixture(
    st: &AdmitStatement, cm: &Hash, key: &FlowEpochKey, ct: &FlowOrderCiphertext,
    admit: &FlowAdmissionProof, circuit: &LoadedSlabCircuit,
) {
    use dsig_field::duplex::with_duplex_tap;
    use dsig_slab::zk::ZkSlabOpening;
    let profile = BinZkProfile::Everyday80;
    let recorded = admission(st, cm, key, ct, admit, profile).unwrap();
    let Recording { flat, tap, public, context, .. } = recorded;
    let p = &admit.proof;
    let ZkSlabOpening::Uniform(opening) = &p.opening;
    assert_eq!(public, public_words(cm, &admit.fee_cm, &admit.digest));
    assert!(p.shout_proofs.is_empty() && p.arx_proofs.is_empty() && p.call_proofs.is_empty());
    let kinds: Vec<_> = flat.runs.iter().map(|r| r.kind).collect();
    let expected: Vec<_> = std::iter::once(0).chain(std::iter::repeat_n(1, p.mul_proofs.len())).chain([3]).collect();
    assert_eq!(kinds, expected);
    assert_eq!(flat.statement[0], 2); // FlatC hiding ending
    assert_eq!(flat.statement[2] as usize, flat.runs.len());
    let binding = &flat.statement[3..3 + flat.statement[1] as usize];
    assert!(tap.absorbed.starts_with(binding));
    let statement = circuit.statement_bytes(&public, &context);
    let mut suffix = vec![statement.len() as u64];
    let le_words = |b: &[u8]| u64::from_le_bytes(b.try_into().unwrap());
    suffix.extend(statement.chunks_exact(8).map(le_words));
    suffix.push(u64::from(profile.id()));
    suffix.extend(opening.commitment.root[..profile.digest_bytes()].chunks_exact(8).map(le_words));
    assert!(binding.ends_with(&suffix));

    // Compare every permutation, including the transition into the opening,
    // to an uncached invocation of the ordinary native verifier.
    let (verdict, native) = with_duplex_tap(|| {
        verify_slab_circuit_by(circuit, &public, &context, profile, Destination::Chain, p, Receivers::Rust)
    });
    verdict.unwrap();
    assert!(tap.calls == native.calls);
    assert!(tap.absorbed == native.absorbed);
    assert!(tap.squeezed == native.squeezed);
    assert_eq!(tap.absorbed.last(), Some(&opening.pcs.pow_nonce));
    let (words, blocks, calls) = flat.opening;
    assert_eq!(words, tap.calls[..calls].iter().map(|c| c.blk_len).sum::<usize>());
    assert_eq!(blocks, tap.calls[..calls].iter().filter(|c| c.is_squeeze).count());
    let first_lane = opening.pcs.lane_evals[0][0];
    assert!(tap.absorbed[words..].starts_with(&first_lane.0.map(|w| w.0)));
    println!("Flow Lean Chain full, {} binding words, {:?} before PCS, {} absorbed, {} squeezed, {} permutations",
        binding.len(), flat.opening, tap.absorbed.len(), tap.squeezed.len(), tap.calls.len());
    println!("(kind, sent, products) {:?}, batch {}",
        flat.runs.iter().map(|r| (r.kind, r.sent.len(), r.products.len())).collect::<Vec<_>>(), flat.batch_sent.len());

    // Keep the entire flat input intact and break only the PCS opening.
    let mut bad = admit.clone();
    let ZkSlabOpening::Uniform(o) = &mut bad.proof.opening;
    o.pcs.openings[0].base_fibers[0].0 ^= 1;
    assert!(admission(st, cm, key, ct, &bad, profile).is_err());
    assert!(verify_slab_circuit_by(circuit, &public, &context, profile, Destination::Offchain, p, Receivers::Lean).is_err());
    let mut bad = admit.clone();
    bad.proof.mul_proofs.reverse();
    assert!(admission(st, cm, key, ct, &bad, profile).is_err());

    // Optional input to the Lean codec round trip. Only the public proof
    // and the exact field elements supplied to the flat receivers.
    if let Some(dir) = std::env::var_os("FLOW_RECORD_DIR") {
        let dir = std::path::Path::new(&dir);
        let fields: Vec<u8> = flat.runs.iter()
            .flat_map(|r| [&r.sent, &r.products, &r.cross, &r.opened])
            .chain([&flat.batch_sent]).flatten().flat_map(|e| e.to_bytes()).collect();
        std::fs::write(dir.join("admission.slp1"), p.to_bytes()).unwrap();
        std::fs::write(dir.join("fields.bin"), fields).unwrap();
    }
}
