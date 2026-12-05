//! Protocol-level falsifiers: proof tampering, strict encoding, statement binding, claim discharge.

mod common;

use common::*;
use dsig_field::fp::P;
use dsig_field::{Fp, Transcript};
use dsig_piop::ir::KeccakVariant;
use dsig_piop::{DescriptorError, IdealOracle, Oracle, OracleError, PiopDescriptor, Proof, VerifyError, Witness, prove, verify};

fn honest(desc: &PiopDescriptor) -> Witness<'_> {
    box_witness(desc, &BOX_EDGES, &[0, 4, 9])
}

fn prove_box(w: &Witness) -> (Proof, IdealOracle) {
    let mut oracle = IdealOracle::new();
    let (proof, _) = prove(w, &mut oracle, &mut Transcript::new(PROTOCOL)).unwrap();
    (proof, oracle)
}

fn check(w: &Witness, proof: Proof, oracle: &IdealOracle) -> Result<(), Rejected> {
    let claims = verify(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).map_err(Rejected::Verify)?;
    oracle.discharge(&claims).map_err(Rejected::Oracle)
}

#[test]
fn every_flipped_byte_is_rejected() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let w = honest(&desc);
    let (proof, oracle) = prove_box(&w);
    check(&w, proof.clone(), &oracle).unwrap();
    let bytes = proof.into_bytes();
    for at in 0..bytes.len() {
        let mut b = bytes.clone();
        b[at] ^= 1 << (at % 8);
        assert!(check(&w, Proof::from_bytes(b), &oracle).is_err(), "flip at byte {at} accepted");
    }
}

#[test]
fn encoding_is_strict() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let w = honest(&desc);
    let (proof, oracle) = prove_box(&w);
    let bytes = proof.into_bytes();
    let short = Proof::from_bytes(bytes[..bytes.len() - 1].to_vec());
    assert_eq!(check(&w, short, &oracle), Err(Rejected::Verify(VerifyError::Truncated)));
    let long = Proof::from_bytes([bytes.clone(), vec![0]].concat());
    assert_eq!(check(&w, long, &oracle), Err(Rejected::Verify(VerifyError::TrailingBytes)));
    // Three 32-byte commitments with 4-byte lengths, then the first field element, set to p.
    let mut b = bytes.clone();
    b[3 * 36..3 * 36 + 8].copy_from_slice(&P.to_le_bytes());
    assert_eq!(check(&w, Proof::from_bytes(b), &oracle), Err(Rejected::Verify(VerifyError::NonCanonical)));
    let mut b = bytes;
    b[0..4].copy_from_slice(&(1u32 << 24).to_le_bytes());
    assert_eq!(check(&w, Proof::from_bytes(b), &oracle), Err(Rejected::Verify(VerifyError::CommitmentTooLarge)));
}

#[test]
fn statement_is_bound() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let w = honest(&desc);
    let (proof, _) = prove_box(&w);
    // Different public inputs under the same proof.
    let mut other = w.public_inputs();
    other.set("world", "claim_box", fps(&[0; 16])).unwrap();
    assert!(verify(&other, &proof, &mut Transcript::new(PROTOCOL)).is_err());
    // A different outer transcript.
    assert!(verify(&w.public_inputs(), &proof, &mut Transcript::new(b"other")).is_err());
    // Missing public inputs.
    let empty = dsig_piop::PublicInputs::new(&desc);
    assert!(matches!(verify(&empty, &proof, &mut Transcript::new(PROTOCOL)), Err(VerifyError::PublicInputs(_))));
}

/// Commits to columns that differ from the ones the prover then proves about.
struct LyingOracle(IdealOracle);

impl Oracle for LyingOracle {
    fn commit(&mut self, table: usize, columns: &[(usize, &[Fp])]) -> Vec<u8> {
        let mut altered: Vec<(usize, Vec<Fp>)> = columns.iter().map(|(c, v)| (*c, v.to_vec())).collect();
        altered[0].1[5] += Fp::ONE;
        let view: Vec<(usize, &[Fp])> = altered.iter().map(|(c, v)| (*c, v.as_slice())).collect();
        self.0.commit(table, &view)
    }
}

#[test]
fn claims_bind_to_the_committed_columns() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let w = honest(&desc);
    let mut lying = LyingOracle(IdealOracle::new());
    let (proof, _) = prove(&w, &mut lying, &mut Transcript::new(PROTOCOL)).unwrap();
    // The PIOP verifier accepts (the prover was consistent with the witness it holds) ...
    let claims = verify(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).unwrap();
    // ... and discharge against what was actually committed exposes it.
    assert!(matches!(lying.0.discharge(&claims), Err(OracleError::WrongValue { .. })));
    // A commitment the oracle never produced is refused.
    let (_, honest_oracle) = prove_box(&w);
    assert!(matches!(honest_oracle.discharge(&claims), Err(OracleError::CommitmentMismatch(_))));
    // An altered claim value is refused (the ideal binding is deterministic, so a fresh
    // honest oracle holds the same commitments).
    let mut forged = run(&w).unwrap();
    forged.evals[0].value += dsig_field::Ext5::ONE;
    let (_, o) = prove_box(&w);
    assert!(matches!(o.discharge(&forged), Err(OracleError::WrongValue { table: 0, .. })));
}

#[test]
fn claims_cover_every_committed_column_phase() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let claims = run(&honest(&desc)).unwrap();
    assert_eq!(claims.commitments.len(), 3);
    // Committed columns per phase. world: zerocheck {box, dia}, GKR all five; rel: {use_box,
    // m_dia} in both; edge: zerocheck {active, src_box, dst_p}, GKR all five.
    assert_eq!(claims.evals.len(), (2 + 5) + (2 + 2) + (3 + 5));
}

#[test]
fn pin_and_canonicality_gate_loading() {
    let mut wrong = pin(KRIPKE_BOX_PIN);
    wrong[0] ^= 0x80;
    assert_eq!(PiopDescriptor::from_canonical_dcbor(KRIPKE_BOX_CBOR, &wrong).unwrap_err(), DescriptorError::PinMismatch);
    let mut bytes = KRIPKE_BOX_CBOR.to_vec();
    bytes.push(0x00);
    assert_eq!(
        PiopDescriptor::from_canonical_dcbor(&bytes, &pin(KRIPKE_BOX_PIN)).unwrap_err(),
        DescriptorError::PinMismatch
    );
}

fn state_bits(s: &dsig_field::keccak::State) -> Vec<u64> {
    (0..2048).map(|j| if j < 1600 { s[j / 64] >> (j % 64) & 1 } else { 0 }).collect()
}

/// Honest permutation bit tables for both calls of `keccak_calls.json`.
fn keccak_witness(desc: &PiopDescriptor) -> Witness<'_> {
    use dsig_field::keccak::{RC, keccak_p, round};
    let mut rng = dsig_field::rng::SplitMix64::new(3);
    let mut w = Witness::new(desc);
    let a: [u64; 25] = core::array::from_fn(|_| rng.next_u64());
    let mut mid = a;
    RC[..12].iter().for_each(|rc| round(&mut mid, *rc));
    let mut out = mid;
    RC[12..].iter().for_each(|rc| round(&mut out, *rc));
    let b: [u64; 25] = core::array::from_fn(|_| rng.next_u64());
    let mut b12 = b;
    keccak_p(&mut b12, 12);
    for (t, s) in [("kin", a), ("kmid", mid), ("kout", out), ("tin", b), ("tout", b12)] {
        set(&mut w, t, "bit", &state_bits(&s));
    }
    w
}

#[test]
fn keccak_obligations_cannot_be_ignored() {
    let desc = load(KECCAK_CBOR, KECCAK_PIN);
    let calls = desc.keccak_gkr_calls();
    assert_eq!(calls[0].variant(), KeccakVariant::Keccak24);
    assert_eq!(calls[0].midpoint(), Some((desc.table("kmid").unwrap().0, 0)));
    assert_eq!(calls[1].variant(), KeccakVariant::TurboShake12);
    assert_eq!((calls[1].midpoint(), calls[1].instances()), (None, 1));

    let w = keccak_witness(&desc);
    let mut oracle = IdealOracle::new();
    let (proof, _) = prove(&w, &mut oracle, &mut Transcript::new(PROTOCOL)).unwrap();
    let claims = verify(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).unwrap();
    let names: Vec<&str> = claims.keccak.iter().map(|k| k.name.as_str()).collect();
    assert_eq!(names, ["permute24", "permute12"]);
    // The PIOP verified, but the ideal path refuses to call that a full verification.
    assert_eq!(oracle.discharge(&claims), Err(OracleError::UndischargedKeccak("permute24".into())));
    oracle.discharge_with(&claims, IdealOracle::keccak_relation).unwrap();

    // Bits that pass every booleanity gate but are not a permutation: only the Keccak
    // discharger catches them.
    for (table, flip) in [("kout", 5), ("kmid", 1599), ("tout", 0)] {
        let mut bad = keccak_witness(&desc);
        let mut bits: Vec<u64> = bad.get(table, "bit").unwrap().iter().map(|v| v.value()).collect();
        bits[flip] ^= 1;
        set(&mut bad, table, "bit", &bits);
        let mut oracle = IdealOracle::new();
        let (proof, _) = prove(&bad, &mut oracle, &mut Transcript::new(PROTOCOL)).unwrap();
        let claims = verify(&bad.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).unwrap();
        assert!(matches!(oracle.discharge_with(&claims, IdealOracle::keccak_relation), Err(OracleError::KeccakRelation(_))), "{table}");
    }

    // A non-bit is caught by the descriptor's booleanity gate before any Keccak check.
    let mut bad = keccak_witness(&desc);
    let mut bits = vec![0u64; 2048];
    bits[777] = 2;
    set(&mut bad, "tin", "bit", &bits);
    assert_eq!(run(&bad).unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "tin".into() }));
}

/// The hiding-mode verifier cannot be used in a way that forgets the Keccak calls: the closed
/// verifier rejects a proof that leaves obligations, and a pending set dropped undischarged
/// panics. The verify_zk(..).map(|_| ()) the callers used to write accepted this proof.
#[test]
fn hiding_mode_keccak_obligations_cannot_be_dropped() {
    use dsig_piop::{ZkVerifyError, prove_zk, verify_zk_closed, verify_zk_open};
    let desc = load(KECCAK_CBOR, KECCAK_PIN);
    let w = keccak_witness(&desc);
    let mut rng = dsig_field::rng::XofRng::from_seed([4; 32]);
    let (proof, _) = prove_zk(&w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    let public = w.public_inputs();
    assert_eq!(
        verify_zk_closed(&public, &proof, &mut Transcript::new(PROTOCOL)),
        Err(ZkVerifyError::UndischargedKeccak { count: 2 })
    );
    let open = || verify_zk_open(&public, &proof, &mut Transcript::new(PROTOCOL)).unwrap();
    let pending = open();
    let names: Vec<&str> = pending.obligations().iter().map(|k| k.name.as_str()).collect();
    assert_eq!(names, ["permute24", "permute12"]);
    assert_eq!(pending.into_obligations().len(), 2);
    // A forgotten pending set panics, whether it is dropped directly or by an early return.
    fn early_return(p: impl Fn() -> dsig_piop::KeccakPending) -> Result<(), ()> {
        let _held = p();
        Err(())?;
        Ok(())
    }
    for case in [0, 1] {
        let dropped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if case == 0 { drop(open()) } else { let _ = early_return(&open); }
        }));
        let msg = dropped.expect_err("dropping undischarged obligations must panic");
        let text = msg.downcast_ref::<String>().map(String::as_str).unwrap_or("");
        assert!(text.contains("Keccak obligation(s) of a verified proof were dropped undischarged"), "{text}");
    }
}
