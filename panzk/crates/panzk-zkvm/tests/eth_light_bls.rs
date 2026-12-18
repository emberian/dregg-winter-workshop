//! Recorded mainnet light-client updates with their aggregate signatures proved: each update's
//! Step proof and the sidecar BLS proofs of its sync committee's aggregate, linked by the update's
//! claim.
//!
//! The Step circuit `Dreggference.Finality.EthStep.stepCircuit` publishes the update's aggregate
//! claim in its public words (the signing committee's root `r`, words 34..41; the participation
//! bits, 42..49; the signing root `m`, 50..57). `step_sound` makes a satisfying trace an
//! `EthereumChain.Step` once `EthStep.Claim bls r bits m` holds, and
//! `Dreggference.Finality.EthBls.claim_of_receive` gives that claim from what this test's receiver
//! checks. Once per sync-committee period, `BlsEpoch::verify_eth_committee`: the 512 committee keys
//! and the aggregate key hash to `r` (`eth_committee_root`, SSZ `Ssz.Committee.root`), and the
//! epoch proof (one copy per key) verifies on those keys and returns the commitment of their
//! decoded table. Per update, `BlsCertificate::verify_eth_claim`: the claim's `r` is the period's,
//! and the certificate proof (one copy per table row, its inclusion bit the update's
//! participation bit) on that table commitment and the pairing proof verify against the bits, the
//! signature and `H`, which the receiver hashes itself from `m` (RFC 9380, here by blst).
//!
//! Inputs, all written by `scripts/emit-all panzk/eth-light` (`eth-step-emit`) into
//! `descriptors/eth_light/`: `NAME.k.vec` (the Step witness), `NAME.k.bls` (signing root,
//! participation bits, signature, aggregate key, 512 keys), `NAME.k.keys.wit`, `NAME.k.cert.wit`
//! and `NAME.k.pairing.wit` (the sidecar witnesses, from `Dsig.Sidecar.Bls.Key.Witness.epoch`,
//! `Bls.Cert.Witness.chain` and `Bls.PairingWitness.witness`, each checked against its circuit by
//! the emitter).
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test eth_light_bls -- --ignored --nocapture
//! ```
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::{
    BlsCertificate, BlsEpoch, EthClaim, G2Coords, eth_committee_root, g2_from_uncompressed, parse_witnesses,
};
use dsig_sidecar::fields::FpBls381;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};
use std::time::Instant;

mod solana_vector;
use solana_vector::placed;

const CONTEXT: &[u8] = b"panzk-zkvm/tests/eth_light_bls";
const STEM: &str = "mainnet-periods-1934-1939";
const UPDATES: usize = 6;
const DST_POP: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

fn read(name: &str) -> Vec<u8> {
    std::fs::read(format!("{}/descriptors/eth_light/{name}", env!("CARGO_MANIFEST_DIR")))
        .unwrap_or_else(|e| panic!("descriptors/eth_light/{name}: {e} (run scripts/emit-all panzk/eth-light)"))
}

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// The receiver's own `H = hash_to_curve(m, DST_POP)`.
fn hash_to_g2(msg: &[u8]) -> G2Coords {
    let mut p = blst::blst_p2::default();
    let mut a = blst::blst_p2_affine::default();
    let mut ser = [0u8; 192];
    unsafe {
        blst::blst_hash_to_g2(&mut p, msg.as_ptr(), msg.len(), DST_POP.as_ptr(), DST_POP.len(), core::ptr::null(), 0);
        blst::blst_p2_to_affine(&mut a, &p);
        blst::blst_p2_affine_serialize(ser.as_mut_ptr(), &a);
    }
    g2_from_uncompressed(&ser).unwrap()
}

/// What an update's `.bls` file holds.
struct Inputs {
    msg: [u8; 32],
    bits: [bool; 512],
    sig: [u8; 96],
    aggregate: [u8; 48],
    keys: Vec<[u8; 48]>,
}

fn inputs(bytes: &[u8]) -> Inputs {
    assert_eq!(bytes.len(), 32 + 64 + 96 + 48 + 512 * 48);
    let mut bits = [false; 512];
    for (i, b) in bits.iter_mut().enumerate() {
        *b = (bytes[32 + i / 8] >> (i % 8)) & 1 == 1;
    }
    Inputs {
        msg: bytes[..32].try_into().unwrap(),
        bits,
        sig: bytes[96..192].try_into().unwrap(),
        aggregate: bytes[192..240].try_into().unwrap(),
        keys: bytes[240..].chunks_exact(48).map(|k| k.try_into().unwrap()).collect(),
    }
}

/// The Step proof of one update: checked, proved and verified; its public words.
fn step_proof(circuit: &LoadedSlabCircuit, vec: &[u8], seed: u8) -> (Vec<u64>, usize, f64, f64) {
    let (index, witness, trailer) = placed(vec);
    assert_eq!(index, (0..circuit.num_words()).collect::<Vec<_>>());
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io, words(trailer));
    circuit.check_witness(&io, &witness).unwrap();
    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([seed; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(circuit, &io, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;
    (io, proof.byte_len(), prove_ms, verify_ms)
}

#[test]
#[ignore = "proves 512 key copies per sync-committee period (about 4 GB)"]
fn recorded_mainnet_updates_verify_with_their_aggregates_proved() {
    let step = LoadedSlabCircuit::from_slcl_bytes(&read("eth_step.slcl")).unwrap();
    let t = Instant::now();
    let profile = CircleP256Profile::Everyday80;
    let epoch = BlsEpoch::new::<FpBls381>(512, profile, dsig_sidecar::Destination::Offchain).unwrap();
    let cert = BlsCertificate::new::<FpBls381>(512, profile, dsig_sidecar::Destination::Offchain).unwrap();
    println!("BLS provers for 512 keys set up in {:?}", t.elapsed());
    let mut store: Option<Vec<u64>> = None;
    // The period's epoch: the committee root, its proof's table (the prover's) and commitment (the
    // receiver's).
    let mut period = None;
    let (mut step_bytes, mut epoch_bytes, mut cert_bytes, mut epochs) = (0usize, 0usize, 0usize, 0usize);
    for k in 1..=UPDATES {
        let name = format!("{STEM} update {k}");
        let (io, sbytes, sprove, sverify) = step_proof(&step, &read(&format!("{STEM}.{k}.vec")), 0xB0 + k as u8);
        if let Some(prev) = &store {
            assert_eq!(io[..34], prev[..], "{name} starts from the store before it");
        }
        store = Some(io[58..].to_vec());

        // The claim the Step publishes is the update's: its signing root and participation bits.
        let claim = EthClaim::from_step_words(&io).unwrap();
        let input = inputs(&read(&format!("{STEM}.{k}.bls")));
        assert_eq!(claim.msg, input.msg, "{name}: signing root");
        assert_eq!(claim.bits, input.bits, "{name}: participation bits");
        assert_eq!(eth_committee_root(&input.keys, &input.aggregate), Some(claim.root), "{name}: committee root");

        // The period's epoch, proved and received once per committee.
        if period.as_ref().is_none_or(|(root, _, _)| *root != claim.root) {
            let copies = parse_witnesses(&read(&format!("{STEM}.{k}.keys.wit")), epoch.keys.circuit.in_size).unwrap();
            let mut rng = XofRng::from_seed([0xD0 + k as u8; 32]);
            let t = Instant::now();
            let (keys, proof, table) = epoch.prove::<FpBls381>(&copies, &mut rng).unwrap();
            let eprove = t.elapsed();
            assert_eq!(keys, input.keys, "{name}: the proved table is the committee");
            let t = Instant::now();
            let received = epoch.verify_eth_committee(&claim.root, &input.keys, &input.aggregate, &proof).unwrap();
            let everify = t.elapsed();
            let elen = proof.byte_len(&epoch.keys);
            epoch_bytes += elen;
            epochs += 1;
            println!("{name}: new period; epoch proof {elen} B, prove {eprove:?}, receiver (committee root, epoch proof) {everify:?}");
            period = Some((claim.root, table, received));
        }
        let (_, table, received) = period.as_ref().unwrap();

        // The certificate's proofs of the aggregate.
        let copies = parse_witnesses(&read(&format!("{STEM}.{k}.cert.wit")), cert.cert.circuit.in_size).unwrap();
        let pairing_copy =
            parse_witnesses(&read(&format!("{STEM}.{k}.pairing.wit")), cert.pairing.circuit.in_size).unwrap().remove(0);
        let mut rng = XofRng::from_seed([0xC0 + k as u8; 32]);
        let t = Instant::now();
        let (public, proof) = cert.prove::<FpBls381>(table, &copies, &pairing_copy, &mut rng).unwrap();
        let bprove = t.elapsed();
        assert_eq!(public.bits, input.bits.to_vec(), "{name}: inclusion bits are the participation bits");
        assert_eq!(public.sig, input.sig, "{name}: signature");

        // The receiver: H from the Step's signing root, then the certificate on the period's table.
        let t = Instant::now();
        let h = hash_to_g2(&claim.msg);
        cert.verify_eth_claim(received, &claim, &input.sig, &h, &proof).unwrap();
        let bverify = t.elapsed();

        // A claim the Step did not publish is refused: another participation bit, another root.
        let mut other = claim.clone();
        other.bits[17] ^= true;
        assert!(cert.verify_eth_claim(received, &other, &input.sig, &h, &proof).is_err());
        let mut other = claim.clone();
        other.root[0] ^= 1;
        assert!(cert.verify_eth_claim(received, &other, &input.sig, &h, &proof).is_err());

        let blen = proof.byte_len(&cert);
        step_bytes += sbytes;
        cert_bytes += blen;
        println!(
            "{name}: {} participants; step proof {sbytes} B, prove {sprove:.1} ms, verify {sverify:.1} ms; \
             certificate proofs {blen} B, prove {bprove:?}, receiver (H, both proofs) {bverify:?}",
            input.bits.iter().filter(|&&b| b).count(),
        );
    }
    println!(
        "{UPDATES} updates: step proofs {step_bytes} B, {epochs} epoch proofs {epoch_bytes} B, certificate proofs \
         {cert_bytes} B; keys the receiver reads once per period: {} B; per update the signature: 96 B",
        512 * 48 + 48
    );
}

/// The same check without proofs: a receiver that holds the 512 committee keys verifies each
/// recorded update's sync aggregate natively with blst (decompress and subgroup-check every key,
/// add the participants' keys, hash the signing root to G2, one two-pairing product), and checks
/// the committee root it compares with the Step's words 34..41. Times are the fastest of five
/// runs of each part; keys checked once serve every update of their period.
#[test]
fn recorded_mainnet_aggregates_verify_natively_with_blst() {
    use blst::BLST_ERROR;
    use blst::min_pk::{AggregatePublicKey, PublicKey, Signature};
    const RUNS: usize = 5;
    let fastest = |f: &mut dyn FnMut()| {
        (0..RUNS)
            .map(|_| {
                let t = Instant::now();
                f();
                t.elapsed()
            })
            .min()
            .unwrap()
    };
    for (stem, n) in [(STEM, UPDATES), ("mainnet", 2)] {
        for k in 1..=n {
            let name = format!("{stem} update {k}");
            let input = inputs(&read(&format!("{stem}.{k}.bls")));
            let mut keys: Vec<PublicKey> = Vec::new();
            let t_keys = fastest(&mut || {
                keys = input.keys.iter().map(|b| PublicKey::key_validate(b).unwrap()).collect();
            });
            let mut root = None;
            let t_root = fastest(&mut || root = eth_committee_root(&input.keys, &input.aggregate));
            assert!(root.is_some(), "{name}: committee root");
            let included: Vec<&PublicKey> = keys.iter().zip(input.bits).filter(|(_, b)| *b).map(|(p, _)| p).collect();
            let mut apk = None;
            let t_agg = fastest(&mut || apk = Some(AggregatePublicKey::aggregate(&included, false).unwrap().to_public_key()));
            let apk = apk.unwrap();
            let mut ok = BLST_ERROR::BLST_VERIFY_FAIL;
            let t_verify = fastest(&mut || {
                let sig = Signature::sig_validate(&input.sig, true).unwrap();
                ok = sig.verify(false, &input.msg, DST_POP, &[], &apk, false);
            });
            assert_eq!(ok, BLST_ERROR::BLST_SUCCESS, "{name}: the aggregate verifies");

            // One participation bit changed: the aggregate key differs and the signature fails.
            let other: Vec<&PublicKey> = keys
                .iter()
                .enumerate()
                .filter(|(i, _)| input.bits[*i] != (*i == 17))
                .map(|(_, p)| p)
                .collect();
            let other = AggregatePublicKey::aggregate(&other, false).unwrap().to_public_key();
            let sig = Signature::sig_validate(&input.sig, true).unwrap();
            assert_ne!(sig.verify(false, &input.msg, DST_POP, &[], &other, false), BLST_ERROR::BLST_SUCCESS);

            println!(
                "{name}: {} participants; blst: keys decompressed and subgroup-checked {t_keys:?}, committee root \
                 {t_root:?}, aggregate {t_agg:?}, hash to G2 + pairing check {t_verify:?}; per update with the \
                 period's keys already checked {:?}, from bytes {:?}",
                included.len(),
                t_agg + t_verify,
                t_keys + t_root + t_agg + t_verify,
            );
        }
    }
}
