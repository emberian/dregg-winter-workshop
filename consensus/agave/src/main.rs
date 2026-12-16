//! One locally trusted epoch-zero validator. Fast certificate only.
use agave_bls_cert_verify::cert_verify::verify_certificate;
use agave_votor_messages::{
    certificate::CertificateType, consensus_message::Block, stake::NonZeroStake,
    unverified_vote_message::UnverifiedCertificate,
};
use solana_bls_signatures::{
    pubkey::{PopVerified, PubkeyAffine},
    signature::AsSignatureAffine,
    PubkeyCompressed, Signature, SignatureCompressed,
};
use solana_hash::Hash;
use std::env;

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let [key, stake, version, slot, block, sig, bitmap] = args.as_slice() else {
        panic!("trusted key stake version, then slot block signature bitmap")
    };
    let pk = PubkeyCompressed(hex::decode(key).unwrap().try_into().unwrap());
    let key = PubkeyAffine::try_from(pk).unwrap();
    // SAFETY: local fixture trusts the sole validator registered at genesis,
    // including possession of its key. Never accept a prover-selected key.
    let rank = (NonZeroStake::new(stake.parse().unwrap()).unwrap(), unsafe {
        PopVerified::new_unchecked(key)
    });
    let block = Block {
        slot: slot.parse().unwrap(),
        block_id: Hash::new_from_array(hex::decode(block).unwrap().try_into().unwrap()).into(),
    };
    let signature = SignatureCompressed(hex::decode(sig).unwrap().try_into().unwrap());
    let cert = UnverifiedCertificate {
        cert_type: CertificateType::FinalizeFast(block),
        signature: Signature::from(signature.try_as_affine().unwrap()),
        bitmap: hex::decode(bitmap).unwrap(),
        shred_version: version.parse().unwrap(),
    };
    if verify_certificate(cert, 1, rank.0, |i| (i == 0).then_some(rank), None).is_err() {
        std::process::exit(1);
    }
}
