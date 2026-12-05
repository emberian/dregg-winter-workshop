// SPDX-License-Identifier: Apache-2.0 OR MIT
#![no_main]

//! Coverage-guided adversarial wire-decoder, canonical bijection, and verifier fuzzer
//! for `[DKT26]` `< 2^{-128}` QROM `HighArityProof::from_bytes` (`QSAGIVC2` +
//! `verify_high_arity_tree`), including rejection of retired `QSAGIVC1`/`QSAGIW24` prefixes
//! and unsupported rate-half profile tags `18`/`19`.

use std::sync::OnceLock;

use libfuzzer_sys::fuzz_target;
use qsag_agg::sig::{EpochWalSink, SigError, WalEpochState};
use qsag_agg::zk_hem::multisig::{MultisigSigner, Policy};
use qsag_agg::zk_hem::v2::params::Profile;
use qsag_agg::{
    AggSigProfile, HighArityProof, IvcPolicyRegistry, IvcShard, IvcSubtreeStatement,
    ValidatorKeypair, ivc_signing_message, prove_high_arity_tree, verify_high_arity_tree,
};

#[derive(Default)]
struct MemWal(Option<WalEpochState>);

impl EpochWalSink for MemWal {
    fn recovered_state(&self, _pk_root: &[u8; 32]) -> Result<Option<WalEpochState>, SigError> {
        Ok(self.0)
    }
    fn persist_latched_epoch(
        &mut self,
        _pk_root: &[u8; 32],
        next: u32,
        epoch: u32,
        mu: &[u8; 32],
    ) -> Result<(), SigError> {
        self.0 = Some((next, epoch, *mu));
        Ok(())
    }
}

struct Ivc2Fixtures {
    stmt: IvcSubtreeStatement,
    proof_wire: Vec<u8>,
}

fn fixtures() -> &'static Ivc2Fixtures {
    static FX: OnceLock<Ivc2Fixtures> = OnceLock::new();
    FX.get_or_init(|| {
        let mut wals = [MemWal::default(), MemWal::default()];
        let mut keys: Vec<_> = (0..2u32)
            .map(|i| {
                ValidatorKeypair::from_master_seed_with_wal(
                    AggSigProfile::JortsPoseidon2,
                    &[0x5A; 32],
                    i,
                    &wals[i as usize],
                )
                .expect("keygen")
            })
            .collect();
        let policies = [
            (0u64, Policy::new(vec![keys[0].pk], 1, 8).expect("policy 0")),
            (1u64, Policy::new(vec![keys[1].pk], 1, 8).expect("policy 1")),
        ];
        let registry = IvcPolicyRegistry::new(&policies).expect("ivc registry");
        let digest = [0x77; 32];
        let sigs: Vec<_> = keys
            .iter_mut()
            .zip(wals.iter_mut())
            .enumerate()
            .map(|(i, (k, wal))| {
                [MultisigSigner {
                    member_index: 0,
                    signature: k
                        .sign_stateful(
                            &ivc_signing_message(registry.root(), i as u64, digest),
                            0,
                            wal,
                        )
                        .expect("sign leaf"),
                }]
            })
            .collect();
        let shards: Vec<_> = policies
            .iter()
            .zip(&sigs)
            .map(|((id, policy), s)| IvcShard {
                shard_id: *id,
                policy,
                signers: s,
            })
            .collect();
        let (stmt, proof) = prove_high_arity_tree(
            &registry,
            digest,
            &shards,
            Profile::TurboShakeJohnson400,
            &[0x33; 32],
        )
        .expect("prove high arity tree");
        assert!(verify_high_arity_tree(&stmt, &proof));
        let proof_wire = proof.to_bytes();
        let decoded = HighArityProof::from_bytes(&proof_wire).expect("roundtrip");
        assert_eq!(decoded, proof);
        Ivc2Fixtures { stmt, proof_wire }
    })
}

fn with_prefix(prefix: &[u8], body: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(prefix.len() + body.len());
    v.extend_from_slice(prefix);
    v.extend_from_slice(body);
    v
}

fuzz_target!(init: {
    fixtures();
}, |data: &[u8]| {
    let fx = fixtures();
    let Some((&sel, rest)) = data.split_first() else {
        return;
    };

    // 1. Raw and prefix-guided decoding on `HighArityProof::from_bytes`:
    //    retired `QSAGIVC1`/`QSAGIW24` prefixes and rate-half tags 18/19 MUST always reject.
    for retired in [
        with_prefix(b"QSAGIVC1\x00", rest),
        with_prefix(b"QSAGIVC1\x11", rest),
        with_prefix(b"QSAGIW24", rest),
        with_prefix(b"QSAGIVC2\x12", rest),
        with_prefix(b"QSAGIVC2\x13", rest),
    ] {
        assert!(HighArityProof::from_bytes(&retired).is_none());
    }

    for cand in [
        rest.to_vec(),
        with_prefix(b"QSAGIVC2\x10", rest),
        with_prefix(b"QSAGIVC2\x11", rest),
    ] {
        if let Some(proof) = HighArityProof::from_bytes(&cand) {
            assert_eq!(proof.to_bytes(), cand);
            let _ = verify_high_arity_tree(&fx.stmt, &proof);
        }
    }

    // 2. Seeded differential mutation over a real `QSAGIVC2` proof image
    if sel & 1 == 0 {
        let mut mutated = fx.proof_wire.clone();
        for edit in rest.chunks_exact(5).take(8) {
            let idx = (u32::from_le_bytes([edit[0], edit[1], edit[2], edit[3]]) as usize)
                % mutated.len();
            mutated[idx] ^= edit[4];
        }
        if mutated != fx.proof_wire
            && let Some(proof) = HighArityProof::from_bytes(&mutated)
        {
            assert_eq!(proof.to_bytes(), mutated);
            assert!(
                !verify_high_arity_tree(&fx.stmt, &proof),
                "mutated HighArityProof forged verification"
            );
        }
    }
});
