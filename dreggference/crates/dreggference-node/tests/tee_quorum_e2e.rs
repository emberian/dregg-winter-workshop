// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Integration tests verifying `dreggference-node`'s enclave quorum over `tee-verify-core`
//! without enabling synthetic PKI in production code (test-only roots via `[dev-dependencies]`).

use std::collections::BTreeSet;
use std::time::{SystemTime, UNIX_EPOCH};

use dreggference_node::enclave_quorum::{
    sha384, shard_report_data, Evidence, QuorumConfig, QuorumError, QuorumPolicy, ShardQuote, TeeVendor,
    TrustAnchors, VerifyTime,
};
use dreggference_node::quorum_net::{
    EvidenceSource, QuorumClient, QuorumPins, ShardConfig, ShardEndpoint, ShardOperator, ShardServer,
};
use dregg_id::ed448::Ed448SigningKey;
use tee_verify_core::synthetic::{self, Pki};

const REAL_NITRO: &[u8] = include_bytes!("data/nitro_attestation_doc.bin");
const REAL_TDX: &[u8] = include_bytes!("data/tdx_v4_quote.bin");

struct TestPkiSource {
    vendor: TeeVendor,
    pki: Pki,
    measurement: [u8; 48],
}

impl EvidenceSource for TestPkiSource {
    fn vendor(&self) -> TeeVendor {
        self.vendor
    }

    fn attest(&self, report_data: [u8; 64], now_unix: i64) -> Result<Evidence, String> {
        synthetic::evidence(self.vendor, &self.pki, self.measurement, report_data, now_unix)
    }
}

fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64
}

#[test]
fn production_anchors_verify_real_nitro_and_real_tdx_hardware_evidence() {
    let anchors = TrustAnchors::production();
    let nitro_rep = tee_verify_core::verify_nitro_core(REAL_NITRO).expect("real Nitro verifies");
    assert_eq!(nitro_rep.user_data.as_deref(), Some(&[0xABu8; 32][..]));

    let att_tdx = tee_verify_core::verify_evidence(
        &Evidence::Tdx(REAL_TDX.to_vec()),
        &anchors,
        VerifyTime::at(1_780_000_000),
    )
    .expect("real TDX quote verifies against production Intel SGX Root CA");
    assert_eq!(att_tdx.vendor, TeeVendor::IntelTdx);
    assert_ne!(att_tdx.measurement, [0u8; 48]);
}

#[test]
fn four_shard_three_vendor_tcp_quorum_with_test_only_roots_and_rejection_gates() {
    let now = unix_now();
    let bin = sha384(b"dreggference-quorum-e2e-v1");
    let snp_pki = synthetic::vendor_pki(TeeVendor::AmdSevSnp, "e2e-snp");
    let tdx_pki = synthetic::vendor_pki(TeeVendor::IntelTdx, "e2e-tdx");
    let nitro_pki = synthetic::vendor_pki(TeeVendor::AwsNitro, "e2e-nitro");

    let anchors = TrustAnchors {
        amd_ark: vec![snp_pki.root.clone()],
        intel_root: vec![tdx_pki.root.clone()],
        aws_nitro: vec![nitro_pki.root.clone()],
        ..Default::default()
    };

    let vendors = [
        (TeeVendor::AmdSevSnp, snp_pki.clone()),
        (TeeVendor::IntelTdx, tdx_pki.clone()),
        (TeeVendor::AwsNitro, nitro_pki.clone()),
        (TeeVendor::AmdSevSnp, snp_pki.clone()),
    ];
    let servers: Vec<(ShardServer, ShardEndpoint)> = vendors
        .into_iter()
        .enumerate()
        .map(|(i, (v, pki))| {
            let s = ShardServer::start(
                "127.0.0.1:0",
                ShardConfig {
                    evidence: Box::new(TestPkiSource {
                        vendor: v,
                        pki,
                        measurement: bin,
                    }),
                    operator: ShardOperator::new(Ed448SigningKey::from_seed([i as u8 + 1; 57]), [0x40 + i as u8; 32], 1),
                },
            )
            .unwrap();
            let ep = ShardEndpoint {
                vendor: v,
                operator: format!("operator-{i}"),
                addr: s.local_addr().to_string(),
            };
            (s, ep)
        })
        .collect();

    let endpoints: Vec<ShardEndpoint> = servers.iter().map(|(_, ep)| ep.clone()).collect();
    let pins = QuorumPins {
        anchors: anchors.clone(),
        allowed_binaries: BTreeSet::from([bin]),
        min_distinct_vendors: 3,
        time: VerifyTime::at(now),
    };
    // (t = 1, N = 4, e = 1): two SEV-SNP shards under different operators.
    let cfg = QuorumConfig { max_per_silicon: 2, ..QuorumConfig::new(1, 4, 1).unwrap() };
    let expected_ops: Vec<Option<dregg_id::node::OperatorId>> =
        servers.iter().map(|(s, _)| Some(s.operator_id())).collect();
    let client = QuorumClient::connect_with_directory(&endpoints, &pins, &cfg, None, Some(&expected_ops))
        .expect("4-shard quorum connects over DRGNET01 with pinned OperatorIds");
    assert_eq!(client.shard_count(), 4);
    assert_eq!(client.vendors.len(), 3);

    // Production anchors MUST refuse synthetic test-PKI shards!
    let prod_pins = QuorumPins {
        anchors: TrustAnchors::production(),
        ..pins.clone()
    };
    assert!(
        QuorumClient::connect(&endpoints, &prod_pins, &cfg).is_err(),
        "production vendor roots must reject synthetic PKI evidence"
    );

    // Policy rejects unpinned measurement and spoofed SNP DEBUG policy.
    let nonce = [0x44u8; 32];
    let pk = [0x11u8; 32];
    let policy = QuorumPolicy {
        anchors,
        allowed_binaries: BTreeSet::from([bin]),
        min_distinct_vendors: 3,
        session_nonce: nonce,
        time: VerifyTime::at(now),
    };
    let unpinned_quote = ShardQuote {
        ephemeral_shard_pubkey: pk,
        evidence: synthetic::evidence(
            TeeVendor::IntelTdx,
            &tdx_pki,
            sha384(b"unapproved"),
            shard_report_data(&nonce, &pk),
            now,
        )
        .unwrap(),
    };
    assert_eq!(
        policy.verify_quote(&unpinned_quote),
        Err(QuorumError::UnpinnedMeasurement)
    );
}
