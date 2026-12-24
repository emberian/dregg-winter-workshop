//! In-process TCP condenser triad integration test using explicit test-only roots via
//! `[dev-dependencies]` (runs under default features without enabling `insecure-synthetic-pki`).

use std::collections::{BTreeMap, BTreeSet};
use std::net::TcpListener;
use std::time::{SystemTime, UNIX_EPOCH};

use dragons_breath_condenser::condenser_net::{
    run_session, Attestor, LocalPool, SessionConfig, Shard,
};
use dragons_breath_condenser::program::{lora_step, run_clear, IMat};
use dragons_breath_condenser::tee_triad::{
    report_data_binding, sha384, EnclaveOffer, TriadPolicy, TrustAnchors, Vendor, VerifyPolicy,
    VerifyTime,
};
use dragons_breath_core::security::SecurityTier;
use tee_verify_core::synthetic::{self, Pki};

const BINS: [&[u8]; 3] = [b"triad-e2e-snp", b"triad-e2e-tdx", b"triad-e2e-nitro"];

fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64
}

struct EphemeralTestAttestor {
    vendor: Vendor,
    pki: Pki,
    measurement: [u8; 48],
    anchors: TrustAnchors,
    allowed: BTreeMap<Vendor, BTreeSet<[u8; 48]>>,
}

impl Attestor for EphemeralTestAttestor {
    fn vendor(&self) -> Vendor {
        self.vendor
    }

    fn offer(&self, nonce: &[u8; 32], shard_pubkey: [u8; 32]) -> EnclaveOffer {
        let rd = report_data_binding(nonce, &shard_pubkey);
        let evidence = synthetic::evidence(self.vendor, &self.pki, self.measurement, rd, unix_now())
            .expect("synthetic test evidence");
        EnclaveOffer {
            evidence,
            shard_pubkey,
        }
    }

    fn policy(&self, nonce: [u8; 32]) -> TriadPolicy {
        TriadPolicy {
            anchors: self.anchors.clone(),
            verify_policy: VerifyPolicy::chain_only_offline(),
            time: VerifyTime::at(unix_now()),
            allowed_measurements: self.allowed.clone(),
            session_nonce: nonce,
        }
    }
}

#[test]
fn in_process_tcp_triad_verifies_via_tee_verify_core_and_rejects_production_roots() {
    let demo = lora_step(6, 24, 4, 6).unwrap();
    let clear = run_clear(&demo.prog, &demo.leaves).unwrap();

    let snp_pki = synthetic::vendor_pki(Vendor::AmdSevSnp, "inproc-snp");
    let tdx_pki = synthetic::vendor_pki(Vendor::IntelTdx, "inproc-tdx");
    let nitro_pki = synthetic::vendor_pki(Vendor::AwsNitro, "inproc-nitro");

    let anchors = TrustAnchors {
        amd_ark: vec![snp_pki.root.clone()],
        intel_root: vec![tdx_pki.root.clone()],
        aws_nitro: vec![nitro_pki.root.clone()],
        ..Default::default()
    };
    let mut allowed = BTreeMap::new();
    allowed.insert(Vendor::AmdSevSnp, BTreeSet::from([sha384(BINS[0])]));
    allowed.insert(Vendor::IntelTdx, BTreeSet::from([synthetic::measured(Vendor::IntelTdx, sha384(BINS[1]))]));
    allowed.insert(Vendor::AwsNitro, BTreeSet::from([sha384(BINS[2])]));

    let specs = [
        (Vendor::AmdSevSnp, snp_pki, sha384(BINS[0])),
        (Vendor::IntelTdx, tdx_pki, sha384(BINS[1])),
        (Vendor::AwsNitro, nitro_pki, sha384(BINS[2])),
    ];
    let mut addrs = Vec::with_capacity(3);
    let mut handles = Vec::with_capacity(3);
    for (vendor, pki, measurement) in specs {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        addrs.push(listener.local_addr().unwrap());
        let att = EphemeralTestAttestor {
            vendor,
            pki,
            measurement,
            anchors: anchors.clone(),
            allowed: allowed.clone(),
        };
        handles.push(std::thread::spawn(move || {
            let mut shard = Shard::new(listener, att);
            shard.serve_session(None).unwrap();
        }));
    }

    let cfg = SessionConfig {
        tier: SecurityTier::TestFast,
        ..SessionConfig::default()
    };
    let got = run_session(
        [addrs[0], addrs[1], addrs[2]],
        |nonce| TriadPolicy {
            anchors: anchors.clone(),
            verify_policy: VerifyPolicy::chain_only_offline(),
            time: VerifyTime::at(unix_now()),
            allowed_measurements: allowed.clone(),
            session_nonce: nonce,
        },
        &demo.prog,
        &demo.leaves,
        &demo.outputs,
        &cfg,
        &mut LocalPool,
    )
    .unwrap();
    let want: Vec<IMat> = demo.outputs.iter().map(|&o| clear[o].clone()).collect();
    assert_eq!(got.outputs, want);
    assert_eq!(got.envelopes.map(|e| e.vendor), [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro]);
    for h in handles {
        h.join().unwrap();
    }
}
