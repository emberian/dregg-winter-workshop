//! Restart before and after a wallet sees a private, approved request.
use super::recovery::{bank, test_purchase};
use super::*;
use dreggference_node::chain::payword::sbf_key_digest;

#[test]
#[ignore = "requires a terminal, registered DREGG_BONSAI_2B_GGUF and loopback bank"]
fn reservation_survives_wallet_delay_and_controller_exit() {
    for visible in [false, true] {
        let session = tempfile::tempdir().unwrap();
        let trusted = tempfile::tempdir().unwrap();
        let pin = trusted.path().join("latest");
        let dir = session.path();
        let mut p = test_purchase(dir);
        p.model_path = PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
        p.min_slot = 15;
        let (bank, original) = {
            let model = PaidModel::load(&p.model_path).unwrap();
            let verifier = model.verifier().unwrap();
            let mut buyer = PaidClient::new(
                &verifier,
                &p.prompt,
                p.temperature_q16,
                p.scope.0,
                p.max_ticks,
                p.unit_price,
                p.expiry_slot,
                p.worker_owner.0,
                p.refund_owner.0,
                &dir.join("client.journal"),
                &p.custody.0,
            )
            .unwrap();
            let grant = buyer.approval_summary(p.asset.0).unwrap();
            buyer.approve(&grant).unwrap();
            let terms = grant.terms;
            let bank = bank::with_terms(sbf_key_digest(), Some(terms));

            let intent = dir.join("wallet.intent");
            let cm = save_request_at(&intent, &bank.pool, &terms, 10, &[7; 32], &[8; 24]).unwrap();
            assert_eq!(cm, bank.leaf);
            save(&dir.join("model.plan"), &buyer.plan_digest()).unwrap();
            let original = Zeroizing::new(fs::read(&intent).unwrap());
            let _store = cold::Store::approve(&p, &pin, cm, 18, grant.nonce).unwrap();
            assert!(!dir.join("request.json").exists());
            if visible {
                cold::expose(&p).unwrap();
            }
            (bank, original)
        };
        let request = dir.join("request.json");
        assert_eq!(request.exists(), visible);
        let siblings: Vec<_> = bank
            .path
            .iter()
            .map(|q| q.siblings.map(|x| hex(&x)))
            .collect();
        let opening =
            json!({"version":1,"index":1,"commitment":hex(&bank.leaf),"siblings":siblings});
        // The fixture wallet waits for exactly the previously approved bytes.
        let wallet = std::thread::spawn(move || {
            let start = Instant::now();
            while !request.exists() {
                assert!(
                    start.elapsed() < Duration::from_secs(8),
                    "reservation never published"
                );
                std::thread::sleep(Duration::from_millis(10));
            }
            assert!(fs::read(&request).unwrap() == *original);
            let parent = request.parent().unwrap();
            save(&parent.join("opening.json"), opening.to_string().as_bytes()).unwrap();
            save(&parent.join("STOP"), b"").unwrap();
        });
        bank::at_url_with_preflight(&bank.keys, bank.good, true, |url| {
            p.rpc_url = url;
            validate(&p)?;
            cold::validate_path(&p, &pin, true)?;
            run(&p, Some(&pin), true)
        })
        .unwrap();
        wallet.join().unwrap();
        let (store, _, _) = cold::Store::resume(&p, &pin, bank.leaf, 1).unwrap();
        assert_eq!((store.initial_slot(), store.floor()), (20, 20));
        assert!(!p.collector_file.exists());
        assert!(dir.join("worker.journal").exists());
    }
}
