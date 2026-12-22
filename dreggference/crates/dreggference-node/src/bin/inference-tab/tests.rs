use super::*;
use dreggference_node::chain::payword::sbf_key_digest;
use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
/// The PayWord key account the fixture deployment names.
const TEST_VK: Address = Address::new_from_array([12; 32]);

#[path = "../../inference_funding/bank.rs"]
#[allow(dead_code)]
mod bank;

#[test]
fn deployment_pins_and_private_grants_are_checked() {
    let description = dreggference_node::network::Description::read(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/network/pool5-devnet.json"),
        None,
    )
    .unwrap();
    let deployment = Deployment::from_description(&description).unwrap();
    let mut cfg = Config::new(&deployment, Hex([10; 32]));
    let pool = cfg.pool(&deployment).unwrap();
    pool.check_genesis(deployment.genesis.as_array()).unwrap();
    let mut other = deployment.clone();
    other.pool.pool_id[0] ^= 1;
    assert!(cfg.pool(&other).is_err());
    cfg.unit_price += 1;
    assert!(cfg.pool(&deployment).is_err());
    let (mut grant, _, _) = fixture(TICKS_PER_TOKEN);
    let bytes = serde_json::to_vec(&grant).unwrap();
    assert!(bytes.len() < 16384);
    let bank = bank::fixture(sbf_key_digest());
    let worker = bank.worker.owner_root(&[0; 32]);
    let decoded: Grant = serde_json::from_slice(&bytes).unwrap();
    assert!(check_grant(&decoded, &bank.pool, worker, MAX_TICKS).is_ok());
    assert!(check_grant(&decoded, &bank.pool, [17; 32], MAX_TICKS).is_err());
    assert!(check_grant(&decoded, &pool, worker, MAX_TICKS).is_err());
    grant.request.channel_secret.0[0] ^= 1;
    assert!(check_grant(&grant, &bank.pool, worker, MAX_TICKS).is_err());
    grant.request.channel_secret.0[0] ^= 1;
    grant.buyer.dir_id.0[3] ^= 1;
    assert!(check_grant(&grant, &bank.pool, worker, MAX_TICKS).is_err());
}

pub(super) fn fixture(ticks: u64) -> (Grant, bank::Fixture, ShieldedPayWordPayer) {
    let pin = sbf_key_digest();
    let b = bank::fixture(pin);
    let payer = ShieldedPayWordPayer::new(
        [9; 32],
        b.pool.scope,
        ticks,
        PRICE,
        25,
        b.worker.owner_root(&[0; 32]),
        b.payer.owner_root(&[0; 32]),
    )
    .unwrap();
    let terms = *payer.terms();
    let b = bank::with_terms(pin, Some(terms));
    let request = Request::new(&b.pool, &terms, ticks * PRICE, &[7; 32], &[8; 24]);
    let grant = Grant {
        opening: Opening {
            version: 1,
            index: 1,
            commitment: request.commitment,
            siblings: std::array::from_fn(|i| b.path[i].siblings.map(Hex)),
        },
        request,
        buyer: RefundContact {
            pk_prf: Hex(b.payer.pk_prf()),
            dir_id: Hex(b.payer.dir_id()),
            ek_1024: Hex(*b.payer.mlkem1024_encapsulation_key()),
        },
    };
    (grant, b, payer)
}

#[test]
fn credit_requires_ordered_durable_earned_ticks() {
    let (grant, b, mut payer) = fixture(MAX_TICKS);
    let d = tempfile::tempdir().unwrap();
    let dir = d.path();
    grant.credit(dir, 0).unwrap();
    let terms = *payer.terms();
    let mut frames = Vec::new();
    for i in 1..=MAX_TICKS as u32 {
        frames.push(payer.issue_tick(i).unwrap().to_wire_bytes());
    }
    let accept = |f: &[u8]| deliver(dir, &grant, terms, f);
    assert!(accept(&frames[1]).is_err());
    let mut corrupt = frames[0];
    corrupt[107] ^= 1;
    assert!(accept(&corrupt).is_err());
    assert!(!dir.join("earned").exists());
    for (i, frame) in frames.iter().enumerate() {
        let n = (i + 1) as u8;
        assert_eq!(accept(frame).unwrap(), n);
        assert_eq!(fs::read(dir.join("earned")).unwrap(), frame);
        // Reconstruct an interrupted ACK with the durable voucher already present.
        grant.credit(dir, n - 1).unwrap();
        assert_eq!(accept(frame).unwrap(), n);
        let credit = fs::read(dir.join("credit")).unwrap();
        assert_eq!(credit[..32], b.leaf);
        assert_eq!(credit[32..], [n]);
        if i > 0 {
            assert!(accept(&frames[i - 1]).is_err());
        }
    }
    save(dir, "settlement.json", b"closed", false).unwrap();
    assert!(accept(frames.last().unwrap()).is_err());
}

#[test]
#[ignore = "D12 native settlement proofs using a loopback bank"]
fn independent_collect_and_timeout() {
    for (reserved, ticks) in [(4, 2u8), (4, 4), (4, 0), (16, 5), (16, 16), (16, 0)] {
        let (grant, b, mut payer) = fixture(reserved);
        let (terms, buyer) = check_grant(&grant, &b.pool, b.worker.owner_root(&[0; 32]), MAX_TICKS)
            .unwrap();
        let collect = ticks > 0;
        let d = tempfile::tempdir().unwrap();
        let dir = d.path();
        save(
            dir,
            "owner.prf",
            &[if collect { 10 } else { 11 }; 32],
            false,
        )
        .unwrap();
        if collect {
            for i in 1..=u32::from(ticks) {
                deliver(
                    dir,
                    &grant,
                    terms,
                    &payer.issue_tick(i).unwrap().to_wire_bytes(),
                )
                .unwrap();
            }
        }
        let mut response = b.good.clone();
        response["context"]["slot"] = serde_json::json!(25);
        bank::at_url(&b.keys, response, |url| {
            let mut rpc = RpcChainClient::new(&url).unwrap();
            settle(
                dir, &b.pool, TEST_VK, &mut rpc, &grant, terms, &buyer, collect, 3, 18,
            )
            .map_err(|e| e.to_string())
        })
        .unwrap();
        let package = SettlementPackage::load(&dir.join("settlement.json")).unwrap();
        let statement = package.job.verified_statement().unwrap();
        let remaining = reserved - u64::from(ticks);
        let refund = if remaining == 0 {
            [0; 32]
        } else {
            terms
                .payer_refund_note(
                    b.pool.asset,
                    remaining * PRICE,
                    grant.request.channel_salt.0,
                )
                .commitment()
        };
        assert_eq!(statement.payer_refund_cm, refund);
        assert_eq!(statement.nf, b.nf);
        assert_eq!(
            package.envelopes.len(),
            if collect && remaining != 0 { 2 } else { 1 }
        );
        assert_eq!(package.job.spend_root().unwrap(), b.root);
        if collect {
            // Reproduce a lease from before the separate salt backup existed.
            let original = private_bytes(&dir.join("payout.salt")).unwrap();
            fs::rename(dir.join("payout.salt"), dir.join("test-only-backup")).unwrap();
            let recover = |key: &FaceIdPrfCustody, nf, k| {
                recovery::worker_delivery(dir, &b.pool, TEST_VK, key, terms, nf, k)
            };
            let note = recover(&b.worker, b.nf, ticks).unwrap();
            assert!(note.salt.as_slice() == original.as_slice());
            assert_eq!(note.amount, u64::from(ticks) * PRICE);
            assert!(recover(&b.payer, b.nf, ticks).is_err());
            assert!(recover(&b.worker, [0; 32], ticks).is_err());
            assert!(recover(&b.worker, b.nf, ticks - 1).is_err());
        }
    }
}

#[test]
fn bounded_credit_session_has_room_to_collect() {
    assert!(check_window(10_000, 2_000, 5, 605).is_ok());
    assert!(check_window(10_000, 2_001, 5, 5).is_err());
    assert!(check_window(10_000, 2_000, 5, 606).is_err());
    assert!(check_window(10_000, 2_000, 5, 4).is_err());
}

#[test]
fn buyer_and_worker_agree_on_exact_funded_length() {
    let mut leaves = std::collections::BTreeSet::new();
    let mut last_frame: Option<Vec<u8>> = None;
    for tokens in 1..=4 {
        let ticks = purchased_ticks(tokens, 16, MAX_TICKS).unwrap();
        assert_eq!(ticks, 4 * tokens);
        assert!(purchased_ticks(tokens, ticks - 1, MAX_TICKS).is_err());
        let (mut grant, b, mut payer) = fixture(ticks);
        let worker = b.worker.owner_root(&[0; 32]);
        let (terms, _) = check_grant(&grant, &b.pool, worker, MAX_TICKS).unwrap();
        let mut prefix = Vec::new();
        grant
            .buyer_prefix(&[9; 32], &b.pool, terms, 20, &mut prefix)
            .unwrap();
        assert_eq!(prefix.len(), 224);
        assert_eq!(&prefix[64..96], &b.leaf);
        assert_eq!(
            u64::from_le_bytes(prefix[192..200].try_into().unwrap()),
            ticks
        );
        assert_eq!(
            u64::from_le_bytes(prefix[200..208].try_into().unwrap()),
            PRICE
        );
        assert!(leaves.insert(b.leaf));
        assert_eq!(grant.request.amount, (ticks * PRICE).to_string());
        assert!(check_grant(&grant, &b.pool, worker, TICKS_PER_TOKEN).is_ok() == (tokens == 1));
        bank::at_url(&b.keys, b.good.clone(), |url| {
            let mut rpc = RpcChainClient::new(&url).unwrap();
            grant
                .observe(&b.pool, &mut rpc, terms, 18)
                .map_err(|e| e.to_string())
        })
        .unwrap();
        if let Some(ref frame) = last_frame {
            assert!(tick(terms, b.pool.scope, frame).is_err());
        }
        last_frame = Some(payer.issue_tick(1).unwrap().to_wire_bytes().to_vec());
        let changed = if ticks == 4 { 8 } else { 4 };
        grant.request.max_ticks = changed.to_string();
        grant.request.amount = changed.to_string();
        assert!(check_grant(&grant, &b.pool, worker, MAX_TICKS).is_err());
    }
    for n in [0, 5, u64::MAX] {
        assert!(purchased_ticks(n, u64::MAX, MAX_TICKS).is_err());
    }
    for ticks in [1, 3, 5, 10, 15] {
        let (grant, b, _) = fixture(ticks);
        assert!(check_grant(&grant, &b.pool, b.worker.owner_root(&[0; 32]), MAX_TICKS)
            .is_err());
    }
}
