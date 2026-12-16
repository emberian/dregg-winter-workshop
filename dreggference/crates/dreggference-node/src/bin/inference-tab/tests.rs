use super::*;
use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
#[path = "../../inference_funding/bank.rs"]
#[allow(dead_code)]
mod bank;

#[test]
fn devnet_pins_and_private_grants_are_checked() {
    let mut cfg = Config::new(Hex([10; 32]));
    let pool = cfg.pool().unwrap();
    assert_eq!(
        pool5_pda(&pool.program, &pool.pool_id).0.to_string(),
        "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc"
    );
    assert_eq!(
        hex(&pool.scope),
        "704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034"
    );
    cfg.unit_price += 1;
    assert!(cfg.pool().is_err());
    let (mut grant, _, _) = fixture();
    let bytes = serde_json::to_vec(&grant).unwrap();
    assert!(bytes.len() < 16384);
    let bank = bank::fixture(sbf_key_digest());
    let worker = bank.worker.owner_root(&[0; 32]);
    let decoded: Grant = serde_json::from_slice(&bytes).unwrap();
    assert!(decoded.check(&bank.pool, worker).is_ok());
    assert!(decoded.check(&bank.pool, [17; 32]).is_err());
    assert!(decoded.check(&pool, worker).is_err());
    grant.request.channel_secret.0[0] ^= 1;
    assert!(grant.check(&bank.pool, worker).is_err());
    grant.request.channel_secret.0[0] ^= 1;
    grant.buyer.dir_id.0[3] ^= 1;
    assert!(grant.check(&bank.pool, worker).is_err());
}

fn fixture() -> (Grant, bank::Fixture, ShieldedPayWordPayer) {
    let pin = sbf_key_digest();
    let b = bank::fixture(pin);
    let payer = ShieldedPayWordPayer::new(
        [9; 32],
        b.pool.scope,
        TICKS,
        PRICE,
        25,
        b.worker.owner_root(&[0; 32]),
        b.payer.owner_root(&[0; 32]),
    )
    .unwrap();
    let terms = *payer.terms();
    let b = bank::with_terms(pin, Some(terms));
    let request = Request::new(&b.pool, &terms, TICKS * PRICE, &[7; 32], &[8; 24]);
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
    let (grant, b, mut payer) = fixture();
    let d = tempfile::tempdir().unwrap();
    let dir = d.path();
    grant.credit(dir, 0).unwrap();
    let terms = *payer.terms();
    let mut frames = Vec::new();
    for i in 1..=TICKS as u32 {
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
    assert!(accept(&frames[3]).is_err());
}

#[test]
#[ignore = "D12 native settlement proofs using a loopback bank"]
fn independent_collect_and_timeout() {
    let (grant, b, mut payer) = fixture();
    let (terms, buyer) = grant.check(&b.pool, b.worker.owner_root(&[0; 32])).unwrap();
    for collect in [true, false] {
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
            for i in 1..=2 {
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
                dir, &b.pool, &mut rpc, &grant, terms, &buyer, collect, 3, 18,
            )
            .map_err(|e| e.to_string())
        })
        .unwrap();
        let package = SettlementPackage::load(&dir.join("settlement.json")).unwrap();
        package.job.verify().unwrap();
        assert_eq!(package.envelopes.len(), if collect { 2 } else { 1 });
        assert_eq!(package.job.spend_root().unwrap(), b.root);
    }
}

#[test]
fn bounded_credit_session_has_room_to_collect() {
    assert!(check_window(10_000, 2_000, 5, 605).is_ok());
    assert!(check_window(10_000, 2_001, 5, 5).is_err());
    assert!(check_window(10_000, 2_000, 5, 606).is_err());
    assert!(check_window(10_000, 2_000, 5, 4).is_err());
}
