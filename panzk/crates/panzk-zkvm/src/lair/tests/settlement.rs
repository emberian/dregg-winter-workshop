use super::*;

#[test]
fn pool5_signing_failure_does_not_spend_or_notify() {
    let (mut home, key) = make_test_lair(8, 9);
    let (base, b) = funded_ratchet_bounty(&key);
    home.attach_pool5_ledger(base.clone());
    let offline = OfflineSigner(&key, std::cell::Cell::new(0));
    let before = home.latch.head();
    let submit = |home: &mut Lair<MacKeyring, AcceptFloor>, signer: &dyn WormholeSigner| {
        home.settle_pool5_cell_turn(
            &b.port,
            &b.authorized_turn,
            &b.in_witnesses,
            &b.bus_salt,
            signer,
            Some(18),
            10,
        )
    };
    assert_eq!(
        submit(&mut home, &offline).unwrap_err(),
        LairError::LatchSigningFailed
    );
    assert_eq!(offline.1.get(), 1);
    assert_eq!(home.latch.head(), before);
    assert_eq!(home.latch.next_seq(), 0);
    assert!(!home.streams.contains_key(&18));
    let ledger = home.pool5.as_ref().unwrap();
    assert_eq!(ledger.checkpoint_bytes(&base), base.checkpoint_bytes(&base));
    assert!(ledger.journal().is_empty());
    assert!(!ledger.is_nullifier_spent(&b.port.in_nullifiers[0]));
    let (paid, entry) = submit(&mut home, &key).unwrap();
    assert_eq!(home.pool5.as_ref().unwrap().journal(), &[paid]);
    assert!(entry.verify(&key.public_key()));
    assert!(submit(&mut home, &key).is_err());
    assert_eq!(home.latch.history(), &[entry]);
    assert_eq!(home.streams[&18].len(), 1);
}

#[test]
fn anchorcall_signing_failure_leaves_all_four_verbs_retryable() {
    use crate::anchor_powercall::{
        AnchorcallEmitCommits, AnchorcallHostIo, AnchorcallNullifierBurn, AnchorcallTokenDelta,
    };
    use crate::layerless_spine::NullifierClass;
    use crate::sorted_gap_nft::digest50_from_u64;
    let (mut home, key) = make_test_lair(8, 9);
    let offline = OfflineSigner(&key, std::cell::Cell::new(0));
    let vk_kernel = [12; 32];
    let mut portal = AnchorPortalHost::new(vk_kernel, 16, 6, true).unwrap();
    portal.credit_vault_reserve(1, 500).unwrap();
    let signal = [0x15; 32];
    let frame = AnchorcallFrame {
        vk_kernel,
        read_roots: portal.current_read_roots(),
        burn_nullifiers: vec![
            AnchorcallNullifierBurn {
                nullifier: digest50_from_u64(101),
                class: NullifierClass::Eternal,
            },
            AnchorcallNullifierBurn {
                nullifier: digest50_from_u64(207),
                class: NullifierClass::Mortal(16),
            },
        ],
        emit_commits: AnchorcallEmitCommits {
            commitments: vec![digest50_from_u64(305)],
            da_payload_root: [43; 32],
        },
        host_io: AnchorcallHostIo {
            token_deltas: vec![AnchorcallTokenDelta {
                asset_id: 1,
                signed_delta: -50,
            }],
            flash_sandwich: None,
            public_ptlc_signal_digest: signal,
        },
    };
    let (eternal, mortal) = portal
        .prepare_burn_witnesses(&frame.burn_nullifiers)
        .unwrap();
    let submit = |home: &mut Lair<MacKeyring, AcceptFloor>,
                  portal: &mut AnchorPortalHost,
                  signer: &dyn WormholeSigner| {
        home.dispatch_anchorcall(
            portal,
            &frame,
            eternal.as_ref(),
            &mortal,
            |vk, stmt| *vk == vk_kernel && *stmt == frame.statement_digest(),
            signer,
        )
    };
    let before = home.latch.head();
    assert_eq!(
        submit(&mut home, &mut portal, &offline).unwrap_err(),
        LairError::LatchSigningFailed
    );
    assert_eq!(offline.1.get(), 1);
    assert_eq!(home.latch.head(), before);
    assert_eq!(portal.current_read_roots(), frame.read_roots);
    assert_eq!(portal.vault_reserve(1), 500);
    assert!(!portal.has_ptlc_signal(&signal));
    let (r, entry) = submit(&mut home, &mut portal, &key).unwrap();
    assert!(entry.verify(&key.public_key()));
    assert_eq!(
        (r.eternal_burned, r.mortal_burned, r.commits_emitted),
        (1, 1, 1)
    );
    assert_eq!(r.post_state_root, portal.current_state_root());
    assert_eq!(r.post_eternal_gap_root, portal.eternal_gap_root());
    assert_eq!(r.post_mortal_wheel_commit, portal.mortal_wheel_commit());
    assert!(portal.has_ptlc_signal(&signal));
    assert_eq!(portal.vault_reserve(1), 450);
    assert!(submit(&mut home, &mut portal, &key).is_err());
    assert_eq!(home.latch.history(), &[entry]);
    assert_eq!(portal.vault_reserve(1), 450);
}
