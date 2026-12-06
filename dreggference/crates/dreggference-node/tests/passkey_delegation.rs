// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The worker's passkey pin against real unlinkable channel-scoped `DRGDEL02` bundles.

use dreggference_node::chat_pipeline::DelegationPolicy;
use dreggference_node::passkey::{verify_delegation, PasskeyPin, PinnedPasskey};
use panzk_passkey::delegation::{ChannelDelegationScope, DelegationBundle};

mod passkey_fixture;
use passkey_fixture::{Credential, ORIGIN, RP_ID};

#[test]
fn only_the_pinned_passkey_delegates_and_a_new_epoch_revokes_the_old_key() {
    let owner = Credential::new(7);
    let pin = PasskeyPin {
        key_commitment: owner.commitment(),
        rp_id: RP_ID.as_bytes().to_vec(),
        origin: ORIGIN.into(),
        require_uv: true,
        min_epoch: 2,
    };
    let (pk_a, pk_b) = ([0xA1; 32], [0xB2; 32]);
    let scope_a = ChannelDelegationScope {
        channel_id: [0xC1; 32],
        spend_cap: 1_000_000,
        expiry_epoch: 10,
    };
    let scope_b = ChannelDelegationScope {
        channel_id: [0xC2; 32],
        spend_cap: 1_000_000,
        expiry_epoch: 10,
    };
    let t = std::time::Instant::now();
    let first = owner.delegate(pk_a, 2, scope_a);
    eprintln!("prove {:?}, bundle {} B", t.elapsed(), first.to_bytes().len());
    let policy = PinnedPasskey::new(pin.clone());
    assert!(!policy.admits(&pk_a));
    let t = std::time::Instant::now();
    assert_eq!(policy.authorize(&first.to_bytes()).unwrap(), pk_a);
    eprintln!("verify {:?}", t.elapsed());
    assert!(policy.admits(&pk_a) && !policy.admits(&pk_b));

    // A bundle re-targeted to another channel key, epoch, channel_id, spend_cap, or expiry_epoch does not verify.
    let mutations: [fn(&mut DelegationBundle); 5] = [
        |b| b.pk_chan = [0xB2; 32],
        |b| b.epoch = 9,
        |b| b.scope.channel_id = [0xC9; 32],
        |b| b.scope.spend_cap += 1,
        |b| b.scope.expiry_epoch += 1,
    ];
    for mutate in mutations {
        let mut forged = first.clone();
        mutate(&mut forged);
        assert!(verify_delegation(&pin, &forged.to_bytes()).unwrap_err().contains("proof rejected"));
    }
    let stranger = Credential::new(8).delegate(pk_b, 2, scope_a);
    assert!(verify_delegation(&pin, &stranger.to_bytes()).unwrap_err().contains("another passkey"));
    let stale = owner.delegate(pk_b, 1, scope_a);
    assert!(policy.authorize(&stale.to_bytes()).unwrap_err().contains("below the floor"));

    assert_eq!(policy.authorize(&owner.delegate(pk_b, 3, scope_a).to_bytes()).unwrap(), pk_b);
    assert!(policy.admits(&pk_b) && !policy.admits(&pk_a), "epoch 3 revokes the epoch 2 key");
    assert!(policy.authorize(&first.to_bytes()).unwrap_err().contains("superseded"));

    // Unlinkable per-channel commitments from the SAME hardware passkey share zero bytes across workers!
    let root_salt = [0x77; 32];
    let unlink_a = owner.delegate_unlinkable(pk_a, 2, scope_a, root_salt);
    let unlink_b = owner.delegate_unlinkable(pk_b, 2, scope_b, root_salt);
    assert_ne!(unlink_a.key_commitment, unlink_b.key_commitment);
    let pin_a = PasskeyPin { key_commitment: unlink_a.key_commitment, ..pin.clone() };
    let pin_b = PasskeyPin { key_commitment: unlink_b.key_commitment, ..pin };
    verify_delegation(&pin_a, &unlink_a.to_bytes()).unwrap();
    verify_delegation(&pin_b, &unlink_b.to_bytes()).unwrap();
    assert!(verify_delegation(&pin_a, &unlink_b.to_bytes()).is_err());
}
