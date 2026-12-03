// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The worker's passkey pin against real `DRGDEL01` bundles.

use dreggference_node::chat_pipeline::DelegationPolicy;
use dreggference_node::passkey::{verify_delegation, PasskeyPin, PinnedPasskey};
use panzk_passkey::delegation::DelegationBundle;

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
    let t = std::time::Instant::now();
    let first = owner.delegate(pk_a, 2);
    eprintln!("prove {:?}, bundle {} B", t.elapsed(), first.to_bytes().len());
    let policy = PinnedPasskey::new(pin.clone());
    assert!(!policy.admits(&pk_a));
    let t = std::time::Instant::now();
    assert_eq!(policy.authorize(&first.to_bytes()).unwrap(), pk_a);
    eprintln!("verify {:?}", t.elapsed());
    assert!(policy.admits(&pk_a) && !policy.admits(&pk_b));

    // A bundle re-targeted to another channel key or epoch does not verify.
    let mutations: [fn(&mut DelegationBundle); 2] = [|b| b.pk_chan = [0xB2; 32], |b| b.epoch = 9];
    for mutate in mutations {
        let mut forged = first.clone();
        mutate(&mut forged);
        assert!(verify_delegation(&pin, &forged.to_bytes()).unwrap_err().contains("proof rejected"));
    }
    let stranger = Credential::new(8).delegate(pk_b, 2);
    assert!(verify_delegation(&pin, &stranger.to_bytes()).unwrap_err().contains("another passkey"));
    let stale = owner.delegate(pk_b, 1);
    assert!(policy.authorize(&stale.to_bytes()).unwrap_err().contains("below the floor"));

    assert_eq!(policy.authorize(&owner.delegate(pk_b, 3).to_bytes()).unwrap(), pk_b);
    assert!(policy.admits(&pk_b) && !policy.admits(&pk_a), "epoch 3 revokes the epoch 2 key");
    assert!(policy.authorize(&first.to_bytes()).unwrap_err().contains("superseded"));
}
