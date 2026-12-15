// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One-block EVM note design experiment.
//!
//! cargo run --offline --profile test -j2 -p dreggference-wire --example lock_note
//!
//! The issuing JoinSplit gets an opaque lock from the recipient. A recipient must
//! validate the kind, lock, amount, asset and opening before accepting payment.
//! An arbitrary lock may be unspendable. Each *spending* circuit must reconstruct
//! its own domain and lock and enforce its authorization and state transition.
//! This example tests commitment binding only. Adoption requires matching circuits,
//! deposit hashes, wallet codecs and verifier keys.
//! No current vault accepts this format.

use dreggference_wire::{
    pool5::{pool5_owner_root, pool5_pk_prf},
    pool5_joinsplit_evm::{evm_note_preimage, pool5_js_evm_k256_slots, EvmNote},
    pool5_payword::Pool5PayWordChannelTerms,
};
use dsig_field::keccak::keccak256;

type Digest = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Standard,
    PayWord,
    Policy,
}

impl Kind {
    // The domain doubles as the discriminator. Constrain it to this set inside
    // the proof so the public commitment needn't reveal which kind was issued.
    fn domain(self) -> &'static [u8; 7] {
        match self {
            Self::Standard => b"DRGPN6K",
            Self::PayWord => b"DRGPW6K",
            Self::Policy => b"DRGPA6K",
        }
    }
}

#[derive(Clone, Copy)]
struct Note {
    kind: Kind,
    asset: Digest,
    amount: u128,
    lock: Digest,
    salt: [u8; 24],
}

impl Note {
    fn preimage(self) -> [u8; 111] {
        let mut buf = [0u8; 111];
        buf[..7].copy_from_slice(self.kind.domain());
        buf[7..39].copy_from_slice(&self.asset);
        buf[39..55].copy_from_slice(&self.amount.to_be_bytes());
        buf[55..87].copy_from_slice(&self.lock);
        buf[87..].copy_from_slice(&self.salt);
        buf
    }

    fn commitment(self) -> Digest {
        keccak256(&self.preimage())
    }

    fn opens(self, cm: Digest, required: Kind, lock: Digest) -> bool {
        self.kind == required && self.lock == lock && self.commitment() == cm
    }
}

// Only output zero may carry a nonstandard lock. Ordinary spends must also
// constrain each real input to Standard and derive its lock from the owner.
fn output_kinds_allowed(outputs: [Note; 3]) -> bool {
    outputs[1..].iter().all(|n| n.kind == Kind::Standard)
}

// A generic application pays one extra hash to bind owner and versioned
// policy digest when the lock is opened. The policy proof must check the
// digest against the authorized program and enforce its effects separately.
fn policy_lock(owner: Digest, policy: Digest) -> Digest {
    let mut buf = [0u8; 71];
    buf[..7].copy_from_slice(b"DRGLCK6");
    buf[7..39].copy_from_slice(&owner);
    buf[39..].copy_from_slice(&policy);
    keccak256(&buf)
}

fn permutations(bytes: usize) -> usize {
    bytes / 136 + 1 // Keccak-256 includes a padding byte even at an exact multiple
}

fn main() {
    let owner = pool5_owner_root(&pool5_pk_prf(&[0x12; 32]), &[0x34; 32]);
    let asset = [0xaa; 32];
    let salt = [1; 24];
    let amount = (1u128 << 100) + 400;
    let baseline = EvmNote::standard(asset, amount, owner, salt);
    let baseline_preimage = evm_note_preimage(&asset, amount, &owner, &baseline.app_tag, &salt);
    assert_eq!(baseline.commitment(), keccak256(&baseline_preimage));

    let plain = Note {
        kind: Kind::Standard,
        asset,
        amount,
        lock: owner,
        salt,
    };
    let cm = plain.commitment();
    assert_ne!(cm, baseline.commitment());
    assert!(plain.opens(cm, Kind::Standard, owner));
    assert_eq!(&plain.preimage()[7..87], &baseline_preimage[7..87]);
    assert_eq!(&plain.preimage()[87..], &baseline_preimage[119..]);
    for i in 0..plain.preimage().len() {
        let mut bytes = plain.preimage();
        bytes[i] ^= 1;
        assert_ne!(keccak256(&bytes), cm);
    }
    let policy = [0x22; 32];
    let app = Note {
        kind: Kind::Policy,
        lock: policy_lock(owner, policy),
        ..plain
    };
    assert!(app.opens(app.commitment(), Kind::Policy, policy_lock(owner, policy)));
    assert!(!app.opens(app.commitment(), Kind::Policy, policy_lock(owner, [3; 32])));
    assert!(!app.opens(app.commitment(), Kind::Policy, policy_lock([4; 32], policy)));

    // PayWord already commits to its app_tag through channel_key and then
    // note_owner_root. Its settlement proof can reuse that computation. It
    // still needs the tick, payout/refund, expiry, authorization and nullifier
    // checks. Keep the current channel's u64 funding range in this fixture.
    let terms =
        Pool5PayWordChannelTerms::open_from_seed(&[0x51; 32], 4, 100, 1000, [0x52; 32], owner)
            .unwrap();
    let secret = [0x53; 32];
    let channel = terms.channel_note(asset, 400, &secret, [3; 24]);
    let pw = Note {
        kind: Kind::PayWord,
        lock: channel.owner_root,
        amount: channel.amount.into(),
        salt: channel.salt,
        ..plain
    };
    let matches = |t: Pool5PayWordChannelTerms| {
        pw.opens(pw.commitment(), Kind::PayWord, t.note_owner_root(&secret))
    };
    assert!(matches(terms));
    assert!(!matches(Pool5PayWordChannelTerms {
        expiry_slot: 1001,
        ..terms
    }));
    assert!(!matches(Pool5PayWordChannelTerms {
        payee_owner_root: owner,
        ..terms
    }));
    assert!(!pw.opens(
        pw.commitment(),
        Kind::PayWord,
        terms.note_owner_root(&[1; 32])
    ));

    for n in [plain, app, pw] {
        for kind in [Kind::Standard, Kind::Policy, Kind::PayWord] {
            let relabeled = Note { kind, ..n };
            assert_eq!(n.commitment() == relabeled.commitment(), n.kind == kind);
            assert_eq!(n.opens(n.commitment(), kind, n.lock), n.kind == kind);
        }
        assert!(output_kinds_allowed([n, plain, plain]));
        assert_eq!(
            output_kinds_allowed([plain, n, plain]),
            n.kind == Kind::Standard
        );
        assert_eq!(
            output_kinds_allowed([plain, plain, n]),
            n.kind == Kind::Standard
        );
    }

    let before = permutations(baseline_preimage.len());
    let after = permutations(plain.preimage().len());
    let old_slots = pool5_js_evm_k256_slots(16);
    let new_slots = 2 * 16 + 5 * after;
    assert_eq!(old_slots - new_slots, 5 * (before - after));
    println!(
        "Note preimage {} -> {} B, {before} -> {after} Keccak-f permutations",
        baseline_preimage.len(),
        plain.preimage().len()
    );
    println!(
        "Depth 16, 2 in / 3 out: {old_slots} -> {new_slots} full slots, excluding short hashes"
    );
    println!("Additional lock hashes at spend: standard 0, PayWord 0 beyond existing channel checks, generic policy 1");
}
