use super::observer;
use dreggference_sdk::delegated_watch::{WatchAuthority, WatchTime};
use panzk_zkvm::bushel_host::{
    cap_turn_message, AuthGrant, BushelHost, CapTable, CapTurn, GrantScope, Target,
};
use panzk_zkvm::spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT};
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

pub type Host = BushelHost<Mldsa44Keyring, observer::Fixed>;

/// The ML-DSA-44 signing keys of the owner and the watcher; the host enrolls only their
/// verifying keys.
pub struct Sender(Vec<(u64, MlDsaSigningKey)>);

impl Sender {
    pub fn tag(&self, who: u64, message: &[u8]) -> Option<Vec<u8>> {
        let (_, sk) = self.0.iter().find(|(p, _)| *p == who)?;
        ml_dsa_sign_deterministic(sk, message, MLDSA44_AUTH_CONTEXT)
    }
}
pub const OWNER: u64 = 1;
pub const WATCHER: u64 = 2;
pub const TARGET: Target = Target::index(71, 42);
pub const SLOT: u32 = 3;
pub fn now(slot: u64) -> WatchTime {
    WatchTime {
        grant_era: slot,
        pool_slot: slot,
    }
}
pub fn authority(host: &Host) -> WatchAuthority {
    WatchAuthority {
        host_id: *host.host_id(),
        owner: OWNER,
        holder: WATCHER,
        slot: SLOT,
        target: TARGET,
    }
}
// Test grants carry no financial authority. The local controller maps each
// immutable lease to one target and knows the watcher's authenticated key.
pub fn setup() -> (Host, Sender) {
    let mut host = observer::observer(400).bushel;
    let mut sender = Sender(Vec::new());
    for who in [OWNER, WATCHER] {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[who as u8; 32]);
        host.authenticator_mut().enroll(who, pk.try_into().expect("ML-DSA-44 public key"));
        sender.0.push((who, sk));
    }
    // Slot 1 routes delegation to the watcher. It permits no invocations.
    let route = AuthGrant {
        holder: OWNER,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(WATCHER)
    };
    assert!(host.install_cap_genesis(
        CapTable::genesis(&[(OWNER, 0, AuthGrant::own(OWNER)), (OWNER, 1, route)]).unwrap()
    ));
    (host, sender)
}

pub fn turn(host: &mut Host, sender: &Sender, action: CapTurn) {
    let seq = host.cap_turn_seq(OWNER);
    let tag = sender
        .tag(
            OWNER,
            &host.signing_message(&cap_turn_message(OWNER, seq, &action)),
        )
        .unwrap();
    host.cap_turn(OWNER, seq, &action, &tag).unwrap();
}

pub fn delegate(
    host: &mut Host,
    sender: &Sender,
    target: Target,
    ops_mask: u64,
    expiry_era: u64,
) {
    let child = AuthGrant {
        root: OWNER,
        holder: WATCHER,
        scope: GrantScope::on(target),
        ops_mask,
        offset: 0,
        cap: 0,
        expiry_era,
        caveats: vec![],
    };
    turn(
        host,
        sender,
        CapTurn::Delegate {
            cap_slot: 0,
            via_slot: 1,
            child,
            dst_slot: SLOT,
        },
    );
}
