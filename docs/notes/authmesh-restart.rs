//! Standalone control for the public spined interface. See authmesh-restart.md.
//! Uses synthetic keys and a newly created temporary journal, entirely in process.
use panzk_zkvm::{
    bushel_host::*,
    spined::{MLDSA44_AUTH_CONTEXT, OP_SUBMIT_TURN, Spined, SpinedGenesis, encode_signed_call},
};
use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};
use std::fs;

const CHAIN: [u8; 32] = [0x51; 32];
/// The principal the key of `seed` names: a principal's index is its key's.
fn id(seed: u8) -> u64 {
    let (pk, _) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
    dregg_authmesh::PrincipalGenesis::of_key(&pk).id()
}

fn sign(key: &MlDsaSigningKey, message: &Digest50) -> Vec<u8> {
    ml_dsa_sign_deterministic(
        key,
        &host_bound_message(&CHAIN, message),
        MLDSA44_AUTH_CONTEXT,
    )
    .unwrap()
}

fn request(keys: &[MlDsaSigningKey; 3], seq: u64, caveat_id: u64, nonce: u64) -> Vec<u8> {
    let [owner, holder, approver] = keys;
    let condition = ThirdPartyCaveat {
        verifier: id(3),
        caveat_id,
    };
    let grant = AuthGrant {
        holder: id(2),
        scope: GrantScope::on(Target::index(0, 0)),
        ops_mask: 1 << META_MIGRATE_BIT,
        caveats: vec![condition],
        expiry_era: 9,
        ..AuthGrant::own(id(1))
    };
    let link = DelegationLink {
        tag: sign(owner, &link_message(&AuthGrant::own(id(1)), &grant)),
        grant,
    };
    let mut call = SignedCall {
        caller: id(2),
        root: id(1),
        authority: CallAuthority::Chain(vec![link]),
        evidence: CallEvidence::default(),
        bushel_id: 0,
        instance_id: 0,
        seq,
        op: HostOp::Meta(MetaOp::SetDefaultDomain {
            to: (seq != 0).then_some(OrderingDomain::LocalPeer),
        }),
        tag: Vec::new(),
    };
    let token = DischargeToken {
        verifier: id(3),
        caveat_id: condition.caveat_id,
        subject: id(2),
        target_scope: GrantScope::on(Target::index(0, 0)),
        discharge_nonce: nonce,
        call_bind: Some(call.action_digest()),
        expiry_era: 9,
    };
    call.evidence.discharges.push(SignedDischarge {
        token,
        tag: sign(approver, &discharge_message(&token)),
        zktls: None,
    });
    call.tag = sign(holder, &call.message());
    let mut bytes = vec![OP_SUBMIT_TURN];
    bytes.extend(encode_signed_call(&call).unwrap());
    bytes
}

fn main() {
    let dir = std::env::temp_dir().join(format!("authmesh-control-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("state");
    let snapshot = dir.join("state.snap");
    let mut genesis = SpinedGenesis::new(CHAIN, id(1));
    genesis.nft_depth = 6;
    genesis.tct_log2_capacity = 8;
    let keys = [1u8, 2, 3].map(|seed| {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
        genesis.enroll(pk.try_into().unwrap());
        sk
    });
    Spined::create(&path, &genesis).unwrap();
    let open = || Spined::open_with_snapshot_every(&path, 0).unwrap();
    let first = request(&keys, 0, 42, 7);
    // A different caveat and a new action still share the verifier's nonce space.
    let spent = request(&keys, 1, 43, 7);
    let fresh = request(&keys, 1, 43, 8);
    let daemon = open();
    daemon.handle(&first).unwrap();
    assert!(matches!(
        daemon.host().bushel_host().log(),
        [LogEntry::Accepted(_)]
    ));
    daemon.checkpoint().unwrap();
    let first_snapshot = fs::read(&snapshot).unwrap();
    drop(daemon);

    let daemon = open();
    assert!(daemon.host().bushel_host().discharge_consumed(id(3), 7));
    daemon.handle(&spent).unwrap();
    assert!(matches!(
        daemon.host().bushel_host().log().last(),
        Some(LogEntry::Refused(r)) if r.reason == Refusal::Auth(AuthFailure::DischargeReplayed)
    ));
    daemon.handle(&fresh).unwrap();
    assert!(matches!(
        daemon.host().bushel_host().log().last(),
        Some(LogEntry::Accepted(_))
    ));
    let expected = daemon.host().bushel_host().log().to_vec();
    let head = daemon.journal_head();
    drop(daemon);
    for (mode, use_snapshot) in [("snapshot plus tail", true), ("full replay", false)] {
        if !use_snapshot {
            fs::remove_file(&snapshot).unwrap();
        }
        // Replaying three requests triggers a new checkpoint on open. Replaying the
        // two-request tail leaves the old one intact. Detect unintended fallback.
        let daemon = Spined::open_with_snapshot_every(&path, 3).unwrap();
        assert_eq!(first_snapshot == fs::read(&snapshot).unwrap(), use_snapshot);
        assert_eq!(daemon.journal_head(), head);
        let guard = daemon.host();
        let bushel = guard.bushel_host();
        assert_eq!(bushel.log(), expected);
        assert!(bushel.discharge_consumed(id(3), 7));
        assert!(bushel.discharge_consumed(id(3), 8));
        assert!(!bushel.discharge_consumed(id(3), 9));
        println!("{mode} agrees on both spent keys, log and journal head");
    }
    println!(
        "{} request bytes, {} journal bytes, {} → {} snapshot bytes",
        first.len(),
        fs::metadata(&path).unwrap().len(),
        first_snapshot.len(),
        fs::metadata(&snapshot).unwrap().len()
    );
    fs::remove_file(snapshot).unwrap();
    fs::remove_file(path).unwrap();
    fs::remove_dir(dir).unwrap();
}
