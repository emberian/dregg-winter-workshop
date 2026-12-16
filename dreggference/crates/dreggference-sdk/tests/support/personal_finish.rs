//! Trusted controller exercise. Only the original grant turn and owner
//! mandate travel forward. Test signers use the harness's deterministic seeds.
use super::{home, key, save, Closed, Pin, Policy, WormholeSigner};
use dreggference_sdk::personal::finish::{FinishGate, FinishRight, FINISH};
use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;
use panzk_zkvm::{
    bushel_host::{
        cap_turn_message, AnchorView, AuthGrant, BushelHost, CapTable, CapTurn, GrantScope,
        META_BUSHEL_ID,
    },
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use std::{fs, path::Path};

const OWNER: u64 = 1;
const HOLDER: u64 = 5;
const EXPIRY: u64 = 20;
type Host = BushelHost<Mldsa44Keyring, Closed>;

pub(super) fn enroll(root: &Path) {
    save(&root.join("finish-holder"), &key(5).public_key());
}

fn service(root: &Path, p: &Policy) -> (Host, FinishRight) {
    let holder_key = fs::read(root.join("finish-holder"))
        .unwrap()
        .try_into()
        .unwrap();
    let mut keys = Mldsa44Keyring::new();
    keys.enroll(OWNER, p.owner);
    keys.enroll(HOLDER, holder_key);
    let meta = home(p).bushel.class(META_BUSHEL_ID).unwrap().clone();
    let mut host = BushelHost::new(
        keys,
        Closed,
        meta,
        AnchorView {
            root_era: p.start,
            now_era: p.start,
        },
    )
    .with_host_id(p.kernel);
    let route = AuthGrant {
        holder: OWNER,
        cap: 0,
        ops_mask: 0,
        ..AuthGrant::own(HOLDER)
    };
    assert!(host.install_cap_genesis(
        CapTable::genesis(&[(OWNER, 0, AuthGrant::own(OWNER)), (OWNER, 1, route)]).unwrap()
    ));
    let right = FinishRight {
        owner: OWNER,
        holder: HOLDER,
        holder_key,
        slot: 3,
        host_id: p.kernel,
        target: (u64::from_le_bytes(*b"FINISH01"), p.lair_id),
    };
    (host, right)
}

fn grant(r: &FinishRight, ops_mask: u64) -> CapTurn {
    let child = AuthGrant {
        root: r.owner,
        holder: r.holder,
        scope: GrantScope::Object(r.target.0, r.target.1),
        offset: 0,
        cap: 0,
        ops_mask,
        expiry_era: EXPIRY,
        caveats: vec![],
    };
    CapTurn::Delegate {
        cap_slot: 0,
        via_slot: 1,
        child,
        dst_slot: r.slot,
    }
}

fn owner_turn(host: &mut Host, op: CapTurn) -> [u8; MLDSA44_SIG_LEN] {
    let seq = host.cap_turn_seq(OWNER);
    let msg = host.signing_message(&cap_turn_message(OWNER, seq, &op));
    let tag = key(1).sign(&msg, MLDSA44_AUTH_CONTEXT).unwrap();
    host.cap_turn(OWNER, seq, &op, &tag).unwrap();
    tag
}

pub(super) fn issue(root: &Path, p: &Policy, approved: &[u8]) {
    let (mut host, right) = service(root, p);
    let mut observe = host.clone();
    owner_turn(&mut observe, grant(&right, 1));
    let id = FinishRight::approval_id(approved);
    assert!(right.authorize(&observe, p.start, id, &key(1)).is_err());

    let tag = owner_turn(&mut host, grant(&right, 1 << FINISH));
    let mandate = right.authorize(&host, p.start, id, &key(1)).unwrap();
    save(
        &root.join("finish"),
        &[id.as_slice(), &tag, &mandate].concat(),
    );
    save(&root.join("finish-head"), &host.caps().table_root());

    // Alternate authority history. No revocation or regrant signatures
    // travel to the holder. Reissuing identical terms must change identity.
    let pin = Pin {
        funding: [1; 32],
        admission: [2; 32],
    };
    let check = |h: &Host| right.challenge(h, p.start, id, pin, [3; 32], &p.owner, &mandate);
    check(&host).unwrap();
    owner_turn(&mut host, CapTurn::Revoke { slot: 0 });
    save(&root.join("finish-head-revoked"), &host.caps().table_root());
    assert!(check(&host).is_err());
    owner_turn(&mut host, grant(&right, 1 << FINISH));
    assert!(check(&host).is_err());
}

type Signature = [u8; MLDSA44_SIG_LEN];
fn restore(root: &Path, p: &Policy) -> (Host, FinishRight, [u8; 32], Signature) {
    let (mut host, right) = service(root, p);
    let packet = fs::read(root.join("finish")).unwrap();
    let (approval, rest) = packet.split_at(32);
    let (tag, mandate) = rest.split_at(MLDSA44_SIG_LEN);
    host.cap_turn(OWNER, 0, &grant(&right, 1 << FINISH), tag)
        .unwrap();
    (
        host,
        right,
        approval.try_into().unwrap(),
        mandate.try_into().unwrap(),
    )
}

const MARKER: &[u8] = b"FINISH-ANSWER/v1";
#[test]
#[ignore = "fresh holder process for the selected latch"]
fn holder() {
    use std::io::{Read, Write};
    let root = std::path::PathBuf::from(std::env::var_os("DWW_FINISH_ROOT").unwrap());
    let p = super::policy(&root);
    let (host, right, id, mandate) = restore(&root, &p);
    let mut input = [0; 32 + 8];
    std::io::stdin().read_exact(&mut input).unwrap();
    // Independently retained admission. Never sign opaque challenge bytes.
    let raw = fs::read(root.join("guard")).unwrap();
    let pin = Pin {
        funding: raw[..32].try_into().unwrap(),
        admission: raw[32..].try_into().unwrap(),
    };
    let draft = input[..32].try_into().unwrap();
    let now = u64::from_le_bytes(input[32..].try_into().unwrap());
    let challenge = right
        .challenge(&host, now, id, pin, draft, &p.owner, &mandate)
        .unwrap();
    let holder = key(5);
    assert_eq!(holder.public_key(), right.holder_key);
    let signature = holder.sign(&challenge, MLDSA44_AUTH_CONTEXT).unwrap();
    std::io::stdout()
        .write_all(&[MARKER, &signature].concat())
        .unwrap();
}

pub(super) fn resume(root: &Path, p: &Policy, pin: Pin, now: u64) -> [u8; 32] {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let dir = root.join("authority");
    let (mut current, right, id, mandate) = restore(root, p);
    let (approved, draft) = p.finish_binding(&dir, pin).unwrap();
    assert_eq!(id, FinishRight::approval_id(&approved));
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "personal_finish::holder",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .env("DWW_FINISH_ROOT", root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&[draft.as_slice(), &now.to_le_bytes()].concat())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let start = out
        .stdout
        .windows(MARKER.len())
        .position(|w| w == MARKER)
        .unwrap()
        + MARKER.len();
    let answer: Signature = out.stdout[start..start + MLDSA44_SIG_LEN]
        .try_into()
        .unwrap();

    let head = |file: &str| -> Result<[u8; 50], String> {
        fs::read(root.join(file))
            .map_err(|e| e.to_string())?
            .try_into()
            .map_err(|_| "grant head length".into())
    };
    let active = || {
        // A competing updater cannot obtain the exclusive grant lease
        // between this lookup and publication.
        assert!(fs::File::open(&dir).unwrap().try_lock().is_err());
        Ok((16, head("finish-head")?))
    };
    let expired = || Ok((EXPIRY + 1, head("finish-head")?));
    let revoked = || Ok((16, head("finish-head-revoked")?));
    let executor = key(4);
    let gate = FinishGate::new(p, &dir, &executor, &active);
    let fresh = || home(p);
    let mut wrong = id;
    wrong[0] ^= 1;
    assert!(right
        .challenge(&current, now, wrong, pin, draft, &p.owner, &mandate)
        .is_err());
    let challenge = right
        .challenge(&current, now, id, pin, draft, &p.owner, &mandate)
        .unwrap();
    let impostor = key(6).sign(&challenge, MLDSA44_AUTH_CONTEXT).unwrap();
    assert!(gate
        .finish(fresh, &mut current, &right, pin, &mandate, &impostor)
        .is_err());
    assert!(FinishGate::new(p, &dir, &executor, &expired)
        .finish(fresh, &mut current, &right, pin, &mandate, &answer)
        .is_err());
    let mut corrupt = mandate;
    corrupt[0] ^= 1;
    assert!(gate
        .finish(fresh, &mut current, &right, pin, &corrupt, &answer)
        .is_err());

    // An old signed grant still verifies after revocation. The controller
    // must read the protected current head before invoking the executor.
    assert_eq!(
        FinishGate::new(p, &dir, &executor, &revoked)
            .finish(fresh, &mut current, &right, pin, &mandate, &answer)
            .unwrap_err(),
        "stale grant table"
    );
    let result = gate
        .finish(fresh, &mut current, &right, pin, &mandate, &answer)
        .unwrap();
    assert_eq!(
        gate.finish(fresh, &mut current, &right, pin, &mandate, &answer)
            .unwrap(),
        result
    );
    println!("Finish-only holder authorized selected latch, stale grant backup refused");
    result
}
