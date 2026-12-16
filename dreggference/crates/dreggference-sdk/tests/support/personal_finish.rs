//! Trusted controller exercise. Only the original grant turn and owner
//! mandate travel forward. Test signers use the harness's deterministic seeds.
use super::{home, key, save, Closed, Pin, Policy, WormholeSigner};
use dreggference_sdk::personal::finish::{FinishGate, FinishRight, FINISH};
use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;
use panzk_zkvm::{
    bushel_host::{
        cap_turn_message, AnchorView, AuthGrant, BushelHost, CapTable, CapTurn, GrantScope,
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
    public_service(p.owner, holder_key, p.kernel, p.lair_id, p.start)
}

fn public_service(
    owner: [u8; 1312],
    holder_key: [u8; 1312],
    kernel: [u8; 32],
    id: u64,
    start: u64,
) -> (Host, FinishRight) {
    let mut keys = Mldsa44Keyring::new();
    keys.enroll(OWNER, owner);
    keys.enroll(HOLDER, holder_key);
    let meta = super::meta();
    let mut host = BushelHost::new(
        keys,
        Closed,
        meta,
        AnchorView {
            root_era: start,
            now_era: start,
        },
    )
    .with_host_id(kernel);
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
        host_id: kernel,
        target: (u64::from_le_bytes(*b"FINISH01"), id),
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
    let pair = service(root, p);
    restore_grant(pair, &fs::read(root.join("finish")).unwrap())
}

fn restore_grant(
    (mut host, right): (Host, FinishRight),
    packet: &[u8],
) -> (Host, FinishRight, [u8; 32], Signature) {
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

/// Public enrollment and the separately learned funding decision. The
/// replacement never needs a path to the controller, bank or proof archive.
pub(super) fn provision(root: &Path, p: &Policy, pin: Pin) {
    let dir = root.join("holder");
    fs::create_dir(&dir).unwrap();
    let mut w = panzk_zkvm::wire::WireWriter::new();
    w.raw(b"DRGFIN01");
    w.raw(&p.owner);
    w.raw(&p.kernel);
    w.u64(p.lair_id);
    w.u64(p.start);
    w.raw(&pin.funding);
    w.raw(&pin.admission);
    w.raw(&fs::read(root.join("finish")).unwrap());
    save(&dir.join("enrollment"), &w.finish());
}

const MARKER: &[u8] = b"FINISH-ANSWER/v1";
#[test]
#[ignore = "fresh holder process for the selected latch"]
fn holder() {
    use std::io::{Read, Write};
    let bytes = fs::read("enrollment").unwrap();
    let mut r = panzk_zkvm::wire::WireReader::new(&bytes).unwrap();
    assert_eq!(r.take(8).unwrap(), b"DRGFIN01");
    let owner = r.arr().unwrap();
    let holder = key(5);
    let base = public_service(
        owner,
        holder.public_key(),
        r.arr().unwrap(),
        r.u64().unwrap(),
        r.u64().unwrap(),
    );
    let pin = Pin {
        funding: r.arr().unwrap(),
        admission: r.arr().unwrap(),
    };
    let (host, right, id, mandate) = restore_grant(base, r.take(32 + 2 * MLDSA44_SIG_LEN).unwrap());
    r.end().unwrap();
    let mut input = [0; 40];
    std::io::stdin().read_exact(&mut input).unwrap();
    let draft = input[..32].try_into().unwrap();
    let now = u64::from_le_bytes(input[32..].try_into().unwrap());
    let challenge = right
        .challenge(&host, now, id, pin, draft, &owner, &mandate)
        .unwrap();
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
    let pending = super::personal_view::coverage::pending_at(
        root, p, pin, draft, now, &current, &right, &mandate,
    );
    let bindings = [
        super::hex(&pending.intent()),
        super::hex(&draft),
        super::hex(&pending.premise_id()),
        super::hex(&pending.challenge()),
    ];
    let planner = |reply: bool, valid: bool, changed: Option<usize>| {
        let Some(binary) = std::env::var_os("PERSONAL_COVERAGE_LEAN") else {
            return;
        };
        let mut actual = bindings.clone();
        if let Some(i) = changed {
            actual[i] = "00".repeat(32);
        }
        let mut args = vec!["finish".to_owned()];
        args.extend(bindings.clone());
        args.extend(actual);
        args.extend(["1", "1", if reply { "1" } else { "0" }].map(str::to_owned));
        args.extend(bindings.clone());
        args.push(if valid { "1" } else { "0" }.to_owned());
        let out = Command::new(binary).args(args).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(
            out.status.success(),
            changed.is_none() && (!reply || valid),
            "{text}"
        );
        if changed.is_none() && !reply {
            assert!(text.starts_with("request-reply "));
        }
        if changed.is_none() && reply && valid {
            assert!(text.starts_with("propose-finish "));
        }
    };
    for index in 0..4 {
        planner(false, false, Some(index));
    }
    planner(false, false, None);
    let respond = || -> Signature {
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "personal_finish::holder",
                "--ignored",
                "--nocapture",
                "--test-threads=1",
            ])
            .env_clear()
            .current_dir(root.join("holder"))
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

        answer
    };
    // Response loss must not change the grant or the selected latch.
    let grant_before = current.caps().table_root();
    let authority_before = fs::read(root.join("finish-head")).unwrap();
    let binding_before = p.finish_binding(&dir, pin).unwrap();
    let _ = respond();
    assert_eq!(current.caps().table_root(), grant_before);
    assert_eq!(fs::read(root.join("finish-head")).unwrap(), authority_before);
    assert_eq!(p.finish_binding(&dir, pin).unwrap(), binding_before);
    planner(false, false, None);
    let answer = respond();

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
    let expected_heads = pending.heads();
    let prepared = dreggference_sdk::personal::repair::Prepared::new(
        pending, p, &dir, &executor, &active, fresh, &current, &right, &mandate,
    )
    .unwrap();
    planner(true, prepared.reply_valid(&impostor), None);
    planner(true, prepared.reply_valid(&answer), None);
    let mut sibling_challenge = prepared.challenge();
    sibling_challenge[0] ^= 1;
    let sibling_reply = key(5).sign(&sibling_challenge, MLDSA44_AUTH_CONTEXT).unwrap();
    assert!(!prepared.reply_valid(&sibling_reply));
    assert!(prepared
        .finish(|| Ok(expected_heads), fresh, &mut current, &sibling_reply)
        .is_err());
    let mut advanced = expected_heads;
    advanced.service.controller[0] ^= 1;
    assert!(prepared
        .finish(|| Ok(advanced), fresh, &mut current, &answer)
        .is_err());
    assert!(prepared
        .finish(|| Ok(expected_heads), fresh, &mut current, &impostor)
        .is_err());
    let result = prepared
        .finish(|| Ok(expected_heads), fresh, &mut current, &answer)
        .unwrap();
    assert_eq!(
        prepared
            .finish(|| Ok(expected_heads), fresh, &mut current, &answer)
            .unwrap(),
        result
    );
    println!("Lean requested exact response after loss; repaired holder reply and exact retries returned the same terminal");
    assert_eq!(
        gate.finish(fresh, &mut current, &right, pin, &mandate, &answer)
            .unwrap(),
        result
    );
    println!("Finish-only holder authorized selected latch, stale grant backup refused");
    result
}
