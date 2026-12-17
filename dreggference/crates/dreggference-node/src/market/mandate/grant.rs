//! A buyer signs the reserve capability before receiving any bids. Reopening
//! replays those turns with only the owner's public key. The parent publishes
//! the winning award once per mandate before any external reservation effect.
use super::super::{observer, ReceiptPqKey, Result};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN as SIG},
    receipt::sha256,
};
use dregg_authmesh::Meter;
use panzk_zkvm::{
    bushel_host::{
        cap_digest, cap_turn_message, host_bound_message, table_digest, AnchorView, AuthGrant,
        BushelHost, CapTable, CapTurn, CertGrade, Digest50, GrantScope, MetaState, OrderingDomain,
        Target,
    },
    lair::Lair,
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};

pub(super) type Home = Lair<Mldsa44Keyring, observer::Fixed>;
type PublicKey = [u8; MLDSA44_PK_LEN];
const OWNER: u64 = 1;
const AGENT: u64 = 7;
const SOURCE: u32 = 0;
const ROUTE: u32 = 1;
const HELD: u32 = 2;
const RESERVE: u32 = 0;
const ERA: u64 = 20; // The local market admits reservations at one fixed era.
const AWARD: &[u8] = b"dreggference/market/reserve-award/v1";

fn deployment(
    domain: [u8; 32],
    owner: &PublicKey,
    agent: &PublicKey,
    cap: u64,
) -> Result<[u8; 32]> {
    if owner == agent || cap == 0 {
        return Err("reserve delegation needs distinct keys and a positive cap".into());
    }
    Ok(sha256(&[
        b"dreggference/market/reserve-host/v1",
        &domain,
        owner,
        agent,
        &cap.to_le_bytes(),
    ]))
}

// The short object ID routes the invocation. Both signers bind the full deployment.
fn object(id: &[u8; 32]) -> Target {
    Target::index(
        u64::from_le_bytes(*b"BUYER001"),
        u64::from_le_bytes(id[..8].try_into().unwrap()),
    )
}

fn grant(id: &[u8; 32], holder: u64, cap: u64) -> AuthGrant {
    let target = object(id);
    AuthGrant {
        root: OWNER,
        holder,
        scope: GrantScope::Object(target.bushel, target.instance),
        ops_mask: 1 << RESERVE,
        offset: 0,
        cap,
        expiry_era: ERA,
        caveats: vec![],
    }
}

// Dropping the source preserves the delegated child. Revoking it would
// instead erase the child and leave a reusable parent capability.
fn turns(id: &[u8; 32], cap: u64) -> [CapTurn; 3] {
    [
        CapTurn::Delegate {
            cap_slot: SOURCE,
            via_slot: ROUTE,
            child: grant(id, AGENT, cap),
            dst_slot: HELD,
        },
        CapTurn::Drop { slot: SOURCE },
        CapTurn::Drop { slot: ROUTE },
    ]
}

pub(super) fn issue(
    domain: [u8; 32],
    owner: &ReceiptPqKey,
    agent: &ReceiptPqKey,
    cap: u64,
) -> Result<Vec<u8>> {
    issue_public(domain, owner, agent.pk(), cap)
}

pub(super) fn issue_public(
    domain: [u8; 32],
    owner: &ReceiptPqKey,
    agent: &PublicKey,
    cap: u64,
) -> Result<Vec<u8>> {
    let id = deployment(domain, owner.pk(), agent, cap)?;
    let mut auth = Vec::with_capacity(3 * SIG);
    for (seq, turn) in turns(&id, cap).iter().enumerate() {
        let message = host_bound_message(&id, &cap_turn_message(OWNER, seq as u64, turn));
        auth.extend(
            owner
                .sign_message(&message, MLDSA44_AUTH_CONTEXT)
                .ok_or("owner signing failed")?,
        );
    }
    Ok(auth)
}

pub(super) fn open(
    domain: [u8; 32],
    owner_pk: &PublicKey,
    agent: &ReceiptPqKey,
    cap: u64,
    auth: &[u8],
) -> Result<Home> {
    open_public(domain, owner_pk, agent.pk(), cap, auth)
}

pub(super) fn open_public(
    domain: [u8; 32],
    owner_pk: &PublicKey,
    agent_pk: &PublicKey,
    cap: u64,
    auth: &[u8],
) -> Result<Home> {
    if auth.len() != 3 * SIG {
        return Err("invalid reserve endowment length".into());
    }
    let id = deployment(domain, owner_pk, agent_pk, cap)?;
    let mut keys = Mldsa44Keyring::new();
    keys.enroll(OWNER, *owner_pk);
    keys.enroll(AGENT, *agent_pk);
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [0; 50],
        controller: OWNER,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: [1; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut host = BushelHost::new(
        keys,
        observer::Fixed,
        meta,
        AnchorView {
            root_era: ERA,
            now_era: ERA,
        },
    )
    .with_host_id(id);
    let route = AuthGrant {
        holder: OWNER,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(AGENT)
    };
    let table = CapTable::genesis(&[
        (OWNER, SOURCE, grant(&id, OWNER, cap)),
        (OWNER, ROUTE, route),
    ])
    .ok_or("invalid reserve genesis")?;
    if !host.install_cap_genesis(table) || !host.bind_pay_vaults(id) {
        return Err("reserve host already initialized".into());
    }
    for (turn, tag) in turns(&id, cap).iter().zip(auth.chunks_exact(SIG)) {
        host.cap_turn_logged(OWNER, host.cap_turn_seq(OWNER), turn, tag)
            .map_err(|e| format!("owner reserve turn: {e:?}"))?;
    }
    let home = Lair::new(42, AGENT, *agent_pk, host);
    check(&home, cap)?;
    Ok(home)
}

pub(super) fn check(home: &Home, amount: u64) -> Result<()> {
    let host = &home.bushel;
    let caps = host.caps();
    let held = caps
        .invoke_via_slot(AGENT, HELD, object(host.host_id()), RESERVE)
        .map_err(|e| format!("reserve authority unavailable: {e:?}"))?;
    // One exercise spends the grant, so its meter starts empty: `debit64` admits a positive
    // amount within the cap.
    if !Meter::at(0).debit(held, amount)
        || held != &grant(host.host_id(), AGENT, held.cap)
        || caps.slot(OWNER, SOURCE).is_some()
        || caps.slot(OWNER, ROUTE).is_some()
        || host.cap_turn_seq(OWNER) != 3
        || host.cap_turn_seq(AGENT) != 0
        || !host.verify_log()
    {
        return Err("invalid or insufficient reserve grant".into());
    }
    Ok(())
}

pub(super) enum Exercise<'a> {
    Sign(&'a ReceiptPqKey),
    Replay(&'a [u8]),
}

/// Return the two signatures required to replay this exact transition.
/// A restored decision must use its original signatures.
pub(super) fn consume(
    home: &mut Home,
    agent: &ReceiptPqKey,
    amount: u64,
    award: [u8; 32],
    signature: Option<&[u8]>,
) -> Result<Vec<u8>> {
    if &home.vat.mldsa44_pk != agent.pk() {
        return Err("wrong reserve agent".into());
    }
    exercise(
        home,
        amount,
        award,
        signature.map_or(Exercise::Sign(agent), Exercise::Replay),
    )
}

pub(super) fn exercise(
    home: &mut Home,
    amount: u64,
    award: [u8; 32],
    exercise: Exercise<'_>,
) -> Result<Vec<u8>> {
    check(home, amount)?;
    if home.vat.principal != AGENT {
        return Err("wrong reserve agent".into());
    }
    let host = &mut home.bushel;
    let credential: Digest50 = cap_digest(
        host.caps()
            .slot(AGENT, HELD)
            .ok_or("missing reserve grant")?,
    );
    let message = sha256(&[
        AWARD,
        host.host_id(),
        &host.log_head(),
        &credential,
        &amount.to_le_bytes(),
        &award,
    ]);
    let turn = CapTurn::Drop { slot: HELD };
    let seq = host.cap_turn_seq(AGENT);
    let record = match exercise {
        Exercise::Replay(bytes) if bytes.len() == 2 * SIG => bytes.to_vec(),
        Exercise::Replay(_) => return Err("invalid reserve award length".into()),
        Exercise::Sign(agent) => {
            if &home.vat.mldsa44_pk != agent.pk() {
                return Err("wrong reserve agent".into());
            }
            let mut out = Vec::with_capacity(2 * SIG);
            out.extend(
                agent
                    .sign_message(&message, AWARD)
                    .ok_or("award signing failed")?,
            );
            let drop_msg = host.signing_message(&cap_turn_message(AGENT, seq, &turn));
            out.extend(
                agent
                    .sign_message(&drop_msg, MLDSA44_AUTH_CONTEXT)
                    .ok_or("agent turn signing failed")?,
            );
            out
        }
    };
    let (choice, release) = record.split_at(SIG);
    if !mldsa44_verify(&home.vat.mldsa44_pk, &message, AWARD, choice) {
        return Err("agent did not approve this reserve award".into());
    }
    host.cap_turn_logged(AGENT, seq, &turn, release)
        .map_err(|e| format!("agent reserve turn: {e:?}"))?;
    if host.caps().table_root() != CapTable::new().table_root() || !host.verify_log() {
        return Err("reserve authority survived consumption".into());
    }
    Ok(record)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_reserve_is_bounded_and_replays_without_owner() -> Result<()> {
        let owner = ReceiptPqKey::from_xi(&[38; 32]);
        let agent = ReceiptPqKey::from_xi(&[39; 32]);
        let other = ReceiptPqKey::from_xi(&[40; 32]);
        let domain = [41; 32];
        let award = [42; 32];
        let auth = issue(domain, &owner, &agent, 12)?;
        let pk = *owner.pk();
        drop(owner);
        assert!(open(domain, &pk, &other, 12, &auth).is_err());
        assert!(open(domain, &pk, &agent, 13, &auth).is_err());
        assert!(open([99; 32], &pk, &agent, 12, &auth).is_err());
        assert!(open(domain, &pk, &agent, 12, &auth[..SIG]).is_err());
        let mut home = open(domain, &pk, &agent, 12, &auth)?;
        assert!(consume(&mut home, &agent, 13, award, None).is_err());
        assert!(consume(&mut home, &other, 11, award, None).is_err());
        let proof = consume(&mut home, &agent, 11, award, None)?;
        assert!(consume(&mut home, &agent, 11, award, None).is_err());
        let mut cold = open(domain, &pk, &agent, 12, &auth)?;
        assert!(consume(&mut cold, &agent, 10, award, Some(&proof)).is_err());
        assert!(consume(&mut cold, &agent, 11, [99; 32], Some(&proof)).is_err());
        let mut tampered = proof.clone();
        tampered[SIG] ^= 1;
        assert!(consume(&mut cold, &agent, 11, award, Some(&tampered)).is_err());
        assert_eq!(consume(&mut cold, &agent, 11, award, Some(&proof))?, proof);
        assert_eq!(cold.bushel.log_head(), home.bushel.log_head());
        assert_eq!(cold.bushel.log().len(), 4);
        assert!(check(&cold, 1).is_err());
        Ok(())
    }
}
