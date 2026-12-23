//! A buyer delegates one named local reserve action to a purchasing agent.
//! The grant lives in the fixture Lair. Pool5 still verifies the spend and
//! consumes the auction note. No delegate receives the buyer's spend key.
use super::{escrow, funding_digest, observer, SolanaSecurityTier, Terms, CAP, QUOTE};
use dark_pouw::xof::SeedSource;
use dreggference_sdk::provider_market::Plan;
use dreggference_wire::receipt::sha256;
use panzk_zkvm::bushel_host::{
    cap_digest, cap_turn_message, AuthGrant, BushelHost, CallAuthenticator, CapTable, CapTurn,
    Digest50, GrantScope, Target,
};
use panzk_zkvm::spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT};
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

type Host = BushelHost<Mldsa44Keyring, observer::Fixed>;

/// One principal's ML-DSA-44 signing key; the host enrolls only its verifying key.
struct Signer(u64, MlDsaSigningKey);

impl Signer {
    fn tag(&self, id: u64, message: &[u8]) -> Option<Vec<u8>> {
        (id == self.0).then(|| ml_dsa_sign_deterministic(&self.1, message, MLDSA44_AUTH_CONTEXT)).flatten()
    }
}
const BUYER: u64 = 1; // observer::observer's controller principal
const AGENT: u64 = 7;
const ROOT_SLOT: u32 = 0;
const ROUTE_SLOT: u32 = 1;
const AGENT_SLOT: u32 = 2;
const RESERVE: u32 = 0;
const METHOD: &[u8] = b"buyer.reserve_verified_passes/v1";

struct Approval {
    owner: Vec<u8>,
    agent: Vec<u8>,
}

/// The object address routes the call. The full digest below authorizes it.
struct Purchase {
    object: Target,
    digest: [u8; 32],
    reserved: u64,
    ceiling: u64,
    era: u64,
}

impl Purchase {
    fn checked(
        host: &Host,
        plan: &Plan,
        terms: &[Terms; 2],
        scope: [u8; 32],
        ceiling: u64,
        era: u64,
        tier: u8,
    ) -> Result<Self, String> {
        // check_terms also recomputes every price * ticks and the checked sum.
        plan.check_terms(terms).map_err(|e| e.to_string())?;
        let request = &plan.request;
        if request.scope != scope
            || request.asset != QUOTE
            || request.buyer != escrow::buyer()?
            || ceiling > CAP
            || plan.reserved > ceiling
            || era >= request.deadline
            || ![
                SolanaSecurityTier::Everyday80.tag(),
                SolanaSecurityTier::Standard128.tag(),
            ]
            .contains(&tier)
        {
            return Err("purchase exceeds approved scope, price or deadline".into());
        }
        let [first, second] = &plan.leases[..] else {
            return Err("expected exactly two reservations".into());
        };
        // The funding digest includes the ordered pay roots, worker and
        // refund owners, prices, tick counts and common deadline.
        let digest = sha256(&[
            METHOD,
            host.host_id(),
            &request.id,
            &request.model_plan,
            &request.policy,
            &request.asset,
            &[tier],
            &funding_digest(&scope, terms),
            &first.key_hash,
            &first.finish_by.to_le_bytes(),
            &second.key_hash,
            &second.finish_by.to_le_bytes(),
            &plan.switches.to_le_bytes(),
            &plan.reserved.to_le_bytes(),
            &ceiling.to_le_bytes(),
            &era.to_le_bytes(),
        ]);
        let object = Target::new(
            u64::from_le_bytes(*b"BUYER001"),
            dregg_authmesh::ObjectName::from_bytes(&digest).expect("a digest of at most 50 bytes"),
        );
        Ok(Self {
            object,
            digest,
            reserved: plan.reserved,
            ceiling,
            era,
        })
    }

    fn grant(&self, holder: u64) -> AuthGrant {
        AuthGrant {
            root: BUYER,
            holder,
            scope: GrantScope::on(self.object),
            ops_mask: 1 << RESERVE,
            offset: 0,
            cap: self.ceiling,
            // One trusted local decision era. The leases can run longer.
            expiry_era: self.era,
            caveats: vec![],
        }
    }

    fn credential(&self, host: &Host, now: u64) -> Result<Digest50, String> {
        let table = host.caps();
        let grant = table
            .invoke_via_slot(AGENT, AGENT_SLOT, self.object, RESERVE)
            .map_err(|_| "reserve grant unavailable")?;
        if grant != &self.grant(AGENT) || now != self.era || self.reserved > grant.cap {
            return Err("reserve grant changed or expired".into());
        }
        Ok(cap_digest(
            table.slot(AGENT, AGENT_SLOT).ok_or("missing agent slot")?,
        ))
    }

    fn message(&self, credential: &Digest50) -> [u8; 32] {
        sha256(&[b"DRGNET/reserve-request/v1", &self.digest, credential])
    }

    fn check_reply(&self, host: &mut Host, era: u64, approval: &Approval) -> Result<(), String> {
        let message = self.message(&self.credential(host, era)?);
        // The short object ID is a local routing key only. Both parties
        // authenticate the complete agreement and current derivation.
        if !host
            .authenticator_mut()
            .verify(BUYER, &message, &approval.owner)
        {
            return Err("buyer did not authorize the current reserve action".into());
        }
        if !host
            .authenticator_mut()
            .verify(AGENT, &message, &approval.agent)
        {
            return Err("agent did not approve the current reserve action".into());
        }
        Ok(())
    }
}

fn owner_turn(host: &mut Host, owner: &Signer, turn: CapTurn) -> Result<(), String> {
    let seq = host.cap_turn_seq(BUYER);
    let tag = owner
        .tag(
            BUYER,
            &host.signing_message(&cap_turn_message(BUYER, seq, &turn)),
        )
        .ok_or("missing local buyer credential")?;
    host.cap_turn(BUYER, seq, &turn, &tag)
        .map_err(|e| format!("purchase capability: {e:?}"))
}

fn enroll(host: &mut Host, id: u64, purpose: &[u8]) -> Signer {
    let seed: [u8; 32] = SeedSource::OsEntropy.draw(purpose);
    let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &seed);
    host.authenticator_mut().enroll(id, pk.try_into().expect("ML-DSA-44 public key"));
    Signer(id, sk)
}

/// For the isolated example only. A fresh host starts with no capabilities
/// or local keys. Never bootstrap a replacement grant to retry a failed spend.
#[allow(clippy::too_many_arguments)]
pub(super) fn purchase<T>(
    host: &mut Host,
    plan: &Plan,
    terms: &[Terms; 2],
    scope: [u8; 32],
    ceiling: u64,
    era: u64,
    tier: u8,
    fund: impl FnOnce(&Host) -> Result<T, String>,
) -> Result<(T, [u8; 32]), String> {
    let order = Purchase::checked(host, plan, terms, scope, ceiling, era, tier)?;
    if [BUYER, AGENT]
        .iter()
        .any(|&id| host.authenticator_mut().key(id).is_some())
    {
        return Err("purchase requires a fresh local controller".into());
    }
    let route = AuthGrant {
        holder: BUYER,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(AGENT)
    };
    let start = CapTable::genesis(&[
        (BUYER, ROOT_SLOT, order.grant(BUYER)),
        (BUYER, ROUTE_SLOT, route),
    ])
    .ok_or("invalid purchase genesis")?;
    if !host.install_cap_genesis(start) {
        return Err("purchase directory already initialized".into());
    }
    let owner = enroll(host, BUYER, b"network/reserve-owner");
    let agent = enroll(host, AGENT, b"network/reserve-agent");
    let grant = CapTurn::Delegate {
        cap_slot: ROOT_SLOT,
        via_slot: ROUTE_SLOT,
        child: order.grant(AGENT),
        dst_slot: AGENT_SLOT,
    };
    let revoke = CapTurn::Revoke { slot: ROOT_SLOT };
    let sign = |host: &Host| -> Result<Approval, String> {
        let message = order.message(&order.credential(host, era)?);
        Ok(Approval {
            owner: owner.tag(BUYER, &message).ok_or("missing buyer approval")?,
            agent: agent.tag(AGENT, &message).ok_or("missing agent approval")?,
        })
    };

    // Replace an outstanding grant in the same slot. Its old reply cannot
    // authorize this award, even with identical terms and principal.
    owner_turn(host, &owner, grant.clone())?;
    let stale = sign(host)?;
    owner_turn(host, &owner, revoke.clone())?;
    assert!(order.check_reply(host, era, &stale).is_err());
    owner_turn(host, &owner, grant)?;
    assert!(order.check_reply(host, era, &stale).is_err());
    let mut live = sign(host)?;
    live.agent[0] ^= 1;
    assert!(order.check_reply(host, era, &live).is_err());
    live.agent[0] ^= 1;
    live.owner[0] ^= 1;
    assert!(order.check_reply(host, era, &live).is_err());
    live.owner[0] ^= 1;
    assert!(order.check_reply(host, era + 1, &live).is_err());
    let mut other = scope;
    other[0] ^= 1;
    assert!(Purchase::checked(host, plan, terms, other, ceiling, era, tier).is_err());
    assert!(Purchase::checked(host, plan, terms, scope, plan.reserved - 1, era, tier).is_err());
    let mut different = plan.clone();
    different.request.policy[0] ^= 1;
    let other = Purchase::checked(host, &different, terms, scope, ceiling, era, tier)?;
    assert!(other.check_reply(host, era, &live).is_err());
    let alt = if tier == SolanaSecurityTier::Everyday80.tag() {
        SolanaSecurityTier::Standard128
    } else {
        SolanaSecurityTier::Everyday80
    };
    let repriced = Purchase::checked(host, plan, terms, scope, ceiling, era, alt.tag())?;
    assert!(repriced.check_reply(host, era, &live).is_err());

    order.check_reply(host, era, &live)?;
    // Consume all derivations under the dedicated parent before crossing
    // the wallet boundary. This local policy cannot settle or refund funds.
    owner_turn(host, &owner, revoke)?;
    if !host.verify_log() || host.caps().slot(AGENT, AGENT_SLOT).is_some() {
        return Err("reserve grant consumption failed".into());
    }
    assert!(order.check_reply(host, era, &live).is_err());
    println!("Lair buyer.reserve_verified_passes approved {} / {} quote once. Replaced and expired grants refused.",order.reserved,order.ceiling);
    // Export the exact order both local principals approved, only on
    // successful dispatch. The buyer separately pins operator activation.
    let funded = fund(host)?;
    Ok((funded, order.digest))
}

#[cfg(test)]
#[path = "grant_tests.rs"]
mod grant_tests;
