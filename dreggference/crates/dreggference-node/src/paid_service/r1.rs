//! R1 grouped-projection grants for the private, ordered D12 workshop host.
//! A hold requires the operator's offer AND acceptance. The trusted buyer
//! controller publishes the terminal payment commitment in a separate step.
//! Neither file asserts funding inclusion or ledger finality. Before exposing
//! an opening, the payout host must check the ordered funding pin, leaf,
//! current history and live operator signature on the payout connection.
use super::REGISTERED;
use dreggference_sdk::{
    dreggfi_router::WalletPublicDescriptor,
    provider_market::{Acceptance, ReservationRequest},
};
use dreggference_wire::{
    pool5::{pool5_scope, POOL5_QUAD_DEPTH},
    pool5_payword::ShieldedPayWordVerifier,
    receipt::sha256,
    tab_voucher::TAB_TICK_WIRE_BYTES,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};

type Word = [u8; 32];
/// The encrypted R1 pilot runs on its own fixed schedule, not on the market's
/// network clock: every pilot order is offered at slot 450 and its channel
/// expires at slot 500.
const NOW: u64 = 450;
pub const PILOT_EXPIRY: u64 = 500;
const MAGIC: &[u8; 8] = b"DRGR1G01";
const FINAL: &[u8] = b"dreggference/encrypted-final/v1";
const MAX_GRANT: usize = ReservationRequest::MAX_LEN + std::mem::size_of::<Acceptance>() + 2048;

/// Capacity is measured in PayWord ticks. The primary reserves five ticks
/// but can deliver only four groups. A suffix reserves exactly its remainder.
pub fn policy(cap: u32) -> Word {
    match cap {
        1..=3 => sha256(&[format!(
            "R1/Everyday80/ColMaxNorm7/10/greedy/paid{}/remaining{}/group24/one-retry/cap{}/v1",
            (4 - cap) * 24,
            cap * 24,
            cap * 2
        )
        .as_bytes()]),
        5 => sha256(&[
            b"R1/Everyday80/ColMaxNorm7/10/greedy/paid0/remaining96/group24/primary/cap10/v1",
        ]),
        _ => [0; 32],
    }
}

pub fn identity(pin: &[u8; 89]) -> Word {
    sha256(&[b"private-suffix-operator/v1", pin])
}

/// The caller supplies the independently pinned Ed448 identity and
/// ML-DSA public-key hash. The key and funded wallet are distinct roles.
pub fn check(r: &ReservationRequest, public: &[u8; 89], sig: &Acceptance) -> Result<(), String> {
    let [lease] = r.plan.leases.as_slice() else {
        return Err("expected one R1 lease".into());
    };
    let cap = lease.ticks;
    let ask = r.offer.offer;
    let q = r.plan.request;
    if !matches!(cap, 1..=3 | 5)
        || public[..57] == [0; 57]
        || public[57..] == [0; 32]
        || r.operator != identity(public)
        || lease.key_hash != public[57..]
        || r.index != 0
        || r.plan.switches != 0
        || q.scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
        || q.asset != [9; 32]
        || q.model_plan != REGISTERED
        || q.policy != policy(cap)
        || q.deadline != PILOT_EXPIRY
        || r.activate_before != NOW + 1
        || ask.capacity != cap
        || ask.unit_price != 2
        || ask.ready_at != NOW
        || !(1..=16).contains(&ask.slots_per_tick)
        || lease.finish_by != NOW + u64::from(cap) * ask.slots_per_tick
        || (cap == 5 && q.id != sha256(&[b"bonsai/private-primary/v1", &r.leaf]))
    {
        return Err("R1 offer, identity, policy or schedule differs".into());
    }
    // SDK validates the signed bid against the full tender and pinned
    // lease, its exact channel terms and the signature over this output.
    r.plan
        .verify_reservations(&[r.reservation()], std::slice::from_ref(sig), NOW)
        .map_err(|e| e.to_string())
}

pub struct Grant {
    pub funding: Word,
    pub index: u32,
    pub nf: Word,
    pub reservation: ReservationRequest,
    pub buyer: WalletPublicDescriptor,
    pub public: [u8; 89],
}

pub fn grant_path(root: &Path, leaf: Word) -> PathBuf {
    root.join(format!("r1-grant-{}", bs58::encode(leaf).into_string()))
}
fn final_path(root: &Path, leaf: Word) -> PathBuf {
    root.join(format!("r1-final-{}", bs58::encode(leaf).into_string()))
}

pub(super) fn read(path: &Path, max: usize) -> Result<Vec<u8>, String> {
    let mut f = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| e.to_string())?;
    let meta = f.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.nlink() != 1 || meta.mode() & 0o077 != 0 || meta.len() > max as u64 {
        return Err("invalid private R1 record".into());
    }
    let mut bytes = vec![0; meta.len() as usize];
    f.read_exact(&mut bytes).map_err(|e| e.to_string())?;
    if f.read(&mut [0]).map_err(|e| e.to_string())? != 0 {
        return Err("R1 record changed".into());
    }
    Ok(bytes)
}

pub(super) fn immutable(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let dir = path.parent().ok_or("missing grant directory")?;
    let mut tmp = tempfile::NamedTempFile::new_in(dir).map_err(|e| e.to_string())?;
    tmp.write_all(bytes)
        .and_then(|_| tmp.as_file().sync_all())
        .map_err(|e| e.to_string())?;
    match tmp.persist_noclobber(path) {
        Ok(_) => (),
        Err(e) if e.error.kind() == std::io::ErrorKind::AlreadyExists => {
            if read(path, bytes.len())? != bytes {
                return Err("conflicting R1 record".into());
            }
        }
        Err(e) => return Err(e.to_string()),
    }
    File::open(dir)
        .and_then(|d| d.sync_all())
        .map_err(|e| e.to_string())
}

fn validate(
    funding: Word,
    index: u32,
    nf: Word,
    r: &ReservationRequest,
    public: &[u8; 89],
    sig: &Acceptance,
    buyer: &WalletPublicDescriptor,
) -> Result<(), String> {
    if funding == [0; 32]
        || nf == [0; 32]
        || index >= 1u32 << (2 * POOL5_QUAD_DEPTH)
        || buyer.owner_root != r.terms.payer_refund_owner_root
    {
        return Err("wrong R1 funding or refund descriptor".into());
    }
    check(r, public, sig)?;
    buyer
        .verify()
        .map_err(|_| "invalid buyer delivery descriptor".to_string())
}

/// Publish before ordering the funding debit. An orphan grants no rights.
/// The host owns the directory and must protect it against rollback.
#[allow(clippy::too_many_arguments)]
pub fn register(
    root: &Path,
    funding: Word,
    index: u32,
    nf: Word,
    r: &ReservationRequest,
    public: &[u8; 89],
    sig: &Acceptance,
    buyer: &WalletPublicDescriptor,
) -> Result<(), String> {
    validate(funding, index, nf, r, public, sig, buyer)?;
    let bytes = [
        MAGIC.as_slice(),
        &[SolanaSecurityTier::Everyday80.tag()],
        &funding,
        &index.to_le_bytes(),
        &nf,
        public,
        sig,
        &buyer.pk_prf,
        &buyer.guardian_policy_root,
        &buyer.owner_root,
        &buyer.dir_id,
        &buyer.ek_1024,
        &r.to_bytes().map_err(|e| e.to_string())?,
    ]
    .concat();
    if bytes.len() > MAX_GRANT {
        return Err("oversized R1 grant".into());
    }
    immutable(&grant_path(root, r.leaf), &bytes)
}

fn take<const N: usize>(data: &mut &[u8]) -> Result<[u8; N], String> {
    let (word, rest) = data.split_first_chunk::<N>().ok_or("short R1 grant")?;
    *data = rest;
    Ok(*word)
}

fn authorized(root: &Path, leaf: Word, wire: &[u8]) -> Result<(Grant, Word), String> {
    if wire.len() != TAB_TICK_WIRE_BYTES {
        return Err("wrong R1 voucher size".into());
    }
    let bytes = read(&grant_path(root, leaf), MAX_GRANT)?;
    let mut data = bytes.as_slice();
    if &take::<8>(&mut data)? != MAGIC
        || take::<1>(&mut data)? != [SolanaSecurityTier::Everyday80.tag()]
    {
        return Err("wrong R1 grant version or tier".into());
    }
    let funding = take(&mut data)?;
    let index = u32::from_le_bytes(take(&mut data)?);
    let nf = take(&mut data)?;
    let public = take(&mut data)?;
    let sig: Acceptance = take(&mut data)?;
    let buyer = WalletPublicDescriptor {
        pk_prf: take(&mut data)?,
        guardian_policy_root: take(&mut data)?,
        owner_root: take(&mut data)?,
        dir_id: take(&mut data)?,
        ek_1024: take(&mut data)?,
    };
    let reservation = ReservationRequest::from_bytes(data).map_err(|e| e.to_string())?;
    if reservation.leaf != leaf || reservation.to_bytes().map_err(|e| e.to_string())? != data {
        return Err("changed R1 channel or reservation".into());
    }
    validate(funding, index, nf, &reservation, &public, &sig, &buyer)?;
    let mut verifier =
        ShieldedPayWordVerifier::new(reservation.terms, reservation.plan.request.scope, 4)
            .map_err(|_| "invalid R1 payment terms")?;
    verifier
        .verify_wire_tick(wire)
        .map_err(|_| "unearned R1 payment")?;
    let pin = sha256(&[FINAL, &sha256(&[&bytes]), wire]);
    Ok((
        Grant {
            funding,
            index,
            nf,
            reservation,
            buyer,
            public,
        },
        pin,
    ))
}

/// Receipt of a cumulative voucher on the exact funded reservation.
/// This is neither a payment authority nor proof of a completed answer.
pub const ACK_DOMAIN: &[u8] = b"dreggference/r1-delivery/v1";
pub fn delivery_digest(r: &ReservationRequest, funding: Word, wire: &[u8]) -> Result<Word, String> {
    if wire.len() != TAB_TICK_WIRE_BYTES {
        return Err("bad receipt frame".into());
    }
    Ok(sha256(&[
        ACK_DOMAIN,
        &funding,
        &sha256(&[&r.to_bytes().map_err(|e| e.to_string())?]),
        wire,
    ]))
}
pub fn check_delivery(
    r: &ReservationRequest,
    funding: Word,
    wire: &[u8],
    ack: &Acceptance,
) -> Result<(), String> {
    let digest = delivery_digest(r, funding, wire)?;
    if !dreggference_wire::mldsa44::mldsa44_verify(
        r.offer.pk(),
        &digest,
        ACK_DOMAIN,
        ack,
    ) {
        return Err("wrong operator delivery receipt".into());
    }
    Ok(())
}

/// Only the trusted controller may seal an agreed cut or completed leg.
/// Require the selected operator to acknowledge precisely that voucher.
pub fn finalize(root: &Path, leaf: Word, wire: &[u8], ack: &Acceptance) -> Result<(), String> {
    let (grant, pin) = authorized(root, leaf, wire)?;
    check_delivery(&grant.reservation, grant.funding, wire, ack)?;
    immutable(&final_path(root, leaf), &[pin.as_slice(), ack].concat())
}
pub fn load(root: &Path, leaf: Word, payment: &[u8]) -> Result<Grant, String> {
    let (grant, pin) = authorized(root, leaf, payment)?;
    let saved = read(
        &final_path(root, leaf),
        32 + std::mem::size_of::<Acceptance>(),
    )?;
    let (digest, ack) = saved.split_at_checked(32).ok_or("short R1 decision")?;
    if digest != pin {
        return Err("R1 voucher differs from terminal authorization".into());
    }
    check_delivery(
        &grant.reservation,
        grant.funding,
        payment,
        ack.try_into().map_err(|_| "short R1 receipt")?,
    )?;
    Ok(grant)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt_pq::ReceiptPqKey;
    use dreggference_sdk::{
        dreggfi_router::DreggFiClientWallet,
        provider_market::{
            BuyerPolicy, Market, Offer, Request, Reservation, WorkerPin, RESERVATION_DOMAIN,
        },
    };
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    fn held(
        cap: u32,
        buyer: Word,
    ) -> (
        ReservationRequest,
        [u8; 89],
        Acceptance,
        ShieldedPayWordPayer,
    ) {
        let key = ReceiptPqKey::from_xi(&[cap as u8; 32]);
        let mut public = [7; 89];
        public[57..].copy_from_slice(&key.pk_hash());
        let scope = pool5_scope(&[1; 32], &[2; 32], &[3; 32]);
        let payee = [6; 32];
        let payer = ShieldedPayWordPayer::new([8; 32], scope, u64::from(cap), 2, 500, payee, buyer)
            .unwrap();
        let terms = *payer.terms();
        let amount = terms.registered_amount().unwrap();
        let leaf = terms
            .channel_note([9; 32], amount, &[2; 32], [3; 24])
            .commitment();
        let request = Request {
            id: if cap == 5 {
                sha256(&[b"bonsai/private-primary/v1", &leaf])
            } else {
                [11; 32]
            },
            model_plan: REGISTERED,
            policy: policy(cap),
            buyer,
            scope,
            asset: [9; 32],
            deadline: 500,
        };
        let bid = Offer {
            request,
            payee,
            unit_price: 2,
            capacity: cap,
            ready_at: NOW,
            slots_per_tick: 2,
        }
        .sign(crate::service_offer::fixture_standing(), *key.pk(), |m, c| key.sign_message(m, c))
        .unwrap();
        let plan = Market::default()
            .award(
                &request,
                &BuyerPolicy {
                    ticks: cap,
                    cap: amount,
                    max_price: 2,
                    incumbent: None,
                    switch_cost: 0,
                },
                &[WorkerPin {
                    key_hash: key.pk_hash(),
                    payee,
                }],
                std::slice::from_ref(&bid),
                NOW,
            )
            .unwrap();
        let r = ReservationRequest::new(
            &plan,
            0,
            Reservation {
                operator: identity(&public),
                offer: &bid,
                terms,
                leaf,
                activate_before: NOW + 1,
            },
        )
        .unwrap();
        let digest = plan.reservation_digest(0, &r.reservation(), NOW).unwrap();
        let sig = key.sign_message(&digest, RESERVATION_DOMAIN).unwrap();
        (r, public, sig, payer)
    }

    #[test]
    fn terminal_operator_grant_refuses_stale_vouchers_and_cross_leg_replay() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let buyer = DreggFiClientWallet::from_webauthn_prf([42; 32], None)
            .unwrap()
            .descriptor();
        let (a, pk, sig, mut payer) = held(5, buyer.owner_root);
        let issue = |funding| register(root, funding, 3, [6; 32], &a, &pk, &sig, &buyer);
        issue([2; 32]).unwrap();
        issue([2; 32]).unwrap();
        assert!(issue([3; 32]).is_err());
        let one = payer.issue_tick(1).unwrap().to_wire_bytes();
        let four = payer.issue_tick(4).unwrap().to_wire_bytes();
        let spare = payer.issue_tick(5).unwrap().to_wire_bytes();
        assert!(load(root, a.leaf, &one).is_err());
        let sign_ack = |cap: u8, r: &ReservationRequest, funding: Word, wire: &[u8]| {
            ReceiptPqKey::from_xi(&[cap; 32])
                .sign_message(&delivery_digest(r, funding, wire).unwrap(), ACK_DOMAIN)
                .unwrap()
        };
        let ack = sign_ack(5, &a, [2; 32], &four);
        assert!(finalize(root, a.leaf, &spare, &ack).is_err());
        assert!(finalize(root, a.leaf, &four, &sign_ack(5, &a, [2; 32], &one)).is_err());
        assert!(finalize(root, a.leaf, &four, &sign_ack(5, &a, [1; 32], &four)).is_err());
        assert!(finalize(root, a.leaf, &four, &sign_ack(1, &a, [2; 32], &four)).is_err());
        finalize(root, a.leaf, &four, &ack).unwrap();
        finalize(root, a.leaf, &four, &ack).unwrap();
        assert!(finalize(root, a.leaf, &one, &ack).is_err());
        assert!(load(root, a.leaf, &one).is_err());
        assert_eq!(load(root, a.leaf, &four).unwrap().public, pk);
        for n in 1..=3 {
            let (r, other, receipt, mut next) = held(n, buyer.owner_root);
            assert!(check(&r, &pk, &receipt).is_err());
            assert!(check(&r, &other, &sig).is_err());
            register(root, [4; 32], 7, [5; 32], &r, &other, &receipt, &buyer).unwrap();
            assert!(finalize(root, r.leaf, &one, &ack).is_err());
            let suffix = next.issue_tick(n).unwrap().to_wire_bytes();
            finalize(
                root,
                r.leaf,
                &suffix,
                &sign_ack(n as u8, &r, [4; 32], &suffix),
            )
            .unwrap();
            let accepted = load(root, r.leaf, &suffix).unwrap();
            assert_eq!(accepted.reservation.terms, r.terms);
            assert!(load(root, a.leaf, &suffix).is_err());
        }
        // A different tier cannot reinterpret the same channel or voucher.
        let path = grant_path(root, a.leaf);
        let mut bytes = std::fs::read(&path).unwrap();
        bytes[MAGIC.len()] = SolanaSecurityTier::Standard128.tag();
        std::fs::write(path, bytes).unwrap();
        assert!(load(root, a.leaf, &four).is_err());
    }
}
