//! The buyer's one-order authority. The command line is the local issuer.
//! Its signing key is discarded before a hold. Recovery can replay its signed
//! Bushel turns but cannot use the tender key to expand the mandate.
mod anchor;
pub(super) mod circulation;
mod debit;
mod grant;
pub(super) fn book_id() -> Result<[u8; 32]> {
    Ok(debit::book_id()?)
}

use super::{
    access, close, directory, quotes, sha256, workshop, AnchorPortalHost, PurchaseRequest,
    ReceiptPqKey, ReservationRequest, Result,
};
use dreggference_node::paid_service::FundingSummary;
use dreggference_sdk::provider_market::{Acceptance, MAX_BIDDERS};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

type Word = [u8; 32];
const LIMIT: usize = 512 << 10;

#[derive(Serialize, Deserialize)]
struct Mandate {
    owner: Vec<u8>,
    max_price: u64,
    routes: Vec<Word>,
    turns: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
struct Evidence {
    mandate: Mandate,
    nonce: Word,
    proof: Vec<u8>,
    exercise: Vec<u8>,
}

pub(super) struct Pending {
    mandate: Mandate,
    home: grant::Home,
    agent: ReceiptPqKey,
    domain: Word,
    cap: u64,
}

pub(super) struct Admission {
    pub home: grant::Home,
    pub portal: AnchorPortalHost,
    pub constraint: [u8; 50],
    pub pin: Word,
    pub funding: dreggference_sdk::dreggfi_router::local_market::FundingAward,
}

fn route(socket: Option<&Path>, key: Word, payee: Word) -> Word {
    sha256(&[
        b"market/route/v1",
        &key,
        &payee,
        socket.map_or(&[][..], |p| p.as_os_str().as_encoded_bytes()),
    ])
}

/// The route of an operator a registry roster lists: its receipt key, its Solana key and where
/// it is reached. Its payee is the one its bid names, taken only when the registry accepts the
/// bid ([`directory::check_registered`]).
fn registered_route(socket: &Path, key: Word, operator: Word) -> Word {
    sha256(&[
        b"market/route/registered/v1",
        &key,
        &operator,
        socket.as_os_str().as_encoded_bytes(),
    ])
}

fn domain(
    request: &PurchaseRequest,
    tender: Word,
    max_price: u64,
    routes: &[Word],
) -> Result<Word> {
    // The price and worker in the mutable request are replaced by the bid.
    // The signed policy instead carries the original effective price ceiling
    // and all acceptable (route, operator key, payout owner) triples.
    let policy = quotes::policy(request.max_ticks, max_price, request.budget)?;
    if max_price != policy.max_price || routes.is_empty() || routes.len() > MAX_BIDDERS {
        return Err("invalid buyer price or route policy".into());
    }
    Ok(sha256(&[
        b"dreggference/market/mandate/v1",
        &debit::book_id()?,
        &quotes::request(
            tender,
            super::registration()?.plan,
            request.buyer,
            request.expiry_slot,
        )
        .to_bytes(),
        &bincode::serialize(&(
            &request.prompt,
            request.temperature_q16,
            request.steps,
            request.max_ticks,
            request.budget,
            max_price,
            request.expiry_slot,
            request.scope,
            request.asset,
            routes,
        ))?,
    ]))
}

impl Pending {
    pub fn issue(
        key: &access::PendingKey,
        request: &PurchaseRequest,
        roster: Option<&Path>,
    ) -> Result<Self> {
        let routes = if let Some(path) = roster {
            let selected = quotes::operator_pin()?;
            directory::roster(super::net(), path)?
                .into_iter()
                .filter(|(_, pin)| selected.is_none_or(|id| id == pin.key_hash()))
                .map(|(path, pin)| match pin {
                    directory::Pin::Pinned(pin) => route(Some(&path), pin.key_hash, pin.payee),
                    directory::Pin::Registered { operator, key_hash } => {
                        registered_route(&path, key_hash, operator)
                    }
                })
                .collect::<Vec<_>>()
        } else {
            vec![route(
                None,
                ReceiptPqKey::from_xi(&[61; 32]).pk_hash(),
                request.worker,
            )]
        };
        if routes.is_empty() {
            return Err("no eligible bid matches the selected operator and payout".into());
        }
        let agent = key.delegate();
        let policy = quotes::policy(request.max_ticks, request.unit_price, request.budget)?;
        let domain = domain(request, key.id(), policy.max_price, &routes)?;
        let turns = grant::issue(domain, &key.owner, &agent, policy.cap)?;
        let home = grant::open(domain, key.owner.pk(), &agent, policy.cap, &turns)?;
        let mandate = Mandate {
            owner: key.owner.pk().to_vec(),
            max_price: policy.max_price,
            routes,
            turns,
        };
        Ok(Self {
            mandate,
            home,
            agent,
            domain,
            cap: policy.cap,
        })
    }

    pub fn check(
        &self,
        request: &PurchaseRequest,
        r: &ReservationRequest,
        socket: Option<&Path>,
    ) -> Result<u64> {
        directory::check_selection(super::net(), r)?;
        let pinned = self
            .mandate
            .routes
            .contains(&route(socket, r.operator, r.terms.payee_owner_root));
        let registered = !pinned
            && socket.is_some_and(|socket| {
                self.mandate.routes.contains(&registered_route(
                    socket,
                    r.operator,
                    r.offer.signed.offer.operator,
                ))
            });
        if registered {
            directory::check_registered(super::net(), &r.offer)?;
        }
        let policy = quotes::policy(request.max_ticks, self.mandate.max_price, request.budget)?;
        r.plan.check_budget(&policy)?;
        let amount = request.reservation()?;
        let tender = r.plan.request;
        if tender
            != quotes::request(
                tender.id,
                super::registration()?.plan,
                request.buyer,
                request.expiry_slot,
            )
            || !(pinned || registered)
            || self.domain
                != domain(
                    request,
                    tender.id,
                    self.mandate.max_price,
                    &self.mandate.routes,
                )?
            || r.plan.reserved != amount
            || r.terms.registered_amount().map_err(|e| format!("{e:?}"))? != amount
            || r.terms.max_ticks != u64::from(request.max_ticks)
            || r.terms.unit_price != request.unit_price
            || r.terms.payee_owner_root != request.worker
            || r.terms.payer_refund_owner_root != request.buyer
            || r.terms.expiry_slot != request.expiry_slot
            || policy.cap != self.cap
        {
            return Err("reservation outside buyer mandate".into());
        }
        grant::check(&self.home, amount)?;
        Ok(amount)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn admit(
        self,
        dir: &Path,
        request: &PurchaseRequest,
        r: &ReservationRequest,
        socket: Option<&Path>,
        accepted: &Acceptance,
        approval: &FundingSummary,
        recovered: super::escrow::Proceeds,
    ) -> Result<(Admission, u64)> {
        if approval.scope != request.scope
            || approval.asset != request.asset
            || approval.terms != r.terms
            || approval.amount != request.reservation()?
            || approval.model != super::registration()?.commitment
        {
            return Err("buyer approval does not describe selected reservation".into());
        }
        self.finish(
            dir,
            request,
            r,
            socket,
            accepted,
            approval.nonce,
            recovered.amount(),
            None,
        )
    }

    /// [`Self::admit`] on a Pool5 network: the buyer funds the channel from
    /// its own account, whose `balance` the debit draws on.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_balance(
        self,
        dir: &Path,
        request: &PurchaseRequest,
        r: &ReservationRequest,
        socket: Option<&Path>,
        accepted: &Acceptance,
        approval: &FundingSummary,
        balance: u64,
    ) -> Result<(Admission, u64)> {
        if super::pool5::deployment().is_none() {
            return Err("only a Pool5 network funds a channel from the buyer's account".into());
        }
        if approval.scope != request.scope
            || approval.asset != request.asset
            || approval.terms != r.terms
            || approval.amount != request.reservation()?
            || approval.model != super::registration()?.commitment
        {
            return Err("buyer approval does not describe selected reservation".into());
        }
        self.finish(dir, request, r, socket, accepted, approval.nonce, balance, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn finish(
        mut self,
        dir: &Path,
        request: &PurchaseRequest,
        r: &ReservationRequest,
        socket: Option<&Path>,
        accepted: &Acceptance,
        nonce: Word,
        recovered: u64,
        saved: Option<(Vec<u8>, Vec<u8>, Word)>,
    ) -> Result<(Admission, u64)> {
        let amount = self.check(request, r, socket)?;
        // The acceptance is rechecked from the reservation's own bytes: this
        // also runs when an order is reopened after its activation window.
        let schedule = super::net().schedule;
        r.plan.verify_reservations(
            &[r.reservation()],
            &[*accepted],
            schedule.accepted_at(r.offer.offer.ready_at),
        )?;
        // On a Pool5 network the buyer spends its own account and the chain
        // orders its deposit, so the award is published in the order itself.
        let chain = super::pool5::deployment().is_some();
        if !chain && recovered != workshop::EXPECTED_PROCEEDS {
            return Err("unexpected recovered quote".into());
        }
        let award = sha256(&[
            b"market/reserve/v1",
            &self.domain,
            &nonce,
            &sha256(&[&r.to_bytes()?]),
            &sha256(&[accepted]),
            &recovered.to_le_bytes(),
        ]);
        let mode = match &saved {
            Some((_, _, pin)) => anchor::Mode::Recover(*pin),
            None if socket.is_some() && !chain => anchor::Mode::Prepare,
            None => anchor::Mode::Isolated,
        };
        let (proof, sig) = match saved {
            None => (debit::prove(award, recovered, self.cap, amount)?, None),
            Some((proof, sig, _)) => (proof, Some(sig)),
        };
        let change = debit::verify(award, recovered, self.cap, amount, &proof)?;
        let exercise = grant::consume(&mut self.home, &self.agent, amount, award, sig.as_deref())?;
        let winner = sha256(&[
            b"market/winner/v1",
            &award,
            &sha256(&[&exercise]),
            &change.to_le_bytes(),
        ]);
        let bytes = bincode::serialize(&Evidence {
            mandate: self.mandate,
            nonce,
            proof,
            exercise,
        })?;
        if bytes.len() > LIMIT {
            return Err("oversized Bushel reserve evidence".into());
        }
        let pin = sha256(&[&bytes]);
        let root = match socket {
            Some(_) if !chain => PathBuf::from(
                std::env::var_os("DREGG_MARKET_ROOT").ok_or("missing market directory")?,
            ),
            _ => dir.to_owned(),
        };
        if !matches!(mode, anchor::Mode::Recover(_)) {
            close::retain(dir, "reserve.bin", &bytes)?;
        }
        // The order's authority starts at the slot the tender was written,
        // which a reopened order recovers from its signed expiry.
        let (portal, constraint, funding) = anchor::dispatch(
            &mut self.home,
            &self.agent,
            self.domain,
            winner,
            &root,
            mode,
            schedule.tender_slot(request.expiry_slot)?,
        )?;
        Ok((
            Admission {
                home: self.home,
                portal,
                constraint,
                funding,
                pin,
            },
            change,
        ))
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn reopen(
    dir: &Path,
    request: &PurchaseRequest,
    r: &ReservationRequest,
    socket: &Path,
    accepted: &Acceptance,
    recovered: u64,
    pin: Word,
    funded_pin: Word,
    pending_nonce: Option<Word>,
) -> Result<Admission> {
    let bytes = close::read(&dir.join("reserve.bin"), LIMIT)?;
    if sha256(&[&bytes]) != pin {
        return Err("buyer reserve evidence changed".into());
    }
    let Evidence {
        mandate,
        nonce,
        proof,
        exercise,
    } = bincode::deserialize(&bytes)?;
    let tender = r.plan.request.id;
    let (agent, owner) = access::signer(dir, tender)?;
    if sha256(&[&mandate.owner]) != owner || pending_nonce.is_some_and(|n| n != nonce) {
        return Err("wrong authority or pending approval".into());
    }
    let domain = domain(request, tender, mandate.max_price, &mandate.routes)?;
    let cap = quotes::policy(request.max_ticks, mandate.max_price, request.budget)?.cap;
    let home = grant::open(
        domain,
        mandate.owner.as_slice().try_into()?,
        &agent,
        cap,
        &mandate.turns,
    )?;
    let pending = Pending {
        mandate,
        home,
        agent,
        domain,
        cap,
    };
    let (admission, _) = pending.finish(
        dir,
        request,
        r,
        Some(socket),
        accepted,
        nonce,
        recovered,
        Some((proof, exercise, funded_pin)),
    )?;
    if admission.pin != pin {
        return Err("non-canonical buyer reserve evidence".into());
    }
    Ok(admission)
}

/// Exercise the inner policy as well as the outer pinned checkpoint.
/// Supply a completed check-market-node admission or payout directory.
#[test]
#[ignore = "requires DREGG_NETWORK_RUN, DREGG_MARKET_ROOT and DREGG_BUYER_HEAD"]
fn original_grant_rejects_repriced_or_substituted_order() -> Result<()> {
    use super::recovery::Order;
    let dir = PathBuf::from(std::env::var_os("DREGG_NETWORK_RUN").unwrap()).join("host/order");
    let order: Order = serde_json::from_slice(&close::read(&dir.join("order.json"), 256 << 10)?)?;
    let r = ReservationRequest::from_bytes(&order.reservation)?;
    let accepted: Acceptance = order.acceptance.as_slice().try_into()?;
    let mut request = PurchaseRequest {
        prompt: order.prompt,
        temperature_q16: order.temperature,
        steps: order.steps,
        max_ticks: r.terms.max_ticks.try_into()?,
        unit_price: r.terms.unit_price,
        budget: order.budget,
        expiry_slot: r.terms.expiry_slot,
        scope: r.plan.request.scope,
        asset: r.plan.request.asset,
        buyer: r.terms.payer_refund_owner_root,
        worker: r.terms.payee_owner_root,
    };
    let check = |req: &PurchaseRequest, pin, socket: &Path| {
        reopen(
            &dir,
            req,
            &r,
            socket,
            &accepted,
            order.recovered,
            pin,
            order.funded_pin,
            None,
        )
    };
    let original = check(&request, order.mandate_pin, &order.socket)?;
    let capacity = request.reservation()?;
    assert!(grant::check(&original.home, capacity).is_err());
    request.prompt[0] ^= 1;
    assert!(check(&request, order.mandate_pin, &order.socket).is_err());
    request.prompt[0] ^= 1;
    request.budget += 1;
    assert!(check(&request, order.mandate_pin, &order.socket).is_err());
    request.budget -= 1;
    assert!(check(&request, order.mandate_pin, Path::new("another-route")).is_err());

    // Even with a freshly computed file pin a substituted issuer, debit or
    // exercise cannot pass the inner replay. Only the scratch copy is edited.
    let raw = close::read(&dir.join("reserve.bin"), LIMIT)?;
    for change in 0..3 {
        let temp = tempfile::tempdir()?;
        let mut e: Evidence = bincode::deserialize(&raw)?;
        match change {
            0 => e.mandate.owner[0] ^= 1,
            1 => e.proof[0] ^= 1,
            _ => e.exercise[0] ^= 1,
        }
        let changed = bincode::serialize(&e)?;
        close::retain(temp.path(), "reserve.bin", &changed)?;
        let err = reopen(
            temp.path(),
            &request,
            &r,
            &order.socket,
            &accepted,
            order.recovered,
            sha256(&[&changed]),
            order.funded_pin,
            None,
        )
        .err()
        .ok_or("accepted changed authorization")?
        .to_string();
        let expected = ["wrong authority", "debit", "award"];
        assert!(err.contains(expected[change]), "unexpected refusal: {err}");
    }
    let cold = check(&request, order.mandate_pin, &order.socket)?;
    assert_eq!(cold.constraint, original.constraint);
    assert_eq!(
        cold.portal.current_read_roots(),
        original.portal.current_read_roots()
    );
    Ok(())
}
