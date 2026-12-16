//! Two fixture operators bid using the same keys pinned for DPW receipts.
use super::*;
#[path = "tender/peer.rs"]
mod peer;
use dreggference_node::{paid_service::REGISTERED, receipt_pq::ReceiptPqKey};
use dreggference_sdk::provider_market::{
    BuyerPolicy, Market, Offer, Plan, Request, Reservation, SignedOffer, WorkerPin,
    RESERVATION_DOMAIN,
};
use dreggference_wire::receipt::sha256;
pub(super) use peer::{credit, pin, signer};

type Word = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const NOW: u64 = 450;

pub(super) struct Tender {
    nonce: Word,
    request: Request,
    roster: Roster,
    bids: [SignedOffer; 2],
    plan: Plan,
    winner: usize,
}

fn fixture_key(i: usize) -> ReceiptPqKey {
    ReceiptPqKey::from_classical_seed(&[46 + i as u8; 57])
}

struct Roster {
    pins: [WorkerPin; 2],
    peers: Option<peer::Peers>,
}

impl Roster {
    fn load() -> Result<Self> {
        let peers = peer::Peers::load()?;
        let pins = [0, 1].map(|i| WorkerPin {
            key_hash: match &peers {
                Some(p) => p.key_hash(i),
                None => fixture_key(i).pk_hash(),
            },
            payee: root(43 + 2 * i as u8),
        });
        Ok(Self { pins, peers })
    }
}

fn policy_digest(remaining: u32) -> Word {
    let policy = format!(
        "R1/Everyday80/ColMaxNorm7/10/greedy/paid{}/remaining{}/group24/one-retry/cap{}/v1",
        (4 - remaining) * 24,
        remaining * 24,
        remaining * 2
    );
    sha256(&[policy.as_bytes()])
}

fn select(
    request: &Request,
    pins: &[WorkerPin; 2],
    bids: &[SignedOffer; 2],
    remaining: u32,
) -> Result<Plan> {
    if !(1..=3).contains(&remaining) {
        return Err("expected one to three unpaid groups".into());
    }
    // Both signed quotes are mandatory. Omission cannot change the award.
    for (bid, pin) in bids.iter().zip(pins) {
        bid.verify(request, *pin, NOW)?;
    }
    let policy = BuyerPolicy {
        ticks: remaining,
        cap: 2 * u64::from(remaining),
        max_price: 2,
        incumbent: None,
        switch_cost: 0,
    };
    let plan = Market::default().award(request, &policy, pins, bids, NOW)?;
    if plan.leases.len() != 1 || plan.leases[0].ticks != remaining || plan.reserved != policy.cap {
        return Err("expected one complete suffix award".into());
    }
    Ok(plan)
}

impl Tender {
    fn request(prefix: &handoff::Prefix, nonce: Word) -> Request {
        let remaining = prefix.remaining;
        // Keep the existing v1 encoding for previously issued two-group awards.
        Request {
            // Commit to the one-use generation, funding pin, nullifier,
            // amount and verified voucher without publishing that preimage.
            id: sha256(&[
                b"bonsai/private-successor/v1",
                &nonce,
                &prefix.leaf,
                &prefix.authority,
                &sha256(&[&prefix.authorized]),
                prefix
                    .tag
                    .as_deref()
                    .unwrap_or("760,6511,314,9338,369/11751")
                    .as_bytes(),
            ]),
            model_plan: REGISTERED,
            policy: policy_digest(remaining),
            buyer: root(42),
            scope: prefix.scope,
            asset: QUOTE,
            deadline: 500,
        }
    }
    pub(super) fn run(prefix: &handoff::Prefix) -> Result<Self> {
        let nonce: Word = draw_os_bytes().map_err(|_| "tender entropy")?;
        let request = Self::request(prefix, nonce);
        let roster = Roster::load()?;
        if let Some(peers) = &roster.peers {
            let bids = [peers.bid(0, &request)?, peers.bid(1, &request)?];
            return Self::from_bids(nonce, request, roster, bids, prefix.remaining);
        }
        let duration = match env::var("DREGG_SUFFIX_SLOTS").as_deref() {
            Err(env::VarError::NotPresent) | Ok("3,1") => [3, 1],
            Ok("1,3") => [1, 3],
            _ => return Err("expected suffix slots 3,1 or 1,3".into()),
        };
        let bid = |i: usize| {
            let signer = fixture_key(i);
            Offer {
                request,
                payee: roster.pins[i].payee,
                unit_price: 2,
                capacity: prefix.remaining,
                ready_at: NOW,
                slots_per_tick: duration[i],
            }
            .sign(*signer.pk(), |m, c| signer.sign_message(m, c))
        };
        let bids = [bid(0)?, bid(1)?];
        Self::from_bids(nonce, request, roster, bids, prefix.remaining)
    }
    fn from_bids(
        nonce: Word,
        request: Request,
        roster: Roster,
        bids: [SignedOffer; 2],
        remaining: u32,
    ) -> Result<Self> {
        let pins = roster.pins;
        let plan = select(&request, &pins, &bids, remaining)?;
        let winner = pins
            .iter()
            .position(|p| p.key_hash == plan.leases[0].key_hash)
            .ok_or("unpinned winner")?;
        Ok(Self {
            nonce,
            request,
            roster,
            bids,
            plan,
            winner,
        })
    }
    pub(super) fn worker(&self) -> u8 {
        43 + 2 * self.winner as u8
    }
    pub(super) fn terms(&self, seed: &Word) -> Result<Terms> {
        Terms::open_registered(
            seed,
            u64::from(self.plan.leases[0].ticks),
            2,
            500,
            self.plan.leases[0].payee,
            self.request.buyer,
        )
        .map_err(|_| "suffix terms".into())
    }
    fn hold<'a>(&self, bid: &'a SignedOffer, terms: Terms, leaf: Word) -> Reservation<'a> {
        Reservation {
            operator: match &self.roster.peers {
                Some(peers) => peers.operator(self.winner),
                None => self.roster.pins[self.winner].key_hash,
            },
            offer: bid,
            terms,
            leaf,
            activate_before: NOW + 1,
        }
    }
    pub(super) fn reserve(&self, dir: &Path, terms: Terms, leaf: Word) -> Result<()> {
        let hold = self.hold(&self.bids[self.winner], terms, leaf);
        let digest = self.plan.reservation_digest(0, &hold, NOW)?;
        let sig = match &self.roster.peers {
            Some(peers) => peers.reserve(self.winner, &self.plan, hold)?,
            None => fixture_key(self.winner)
                .sign_message(&digest, RESERVATION_DOMAIN)
                .ok_or("reservation signature")?,
        };
        self.plan.verify_reservations(&[hold], &[sig], NOW)?;
        let mut f = fs::File::create_new(dir.join("award"))?;
        f.write_all(&self.nonce)?;
        for bid in &self.bids {
            f.write_all(&bid.to_bytes())?;
        }
        f.write_all(&sig)?;
        f.sync_all()?;
        self.check(dir, terms, leaf)?;
        eprintln!(
            "suffix winner={} finish={} award_bytes={} reserved={}",
            self.worker(),
            self.plan.leases[0].finish_by,
            f.metadata()?.len(),
            self.plan.reserved
        );
        Ok(())
    }
    pub(super) fn check(&self, dir: &Path, terms: Terms, leaf: Word) -> Result<()> {
        let saved = Self::read(dir, terms, leaf, |_| self.request)?;
        if self.nonce != saved.nonce || self.bids != saved.bids || self.plan != saved.plan {
            return Err("changed award".into());
        }
        Ok(())
    }

    pub(super) fn audit(
        prefix: &handoff::Prefix,
        dir: &Path,
        terms: Terms,
        leaf: Word,
    ) -> Result<()> {
        let award = Self::read(dir, terms, leaf, |nonce| Self::request(prefix, nonce))?;
        eprintln!(
            "reopened award for worker {} at {} quote",
            award.worker(),
            award.plan.reserved
        );
        Ok(())
    }

    fn read(
        dir: &Path,
        terms: Terms,
        leaf: Word,
        request: impl FnOnce(Word) -> Request,
    ) -> Result<Self> {
        let mut f = fs::File::open(dir.join("award"))?;
        let mut nonce = [0; 32];
        f.read_exact(&mut nonce)?;
        let mut read = || -> Result<SignedOffer> {
            let mut bytes = [0; SignedOffer::LEN];
            f.read_exact(&mut bytes)?;
            Ok(SignedOffer::from_bytes(&bytes)?)
        };
        let bids = [read()?, read()?];
        let mut sig = [0; dreggference_wire::mldsa44::MLDSA44_SIG_LEN];
        f.read_exact(&mut sig)?;
        if f.read(&mut [0])? != 0 {
            return Err("trailing award bytes".into());
        }
        let remaining = u32::try_from(terms.max_ticks)?;
        let saved = Self::from_bids(nonce, request(nonce), Roster::load()?, bids, remaining)?;
        let hold = saved.hold(&saved.bids[saved.winner], terms, leaf);
        saved.plan.verify_reservations(&[hold], &[sig], NOW)?;
        Ok(saved)
    }
}
