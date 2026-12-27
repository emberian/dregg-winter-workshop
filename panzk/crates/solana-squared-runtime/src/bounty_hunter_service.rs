// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared hunt-bounties`: look for circuits that somebody pays to have cheaper, find a cheaper one, and offer it
//! ([`panzk_zkvm::solana_squared::bounty_hunter`]).
//!
//! [`BountyHunterService::tick`] is one look at a [`Board`]. An offer leaves only in an envelope that the committee opens once its place in the ledger is
//! fixed: a circuit that goes out in the open is anybody's. So a board that gives no ticket for one gets no offer, and the find stays here.
//!
//! Look for public Word64 kernels on `/bounties`, or in `/state` under `contracts` and `brains`.
//! Each has `slbc`, `slrn` (hex), `given`, `reward`, `bounty` and `weights`. Other contracts
//! are passed over. Only a checked offer worth sending needs a ticket from `/ggm/ticket`. It is asked
//! for under a key that is made for that offer alone and signs its envelope: the members' keys of a
//! ticket open every envelope under it, and they are given for the one that the ticket's owner signed.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

use panzk_zkvm::solana_squared::bounty_hunter::{Circuit, Cost, HuntError, Order, Ticket, Upgrade, Weights, check, encode_passes, seal, supercompile_for_bounty, supercompile_slbc_slrn};
use dsig_solana_wire::bridge_vault::Handoff;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketEnvelope, TicketLease, TicketSlab, Vector};
use serde_json::{Value, json};

use crate::book::unhex;
use crate::bounty::{At, Desk, num, text};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact};

/// A circuit that somebody pays to have cheaper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listing {
    pub address: [u8; 32],
    pub slbc: Vec<u8>,
    pub slrn: Vec<u8>,
    /// The public words that are the prompt's: an order may take no other as given.
    pub given: usize,
    pub weights: Weights,
    /// Limits on the submitted order and the circuit together with that order.
    pub max_steps: u64,
    pub max_nodes: u64,
    /// Lamports for each unit of weight saved, and what is there to pay them.
    pub reward: u64,
    pub bounty: u64,
}

impl Listing {
    /// Lean `Setting.prize`.
    pub fn prize(&self, before: u128, after: u128) -> u64 {
        u64::try_from(before.saturating_sub(after).saturating_mul(self.reward.into())).unwrap_or(u64::MAX).min(self.bounty)
    }

    fn read(v: &Value) -> Result<Option<Self>, String> {
        if v["slbc"].is_null() {
            return Ok(None);
        }
        let w = &v["weights"];
        // Kernel contracts always publish both limits. Other issuers can
        // list a program without imposing an additional size limit.
        let limit = |key: &str| {
            if v["kind"] != "kernel" && v.get(key).is_none() { Ok(u64::MAX) } else { num(v, key) }
        };
        Ok(Some(Listing {
            address: decode_hex_exact("a contract's address", text(v, "address")?)?,
            slbc: unhex("a circuit", text(v, "slbc")?)?,
            slrn: unhex("an order", text(v, "slrn")?)?,
            given: usize::try_from(num(v, "given")?).map_err(|e| e.to_string())?,
            weights: Weights { mul: num(w, "mul")?, and: num(w, "and")?, shifted: num(w, "shifted")?, shout: num(w, "shout")? },
            max_steps: limit("maxSteps")?,
            max_nodes: limit("maxNodes")?,
            reward: num(v, "reward")?,
            bounty: num(v, "bounty")?,
        }))
    }
}

/// A place of the committee's schedule, as it is given out.
pub struct Place {
    pub setup: Setup,
    pub epoch: u64,
    pub slab: u32,
    pub index: u32,
    pub threshold: usize,
    pub keys: Vec<Vector>,
    /// The network's instance, and the members' word that the ticket is the key's that asked for it.
    pub vault: [u8; 32],
    pub lease: TicketLease,
}

/// Where bounties are listed and offers handed in.
pub trait Board {
    fn listings(&self) -> Result<Vec<Listing>, String>;
    /// A ticket for whoever asks under the key `owner`, which is its alone by the members' word.
    fn place(&self, owner: &[u8; 32]) -> Result<Place, String>;
    fn hand_in(&self, envelope: &SingleUseTicketEnvelope) -> Result<(), String>;
}

/// What came of a listing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    Offered { address: [u8; 32], before: Cost, after: Cost, prize: u64, bytes: usize },
    /// It is cheaper, and for less than is asked.
    TooLittle { address: [u8; 32], prize: u64 },
    Nothing { address: [u8; 32] },
    /// The circuit is none that the search reads.
    Passed { address: [u8; 32], why: HuntError },
    /// No offer for it could be made or handed in this time. It is looked at again.
    Failed { address: [u8; 32], why: String },
}

pub struct BountyHunterService<B> {
    pub board: B,
    /// Who is paid.
    pub finder: [u8; 32],
    /// The least prize worth an offer.
    pub least: u64,
    /// Listings that were settled one way or the other, by address, circuit and funding up to the threshold.
    seen: BTreeSet<([u8; 32], [u8; 32])>,
}

impl<B: Board> BountyHunterService<B> {
    pub fn new(board: B, finder: [u8; 32], least: u64) -> Self {
        BountyHunterService { board, finder, least, seen: BTreeSet::new() }
    }

    /// Revisit a listing when its circuit or eligibility changes. Failed handoffs remain retryable.
    pub fn tick(&mut self) -> Result<Vec<Found>, String> {
        let mut out = Vec::new();
        let mut live = BTreeSet::new();
        for l in self.board.listings()? {
            if l.bounty == 0 || l.reward == 0 {
                continue;
            }
            let mut h = blake3::Hasher::new();
            h.update(&(l.slbc.len() as u64).to_le_bytes());
            h.update(&l.slbc);
            h.update(&l.slrn);
            let w = l.weights;
            for n in [l.given as u64, w.mul, w.and, w.shifted, w.shout, l.max_steps, l.max_nodes,
                l.reward, l.bounty.min(self.least), self.least] {
                h.update(&n.to_le_bytes());
            }
            h.update(&self.finder);
            let mark = (l.address, *h.finalize().as_bytes());
            live.insert(mark);
            if !self.seen.contains(&mark) {
                // Whoever lists one that no offer gets through for keeps nobody from the others.
                match self.look(&l) {
                    Ok(found) => {
                        out.push(found);
                        self.seen.insert(mark);
                    }
                    Err(why) => out.push(Found::Failed { address: l.address, why }),
                }
            }
        }
        self.seen.retain(|mark| live.contains(mark));
        Ok(out)
    }

    fn look(&self, l: &Listing) -> Result<Found, String> {
        let address = l.address;
        let up = match supercompile_for_bounty(&l.slbc, &l.slrn, &l.weights, l.given, l.max_steps, l.max_nodes) {
            Ok(Some(up)) => up,
            Ok(None) => return Ok(Found::Nothing { address }),
            Err(why) => return Ok(Found::Passed { address, why }),
        };
        let [before, after] = match checked(l, &up, &self.finder) {
            Ok(w) => w,
            Err(why) => return Ok(Found::Passed { address, why }),
        };
        let prize = l.prize(before, after);
        if prize < self.least {
            return Ok(Found::TooLittle { address, prize });
        }
        // The ticket is asked for under a key that is made for this offer and signs its envelope: nothing else is opened under the ticket, whoever gave it.
        let owner = SigningKey::from_bytes(&fresh_secret()?);
        let p = self.board.place(&owner.verifying_key().to_bytes())?;
        let ticket = Ticket { setup: &p.setup, epoch: p.epoch, slab: p.slab, index: p.index, threshold: p.threshold, keys: &p.keys, token: None };
        let seed = fresh_secret()?;
        let envelope = seal(&up, (&l.slbc, &l.slrn), address, self.finder, &l.weights, ticket, &seed).map_err(|e| format!("{e:?}"))?;
        let envelope = envelope.owned_by(p.vault, p.lease, |word| owner.sign(word).to_bytes());
        self.board.hand_in(&envelope)?;
        Ok(Found::Offered { address, before: up.before, after: up.after, prize, bytes: envelope.to_bytes().len() })
    }
}

/// What the bounty will ask, asked here first.
fn checked(l: &Listing, up: &Upgrade, finder: &[u8; 32]) -> Result<[u128; 2], HuntError> {
    let old = (&l.slbc[..], &l.slrn[..]);
    check(old, (&up.slbc, &up.slrn), &up.certificate(old.0, old.1, finder), finder, &l.weights, l.given)
}

/// The ticket that a node answered whoever asked under the key `owner`, for a hunter that has the manifest: its slab `first`, which `/network` names too, and its committee's
/// entry. The slab is the network's, the keys are its members', and as many members as open an envelope say that the ticket is `owner`'s ([`crate::tickets::given`]): without that
/// the node could have given the ticket to another as well, and would read the offer by having the other's envelope opened.
pub(crate) fn parse_ticket_place(network: &Value, told: &Value, first: &TicketSlab, entry: &Handoff, pin: [u8; 32], owner: &[u8; 32]) -> Result<Place, String> {
    if decode_hex_exact::<32>("network.tickets", text(network, "tickets")?)? != pin || first.digest() != pin {
        return Err("the network ticket slab differs from the manifest".into());
    }
    let g = crate::tickets::given(first, entry, told, owner)?;
    Ok(Place { epoch: g.slab.epoch, slab: g.slab.slab_id, index: g.ticket, threshold: g.slab.threshold as usize, setup: g.setup, keys: g.keys, vault: g.vault, lease: g.lease })
}

/// A node of a network.
struct Node(Desk, NetworkManifest);

fn listings(state: &Value) -> Result<Vec<Listing>, String> {
    let mut out = Vec::new();
    let contracts = state.as_array().or_else(|| state["contracts"].as_array()).ok_or("no bounty listings")?;
    let brains = state.get("brains").and_then(Value::as_array).into_iter().flatten();
    for (i, contract) in contracts.iter().chain(brains).enumerate() {
        match Listing::read(contract) {
            Ok(Some(l)) => out.push(l),
            Ok(None) => (),
            Err(e) => eprintln!("skipping bounty listing {i}: {e}"),
        }
    }
    Ok(out)
}

fn discover(get: impl Fn(&str) -> Result<Value, String>) -> Result<Vec<Listing>, String> {
    match get("/bounties").and_then(|v| listings(&v)) {
        Ok(found) => Ok(found),
        Err(_) => listings(&get("/state")?),
    }
}

// A queued envelope has no result yet. A failed or missing opening must
// leave the listing eligible for a fresh ticket on a subsequent tick.
fn opened(receipt: &Value, ticket: u32) -> Result<(), String> {
    if receipt["opened"] != true || num(receipt, "ticket_j")? != u64::from(ticket) {
        return Err(format!("no confirmed opening for ticket {ticket}"));
    }
    Ok(())
}

impl Board for Node {
    fn listings(&self) -> Result<Vec<Listing>, String> {
        discover(|path| self.0.ask(path, None))
    }

    fn place(&self, owner: &[u8; 32]) -> Result<Place, String> {
        let net = self.0.ask("/network", None).map_err(|e| format!("no /network setup for tickets: {e}"))?;
        let v = self.0.ask(&format!("/ggm/ticket?owner={}", hex::encode(owner)), None).map_err(|e| format!("no envelope to be had, and an offer in the open is anybody's: {e}"))?;
        let pin = self.0.tickets.ok_or("the manifest has no ticket slab")?;
        let first = self.1.ticket_slab.as_ref().ok_or("the manifest has no ticket slab")?.slab()?;
        parse_ticket_place(&net, &v, &first, &self.1.handoff()?, pin, owner)
    }

    fn hand_in(&self, envelope: &SingleUseTicketEnvelope) -> Result<(), String> {
        let body = json!({ "kind": "sealed_gg_envelope", "envelope_wire_hex": hex::encode(envelope.to_bytes()) });
        opened(&self.0.ask("/submit", Some(&body))?, envelope.ticket_j)
    }
}

#[derive(Debug, clap::Args)]
pub struct HuntArgs {
    /// A circuit in a file, to make cheaper here: nothing is sent.
    #[arg(long, requires = "slrn", requires = "out", conflicts_with = "network")]
    slbc: Option<PathBuf>,
    /// The order of its words.
    #[arg(long)]
    slrn: Option<PathBuf>,
    /// Where the cheaper circuit goes: `<out>.slbc`, `<out>.slrn`, and the reason as `<out>.passes`, which Lean's `SlabSupercompileCodec.checkUpgrade` reads.
    #[arg(long)]
    out: Option<PathBuf>,
    /// The network whose bounties to look at, and the node to ask.
    #[arg(long, required_unless_present = "slbc")]
    network: Option<PathBuf>,
    #[arg(long)]
    node: Option<String>,
    /// The account that is paid, in hex.
    #[arg(long, required_unless_present = "slbc")]
    finder: Option<String>,
    /// The least prize worth an offer, in lamports.
    #[arg(long, default_value_t = 1)]
    least: u64,
    /// Look again after so many seconds. Without it, once.
    #[arg(long)]
    every: Option<u64>,
}

fn here(slbc: &Path, slrn: &Path, out: &Path) -> Result<(), String> {
    let read = |p: &Path| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()));
    let (c, o, w) = (read(slbc)?, read(slrn)?, Weights::default());
    let Some(up) = supercompile_slbc_slrn(&c, &o, &w).map_err(|e| format!("{e:?}"))? else {
        println!("nothing cheaper was found: {:?}, {} words", Circuit::decode(&c).map_err(|e| format!("{e:?}"))?.cost(), Circuit::decode(&c).map_err(|e| format!("{e:?}"))?.words);
        return Ok(());
    };
    let given = Order::decode(&o).map_err(|e| format!("{e:?}"))?.inputs.len();
    for (ext, b) in [("slbc", &up.slbc), ("slrn", &up.slrn), ("passes", &encode_passes(&up.passes))] {
        let p = out.with_extension(ext);
        std::fs::write(&p, b).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    println!("{:?} -> {:?}, words {} -> {}, weight {} -> {}, {} passes, {given} inputs", up.before, up.after, up.words[0], up.words[1], up.before.weigh(&w), up.after.weigh(&w), up.passes.len());
    Ok(())
}

/// Report every outcome before failing a one-shot hunt. A monitoring
/// process keeps polling, with failed listings still eligible to retry.
fn report(found: Vec<Found>) -> Result<(), String> {
    let mut failed = 0;
    for f in found {
        println!("{f:?}");
        if matches!(f, Found::Failed { .. }) {
            failed += 1;
        }
    }
    if failed > 0 {
        return Err(format!("could not confirm {failed} bounty offer(s)"));
    }
    Ok(())
}

pub fn run(a: HuntArgs) -> Result<(), String> {
    if let (Some(c), Some(o), Some(out)) = (&a.slbc, &a.slrn, &a.out) {
        return here(c, o, out);
    }
    let at = At { network: a.network.ok_or("--network")?, node: a.node };
    let finder = decode_hex_exact("--finder", &a.finder.ok_or("--finder")?)?;
    let manifest = NetworkManifest::load(&at.network)?;
    let mut service = BountyHunterService::new(Node(Desk::new(&at)?, manifest), finder, a.least);
    loop {
        match service.tick().and_then(report) {
            Ok(()) => (),
            Err(e) if a.every.is_some() => eprintln!("{e}"),
            Err(e) => return Err(e),
        }
        let Some(s) = a.every else { return Ok(()) };
        std::thread::sleep(Duration::from_secs(s.max(1)));
    }
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};

    use panzk_zkvm::solana_squared::operator::signed_by;
    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, SealedPayload, SingleUseTicketColumn, TicketName, open_single_use_ticket, verify_all_ticket_columns};

    use super::*;

    /// `x = c * a + c * b` on the words `c a b lo hi lo hi x`: the bytes of its circuit and order. `false` is a bare word, `true` one doubled.
    fn two_products() -> [Vec<u8>; 2] {
        let u = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
        let form = |ts: &[(u32, bool)]| {
            let terms = ts.iter().flat_map(|(w, d)| [&w.to_le_bytes()[..], if *d { &[1, 1] } else { &[0, 0] }].concat());
            [vec![0; 8], u(&[ts.len() as u32]), terms.collect()].concat()
        };
        let bare = |w: u32| form(&[(w, false)]);
        let sum = [form(&[(5, true), (7, true)]), form(&[(3, true), (7, true)]), form(&[(3, true), (5, true), (3, false), (5, false), (7, true), (7, false)])].concat();
        let muls: Vec<u8> = [0, 1, 3, 4, 0, 2, 5, 6].into_iter().flat_map(bare).collect();
        let slbc = [b"SLBC".to_vec(), u(&[1, 8, 4, 1, 2, 0, 0]), u(&[0, 1, 2, 7]), sum, muls].concat();
        let slrn = [b"SLRN".to_vec(), u(&[1, 3, 0, 0, 1, 1, 2, 2, 3, 5, 3, 4, 0, 5, 5, 6, 1, 12, 7, 0])].concat();
        [slbc, slrn]
    }

    /// A bounty and its committee in one place: it opens an envelope with its releases and pays by the rule.
    struct Hall {
        listing: RefCell<Listing>,
        masters: RefCell<Vec<GgmTicketMaster>>,
        next: Cell<u32>,
        open: bool,
        paid: RefCell<Vec<([u8; 32], u64)>>,
    }

    const SEATS: usize = 4;
    const VAULT: [u8; 32] = [0x76; 32];

    impl Hall {
        fn new(open: bool) -> Self {
            let [slbc, slrn] = two_products();
            let listing = Listing { address: [9; 32], slbc, slrn, given: 3, weights: Weights::default(), max_steps: 3, max_nodes: 64, reward: 10, bounty: 100 };
            let masters = (0..SEATS).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
            Hall { listing: listing.into(), masters: RefCell::new(masters), next: Cell::new(0), open, paid: RefCell::default() }
        }
        fn setup() -> Setup {
            Setup::new_single_use([5; 32], SEATS).unwrap()
        }
        /// The members' keys of their seats: three of them say whose a ticket is.
        fn seats() -> Vec<SigningKey> {
            (0..SEATS as u8).map(|i| SigningKey::from_bytes(&[i + 0x31; 32])).collect()
        }
        fn keys(&self, j: u32) -> Vec<Vector> {
            let s = Self::setup();
            let trees: Vec<_> = self.masters.borrow().iter().map(|m| m.build_slab_tree(&s, 0, 8).unwrap()).collect();
            let roots: Vec<_> = trees.iter().map(|t| t.root()).collect();
            verify_all_ticket_columns(&s, 1, 0, j, 8, &roots, &trees.iter().map(|t| t.open_column(j).unwrap()).collect::<Vec<_>>()).unwrap()
        }
    }

    impl Board for &Hall {
        fn listings(&self) -> Result<Vec<Listing>, String> {
            Ok(vec![self.listing.borrow().clone()])
        }
        fn place(&self, owner: &[u8; 32]) -> Result<Place, String> {
            if !self.open {
                return Err("no tickets".into());
            }
            let j = self.next.get();
            let word = TicketName { vault: VAULT, epoch: 1, slab_id: 0, ticket_j: j }.lease_word(owner);
            let lease = TicketLease { owner: *owner, signatures: (0..3).zip(Hall::seats()).map(|(i, k)| (i, k.sign(&word).to_bytes())).collect() };
            Ok(Place { setup: Hall::setup(), epoch: 1, slab: 0, index: j, threshold: 3, keys: self.keys(j), vault: VAULT, lease })
        }
        fn hand_in(&self, e: &SingleUseTicketEnvelope) -> Result<(), String> {
            let (s, j) = (Hall::setup(), e.ticket_j);
            // The committee opens what the owner of the ticket signed, and nothing else.
            let members: Vec<[u8; 32]> = Hall::seats().iter().map(|k| k.verifying_key().to_bytes()).collect();
            if !e.is_owned(VAULT, &members, 3, &signed_by) {
                return Err("an envelope that the owner of its ticket did not sign".into());
            }
            let keys = self.keys(j);
            let releases: Vec<Release> = self.masters.borrow_mut().iter_mut().take(3).map(|m| m.release_and_puncture(&s, 0, j).unwrap().into_release()).collect();
            let (_, open) = open_single_use_ticket(&s, 3, &keys, e, &releases).map_err(|e| format!("{e:?}"))?;
            use panzk_zkvm::solana_squared::bounty::{KernelContract, KernelMove, KernelTerms, Paid};
            let SealedPayload::ZoleanSupercompilerBounty {
                bounty_account, submitter_owner, claimed_wcet_cycles, slbc_bytes, slrn_bytes, ratchet_cert_bytes,
            } = SealedPayload::from_bytes(&open).unwrap() else { return Err("another payload".into()) };
            let mut l = self.listing.borrow_mut();
            assert_eq!(l.address, bounty_account);
            let terms = KernelTerms {
                owner: [1; 32], sponsor: [2; 32], number: 0, given: l.given as u64, weights: l.weights,
                reward: l.reward, max_steps: l.max_steps, max_nodes: l.max_nodes,
            };
            let old = KernelContract { slbc: l.slbc.clone(), slrn: l.slrn.clone(), principal: 500, bounty: l.bounty };
            old.direct(&terms)?;
            let action = KernelMove::Improve {
                slbc: slbc_bytes, slrn: slrn_bytes, certificate: ratchet_cert_bytes, finder: submitter_owner,
            };
            let (new, gain, Paid::Finder(who, prize)) = old.after(&terms, &action)? else { panic!("no finder") };
            new.direct(&terms)?;
            assert_eq!((new.principal, gain), (old.principal, -i128::from(prize)));
            assert_eq!(new.weight(&terms)?, u128::from(claimed_wcet_cycles));
            (l.slbc, l.slrn, l.bounty) = (new.slbc, new.slrn, new.bounty);
            self.paid.borrow_mut().push((who, prize));
            self.next.set(j + 1);
            Ok(())
        }
    }

    #[test]
    fn hunt_bounties_takes_a_prize_once_and_sends_nothing_in_the_open() {
        let hall = Hall::new(true);
        let mut s = BountyHunterService::new(&hall, [7; 32], 10);
        hall.listing.borrow_mut().bounty = 1;
        assert_eq!(s.tick().unwrap(), [Found::TooLittle { address: [9; 32], prize: 1 }]);
        assert!(s.tick().unwrap().is_empty());
        hall.listing.borrow_mut().bounty = 100;
        let Found::Offered { before, after, prize, .. } = s.tick().unwrap().remove(0) else { panic!("no offer") };
        let w = Weights::default();
        assert_eq!(u128::from(prize), (10 * (before.weigh(&w) - after.weigh(&w))).min(100));
        assert_eq!(*hall.paid.borrow(), [([7; 32], prize)]);
        // The cheaper circuit is in force: whoever looks finds nothing more in it.
        hall.listing.borrow_mut().bounty = 100;
        assert_eq!(s.tick().unwrap(), [Found::Nothing { address: [9; 32] }]);
        assert_eq!(s.tick().unwrap(), []);
        assert_eq!(s.seen.len(), 1);
        assert_eq!(BountyHunterService::new(&hall, [8; 32], 1).tick().unwrap(), [Found::Nothing { address: [9; 32] }]);

        let hall = Hall::new(false);
        let failed = BountyHunterService::new(&hall, [7; 32], 1).tick().unwrap();
        assert!(matches!(&failed[..], [Found::Failed { .. }]) && hall.paid.borrow().is_empty());
        assert!(report(failed).is_err());
        assert_eq!(BountyHunterService::new(&hall, [7; 32], 101).tick().unwrap(), [Found::TooLittle { address: [9; 32], prize: 100 }]);
    }

    #[test]
    fn hunter_uses_listing_prices_and_limits_before_taking_a_ticket() {
        let hall = Hall::new(true);
        let [slbc, slrn] = two_products();
        let kernel = json!({
            "kind": "kernel", "address": hex::encode([9; 32]), "slbc": hex::encode(&slbc), "slrn": hex::encode(&slrn),
            "given": "3", "weights": { "mul": "16", "and": "4", "shifted": "1", "shout": "8" },
            "reward": "10", "bounty": "1000", "maxNodes": "64", "maxSteps": "3"
        });
        let mut invalid = kernel.clone();
        invalid["maxSteps"] = json!("unknown");
        let state = json!({ "contracts": [{"circuit": "00"}, invalid, kernel] });
        let mut found = listings(&state).unwrap();
        assert_eq!(found.len(), 1);
        let live = found.pop().unwrap();
        let mut service = BountyHunterService::new(&hall, [7; 32], 100);
        for change in [
            Listing { max_steps: 1, ..live.clone() },
            Listing { max_nodes: 1, ..live.clone() },
            Listing { weights: Weights { mul: 0, ..live.weights }, ..live.clone() },
        ] {
            hall.listing.replace(change);
            assert_eq!(service.tick().unwrap(), [Found::Nothing { address: live.address }]);
        }
        hall.listing.replace(Listing { reward: 1, ..live.clone() });
        assert_eq!(service.tick().unwrap(), [Found::TooLittle { address: live.address, prize: 16 }]);
        assert_eq!(hall.next.get(), 0);
        hall.listing.replace(live);
        assert!(matches!(&service.tick().unwrap()[..], [Found::Offered { prize: 160, .. }]));
        assert_eq!(hall.listing.borrow().bounty, 840);
        assert_eq!(*hall.paid.borrow(), [([7; 32], 160)]);
    }

    #[test]
    fn hunter_discovers_contracts_and_agent_brains_on_either_board() {
        let [slbc, slrn] = two_products();
        let contract = json!({
            "kind": "kernel", "address": hex::encode([1; 32]), "slbc": hex::encode(slbc), "slrn": hex::encode(slrn),
            "given": 3, "weights": { "mul": 16, "and": 4, "shifted": 1, "shout": 8 },
            "reward": 10, "bounty": 100, "maxNodes": 64, "maxSteps": 3
        });
        let mut brain = contract.clone();
        brain["kind"] = json!("brain");
        brain["address"] = json!(hex::encode([2; 32]));
        brain.as_object_mut().unwrap().remove("maxSteps");
        brain.as_object_mut().unwrap().remove("maxNodes");
        let direct = discover(|path| {
            assert_eq!(path, "/bounties");
            Ok(json!([contract, brain]))
        }).unwrap();
        let fallback = discover(|path| match path {
            "/bounties" => Err("no such route".into()),
            "/state" => Ok(json!({ "contracts": [contract], "brains": [brain] })),
            _ => unreachable!(),
        }).unwrap();
        assert_eq!(direct, fallback);
        assert_eq!(direct.iter().map(|l| l.address).collect::<Vec<_>>(), [[1; 32], [2; 32]]);
        assert_eq!(direct[1].max_nodes, u64::MAX);
        assert!(discover(|_| Err("offline".into())).is_err());
    }

    #[test]
    fn hunter_requires_the_opening_of_its_own_ticket() {
        assert!(opened(&json!({"opened": true, "ticket_j": 13}), 13).is_ok());
        assert!(opened(&json!({"opened": false, "ticket_j": 13}), 13).is_err());
        assert!(opened(&json!({"opened": true, "ticket_j": 12}), 13).is_err());
        assert!(opened(&json!({"seq": 13}), 13).is_err());
    }

    /// Two contracts, and the board takes no offer for the first.
    struct Refuses<'a>(&'a Hall, Cell<u32>);

    impl Board for &Refuses<'_> {
        fn listings(&self) -> Result<Vec<Listing>, String> {
            let l = self.0.listing.borrow().clone();
            Ok(vec![Listing { address: [1; 32], ..l.clone() }, l])
        }
        fn place(&self, owner: &[u8; 32]) -> Result<Place, String> {
            self.0.place(owner)
        }
        fn hand_in(&self, e: &SingleUseTicketEnvelope) -> Result<(), String> {
            if self.1.replace(self.1.get() + 1) % 2 == 0 { Err("an envelope that is too long".into()) } else { self.0.hand_in(e) }
        }
    }

    #[test]
    fn a_contract_that_no_offer_gets_through_for_hides_no_other() {
        let hall = Hall::new(true);
        let board = Refuses(&hall, Cell::new(0));
        let found = BountyHunterService::new(&board, [7; 32], 1).tick().unwrap();
        assert!(matches!(&found[..], [Found::Failed { address: [1, ..], .. }, Found::Offered { address: [9, ..], .. }]), "{found:?}");
        assert_eq!(hall.paid.borrow().len(), 1);
    }

    /// What a node answers at `/ggm/ticket` ([`crate::tickets::Tickets::told_to`]), as the hunter takes it: the slab that `/network` and the manifest name, every key by its path to its
    /// member's root, and the members' word that the ticket is the hunter's key's. What it seals and signs under it the members open; a ticket without that word, or with it for another
    /// key, it seals nothing under.
    #[test]
    fn parse_ticket_place_verifies_real_tickets_told_json_and_rejects_tampering() {
        use std::collections::BTreeSet;
        use crate::tickets::{Keys, Opening, Tickets, keygen};

        let dir = tempfile::tempdir().unwrap();
        let made = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
            max_seqs: 1,
            max_rounds: 1,
            ticket_bits: 0,
            tickets: 0,
            pool: false,
            ..crate::cli::KeygenOptions::new(dir.path().join("n"))
        })
        .unwrap();
        let mut manifest = made.manifest;
        let roster = manifest.handoff().unwrap();
        let seats: Vec<SigningKey> = (0..4).map(|i| crate::config::load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        assert_eq!(manifest.member_pubkeys().unwrap(), seats.iter().map(|k| k.verifying_key().to_bytes()).collect::<Vec<_>>());
        let secrets = [[1; 32], [2; 32], [3; 32], [4; 32]];
        let cfg = keygen(&roster, &[], &secrets, [0x99; 32], 8).unwrap();
        let slab = cfg.slab().unwrap();
        let pin = slab.digest();
        let network_json = json!({ "tickets": hex::encode(pin) });
        manifest.ticket_slab = Some(cfg);
        let tickets = Tickets::of(&manifest).unwrap().unwrap();
        let at = (crate::tickets::SLAB, 2);
        let mut member_keys: Vec<Keys> = (0u32..4).zip(&secrets).map(|(i, s)| Keys::open(&tickets, &roster, i, s, &BTreeSet::new()).unwrap()).collect();
        let cols: Vec<SingleUseTicketColumn> = member_keys.iter().map(|k| k.column(at).unwrap()).collect();
        let owner = SigningKey::from_bytes(&[0x0e; 32]);
        let key = owner.verifying_key().to_bytes();
        let signatures: Vec<_> = (0u32..3).map(|i| (i, member_keys[i as usize].give_to(&tickets, &seats[i as usize], at, key, || Ok(())).unwrap())).collect();
        let lease = TicketLease { owner: key, signatures };
        let told = tickets.told_to(at, &cols, &[], &lease).unwrap();
        let parse = |told: &Value, pin: [u8; 32], owner: &[u8; 32]| parse_ticket_place(&network_json, told, &slab, &roster, pin, owner).map(|p| (p.epoch, p.slab, p.index, p.threshold, p.keys.len()));

        // What the node answers is taken, sealed under, signed and opened.
        let place = parse_ticket_place(&network_json, &told, &slab, &roster, pin, &key).unwrap();
        assert_eq!((place.epoch, place.slab, place.index, place.threshold, place.keys.len(), place.vault), (roster.epoch, 0, 2, 3, 4, roster.instance));
        let [slbc, slrn] = two_products();
        let weights = Weights::default();
        let up = supercompile_slbc_slrn(&slbc, &slrn, &weights).unwrap().unwrap();
        let t = Ticket { setup: &place.setup, epoch: place.epoch, slab: place.slab, index: place.index, threshold: place.threshold, keys: &place.keys, token: None };
        let bare = seal(&up, (&slbc, &slrn), [0xaa; 32], [0xbb; 32], &weights, t, &[0x44; 32]).unwrap();
        let env = bare.clone().owned_by(place.vault, place.lease.clone(), |w| owner.sign(w).to_bytes());
        assert!(tickets.owned(&env) && !tickets.owned(&bare));
        let releases: Vec<Release> = member_keys[..3].iter_mut().flat_map(|k| k.give(&tickets, &[at]).unwrap()).collect();
        let open = tickets.open(&env, &Opening { columns: cols, releases }).unwrap().unwrap();
        let SealedPayload::ZoleanSupercompilerBounty { submitter_owner, slbc_bytes, slrn_bytes, ratchet_cert_bytes, .. } = SealedPayload::from_bytes(&open).unwrap() else {
            panic!("expected ZoleanSupercompilerBounty");
        };
        assert_eq!(submitter_owner, [0xbb; 32]);
        assert!(check((&slbc, &slrn), (&slbc_bytes, &slrn_bytes), &ratchet_cert_bytes, &submitter_owner, &weights, 3).is_ok());

        // A key or a path that is not the member's, a root that the manifest does not have, or another slab than `/network` names.
        for at in ["key", "path"] {
            let mut bent = told.clone();
            let was = bent["columns"][0][at].as_str().unwrap().to_string();
            bent["columns"][0][at] = Value::String(format!("{:02x}{}", u8::from_str_radix(&was[..2], 16).unwrap() ^ 0xff, &was[2..]));
            assert!(parse(&bent, pin, &key).unwrap_err().contains("not the members' keys"), "{at}");
        }
        let mut bad_root = told.clone();
        bad_root["slab"]["roots"][0] = Value::String(hex::encode([0xffu8; 32]));
        assert!(parse(&bad_root, pin, &key).unwrap_err().contains("another first slab"));
        assert!(parse(&told, [0x11; 32], &key).unwrap_err().contains("manifest"));

        // The members' word that the ticket is another key's, two members' word, or the word of others than the committee: the hunter seals nothing.
        let other = SigningKey::from_bytes(&[0x0f; 32]).verifying_key().to_bytes();
        assert!(parse(&told, pin, &other).unwrap_err().contains("fewer members"));
        let mut two = told.clone();
        two["lease"]["signatures"].as_array_mut().unwrap().pop();
        assert!(parse(&two, pin, &key).unwrap_err().contains("fewer members"));
        let mut others = told.clone();
        others["lease"]["members"][3] = json!(hex::encode(other));
        assert!(parse(&others, pin, &key).unwrap_err().contains("others than the committee"));
        let mut none = told.clone();
        none.as_object_mut().unwrap().remove("lease");
        assert!(parse(&none, pin, &key).is_err() && parse(&tickets.told(at, &[], &[]).unwrap(), pin, &key).is_err());
    }
}
