// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared hunt-bounties`: look for circuits that somebody pays to have cheaper, find a cheaper one, and offer it
//! ([`panzk_zkvm::solana_squared::bounty_hunter`]).
//!
//! [`BountyHunterService::tick`] is one look at a [`Board`]. An offer leaves only in an envelope that the committee opens once its place in the ledger is
//! fixed: a circuit that goes out in the open is anybody's. So a board that gives no ticket for one gets no offer, and the find stays here.
//!
//! Look for public Word64 kernels on `/bounties`, or in `/state` under `contracts` and `brains`.
//! Each has `slbc`, `slrn` (hex), `given`, `reward`, `bounty` and `weights`. Other contracts
//! are passed over. Only a checked offer worth sending needs a ticket from `/ggm/ticket`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

use panzk_zkvm::solana_squared::bounty_hunter::{Circuit, Cost, HuntError, Order, Ticket, Upgrade, Weights, check, encode_passes, seal, supercompile_for_bounty, supercompile_slbc_slrn};
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketColumn, SingleUseTicketEnvelope, TicketSlab, Vector, verify_all_ticket_columns};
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
}

/// Where bounties are listed and offers handed in.
pub trait Board {
    fn listings(&self) -> Result<Vec<Listing>, String>;
    fn place(&self) -> Result<Place, String>;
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
        let p = self.board.place()?;
        let ticket = Ticket { setup: &p.setup, epoch: p.epoch, slab: p.slab, index: p.index, threshold: p.threshold, keys: &p.keys, token: None };
        let seed = fresh_secret()?;
        let envelope = seal(&up, (&l.slbc, &l.slrn), address, self.finder, &l.weights, ticket, &seed).map_err(|e| format!("{e:?}"))?;
        self.board.hand_in(&envelope)?;
        Ok(Found::Offered { address, before: up.before, after: up.after, prize, bytes: envelope.to_bytes().len() })
    }
}

/// What the bounty will ask, asked here first.
fn checked(l: &Listing, up: &Upgrade, finder: &[u8; 32]) -> Result<[u128; 2], HuntError> {
    let old = (&l.slbc[..], &l.slrn[..]);
    check(old, (&up.slbc, &up.slrn), &up.certificate(old.0, old.1, finder), finder, &l.weights, l.given)
}

/// Parse the live `/ggm/ticket` response (`crate::tickets::Tickets::told`) against the pinned
/// `/network` `"tickets"` slab digest (and optional manifest pin), verifying every committee
/// member's Merkle column proof via [`verify_all_ticket_columns`].
pub(crate) fn parse_ticket_place(network: &Value, told: &Value, manifest_pin: Option<[u8; 32]>) -> Result<Place, String> {
    let net_pin: [u8; 32] = decode_hex_exact("network.tickets", text(network, "tickets")?)?;
    if let Some(expected) = manifest_pin
        && expected != net_pin
    {
        return Err("the node's /network ticket slab digest does not match the manifest".into());
    }
    let slab_v = &told["slab"];
    if !slab_v.is_object() {
        return Err("no slab in /ggm/ticket response".into());
    }
    let roots_arr = slab_v["roots"].as_array().ok_or("no slab.roots in /ggm/ticket response")?;
    let roots: Vec<[u8; 32]> = roots_arr
        .iter()
        .map(|r| decode_hex_exact("slab.roots", r.as_str().ok_or("non-string root")?))
        .collect::<Result<_, _>>()?;
    let slab = TicketSlab {
        seed: decode_hex_exact("slab.seed", text(slab_v, "seed")?)?,
        epoch: num(slab_v, "epoch")?,
        slab_id: u32::try_from(num(slab_v, "slab")?).map_err(|e| e.to_string())?,
        tickets: u32::try_from(num(slab_v, "tickets")?).map_err(|e| e.to_string())?,
        threshold: u32::try_from(num(slab_v, "threshold")?).map_err(|e| e.to_string())?,
        roots,
    };
    if slab.digest() != net_pin {
        return Err("ticket slab does not match /network pinned digest".into());
    }
    place_from_slab(slab, told)
}

fn place_from_slab(slab: TicketSlab, told: &Value) -> Result<Place, String> {
    let ticket = u32::try_from(num(told, "ticket")?).map_err(|e| e.to_string())?;
    let cols_arr = told["columns"].as_array().ok_or("no columns in /ggm/ticket response")?;
    let columns: Vec<SingleUseTicketColumn> = cols_arr
        .iter()
        .map(|c| {
            let member = usize::try_from(num(c, "member")?).map_err(|e| e.to_string())?;
            let u_bytes = unhex("column.key", text(c, "key")?)?;
            let path_bytes = unhex("column.path", text(c, "path")?)?;
            let (path, rest) = path_bytes.as_chunks::<32>();
            if !rest.is_empty() {
                return Err("column.path length is not a multiple of 32 bytes".into());
            }
            Ok(SingleUseTicketColumn { member, slab_id: slab.slab_id, ticket_j: ticket, u_bytes, path: path.to_vec() })
        })
        .collect::<Result<_, String>>()?;
    let setup = Setup::new_single_use(slab.seed, slab.roots.len()).map_err(|e| format!("a ticket's committee: {e:?}"))?;
    let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, ticket, slab.tickets, &slab.roots, &columns)
        .map_err(|e| format!("ticket column verification failed: {e:?}"))?;
    Ok(Place {
        setup,
        epoch: slab.epoch,
        slab: slab.slab_id,
        index: ticket,
        threshold: slab.threshold as usize,
        keys,
    })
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

    fn place(&self) -> Result<Place, String> {
        let net = self.0.ask("/network", None).map_err(|e| format!("no /network setup for tickets: {e}"))?;
        let v = self.0.ask("/ggm/ticket", None).map_err(|e| format!("no envelope to be had, and an offer in the open is anybody's: {e}"))?;
        let pin = self.0.tickets.ok_or("the manifest has no ticket slab")?;
        if num(&v["slab"], "slab")? == u64::from(crate::tickets::SLAB) {
            return parse_ticket_place(&net, &v, Some(pin));
        }
        let first = self.1.ticket_slab.as_ref().ok_or("the manifest has no ticket slab")?.slab()?;
        if decode_hex_exact::<32>("network.tickets", text(&net, "tickets")?)? != pin || first.digest() != pin {
            return Err("the network ticket slab differs from the manifest".into());
        }
        let entry = self.1.handoff()?;
        let slab = crate::tickets::told_slab(&first, &entry, &v)?;
        place_from_slab(slab, &v)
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

    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, SealedPayload, open_single_use_ticket, verify_all_ticket_columns};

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
        fn place(&self) -> Result<Place, String> {
            if !self.open {
                return Err("no tickets".into());
            }
            let j = self.next.get();
            Ok(Place { setup: Hall::setup(), epoch: 1, slab: 0, index: j, threshold: 3, keys: self.keys(j) })
        }
        fn hand_in(&self, e: &SingleUseTicketEnvelope) -> Result<(), String> {
            let (s, j) = (Hall::setup(), e.ticket_j);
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
        fn place(&self) -> Result<Place, String> {
            self.0.place()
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

    /// Integration check against the actual `crate::tickets::Tickets::told` `/ggm/ticket` JSON wire
    /// format and `/network` `"tickets"` slab digest pin, verifying Merkle column proofs end-to-end.
    #[test]
    fn parse_ticket_place_verifies_real_tickets_told_json_and_rejects_tampering() {
        use std::collections::BTreeSet;
        use crate::tickets::{Keys, Opening, Tickets, keygen};

        let dir = tempfile::tempdir().unwrap();
        let mut manifest = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
            max_seqs: 1,
            max_rounds: 1,
            ticket_bits: 0,
            tickets: 0,
            pool: false,
            ..crate::cli::KeygenOptions::new(dir.path().join("n"))
        })
        .unwrap()
        .manifest;
        let roster = manifest.handoff().unwrap();
        let secrets = [[1; 32], [2; 32], [3; 32], [4; 32]];
        let cfg = keygen(&roster, &secrets, [0x99; 32], 8).unwrap();
        let slab = cfg.slab().unwrap();
        let pin = slab.digest();
        let network_json = json!({ "tickets": hex::encode(pin) });
        manifest.ticket_slab = Some(cfg);
        let tickets = Tickets::of(&manifest).unwrap().unwrap();
        let mut member_keys: Vec<Keys> = (0u32..4).zip(&secrets).map(|(i, s)| Keys::open(&tickets, &roster, i, s, &BTreeSet::new()).unwrap()).collect();
        let cols: Vec<SingleUseTicketColumn> = member_keys.iter().map(|k| k.column((crate::tickets::SLAB, 2)).unwrap()).collect();
        let told = tickets.told((crate::tickets::SLAB, 2), &cols, &[]).unwrap();

        // Happy path: real `Tickets::told` JSON parses, verifies every Merkle proof, seals, and opens via `Tickets::open`.
        let place = parse_ticket_place(&network_json, &told, Some(pin)).unwrap();
        assert_eq!((place.epoch, place.slab, place.index, place.threshold, place.keys.len()), (roster.epoch, 0, 2, 3, 4));
        let [slbc, slrn] = two_products();
        let weights = Weights::default();
        let up = supercompile_slbc_slrn(&slbc, &slrn, &weights).unwrap().unwrap();
        let t = Ticket { setup: &place.setup, epoch: place.epoch, slab: place.slab, index: place.index, threshold: place.threshold, keys: &place.keys, token: None };
        let env = seal(&up, (&slbc, &slrn), [0xaa; 32], [0xbb; 32], &weights, t, &[0x44; 32]).unwrap();
        let releases: Vec<Release> = member_keys[..3].iter_mut().flat_map(|k| k.give(&tickets, &[(crate::tickets::SLAB, 2)]).unwrap()).collect();
        let open = tickets.open(&env, &Opening { columns: cols, releases }).unwrap().unwrap();
        let SealedPayload::ZoleanSupercompilerBounty { submitter_owner, slbc_bytes, slrn_bytes, ratchet_cert_bytes, .. } = SealedPayload::from_bytes(&open).unwrap() else {
            panic!("expected ZoleanSupercompilerBounty");
        };
        assert_eq!(submitter_owner, [0xbb; 32]);
        assert!(check((&slbc, &slrn), (&slbc_bytes, &slrn_bytes), &ratchet_cert_bytes, &submitter_owner, &weights, 3).is_ok());

        // Tampered column key is refused by Merkle column verification.
        let mut bad_key = told.clone();
        let k0 = bad_key["columns"][0]["key"].as_str().unwrap().to_string();
        let flipped = format!("{:02x}{}", u8::from_str_radix(&k0[..2], 16).unwrap() ^ 0xff, &k0[2..]);
        bad_key["columns"][0]["key"] = Value::String(flipped);
        assert!(parse_ticket_place(&network_json, &bad_key, Some(pin)).err().expect("expected refusal").contains("column verification"));

        // Tampered Merkle path is refused.
        let mut bad_path = told.clone();
        let p0 = bad_path["columns"][0]["path"].as_str().unwrap().to_string();
        let flipped_p = format!("{:02x}{}", u8::from_str_radix(&p0[..2], 16).unwrap() ^ 0xff, &p0[2..]);
        bad_path["columns"][0]["path"] = Value::String(flipped_p);
        assert!(parse_ticket_place(&network_json, &bad_path, Some(pin)).err().expect("expected refusal").contains("column verification"));

        // Lying slab root mismatched against `/network["tickets"]` pin is refused.
        let mut bad_root = told.clone();
        bad_root["slab"]["roots"][0] = Value::String(hex::encode([0xffu8; 32]));
        assert!(parse_ticket_place(&network_json, &bad_root, Some(pin)).err().expect("expected refusal").contains("pinned digest"));
        assert!(parse_ticket_place(&network_json, &told, Some([0x11; 32])).err().expect("expected refusal").contains("manifest"));
    }
}
