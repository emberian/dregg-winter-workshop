// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a batch has sealed that its lock opens, and how whoever votes for it, opens it or signs its header reads that.
//!
//! A batch's public part names all that it takes in, and of that which orders of the flow curve are summed ([`PublicPart::flow_items`]) and which tickets' envelopes are opened
//! ([`PublicPart::open_tickets`]). While the members vote nothing of them is open. A member reads the public part itself ([`sealed_of`]), adds the orders up itself, and votes for a batch only when it
//! would open what the batch holds. When the batch is locked, each member gives its share of that sum and its keys of those tickets to whoever shows it the lock, and for a batch that is not locked nobody
//! gives anything ([`crate::core`]; Lean `LockOpens`). It is asked for nothing else, so nobody can have the members open one order under the name of a sum.
//!
//! A sum of one order is that order, so one is never summed alone ([`LEAST_ORDERS`]). And **no note is in two sums**. A sum shows how much is bought and sold at every price, and which orders are in it is
//! public by the notes that they spend. An order that is offered again unchanged is a new order of the same note: with A and B in one sum and A, B and C in the next, the second less the first is C. That
//! more of the second sum's orders are new does not mend it: where A alone of the first is in the second too, what both show is A's. So an order whose note was in an opened sum is in no other, by the state of
//! the ledger ([`crate::book::DeskState::opened_notes`]) and by what each member gave its share for. Any two orders of a sum could then have been each other's, and nothing that was opened would be different
//! (Lean `LockOpens.exchanged_orders_open_alike`). Whoever wants to offer the note again makes a new note of it first (`POST /renew`), which nobody connects with the old one.
//!
//! With a batch that has envelopes go the keys by which their tickets are checked, every member's of each ([`check_columns`]): they are public, and whoever has the batch and its lock opens the
//! envelopes with what a quorum gives, also while a member is away.
//!
//! What was opened is beside the locked bytes: the batch's public part with the members' shares and with what the envelopes hold, and for each envelope what opens it ([`Shows`]). A node keeps no such
//! batch, and a member signs the header of none, whose openings it has not checked ([`check_opened`]); and a locked batch that leaves something unopened which it holds is none that anybody signs.
//!
//! **Who gave.** A member that gives what opens a batch signs the batch's inputs with it ([`crate::anchor::batch_seal`]), one batch a number, and its log has that first. The signatures of a quorum go with
//! the opened batch. A member that signed for two batches of one number gave what opens both, and the stake program takes its bond for the two signatures.

use std::collections::{BTreeMap, BTreeSet};

use dsig_solana_wire::finality::AnchorSeal;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchAggregate, FlowOrderCiphertext};
use panzk_zkvm::solana_squared::shielded_amm::{AdmittedFlow, FlowSpend, Hash, Spend, flow_venue, note_asset};
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, flow_order_binding_of, flow_order_digest, scope as notes_scope};
use panzk_zkvm::solana_squared::slot_encrypt::SingleUseTicketEnvelope;
use serde::{Deserialize, Serialize};

use crate::anchor::{SealWire, Sealers, batch_seal};
use crate::book::{Env, PublicPart, intent_of};
use crate::tickets::{Opening, Tickets, number, ticket_of};
use crate::wire::MempoolAction;

/// Absolute minimum total orders in any opened sum (one order alone is never summed).
pub const LEAST_ORDERS: usize = 2;
/// Default minimum number of non-public orders required to open a sum (standing maker orders
/// with public terms do not count). A batch with fewer than `LEAST_PRIVATE_ORDERS` non-public
/// orders opens only when every non-public order in it explicitly bound `FlowOrderCrowd::TradeNow`.
pub const LEAST_PRIVATE_ORDERS: usize = 3;
/// And at the most, in one batch.
pub const MOST_ORDERS: usize = 48;

pub(crate) fn is_default_crowd(crowd: &FlowOrderCrowd) -> bool {
    crowd.is_default()
}

pub(crate) mod crowd_serde {
    use panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(crowd: &FlowOrderCrowd, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(crowd.as_str())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<FlowOrderCrowd, D::Error> {
        let s = String::deserialize(d)?;
        FlowOrderCrowd::parse(&s).ok_or_else(|| serde::de::Error::custom(format!("unknown flow order crowd {s:?}")))
    }
}

/// Whether the orders with privacy rules `crowds` may be summed and opened together:
/// - Always requires at least `LEAST_ORDERS` (2) total orders.
/// - Public standing-maker orders (`PublicMaker`) never count toward the non-public count.
/// - If any order has the default `Private` rule, the batch must have at least `LEAST_PRIVATE_ORDERS` (3)
///   non-public orders (`Private` + `TradeNow`).
/// - With fewer than 3 non-public orders, every non-public order in the sum must have explicitly bound `TradeNow`.
pub fn flow_crowd_allows(crowds: impl IntoIterator<Item = FlowOrderCrowd>) -> bool {
    let mut total = 0usize;
    let mut non_public = 0usize;
    let mut any_strict_private = false;
    for crowd in crowds {
        total += 1;
        match crowd {
            FlowOrderCrowd::Private => {
                non_public += 1;
                any_strict_private = true;
            }
            FlowOrderCrowd::TradeNow => {
                non_public += 1;
            }
            FlowOrderCrowd::PublicMaker => {}
        }
    }
    total >= LEAST_ORDERS && (!any_strict_private || non_public >= LEAST_PRIVATE_ORDERS)
}

/// Whether `crowds` contains an openable sum — either all of `crowds`, or the non-`Private`
/// (`TradeNow` + `PublicMaker`) subset leaving waiting `Private` orders untouched.
pub fn flow_crowd_allows_any(crowds: &[FlowOrderCrowd]) -> bool {
    flow_crowd_allows(crowds.iter().copied())
        || flow_crowd_allows(crowds.iter().copied().filter(|c| *c != FlowOrderCrowd::Private))
}
/// What the owner of such a note is told.
pub const IN_A_SUM: &str = "the note was in a sum of orders that was opened, and no note is in two: it is not spent. Take it back first (POST /renew), and offer the note that comes of it";
/// The bytes of a public part with something sealed in it, at the most. A member reads all of it before it votes, proofs and all, and it goes to every member in one message, as hex
/// (`net::MAX_PEER_BODY` is 64 MiB).
pub const MOST_PUBLIC: usize = 24 << 20;

/// What a batch has sealed, read.
#[derive(Clone, Debug)]
pub struct Inputs {
    /// The sum of the orders that are to be summed, and the escrow note of each.
    pub sum: Option<Box<FlowBatchAggregate>>,
    pub orders: Vec<Hash>,
    /// The nullifiers of the notes that those orders spend, none twice.
    pub notes: Vec<Hash>,
    /// The envelopes that are to be opened, in the order of their tickets in the inputs.
    pub envelopes: Vec<SingleUseTicketEnvelope>,
}

fn admission_proof(encoded: Option<&str>) -> Result<FlowAdmissionProof, String> {
    let encoded = encoded.ok_or("missing flow_admit_hex")?;
    let bytes = hex::decode(encoded).map_err(|_| "invalid flow_admit_hex")?;
    FlowAdmissionProof::from_bytes(&bytes).ok_or_else(|| "malformed Flow admission proof".into())
}

/// Both the sequencer and a seat asked to sign a sum check the same public statement.
/// Use the pool's pinned key and ladder even if a wallet also sent a key.
pub(crate) fn check_flow_admission(env: &Env, order: &FlowOrderCiphertext, third: &Hash, encoded: Option<&str>) -> Result<(), String> {
    let pool = env.pool.as_ref().ok_or("no shielded account")?;
    let key = pool.flow_key.as_ref().ok_or("no Flow epoch key")?;
    let statement = AdmitStatement {
        venue: flow_venue(&pool.shielded),
        money: note_asset(NATIVE),
        goods: note_asset(pool.shielded.asset),
        ladder: pool.ladder,
        most: FLOW_ADMIT_MAX_LOTS,
    };
    let proof = admission_proof(encoded)?;
    if &proof.fee_cm != third {
        return Err("flow fee commitment differs from the third spend output".into());
    }
    verify_flow_admission(&statement, &order.escrow_note_cm, key, order, &proof, env.profile())
        .map_err(|e| format!("Flow admission failed: {e}"))
}

#[test]
fn flow_admission_rejects_absent_and_malformed_proofs() {
    for proof in [None, Some(""), Some("xx"), Some("00010203")] {
        assert!(admission_proof(proof).is_err());
    }
}

#[test]
fn flow_crowd_enforces_three_non_public_and_excludes_public_maker() {
    use FlowOrderCrowd::{Private, PublicMaker, TradeNow};
    assert!(!flow_crowd_allows([]));
    assert!(!flow_crowd_allows([Private]));
    assert!(!flow_crowd_allows([TradeNow]));
    assert!(!flow_crowd_allows([PublicMaker]));
    assert!(!flow_crowd_allows([PublicMaker, Private]), "standing maker must not count");
    assert!(!flow_crowd_allows([Private, Private]), "2 private orders leak by subtraction");
    assert!(!flow_crowd_allows([PublicMaker, Private, Private]), "2 private + standing maker still only 2 non-public");
    assert!(!flow_crowd_allows([PublicMaker, Private, TradeNow]), "another trader's trade_now cannot force open a private order");
    assert!(flow_crowd_allows([Private, Private, Private]));
    assert!(flow_crowd_allows([PublicMaker, Private, Private, Private]));
    assert!(flow_crowd_allows([PublicMaker, TradeNow]), "owner-signed trade_now clears against standing maker");
    assert!(flow_crowd_allows([TradeNow, TradeNow]), "two owner-signed trade_now orders clear");
    assert!(flow_crowd_allows_any(&[PublicMaker, Private, TradeNow]), "TradeNow + PublicMaker subset can clear while Private waits");
    assert!(!flow_crowd_allows_any(&[PublicMaker, Private, Private]));
}

#[path = "owner_flow.rs"]
pub mod owner_flow;

/// Select exactly the orders of the locked sum before any expensive checks.
fn selected(p: &PublicPart) -> Result<Vec<&MempoolAction>, String> {
    if p.flow_items.len() < LEAST_ORDERS || !p.flow_items.is_sorted_by(|a, b| a < b) {
        return Err("a sum of one order, or of one twice".into());
    }
    let mut crowds = Vec::with_capacity(p.flow_items.len());
    let mut orders = Vec::with_capacity(p.flow_items.len());
    for i in &p.flow_items {
        let a = &p.items.get(*i as usize).ok_or("an order that is not in the batch")?.action;
        let MempoolAction::FlowCurveOrder { crowd, .. } = a else {
            return Err("something else than an order in the sum".to_string());
        };
        orders.push(a);
        crowds.push(*crowd);
    }
    if !flow_crowd_allows(crowds) {
        return Err(format!(
            "a sum needs at least {LEAST_PRIVATE_ORDERS} non-public orders (the standing maker is not counted) unless every non-public order in it chose trade_now"
        ));
    }
    Ok(orders)
}

type Admission = (FlowOrderCiphertext, FlowOrderCrowd, FlowAdmissionProof);

/// Decode the two sibling proofs once. Both receivers must still verify
/// their own spend format and check the admission against the installed key.
fn decode_order(a: &MempoolAction, venue: Hash) -> Result<(FlowSpend, Admission), String> {
    let MempoolAction::FlowCurveOrder { until, flow_ciphertext_wire_hex: x, flow_admit_hex, spend_wire_hex, crowd, .. } = a else {
        return Err("something else than an order in the sum".to_string());
    };
    let proof = admission_proof(flow_admit_hex.as_deref())?;
    // Spend::to_bytes starts with the anchor, two nullifiers and three outputs.
    if spend_wire_hex.get(320..384).is_none_or(|s| !s.eq_ignore_ascii_case(&hex::encode(proof.fee_cm))) {
        return Err("flow fee commitment differs from the third spend output".into());
    }
    let wire = hex::decode(x).map_err(|e| e.to_string())?;
    let c = FlowOrderCiphertext::from_bytes(&wire)
        .map_err(|e| format!("an order's ciphertext: {e:?}"))?;
    let note = intent_of(a).filter(|n| *n == c.escrow_note_cm && c.venue_id == venue).ok_or("a ciphertext of another order")?;
    let spend_bytes = hex::decode(spend_wire_hex).map_err(|e| format!("an order's spend: {e}"))?;
    let spend = Spend::from_bytes(&spend_bytes).ok_or("malformed flow spend")?;
    if spend.made[0] != note {
        return Err("a ciphertext of another order".into());
    }
    let ciphertext = flow_order_digest(&wire, *crowd);
    Ok((FlowSpend { spend, until: *until, ciphertext }, (c, *crowd, proof)))
}

fn flow_terms(pool: &crate::book::PoolEnv) -> AdmitStatement {
    AdmitStatement {
        venue: flow_venue(&pool.shielded),
        money: note_asset(NATIVE),
        goods: note_asset(pool.shielded.asset),
        ladder: pool.ladder,
        most: FLOW_ADMIT_MAX_LOTS,
    }
}

/// Verify every summed order's mandatory `FlowOrderAdmission` proof, owner-bound `FlowOrderCrowd`
/// spend binding, and the `K = 3` non-public crowd rule, then accumulate the admitted sum.
pub fn admitted_flow<'a>(env: &'a Env, p: &PublicPart) -> Result<Option<AdmittedFlow<'a>>, String> {
    if p.flow_items.is_empty() {
        return Ok(None);
    }
    let orders = selected(p)?;
    let pool = env.pool.as_ref().ok_or("no shielded account")?;
    let key = pool.flow_key.as_ref().ok_or("no Flow epoch key")?;
    let terms = flow_terms(pool);
    let venue = terms.venue;
    let scope = notes_scope(&env.inst, &pool.notes);
    let mut admitted = AdmittedFlow::new(terms, key);
    for a in orders {
        let (o, (c, crowd, proof)) = decode_order(a, venue)?;
        let binding = flow_order_binding_of(&scope, &venue, o.until, &o.ciphertext);
        // The depth of the tree is the ledger's to know, and the leg asks it there: here either depth will do.
        let l1 = pool.shielded.on_l1();
        o.spend.check_for_depth(&scope, 0, &binding, env.profile(), l1, !l1)?;
        admitted.push(o.spend.made[0], &c, crowd, &proof, env.profile())?;
    }
    Ok(Some(admitted))
}

/// Said of a private order in a batch that has no pads ([`opens_sums_at`]).
pub(crate) const NO_PAD: &str = "this network takes no private order any more: what its members open them with was dealt for its first batches, and those are over";

/// Whether the members can open a sum of private orders in batch `seq`. Seats beyond ten have a pad for each of a set number of batches, dealt with the key: a batch after those that had a sum in it would be
/// locked and never opened, and it would be the last.
pub(crate) fn opens_sums_at(env: &Env, seq: u64) -> bool {
    env.pool.as_ref().is_none_or(|p| pool_opens_sums_at(p, seq))
}

/// This decision uses the installed key and its proof rows. A finite
/// advertised interval alone does not rule out unweighted opening.
pub(crate) fn pool_opens_sums_at(p: &crate::book::PoolEnv, seq: u64) -> bool {
    // Even a one-seat owner in a weighted deal needs a proof. Small deals
    // may have unlimited pads, but their committed proof window still ends.
    if p.flow_seating.as_ref().is_some_and(|s| s.seats.iter().any(|&n| n != 1)) {
        return !p.zero_leak_clearing && p.flow_checks.as_ref().is_some_and(|k| k.covers(seq));
    }
    p.flow_key.as_ref().is_none_or(|k| k.opens_any_batch() || p.flow_checks.as_ref().is_some_and(|c| c.covers(seq)))
}

/// The sum of the orders that `p` names, and their escrow notes.
pub fn sum_of(env: &Env, p: &PublicPart) -> Result<Option<(FlowBatchAggregate, Vec<Hash>)>, String> {
    admitted_flow(env, p)?.map(AdmittedFlow::finish).transpose()
}

impl Inputs {
    /// Read the inputs of batch `seq` from the bytes that are signed.
    pub fn read(env: &Env, tickets: Option<&Tickets>, seq: u64, bytes: &[u8]) -> Result<Self, String> {
        Self::read_public(env, tickets, seq, bytes).map(|(of, _)| of)
    }

    pub(crate) fn read_public(env: &Env, tickets: Option<&Tickets>, seq: u64, bytes: &[u8]) -> Result<(Self, PublicPart), String> {
        let p = PublicPart::from_bytes(bytes)?;
        let of = Self::from_parsed(env, tickets, seq, &p, bytes)?;
        Ok((of, p))
    }

    /// Use the very part decoded from `bytes`. The canonical check still applies
    /// to every incoming proposal, including one already named by a lock.
    pub(crate) fn from_parsed(env: &Env, tickets: Option<&Tickets>, seq: u64, p: &PublicPart, bytes: &[u8]) -> Result<Self, String> {
        Self::extract(env, tickets, seq, p, Some(bytes))
    }

    /// Only the input fields enter these checks. For a batch already opened
    /// we construct the signed bytes ourselves from exactly these fields.
    fn extract(env: &Env, tickets: Option<&Tickets>, seq: u64, p: &PublicPart, received: Option<&[u8]>) -> Result<Self, String> {
        p.check_rotation(env, seq)?;
        env.check_custody_inputs(seq, p)?;
        if received.is_some_and(|bytes| !p.matches_inputs(bytes)) {
            return Err("not a batch's inputs, or something of them is opened already".into());
        }
        if !p.flow_items.is_empty() && !opens_sums_at(env, seq) {
            return Err(NO_PAD.into());
        }
        let (sum, orders) = sum_of(env, p)?.map_or((None, vec![]), |(s, o)| (Some(Box::new(s)), o));
        let notes: Vec<Hash> = p.flow_items.iter().filter_map(|i| p.items.get(*i as usize)).flat_map(|i| crate::book::spent_nullifiers(&i.action)).collect();
        if notes.iter().collect::<BTreeSet<_>>().len() != notes.len() {
            return Err("two orders of one note in a sum".into());
        }
        let (epoch, mut under) = (env.shares.epoch_of(seq), BTreeMap::<u64, SingleUseTicketEnvelope>::new());
        if let Some(t) = tickets {
            // The keys that open one envelope under a ticket open every other. So an envelope counts only as its ticket's owner's ([`Tickets::owned`]), and inputs that have another one under a
            // ticket of this epoch are no inputs: nobody gives a share or a key for them, votes for their batch, or takes it as opened. Of two that the owner signed the first counts.
            for e in p.envelopes()?.into_iter().filter(|e| t.names(e, epoch)) {
                if !t.owned(&e) {
                    return Err(format!("the envelope under ticket {} is not its owner's: whoever gave the ticket could read another under it", e.ticket_j));
                }
                under.entry(number(ticket_of(&e))).or_insert(e);
            }
        }
        let envelopes = p.open_tickets.iter().map(|j| under.remove(j).ok_or_else(|| format!("no envelope under ticket {j}, or one that is opened twice"))).collect::<Result<_, _>>()?;
        Ok(Inputs { sum, orders, notes, envelopes })
    }

    /// What is in no other sum once a share of this one is given: the orders, and the notes that they spend.
    pub(crate) fn once(&self) -> impl Iterator<Item = &Hash> {
        self.orders.iter().chain(&self.notes)
    }

    /// Whether there is something to open.
    pub fn opens(&self) -> bool {
        self.sum.is_some() || !self.envelopes.is_empty()
    }
}

/// What batch `seq` has sealed, by its public part `public`, as a member reads it before it votes: nothing of it is open, each summed order has the proof that it is the order it encrypts, there are two of
/// them or more and none twice, each envelope is under a ticket of this network, and the set is no larger than a member can read in a round.
pub fn sealed_of(env: &Env, tickets: Option<&Tickets>, seq: u64, public: &[u8]) -> Result<(Inputs, PublicPart), String> {
    let p = PublicPart::from_bytes(public)?;
    let of = sealed_part(env, tickets, seq, &p, public)?;
    Ok((of, p))
}

pub(crate) fn sealed_part(env: &Env, tickets: Option<&Tickets>, seq: u64, p: &PublicPart, public: &[u8]) -> Result<Inputs, String> {
    let of = Inputs::from_parsed(env, tickets, seq, p, public)?;
    if of.orders.len() > MOST_ORDERS {
        return Err(format!("a sum of {} orders: a batch has {MOST_ORDERS} at the most", of.orders.len()));
    }
    if of.opens() && public.len() > MOST_PUBLIC {
        return Err(format!("a batch with something sealed in it and {} bytes of public part: the members read {MOST_PUBLIC} at the most", public.len()));
    }
    Ok(of)
}

/// Have `p` open nothing where it would be larger than the members read ([`sealed_of`]): no member votes for such a batch, and the one that makes it proposes nothing else at its number. What is sealed
/// waits for a batch with less beside it. A draft's items alone are smaller ([`crate::book::MOST_ITEMS`]); what comes with them, entries of L1's queue and members' keys, no draft counts.
pub fn shut_if_too_large(p: &mut PublicPart) {
    if p.sealed() && crate::book::json_size(p).map_or(true, |n| n > MOST_PUBLIC) {
        (p.flow_items, p.open_tickets) = (vec![], vec![]);
    }
}

const _: () = assert!(crate::book::MOST_ITEMS < MOST_PUBLIC);

#[test]
fn a_batch_that_opens_something_is_no_larger_than_its_members_read() {
    let of = |bytes: usize| PublicPart { keys: vec![vec![0xaa; bytes].into()], flow_items: vec![0, 1], open_tickets: vec![7], ..PublicPart::default() };
    let beside = of(0).to_bytes().len();
    let limit = (MOST_PUBLIC - beside) / 2;
    for (bytes, opens) in [(0, true), (limit, true), (limit + 1, false), (MOST_PUBLIC / 2 + 1, false)] {
        let mut p = of(bytes);
        shut_if_too_large(&mut p);
        assert_eq!((p.sealed(), p.keys[0].len()), (opens, bytes));
        assert!(!p.sealed() || p.to_bytes().len() <= MOST_PUBLIC);
    }
}

/// What shows who gave what opens a locked batch, and that what the batch says of its envelopes is what they hold.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Shows {
    /// The signatures of a quorum of the members that gave, under the batch's inputs. None before the batch is locked.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seal: Option<SealWire>,
    /// For each envelope that the batch opens, [`Opening::to_bytes`]: every member's key of its ticket, and once the batch is locked what the members gave that opens it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tickets_hex: Vec<String>,
}

/// What goes with a batch before it is locked: for each envelope of `of`, the key of its ticket of every member that the envelope is sealed to ([`Tickets::sealed_to`]), under the roots of the
/// ticket's slab, and nothing that opens anything. A batch that is locked without one of them could wait for a member that is away. An envelope for other seats than its slab has holds
/// nothing, and waits for no key.
pub fn check_columns(tickets: Option<&Tickets>, of: &Inputs, how: &Shows) -> Result<(), String> {
    if how.seal.is_some() {
        return Err("a batch with the signatures of those who opened it, before it is locked".into());
    }
    if how.tickets_hex.len() != of.envelopes.len() {
        return Err("not the members' keys of each envelope's ticket".into());
    }
    for (e, by) in of.envelopes.iter().zip(&how.tickets_hex) {
        let t = tickets.ok_or("envelopes in a network without tickets")?;
        let by = hex::decode(by).ok().and_then(|b| Opening::from_bytes(&b)).ok_or("not the keys of an envelope's ticket")?;
        let (at, seats) = (ticket_of(e), by.columns.iter().map(|c| c.member).collect::<BTreeSet<_>>());
        let wanted: Option<BTreeSet<usize>> = t.sealed_to(e).map(|s| s.into_iter().collect());
        if !by.releases.is_empty() || seats.len() != by.columns.len() || wanted.is_some_and(|w| w != seats) || !by.columns.iter().all(|c| t.is_key(at, c)) {
            return Err(format!("not every member's key of ticket {}, or something that opens it before the lock", e.ticket_j));
        }
    }
    Ok(())
}

/// Whoever signs the header of batch `seq`, which is locked, sees first that the batch opened all that it holds, that what it says it opened is what the members' shares and keys open, and that a quorum
/// `by` signed its inputs when they gave. `p` is its public part with the openings, whose inputs the locked batch names. What the quorum signed, where the batch holds something.
pub fn check_opened(env: &Env, tickets: Option<&Tickets>, by: &Sealers, seq: u64, p: &PublicPart, how: &Shows) -> Result<Option<AnchorSeal>, String> {
    check_opened_part(env, tickets, by, seq, p, &p.inputs(), (how.seal.as_ref(), &how.tickets_hex))
}

const SPELLED: &str = "what the lock opened is not spelled as everybody spells it";

/// Whether a payment is in the one form that members sign: one spelling, and each of its settlements gives to the venue or takes from
/// it and not both, for the proof is of the difference alone.
pub(crate) fn one_payment(paid: &crate::wire::HexBytes) -> Result<(), String> {
    if !paid.canonical() {
        return Err(SPELLED.into());
    }
    let read = panzk_zkvm::solana_squared::shielded_amm::FlowPaid::from_bytes(paid.trimmed()?);
    if read.is_some_and(|f| f.runs.iter().any(|r| r.0[0] != 0 && r.0[1] != 0)) {
        return Err("a settlement that gives to the venue and takes from it at once".into());
    }
    Ok(())
}

/// Whether what came after the lock is in the one form that members sign. The state that they sign is over it as it is spelled
/// ([`crate::again::Script::follows`]), so whoever opens a batch could otherwise show each member another state of the same header.
/// Asked where a member signs, and not where a batch is read again: what was signed before was signed as it is.
pub(crate) fn one_form(p: &PublicPart) -> Result<(), String> {
    if !p.opened_ggm_hex.iter().all(crate::wire::HexBytes::canonical) {
        return Err(SPELLED.into());
    }
    if let Some(paid) = &p.flow_paid_hex {
        one_payment(paid)?;
    }
    if p.flow_items.is_empty() && (!p.flow_shares_hex.is_empty() || p.flow_clearing_hex.is_some()) {
        return Err("a batch that sums no orders, with what opens a sum".into());
    }
    Ok(())
}

pub(crate) fn check_opened_part(
    env: &Env, tickets: Option<&Tickets>, by: &Sealers, seq: u64, p: &PublicPart,
    inputs: &[u8], (seal, openings): (Option<&SealWire>, &[String]),
) -> Result<Option<AnchorSeal>, String> {
    if !p.sealed() {
        return if p.opens() || p.flow_paid_hex.is_some() || !openings.is_empty() { Err("a batch that opened what it does not hold".into()) } else { Ok(None) };
    }
    one_form(p)?;
    let of = Inputs::extract(env, tickets, seq, p, None)?;
    let signed = batch_seal(&env.instance, seq, inputs)?;
    by.check(seal.ok_or("a batch that was opened, without the signatures of those who gave")?, &signed)?;
    // The lock opens everything that the batch holds: with at most `f` members away the others' shares are enough (Lean `LockOpens.shown_lock_opens`), so nobody has a reason to go on without.
    if of.sum.is_some() != env.opened_flow(p).is_some() {
        return Err("a locked batch whose orders' sum is not opened, or not by the members' shares".into());
    }
    if [p.opened_ggm_hex.len(), openings.len()] != [of.envelopes.len(); 2] {
        return Err("not an opening for each envelope".into());
    }
    let t = tickets.filter(|_| !of.envelopes.is_empty());
    for ((e, by), says) in of.envelopes.iter().zip(openings).zip(&p.opened_ggm_hex) {
        let by = hex::decode(by).ok().and_then(|b| Opening::from_bytes(&b)).ok_or("not what opens an envelope")?;
        if t.ok_or("envelopes in a network without tickets")?.open(e, &by)?.as_deref().unwrap_or_default() != says.strict().ok_or("invalid opened envelope hex")? {
            return Err(format!("the envelope of ticket {} holds something else", e.ticket_j));
        }
    }
    Ok(Some(signed))
}
