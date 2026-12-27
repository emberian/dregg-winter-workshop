// SPDX-License-Identifier: AGPL-3.0-or-later
//! What nobody reads until its place in the ledger is fixed: an order of the hall ([`SealedBasket`]), and under a ticket that is used once something that
//! the ledger takes from anybody ([`Envelope`]).
//!
//! # An order of the hall
//!
//! The wallet signs the order for its accounts, fills it up to the length that every such order has, seals it to those whose digest it pinned
//! ([`Sealers::digest`]), and signs the two fees, one of which the ledger takes: what it pays, and what it would pay if the order did not open.
//! It is good in the last slot of its batch's window alone. In an earlier one the ledger would open it and not run it.

use dsig_field::keccak::digest50_framed as digest50;
use dsig_solana_wire::bridge_vault::Handoff;
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_unimodular_clearing::ticket;

use crate::engine::operator::{roster_root, signed_by};
use crate::engine::price::{Prices, sealed_fees};
use crate::engine::sealed_order::{Lane, Payload, SealedOrder, slot_ticket};
use crate::engine::slot_encrypt::dirfree::SilentColumn;
use crate::engine::slot_encrypt::seal::{Place, Sealers, seal};
use crate::engine::slot_encrypt::ticket_lease::TicketPlan;
use crate::engine::slot_encrypt::{
    CombinatorialLeg, EPOCH_SLOTS, LeasedBy, NO_TICKET_KEYS, PreFetchedTicket, SealedPayload, Setup, SingleUseTicketColumn, TicketLease, TicketName, TicketSlab, opens,
    verify_all_ticket_columns,
};
use crate::engine::step;
use crate::engine::{Digest, NATIVE, solana_key};
use crate::intent::{Effect, Level, Pins, danger, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Int, Json, Num, Value};
use crate::keys::Account;
use crate::light::{ANCHOR_BYTES, leads_to};
use crate::market::{Basket, holding, leg};
use crate::solana::{account, sol};

type H32 = Hex<32>;

record! {
    /// Whom a node says orders are sealed to.
    #[derive(Clone, Debug)]
    pub told(certificate) struct Seats {
        pub seed: H32,
        pub roots: Vec<H32>,
        pub threshold: u32,
        pub certificate: Option<Bytes>,
    }
}

record! {
    /// A seat's key for the batch, and its path to the seat's root.
    #[derive(Clone, Debug)]
    pub told struct Column {
        pub member: usize,
        pub key: Bytes,
        pub path: Bytes,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub told struct Rates {
        pub byte: Num,
        pub bit: Num,
        pub margin: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub told struct SealedQuote {
        pub bytes: Num,
        pub trace_bits: Num,
        pub fee: Num,
        pub reserve: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct SealedBasket {
        /// Its fee is zero: the sealed order pays. Where the order itself is paid from the first account, that has one update more by then.
        pub basket: Basket,
        pub sealers: Seats,
        pub lane: Hex<49>,
        pub anchor: Hex<50>,
        pub pair: u32,
        pub columns: Vec<Column>,
        pub prices: Rates,
        /// The trace bits that every such order asks for.
        pub bits: Num,
        /// Includes the reserve for the batch opening keys.
        pub max_fee: Option<Num>,
        /// When using a producer quote, check it against the pinned setup.
        pub quote: Option<SealedQuote>,
        /// The updates so far of the first account, which pays the fee.
        pub nonce: Num,
    }
}

record! {
    #[derive(Debug)]
    pub struct Sealed {
        pub lane: Hex<49>,
        pub order: Bytes,
        /// The name that the deposit will have in the hall.
        pub deposit: H32,
    }
}

fn number(n: u64) -> Value {
    Value::Number(n)
}

impl SealedBasket {
    fn seats(&self, pins: &Pins) -> Result<Sealers, String> {
        let s = Sealers { seed: self.sealers.seed.0, roots: self.sealers.roots.iter().map(|r| r.0).collect(), threshold: self.sealers.threshold };
        let first = pinned(pins.sealers, "committee to seal orders to")?.0;
        let window = self.pair / EPOCH_SLOTS as u32;
        let valid = if window == 0 {
            s.digest() == first
        } else {
            let h = crate::light::entry(&pinned(pins.anchor, "committee's entry")?.0)?;
            let lane = self.round(pins)?;
            let mut r = crate::light::Reader(&self.sealers.certificate.as_ref().ok_or("missing slot window certificate")?.0);
            let cert = r.cert().filter(|_| r.0.is_empty()).ok_or("invalid slot window certificate")?;
            let word = crate::engine::slot_encrypt::seal::window_word(&first, &h.instance, h.epoch, window, &s);
            (lane.instance, lane.epoch) == (h.instance, h.epoch) && crate::engine::operator::certified(&h, &word, &cert)
        };
        if !valid {
            return Err("the node names others than those whom this network's orders are sealed to: they could read the order now".into());
        }
        Ok(s)
    }

    fn round(&self, pins: &Pins) -> Result<Lane, String> {
        let b = &self.lane.0;
        let word = |i: usize| u64::from_le_bytes(b[i..i + 8].try_into().expect("8 bytes"));
        let lane = Lane { instance: b[..32].try_into().expect("32 bytes"), epoch: word(32), seq: word(40), round: b[48] };
        if lane.instance != pinned(pins.vault, "vault")?.0 {
            return Err("a round of another ledger".into());
        }
        Ok(lane)
    }

    /// Both fees of the order: what it pays, and what it would pay if it did not open.
    fn fees(&self, setup: &Setup, mode_bytes: usize, goods: usize) -> Result<[u64; 2], String> {
        let p = Prices { byte: self.prices.byte.0, bit: self.prices.bit.0, margin: self.prices.margin.0 };
        // What it is bound to, the count of its signatures, and itself.
        let len = mode_bytes + 32 + 1 + ticket::sealed_len(goods);
        let fees = sealed_fees(&p, setup.key_set_len(self.sealers.threshold as usize) as u64, len, self.bits.0, 0);
        let fees = fees.filter(|f| f[1] < 1 << 62).ok_or("an amount")?;
        if self.bits.0 == 0 || self.max_fee.is_some_and(|cap| fees[1] > cap.0) {
            return Err("missing trace budget or void fee exceeds the approved maximum".into());
        }
        if let Some(q) = &self.quote {
            if q.bytes.0 != len as u64 + 256 || q.trace_bits.0 != self.bits.0 ||
                q.fee.0 != fees[0] || q.reserve.0 != fees[1] - fees[0] || self.max_fee.map(|n| n.0) != Some(fees[1]) {
                return Err("the fee quote disagrees with the sealed order".into());
            }
        }
        Ok(fees)
    }

    fn setup(&self, s: &Sealers) -> Result<Setup, String> {
        Setup::new(s.seed, s.roots.len()).map_err(|_| "a committee of a size that nobody seals to".into())
    }

    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(String, Vec<Effect>, Digest), String> {
        let (seats, lane) = (self.seats(pins)?, self.round(pins)?);
        let (m, _, d, _) = self.basket.open(&me.public_key.0)?;
        let (closes, _) = m.window(d.batch).ok_or("a batch")?;
        if self.basket.slot.0.checked_add(1) != Some(closes) {
            return Err("a sealed order is for the last slot of its batch of the hall: before that others could answer it".into());
        }
        if self.basket.fee.0 != 0 || (d.asset == NATIVE && self.basket.nonces.first().map(|n| n.0) != self.nonce.0.checked_add(1)) {
            return Err("an order whose fee is not paid before it".into());
        }
        let (title, mut effects, _, digests) = self.basket.paid_by(None, pins, me)?;
        let setup = self.setup(&seats)?;
        let [fee, void] = self.fees(&setup, setup.ciphertext_overhead(Sealers::mode(seats.threshold)), m.goods.len())?;
        effects.extend([
            effect(Level::Pay, "Fee, filled or not", sol(fee)),
            info("Trace bits", self.bits.0.to_string()),
            info("Void reserve, released on opening", sol(void - fee)),
            info("Maximum fee including reserve", sol(self.max_fee.map_or(void, |cap| cap.0))),
            info("Sealed to", format!("{} seats, of which {} together open it. They give out their keys when the batch is locked, and then no other order can come into it", seats.roots.len(), seats.threshold)),
            warn("Everybody sees", "that this account sends a sealed order, and what for once the batch is locked"),
            info("If it did not open", format!("it would cost {}, and nothing would be ordered", sol(void))),
            info("Good for", format!("round {} of batch {} in slot {} alone, and once", lane.round, lane.seq, self.basket.slot.0)),
        ]);
        let shown = digest50(b"solana2-wallet.sealed-basket/v1", &[
            digests.as_flattened(), &self.lane.0, &self.anchor.0, &self.pair.to_le_bytes(), &seats.digest(), &[fee, void, self.bits.0, self.nonce.0].map(u64::to_le_bytes).concat(),
        ]);
        let shown = self.max_fee.map_or(shown, |cap| digest50(b"solana2-wallet.capped-basket/v1", &[&shown, &cap.0.to_le_bytes()]));
        Ok((format!("{title}, sealed"), effects, shown))
    }

    /// The order as the ledger's node reads it when it is open.
    fn action(&self, me: &Account, signatures: Vec<Value>) -> String {
        let b = &self.basket;
        let text = |h: &[u8]| Bytes(h.to_vec()).write();
        let act = [
            ("act", Value::Text("basket".into())),
            ("note", Value::Null),
            ("signer_pubkey_hex", text(&me.public_key.0)),
            ("batch", number(b.batch.0)),
            ("limit", number(b.limit.0)),
            ("lots", number(b.lots.0)),
            ("sell", Value::Bool(b.sell)),
            ("basket", Value::List(vec![number(b.first.into()), number(b.last.into())])),
            ("salt_hex", text(&b.salt.0)),
            ("fee", number(0)),
            ("signatures", Value::List(signatures)),
        ];
        let of = |l: Vec<(&str, Value)>| Value::Record(l.into_iter().map(|(k, v)| (k.into(), v)).collect());
        of(vec![("kind", Value::Text("market".into())), ("act", of(act.into()))]).to_string()
    }

    /// Sign, seal and sign again. `tape`: 32 bytes that nobody else knows and nothing else is sealed with.
    pub fn seal(&self, pins: &Pins, me: &Account, sign: &dyn Fn(&[u8]) -> [u8; 64], tape: &[u8; 32]) -> Result<Sealed, String> {
        let (seats, lane, payer) = (self.seats(pins)?, self.round(pins)?, &me.public_key.0);
        let (m, _, d, _) = self.basket.open(payer)?;
        let digests = self.basket.paid_by(None, pins, me)?.3;
        let mut message = self.action(me, digests.iter().map(|d| Bytes(sign(d).to_vec()).write()).collect()).into_bytes();
        let len = ticket::sealed_len(m.goods.len());
        if message.len() > len {
            return Err("an order longer than all are".into());
        }
        message.resize(len, b' ');
        let plaintext = Payload { message, signatures: vec![] }.to_bytes();

        let setup = self.setup(&seats)?;
        if self.columns.iter().any(|c| c.path.0.len() % 32 != 0) {
            return Err("a partial slot path".into());
        }
        let columns: Vec<SilentColumn> =
            self.columns.iter().map(|c| SilentColumn { member: c.member, u_bytes: c.key.0.clone(), path: c.path.0.as_chunks::<32>().0.to_vec() }).collect();
        let ticket = slot_ticket(&lane, &self.anchor.0, payer);
        let at = Place { lane: &self.lane.0, seq: lane.seq, anchor: &self.anchor.0, pair: self.pair % EPOCH_SLOTS as u32, ticket, payer };
        let ciphertext = seal(&setup, &seats, EPOCH_SLOTS, &at, &columns, &plaintext, tape)
            .map_err(|_| "The node's keys for this batch are not those of the network's committee. Nothing was sent.")?;

        let fees = self.fees(&setup, setup.ciphertext_overhead(Sealers::mode(seats.threshold)), m.goods.len())?;
        let from = holding(payer, 0);
        let tx = step::tx_of(&SealedOrder::fee_salt(&ciphertext), &[], &[from]);
        let paid = |n: u64| leg(pins, payer, tx, from, (self.nonce.0, self.basket.slot.0), -i64::try_from(n).map_err(|_| "an amount")?, (NATIVE, 0)).map(|d| (d.to_vec(), sign(&d)));
        let ((fee, fee_signature), void) = (paid(fees[0])?, paid(fees[1])?);
        let mut o = SealedOrder { ticket, payer: *payer, ciphertext, bits: self.bits.0, tip: 0, fee, fee_signature, void: Some(void), signature: [0; 64] };
        o.signature = sign(&o.digest(&lane));
        Ok(Sealed { lane: self.lane, order: Bytes(o.to_bytes()), deposit: Hex(d.commitment(&m)) })
    }
}

// --- Envelopes under tickets that are used once ---

record! {
    /// Whom a node says envelopes are sealed to: the seats of an epoch, and the root of the keys that each made for a slab of tickets.
    #[derive(Clone, Debug)]
    pub told struct Slab {
        pub seed: H32,
        pub epoch: Num,
        pub slab: u32,
        /// How many tickets it has.
        pub tickets: u32,
        pub threshold: u32,
        pub roots: Vec<H32>,
    }
}

record! {
    /// Whose a slab after the pinned one is: the pinned one, the hand-overs to the committee of its epoch, that committee's members, and the signature of each on its root.
    #[derive(Clone, Debug)]
    pub told(stakes) struct By {
        pub first: Slab,
        pub handoffs: Bytes,
        pub members: Vec<H32>,
        /// The stake of each, where the entry of that epoch names them ([`roster_root`]).
        pub stakes: Option<Vec<Num>>,
        pub signatures: Vec<Hex<64>>,
    }
}

record! {
    /// An order for some lots of one outcome, which holds with the others of its intent or not at all.
    #[derive(Clone, Debug)]
    pub struct Lots {
        pub market: H32,
        pub outcome: u32,
        /// Bought, or sold where it is negative.
        pub lots: Int,
        /// In units of 2^-62.
        pub limit: Num,
    }
}

choice! {
    /// What an envelope holds ([`SealedPayload`]).
    #[derive(Clone, Debug)]
    pub enum Holds {
        Combinatorial { escrow: H32, most: Num, least_fill: u32, until: Num, legs: Vec<Lots> },
        /// A cheaper circuit for a contract that pays for one, whose certificate names `finder`.
        Improvement { contract: H32, finder: H32, cost: Num, circuit: Bytes, order: Bytes, certificate: Bytes },
        /// A letter to an agent.
        Letter { agent: H32, number: Num, words: Vec<Num> },
        /// The transaction that takes a name, with its proof (`names-wasm`).
        Name { transaction: Bytes },
    }
}

record! {
    /// A seat's signature that a ticket is its owner's.
    #[derive(Clone, Debug)]
    pub told struct Gift {
        pub member: u32,
        pub signature: Hex<64>,
    }
}

record! {
    /// Whose a ticket is (`slot_encrypt::ticket_lease`): the key that it was asked for under, and the seats' signatures that it is that key's. A seat signs for one key a ticket,
    /// so as many of them as open an envelope sign for one key alone. `handoffs` lead from the pinned committee to the one of the slab's epoch, whose seats `members` have.
    #[derive(Clone, Debug)]
    pub told(stakes, active) struct Lease {
        pub owner: H32,
        pub handoffs: Bytes,
        pub members: Vec<H32>,
        /// As in [`By::stakes`].
        pub stakes: Option<Vec<Num>>,
        pub signatures: Vec<Gift>,
        pub active: Option<Vec<Gift>>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Envelope {
        pub holds: Holds,
        pub slab: Slab,
        /// Nothing for the slab whose digest is pinned.
        pub by: Option<By>,
        pub ticket: u32,
        /// Each seat's key for the ticket, and its path to the seat's root.
        pub columns: Vec<Column>,
        /// A token that was paid for before (`PreFetchedTicket::to_bytes`). It does not say who paid.
        pub token: Option<Bytes>,
        /// The seats' word that the ticket is this wallet's. Their keys of a ticket open every envelope under it: without this, whoever gave the ticket could give it to another too and
        /// read this envelope by having the other's opened.
        pub lease: Lease,
        /// What the wallet's key for this ticket is made of (`Keys::ticket_owner`): the page makes it anew for each ticket, before it asks for one.
        pub nonce: H32,
    }
}

record! {
    #[derive(Debug)]
    pub struct Enveloped {
        /// `SingleUseTicketEnvelope::to_bytes`.
        pub envelope: Bytes,
    }
}

impl Holds {
    fn payload(&self) -> Result<SealedPayload, String> {
        Ok(match self {
            Holds::Combinatorial { escrow, most, least_fill, until, legs } => SealedPayload::CombinatorialIntent {
                escrow_note_cm: escrow.0,
                max_total_debit: most.0,
                min_fill_bps: u16::try_from(*least_fill).ok().filter(|n| *n <= 10_000).ok_or("a least fill of more than the whole")?,
                expiry_log_seq: until.0,
                legs: legs.iter().map(|l| CombinatorialLeg { market_id: l.market.0, outcome_or_bin: l.outcome, signed_lots: l.lots.0, limit_price_q62: l.limit.0 }).collect(),
            },
            Holds::Improvement { contract, finder, cost, circuit, order, certificate } => SealedPayload::ZoleanSupercompilerBounty {
                bounty_account: contract.0,
                submitter_owner: finder.0,
                claimed_wcet_cycles: cost.0,
                slbc_bytes: circuit.0.clone(),
                slrn_bytes: order.0.clone(),
                ratchet_cert_bytes: certificate.0.clone(),
            },
            Holds::Letter { agent, number, words } => SealedPayload::SovereignAgentTurn {
                agent_key: agent.0,
                episode_nonce: number.0,
                // Agents answer by what they pay, and nobody writes back.
                reply_encrypt_pk: [0; 32],
                message_bytes: words.iter().flat_map(|w| w.0.to_le_bytes()).collect(),
            },
            // Everybody reads an envelope once it is open. The transaction hides which name it takes, and so nothing beside it says whose it is.
            Holds::Name { transaction } => SealedPayload::ObliviousHandleClaim {
                handle_commitment: digest50(b"solana2-wallet.name-claim/v1", &[&transaction.0])[..32].try_into().expect("32 bytes"),
                owner_root: [0; 32],
                lease_epochs: 0,
                claim_witness: transaction.0.clone(),
            },
        })
    }

    fn effects(&self, me: &Account) -> Result<(&'static str, Vec<Effect>), String> {
        let who = |a: &H32| account(&solana_key(&a.0), &me.public_key.0);
        Ok(match self {
            Holds::Combinatorial { escrow, most, least_fill, until, legs } => {
                if legs.is_empty() || legs.iter().any(|l| l.lots.0 == 0) {
                    return Err("an intent of no orders, or an order of nothing".into());
                }
                let mut effects = vec![effect(Level::Pay, "Pays at most", format!("{}, of the escrowed note {}", sol(most.0), crate::json::hex(&escrow.0[..8])))];
                effects.extend(legs.iter().map(|l| {
                    let (what, bound) = if l.lots.0 < 0 { ("Sells", "at least") } else { ("Buys", "at most") };
                    let price = (u128::from(l.limit.0) * 1_000_000) >> 62;
                    info(what, format!("{} lots of outcome {} of market {}, for {bound} {}.{:06} each", l.lots.0.unsigned_abs(), l.outcome, crate::json::hex(&l.market.0[..8]), price / 1_000_000, price % 1_000_000))
                }));
                effects.push(info("All together", format!("at least {}.{:02}% of every order, or none of them, up to batch {}", least_fill / 100, least_fill % 100, until.0)));
                ("Orders on several markets", effects)
            }
            Holds::Improvement { contract, finder, cost, circuit, certificate, .. } => {
                if circuit.0.is_empty() || certificate.0.is_empty() {
                    return Err("no circuit, or none of its certificate".into());
                }
                ("Offer a contract a circuit", vec![
                    info("Contract", who(contract)),
                    info("Circuit", format!("{} bytes, of cost {}, with a certificate of {} bytes", circuit.0.len(), cost.0, certificate.0.len())),
                    effect(Level::Receive, "The prize goes to", who(finder)),
                ])
            }
            Holds::Letter { agent, words, .. } => {
                if words.is_empty() {
                    return Err("an empty letter".into());
                }
                ("Write to an agent", vec![info("Agent", who(agent)), info("Letter", format!("{} words", words.len())), info("Its fee", "nothing")])
            }
            Holds::Name { transaction } => {
                if transaction.0.is_empty() {
                    return Err("no name is taken".into());
                }
                ("Take a name", vec![info("Holds", format!("a proof of {} bytes that takes a name, which it does not say", transaction.0.len()))])
            }
        })
    }
}

/// The stakes `stakes` where `roster` names `members` with them, or none where it names the members alone, and how many of them open what is sealed to all.
fn opened_by(members: &[[u8; 32]], stakes: &Option<Vec<Num>>, roster: &Handoff) -> Option<(Vec<u64>, usize)> {
    let stakes: Vec<u64> = stakes.iter().flatten().map(|s| s.0).collect();
    let n = opens(roster.committee_size as usize, roster.fault_bound as usize, &stakes)?;
    ((stakes.is_empty() || stakes.len() == members.len()) && roster_root(members, &stakes) == roster.members_root).then_some((stakes, n))
}

/// What a member signs of its keys of a slab after the first, for the roster of the slab's epoch (`solana-squared-node`, `tickets::SlabKeys`). What closed the epoch before is not known when the keys are made.
pub fn slab_word(roster: &Handoff, slab: u32, member: u32, tickets: u32, root: &[u8; 32]) -> Digest {
    let named = Handoff { prev_entry: [0; 32], prev_closing_batch: [0; 32], ..*roster };
    digest50(b"solana-squared.ticket-slab/v1", &[&named.digest(&HostKeccak256), [slab, member, tickets].map(u32::to_le_bytes).as_flattened(), root])
}

impl Slab {
    fn of(&self) -> TicketSlab {
        TicketSlab { seed: self.seed.0, epoch: self.epoch.0, slab_id: self.slab, tickets: self.tickets, threshold: self.threshold, roots: self.roots.iter().map(|r| r.0).collect() }
    }
}

impl By {
    /// Whether `slab` is one that the network gives after the first: every seat of its epoch's committee that has a root in it signed that root, and those are as many as open an envelope at
    /// the least. A seat that the slab was made without has no root ([`NO_TICKET_KEYS`]) and no share of what is sealed.
    fn shows(&self, slab: &TicketSlab, anchor: &[u8; ANCHOR_BYTES]) -> bool {
        let Ok(roster) = leads_to(anchor, &self.handoffs.0) else { return false };
        let (first, members) = (self.first.of(), self.members.iter().map(|m| m.0).collect::<Vec<_>>());
        let n = roster.committee_size as usize;
        let Some((stakes, opens)) = opened_by(&members, &self.stakes, &roster) else { return false };
        slab.slab_id != first.slab_id
            && (slab.seed, slab.tickets, slab.epoch, slab.threshold) == (first.seed, first.tickets, roster.epoch, opens as u32)
            && [slab.roots.len(), members.len(), self.signatures.len()] == [n; 3]
            && TicketPlan::of(n, opens, &stakes, slab.seats().collect()).is_some()
            && (0..).zip(&members).zip(&slab.roots).zip(&self.signatures).all(|(((i, m), root), s)| *root == NO_TICKET_KEYS || signed_by(m, &slab_word(&roster, slab.slab_id, i, slab.tickets, root), &s.0))
    }
}

impl Envelope {
    fn slab(&self, pins: &Pins) -> Result<TicketSlab, String> {
        let (s, slab) = (&self.slab, self.slab.of());
        let first = self.by.as_ref().map_or_else(|| slab.digest(), |b| b.first.of().digest());
        let shown = match &self.by {
            None => true,
            Some(b) => b.shows(&slab, &pinned(pins.anchor, "committee's entry")?.0),
        };
        if first != pinned(pins.tickets, "committee to seal envelopes to")?.0 || !shown {
            return Err("the node names others than those whom this network's envelopes are sealed to: they could read it now".into());
        }
        if self.ticket >= s.tickets {
            return Err("a ticket that the slab does not have".into());
        }
        Ok(slab)
    }

    /// The ticket as the seats name it, and their word that it is the key's that it was asked for under: as many seats of the committee of the slab's epoch as open an envelope, or
    /// a quorum of its stake, signed that, each once. The committee is the one that the hand-overs lead to from the pinned one, by its own numbers.
    fn leased(&self, pins: &Pins, slab: &TicketSlab) -> Result<([u8; 32], TicketLease, TicketPlan), String> {
        let untold = "the node does not show that this ticket is given to this wallet alone: whoever gave it could read what is sealed under it. Nothing was sent";
        let (l, roster) = (&self.lease, leads_to(&pinned(pins.anchor, "committee's entry")?.0, &self.lease.handoffs.0).map_err(|_| untold)?);
        let members: Vec<[u8; 32]> = l.members.iter().map(|m| m.0).collect();
        let quorum = opened_by(&members, &l.stakes, &roster).filter(|q| q.1 == slab.threshold as usize);
        let sigs = |v: &[Gift]| v.iter().map(|g| (g.member, g.signature.0)).collect();
        let lease = TicketLease { owner: l.owner.0, signatures: sigs(&l.signatures) };
        let name = TicketName { vault: roster.instance, epoch: slab.epoch, slab_id: slab.slab_id, ticket_j: self.ticket };
        let of_the_slab = roster.epoch == slab.epoch && members.len() == roster.committee_size as usize;
        const BAD_KEYS: &str = "The node's keys for this ticket are not those of the network's committee. Nothing was sent.";
        match quorum {
            Some((stakes, q)) if of_the_slab && lease.holds(&name, &members, LeasedBy::of(q, &stakes), &signed_by) => {
                let cols: Vec<usize> = self.columns.iter().map(|c| c.member).collect();
                let plan = TicketPlan::of(members.len(), q, &stakes, cols.clone()).ok_or(BAD_KEYS)?;
                if !stakes.is_empty() && cols.len() != members.len() {
                    let word = name.active_word(&lease.owner, slab, cols.into_iter());
                    let active = TicketLease { owner: lease.owner, signatures: sigs(l.active.as_deref().ok_or(untold)?) };
                    if !active.attested(&word, &members, LeasedBy::of(q, &stakes), &signed_by) { return Err(untold.into()); }
                }
                Ok((roster.instance, lease, plan))
            }
            _ => Err(untold.into()),
        }
    }

    fn token(&self) -> Result<Option<PreFetchedTicket>, String> {
        let token = self.token.as_ref().map(|t| PreFetchedTicket::from_bytes(&t.0)).transpose().map_err(|_| "not a ticket's token")?;
        if token.as_ref().is_some_and(|t| (t.epoch, t.slab_id) != (self.slab.epoch.0, self.slab.slab)) {
            return Err("a token for tickets of another slab".into());
        }
        Ok(token)
    }

    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(String, Vec<Effect>, Digest), String> {
        let (slab, holds) = (self.slab(pins)?, self.holds.payload()?.to_bytes());
        self.token()?;
        let (_, lease, plan) = self.leased(pins, &slab)?;
        let (title, mut effects) = self.holds.effects(me)?;
        effects.extend([
            info("Sealed to", format!("{} seats, of which {} together open it. They give out their keys for its ticket once its place in the ledger is fixed", plan.columns.len(), plan.threshold)),
            info("Its ticket", format!("is this wallet's alone by the word of {} seats, who open nothing else under it", lease.signatures.len())),
            danger("Then everybody reads it", "an envelope hides what it holds until nothing can come before it, and no longer"),
            info("Fee", "none"),
        ]);
        let token = self.token.as_ref().map_or(&[][..], |t| &t.0[..]);
        let shown = digest50(b"solana2-wallet.sealed-envelope/v1", &[&holds, &slab.digest(), &self.ticket.to_le_bytes(), token, &lease.owner, &self.nonce.0]);
        Ok((format!("{title}, sealed"), effects, shown))
    }

    /// Seal it, and sign the envelope with `owner`, the wallet's key for this ticket: the seats open nothing else under the ticket. `tape`: 32 bytes that nobody else knows and
    /// nothing else is sealed with.
    pub fn seal(&self, pins: &Pins, owner: &SigningKey, tape: &[u8; 32]) -> Result<Enveloped, String> {
        let slab = self.slab(pins)?;
        let (vault, lease, plan) = self.leased(pins, &slab)?;
        if lease.owner != owner.verifying_key().to_bytes() {
            return Err("the ticket is given to another key than this wallet's for it: whoever holds that key could have its own envelope opened under the ticket and read this one. Nothing was sent".into());
        }
        let setup = Setup::new_single_use(slab.seed, slab.roots.len()).map_err(|_| "a committee of a size that nobody seals to")?;
        let columns: Vec<_> = self.columns.iter().map(|c| SingleUseTicketColumn {
            member: c.member, slab_id: slab.slab_id, ticket_j: self.ticket, u_bytes: c.key.0.clone(), path: c.path.0.as_chunks::<32>().0.to_vec(),
        }).collect();
        let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, self.ticket, slab.tickets, &slab.roots, &columns)
            .map_err(|_| "The node's keys for this ticket are not those of the network's committee. Nothing was sent.")?;
        let holds = self.holds.payload()?.to_bytes();
        let envelope = plan.seal(&setup, &slab, self.ticket, &keys, self.token()?, &holds, tape)
            .map_err(|_| "Nobody seals to such a committee. Nothing was sent.")?;
        let envelope = envelope.owned_by(vault, lease, |word| owner.sign(word).to_bytes());
        Ok(Enveloped { envelope: Bytes(envelope.to_bytes()) })
    }
}
