// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a quorum seals of a batch before anything in it is opened, and what may be opened of it then.
//!
//! The sequencer shows every member the batch's inputs ([`PublicPart::inputs`]): all that it takes in, and of that which orders of the flow curve are summed ([`PublicPart::flow_items`]) and which
//! tickets' envelopes are opened ([`PublicPart::open_tickets`]). A member reads them itself ([`Inputs::read`]), adds the orders up itself, and signs what it read. When more than two thirds have signed
//! ([`crate::anchor`]) each gives its share of that sum and its keys of those tickets. It is asked for nothing else, so a sequencer cannot have the seats open one order under the name of a sum.
//!
//! A sum of one order is that order, so one is never summed alone ([`LEAST_ORDERS`]); and no order is in two sums, for the difference of two that it alone is not in both of is the order too. An order
//! whose sum was opened and which was not paid leaves the window: its owner has its note, and sends another.
//!
//! **Many producers.** Who wins a slot has its inputs sealed before it makes the block, and shows the seats first that it won, with the proof that a block has ([`won_for`]). Otherwise anybody could ask
//! at every number, and the one seal that a seat gives of each would be gone. The seats count for their stake, by the table that the votes for the block are weighed by. The block has the openings, and what
//! shows them ([`Shows`]) goes with its batch: a node keeps no batch, and a member votes for none, whose openings it has not checked ([`check_opened`]).

use std::collections::BTreeMap;

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::finality::AnchorSeal;
use panzk_zkvm::solana_squared::{Digest, NATIVE};
use panzk_zkvm::solana_squared::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchAggregate, FlowOrderCiphertext};
use panzk_zkvm::solana_squared::shielded_amm::{AdmittedFlow, Hash, flow_venue, note_asset};
use panzk_zkvm::solana_squared::slot_encrypt::SingleUseTicketEnvelope;
use serde::{Deserialize, Serialize};

use crate::anchor::{SealWire, Sealers, batch_seal};
use crate::book::{Env, PublicPart, intent_of};
use crate::tickets::{Opening, Tickets, number, ticket_of};
use crate::wire::MempoolAction;

/// Orders of the flow curve that are opened together, at the least.
pub const LEAST_ORDERS: usize = 2;

/// A batch's inputs, read.
#[derive(Clone, Debug)]
pub struct Inputs {
    pub seal: AnchorSeal,
    /// The sum of the orders that are to be summed, and the escrow note of each.
    pub sum: Option<Box<FlowBatchAggregate>>,
    pub orders: Vec<Hash>,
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
pub(crate) fn check_flow_admission(env: &Env, order: &FlowOrderCiphertext, encoded: Option<&str>) -> Result<(), String> {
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
    verify_flow_admission(&statement, &order.escrow_note_cm, key, order, &proof, env.profile())
        .map_err(|e| format!("Flow admission failed: {e}"))
}

#[test]
fn flow_admission_rejects_absent_and_malformed_proofs() {
    for proof in [None, Some(""), Some("xx"), Some("00010203")] {
        assert!(admission_proof(proof).is_err());
    }
}

/// Verify every summed order's mandatory `FlowOrderAdmission` proof and accumulate the admitted sum.
pub fn admitted_flow<'a>(env: &'a Env, p: &PublicPart) -> Result<Option<AdmittedFlow<'a>>, String> {
    if p.flow_items.is_empty() {
        return Ok(None);
    }
    if p.flow_items.len() < LEAST_ORDERS || !p.flow_items.is_sorted_by(|a, b| a < b) {
        return Err("a sum of one order, or of one twice".into());
    }
    let pool = env.pool.as_ref().ok_or("no shielded account")?;
    let key = pool.flow_key.as_ref().ok_or("no Flow epoch key")?;
    let venue = flow_venue(&pool.shielded);
    let terms = AdmitStatement {
        venue,
        money: note_asset(NATIVE),
        goods: note_asset(pool.shielded.asset),
        ladder: pool.ladder,
        most: FLOW_ADMIT_MAX_LOTS,
    };
    let mut admitted = AdmittedFlow::new(terms, key);
    for i in &p.flow_items {
        let a = &p.items.get(*i as usize).ok_or("an order that is not in the batch")?.action;
        let MempoolAction::FlowCurveOrder { flow_ciphertext_wire_hex: x, flow_admit_hex, .. } = a else {
            return Err("something else than an order in the sum".to_string());
        };
        let proof = admission_proof(flow_admit_hex.as_deref())?;
        let c = FlowOrderCiphertext::from_bytes(&hex::decode(x).map_err(|e| e.to_string())?)
            .map_err(|e| format!("an order's ciphertext: {e:?}"))?;
        let note = intent_of(a).filter(|n| *n == c.escrow_note_cm && c.venue_id == venue).ok_or("a ciphertext of another order")?;
        admitted.push(note, &c, &proof, env.profile())?;
    }
    Ok(Some(admitted))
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
        p.check_rotation(&env.shares, seq)?;
        env.check_custody_inputs(seq, &p)?;
        if p.inputs() != bytes {
            return Err("not a batch's inputs, or something of them is opened already".into());
        }
        let (sum, orders) = sum_of(env, &p)?.map_or((None, vec![]), |(s, o)| (Some(Box::new(s)), o));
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
        Ok((Inputs { seal: batch_seal(&env.instance, seq, bytes)?, sum, orders, envelopes }, p))
    }
}

/// What shows that a quorum sealed the inputs of a batch, and that what it says of its envelopes is what they hold.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Shows {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seal: Option<SealWire>,
    /// For each envelope that is opened what opens it: [`Opening::to_bytes`].
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tickets_hex: Vec<String>,
}

/// What stands in the place of a batch's root in the proof that a slot was won, where a producer shows the seats that it may have these inputs sealed. It is the root of no batch.
pub fn won_for(inputs: &[u8]) -> Digest {
    digest50_framed(b"solana-squared.sealed-inputs/v1", &[inputs])
}

/// Whoever signs a batch's header sees first that what the batch says it opened is what the seats opened, of inputs that a quorum sealed. The sum of its orders it makes again with the batch.
pub fn check_opened(env: &Env, tickets: Option<&Tickets>, by: &Sealers, seq: u64, p: &PublicPart, how: &Shows) -> Result<(), String> {
    if !p.opens() {
        return Ok(());
    }
    let of = Inputs::read(env, tickets, seq, &p.inputs())?;
    by.check(how.seal.as_ref().ok_or("a batch that opened what nobody sealed")?, &of.seal)?;
    if p.opened_ggm_hex.is_empty() && how.tickets_hex.is_empty() {
        return Ok(());
    }
    let t = tickets.ok_or("envelopes in a network without tickets")?;
    if [p.opened_ggm_hex.len(), how.tickets_hex.len()] != [of.envelopes.len(); 2] {
        return Err("not an opening for each envelope".into());
    }
    for ((e, by), says) in of.envelopes.iter().zip(&how.tickets_hex).zip(&p.opened_ggm_hex) {
        let by = hex::decode(by).ok().and_then(|b| Opening::from_bytes(&b)).ok_or("not what opens an envelope")?;
        if hex::encode(t.open(e, &by)?.unwrap_or_default()) != says.to_ascii_lowercase() {
            return Err(format!("the envelope of ticket {} holds something else", e.ticket_j));
        }
    }
    Ok(())
}
