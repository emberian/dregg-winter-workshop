// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the members have the sequencer take in: whoever is turned away there gives an action to a member (`POST /focil`), and the members sign no inputs of a batch that leave it out while it could run
//! ([`panzk_zkvm::solana_squared::focil`], Lean `PanZk.Zkvm.FocilInclusionList`).
//!
//! A member lists what it was given for the batch after the one that is made now, and sends the list, with the actions, to the sequencer and to the other members. When a batch's number has come a member
//! takes no list of that number any more, and the sequencer still does until it shows the inputs: so it has what the members have, one batch's time before they ask for it. A list that reaches only
//! members costs that batch its seal and no more; the next lists have the action again.
//!
//! Test each demand against the state before the batch. Only higher-ranked transactions can take its room or conflict with its account ([`Lists::check`]).
//! At an equal rate two demands rank by their digests. An action that no list names holds an account against a demand only at a higher rate: it is the sequencer's to make, and so is its digest.
//! A batch without a seal opens no order and no envelope, but it is a batch: this holds back what a sequencer earns by its private orders, and does not stop a ledger whose sequencer leaves somebody out.
//! What is signed for one slot of the ledger is good in one batch alone, so it is signed for the batch that the member names in its answer. A network where nobody sends anything makes no batch for a
//! list's sake before that one.
//! A member whose state is behind the batches that are made judges nothing: where they come faster than their proofs, a list is a request, and no more.
//! Not everything can be listed ([`listed`]): what only the sequencer can sign or prove, and what is encrypted.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use ed25519_dalek::SigningKey;
use panzk_zkvm::checked;
use panzk_zkvm::solana_squared::focil::{FocilInclusionList, FocilRules, ObservedLists, RefusalReason, TxEntry, verify_anchor_satisfies_focil};

use crate::book::{DeskState, Draft, Env, MOST_ITEMS, PublicItem, PublicPart};
use crate::markets::MarketAct;
use crate::wire::{AgentAct, MempoolAction};

/// What one list may name.
const LIST_BYTES: u64 = 1 << 20;
const LIST_ENTRIES: usize = 256;
/// Batches for which a member lists an action again.
const TIMES: u64 = 8;
/// Numbers before and after the current one whose lists are kept.
const NEAR: u64 = 2;

type Id = [u8; 32];

/// Lamports offered to the ledger. Payments to an agent or a market are not transaction fees.
fn lamport_fee(action: &MempoolAction) -> u64 {
    use crate::claims::Act;
    use MempoolAction::*;
    match action.does() {
        TransferOrExit { fee, .. } | AcrossInstances { fee, .. } | FissionOrder { fee, .. }
        | Shield { fee, .. } | LandNote { fee, .. } | ShieldedExit { fee, .. } | AgileMove { fee, .. }
        | ReverseOrderFund { fee, .. } | BountyFund { fee, .. } | KernelBountyFund { fee, .. } | EvmAccountStep { fee, .. } => *fee,
        SettleBelow(s) => s.fee,
        Message { message_hex, .. } | SettleChild { above: crate::wire::SignedMessage { message_hex, .. }, .. } => {
            use panzk_zkvm::solana_slot::partial_zk::{parse_solana_message, transaction_fee};
            crate::book::unhex("a message", message_hex).and_then(|m| transaction_fee(&parse_solana_message(&m)?)).unwrap_or(0)
        }
        Market { act } => match act {
            MarketAct::Order { fee, .. } | MarketAct::Quote { fee, .. } | MarketAct::Basket { fee, .. }
            | MarketAct::MintRange { fee, .. } | MarketAct::DarkLadderPost { fee, .. }
            | MarketAct::DarkLadderSweep { fee, .. } | MarketAct::DarkLadderTapOut { fee, .. } => *fee,
            MarketAct::Claims { of } => match of {
                Act::Split { fee, .. } | Act::Merge { fee, .. } | Act::Redeem { fee, .. }
                | Act::Bid { fee, .. } | Act::Take { fee, to: Some(_), .. } | Act::SeedDealer { fee, .. }
                | Act::BearerTransfer { fee, .. } | Act::AutopoieticVenue { fee, .. } | Act::DealerTrade { fee, .. } | Act::PolytopeCover { fee, .. } => *fee,
                _ => 0,
            },
            _ => 0,
        },
        _ => 0,
    }
}

/// Size, fee rate and digest are all determined by the public item.
fn entry_of(item: &PublicItem) -> TxEntry {
    let b = serde_json::to_vec(item).expect("an item is JSON");
    let bytes = b.len() as u64;
    TxEntry { digest: blake3::derive_key("solana-squared-node listed action v1", &b), bytes, fee_rate: lamport_fee(&item.action) / bytes }
}

/// How a list names `action`, if it may.
pub fn listed(action: &MempoolAction) -> Result<TxEntry, String> {
    let mut a = action.clone();
    match a.does_mut() {
        MempoolAction::ShieldedFaucet { .. } | MempoolAction::Market { act: MarketAct::Fund { .. } } => return Err("the sequencer alone signs this payment".into()),
        MempoolAction::AgentMove { what: AgentAct::Crank { shown_hex: None }, .. } => return Err("the sequencer adds what this agent thinks: send it with that".into()),
        MempoolAction::FlowCurveOrder { .. } | MempoolAction::SealedGgEnvelope { .. } => return Err("nobody but the sequencer can say whether this is good".into()),
        MempoolAction::ReserveBlindTicket { .. } | MempoolAction::SubmitBlindOrder { .. } => return Err("this is of one batch's tickets".into()),
        _ => {}
    }
    let e = entry_of(&action.clone().into());
    if e.bytes > LIST_BYTES { Err(format!("{} bytes, and a list takes {LIST_BYTES}", e.bytes)) } else { Ok(e) }
}

/// The lists for one batch, and the actions in them.
struct Seen {
    lists: ObservedLists,
    actions: BTreeMap<Id, MempoolAction>,
}

impl Seen {
    fn new(instance: Id, seq: u64) -> Self {
        Seen { lists: ObservedLists::new(FocilRules { instance, log_seq: seq, max_il_bytes: LIST_BYTES, cap_bytes: MOST_ITEMS as u64 }), actions: BTreeMap::new() }
    }

    /// The listed actions that are not among `items`, each once.
    fn missing(&self, items: &[PublicItem]) -> Vec<(Id, MempoolAction)> {
        let mut had: BTreeSet<Id> = items.iter().map(|i| entry_of(i).digest).collect();
        let all = self.lists.lists().iter().flat_map(|l| &l.entries);
        all.filter(|e| had.insert(e.digest)).filter_map(|e| Some((e.digest, self.actions.get(&e.digest)?.clone()))).collect()
    }
}

/// What came of a list.
#[derive(Debug)]
pub enum Heard {
    /// It says nothing new, or it came when no more lists of its batch are taken.
    Nothing,
    /// Its actions.
    New(Vec<MempoolAction>),
    /// Its seat signed another for this batch, and none of its lists counts: the two, for those who have one.
    Twice(Box<[FocilInclusionList; 2]>),
}

/// The lists that a member or the sequencer has.
#[derive(Default)]
pub struct Lists(BTreeMap<u64, Seen>);

impl Lists {
    /// Take a list with its actions. `now` is the number of the batch that is made, and `open` the first whose lists are still taken. An entry whose action did not come demands nothing.
    pub fn hear(&mut self, instance: Id, keys: &[Id], (now, open): (u64, u64), list: FocilInclusionList, actions: Vec<MempoolAction>) -> Result<Heard, String> {
        self.0 = self.0.split_off(&now.saturating_sub(NEAR));
        let seq = list.log_seq;
        if !(now.saturating_sub(NEAR)..=now + NEAR).contains(&seq) || list.entries.len() > LIST_ENTRIES {
            return Err("a list of another time, or one that is too long".into());
        }
        // A late one can still show that its seat signed two.
        let has = |s: &Seen| s.lists.lists().iter().any(|l| l.seat == list.seat);
        if seq < open && !self.0.get(&seq).is_some_and(has) {
            return Ok(Heard::Nothing);
        }
        let is_of = |e: &TxEntry| list.entries.contains(e);
        let actions: Vec<(TxEntry, MempoolAction)> = actions.into_iter().take(LIST_ENTRIES).filter_map(|a| Some((listed(&a).ok().filter(is_of)?, a))).collect();
        let mut fresh = Seen::new(instance, seq);
        let s = self.0.get_mut(&seq).unwrap_or(&mut fresh);
        let (seat, had) = (list.seat, (s.lists.lists().len(), s.lists.equivocations().len()));
        let r = s.lists.admit(list, keys);
        let now_has = (s.lists.lists().len(), s.lists.equivocations().len());
        let heard = match r {
            Err(RefusalReason::FocilEquivocation { .. }) if now_has.1 > had.1 => Heard::Twice(Box::new(s.lists.equivocations()[&seat].clone())),
            Err(RefusalReason::FocilEquivocation { .. }) => Heard::Nothing,
            Err(e) => return Err(e.to_string()),
            Ok(()) if seq < open => Heard::Nothing,
            // The same list may come again with more of its actions.
            Ok(()) => {
                let new: Vec<_> = actions.into_iter().filter(|a| s.actions.insert(a.0.digest, a.1.clone()).is_none()).map(|a| a.1).collect();
                if new.is_empty() && now_has.0 == had.0 { Heard::Nothing } else { Heard::New(new) }
            }
        };
        if !fresh.lists.lists().is_empty() {
            self.0.insert(seq, fresh);
        }
        Ok(heard)
    }

    /// The actions listed for batch `seq` that are not among `items`.
    pub fn missing(&self, seq: u64, items: &[PublicItem]) -> Vec<(Id, MempoolAction)> {
        self.0.get(&seq).map(|s| s.missing(items)).unwrap_or_default()
    }

    /// Whether the inputs `p` of batch `seq` have what the lists of that batch demand. `pre` is the state before it, if this member has it. The inputs are run only where they lack something listed.
    pub fn check(&self, env: &mut Env, pre: Option<&DeskState>, seq: u64, p: &PublicPart) -> Result<(), String> {
        let missing = self.missing(seq, &p.items);
        let Some(seen) = self.0.get(&seq).filter(|_| !missing.is_empty()) else { return Ok(()) };
        // A member that is behind cannot say whether what is missing would run. If it refused, anybody could take the seals of a busy network by listing what never runs.
        let Some(pre) = pre.filter(|s| s.seq == seq) else { return Ok(()) };
        if pre.ledger.inbox != p.inbox {
            return Err("inputs that begin elsewhere in L1's queue".into());
        }
        let entries = p.entries()?;
        let rank = |e: &TxEntry| (Reverse(e.fee_rate), e.digest);
        // Whoever makes an action picks its digest. Between two that members were given, the lower one is nobody's choice against the other.
        // The sequencer adds what it likes, as often as it takes to come out lower, so what no list names needs a higher rate.
        let demanded = |e: &TxEntry| seen.lists.lists().iter().any(|l| l.entries.contains(e));
        let outranks = |other: &TxEntry, e: &TxEntry| if demanded(other) { rank(other) < rank(e) } else { other.fee_rate > e.fee_rate };
        let mut owed = Vec::new();
        for (_, action) in missing {
            let item = PublicItem::from(action);
            // Neither earlier demands nor any proposed item may consume this trial's room or nonce.
            if Draft::new(env, pre, &entries)?.offer(env, item.clone()).is_ok() {
                owed.push(item);
            }
        }
        checked::none_waits()?;
        if owed.is_empty() {
            return Ok(());
        }
        let mut batch = Draft::new(env, pre, &entries)?;
        let mut runs = Vec::new();
        let mut conflicts = BTreeMap::<_, Vec<_>>::new();
        for item in &p.items {
            if batch.offer(env, item.clone()).is_ok() {
                let e = entry_of(item);
                for key in crate::book::touches(env, &item.action) {
                    conflicts.entry(key).or_default().push((e, item));
                }
                runs.push(e);
            }
        }
        let mut valid: BTreeMap<_, _> = runs.iter().map(|e| (e.digest, *e)).collect();
        for item in owed {
            let e = entry_of(&item);
            // Sharing an address alone need not exclude either action. Require a higher-ranked
            // included action which runs by itself and actually blocks this demand.
            let mut excluded = false;
            let mut tried = BTreeSet::new();
            for key in crate::book::touches(env, &item.action) {
                for (other, candidate) in conflicts.get(&key).into_iter().flatten() {
                    if outranks(other, &e) && tried.insert(other.digest) {
                        let mut pair = Draft::new(env, pre, &entries)?;
                        if pair.offer(env, (*candidate).clone()).is_ok() && pair.offer(env, item.clone()).is_err() {
                            excluded = true;
                            break;
                        }
                    }
                }
                if excluded { break; }
            }
            if !excluded {
                valid.insert(e.digest, e);
            }
        }
        checked::none_waits()?;
        verify_anchor_satisfies_focil(&runs, &seen.lists, |e| valid.get(&e.digest) == Some(e)).map_err(|e| e.to_string())
    }

    /// How many lists there are of each batch.
    pub fn counts(&self) -> BTreeMap<u64, usize> {
        self.0.iter().map(|(seq, s)| (*seq, s.lists.lists().len())).collect()
    }
}

/// What a member was given to list.
#[derive(Default)]
pub struct Given {
    waits: Vec<(TxEntry, MempoolAction, u64)>,
    /// Its last list: a member signs one a batch.
    last: Option<(FocilInclusionList, Vec<MempoolAction>)>,
}

impl Given {
    /// Keep `action`, which is to be listed for the batches after `now`.
    pub fn take(&mut self, action: MempoolAction, now: u64) -> Result<Id, String> {
        let e = listed(&action)?;
        if self.waits.iter().any(|w| w.0 == e) {
            return Ok(e.digest);
        }
        if self.waits.len() >= LIST_ENTRIES || self.waits.iter().map(|w| w.0.bytes).sum::<u64>() + e.bytes > LIST_BYTES {
            return Err("this member's list is full: try again, or ask another member".into());
        }
        self.waits.push((e, action, now + TIMES));
        Ok(e.digest)
    }

    /// Nobody needs to list these any more.
    pub fn has(&mut self, items: &[PublicItem]) {
        if !self.waits.is_empty() {
            let there: BTreeSet<Id> = items.iter().map(|i| entry_of(i).digest).collect();
            self.waits.retain(|w| !there.contains(&w.0.digest));
        }
    }

    /// This member's list for the batch after `now`, the same whenever it is asked for: none where it has nothing to list.
    pub fn list(&mut self, key: &SigningKey, instance: Id, seat: u16, now: u64) -> Option<&(FocilInclusionList, Vec<MempoolAction>)> {
        if self.last.as_ref().is_none_or(|l| l.0.log_seq <= now) {
            self.waits.retain(|w| w.2 > now);
            if self.waits.is_empty() {
                return None;
            }
            let (entries, actions) = self.waits.iter().map(|w| (w.0, w.1.clone())).unzip();
            self.last = Some((FocilInclusionList::sign(key, instance, now + 1, seat, entries), actions));
        }
        self.last.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const INST: Id = [7; 32];

    fn key(i: u8) -> SigningKey {
        SigningKey::from_bytes(&[i + 1; 32])
    }

    fn keys() -> Vec<Id> {
        (0..4).map(|i| key(i).verifying_key().to_bytes()).collect()
    }

    fn name(i: u8) -> MempoolAction {
        MempoolAction::Name { tx_hex: hex::encode([i; 40]) }
    }

    /// Actions are compared by all that they say.
    fn said(x: impl std::fmt::Debug) -> String {
        format!("{x:?}")
    }

    fn list(seat: u8, now: u64, of: &[MempoolAction]) -> (FocilInclusionList, Vec<MempoolAction>) {
        let mut g = Given::default();
        of.iter().for_each(|a| drop(g.take(a.clone(), now).unwrap()));
        g.list(&key(seat), INST, seat.into(), now).unwrap().clone()
    }

    #[test]
    fn a_member_signs_one_list_a_batch() {
        let mut g = Given::default();
        assert!(g.list(&key(0), INST, 0, 4).is_none());
        g.take(name(1), 4).unwrap();
        let first = g.list(&key(0), INST, 0, 4).unwrap().clone();
        assert_eq!((first.0.log_seq, first.1.len()), (5, 1));
        // What comes later is in the next one.
        g.take(name(2), 4).unwrap();
        assert_eq!(said(g.list(&key(0), INST, 0, 4)), said(Some(&first)));
        assert_eq!(g.list(&key(0), INST, 0, 5).unwrap().1.len(), 2);
        g.has(&[name(1).into()]);
        assert_eq!(said(&g.list(&key(0), INST, 0, 6).unwrap().1), said([name(2)]));
        assert!(g.list(&key(0), INST, 0, 4 + TIMES).is_none());
    }

    #[test]
    fn a_list_is_taken_in_its_time_and_demands_what_came_with_it() {
        let mut l = Lists::default();
        let (a, with) = list(1, 4, &[name(1), name(2)]);
        assert!(matches!(l.hear(INST, &keys(), (9, 10), a.clone(), with.clone()), Err(_)));
        assert_eq!(said(l.hear(INST, &keys(), (5, 6), a.clone(), with.clone())), said(Ok::<_, String>(Heard::Nothing)), "batch 5 has begun");
        assert!(l.missing(5, &[]).is_empty());
        // One of its actions did not come, and one is there that it does not name.
        assert_eq!(said(l.hear(INST, &keys(), (4, 5), a.clone(), vec![name(2), name(3)])), said(Ok::<_, String>(Heard::New(vec![name(2)]))));
        assert_eq!(said(l.missing(5, &[]).into_iter().map(|m| m.1).collect::<Vec<_>>()), said([name(2)]));
        assert!(l.missing(5, &[name(2).into()]).is_empty() && l.missing(6, &[]).is_empty());
        assert_eq!(said(l.hear(INST, &keys(), (5, 6), a.clone(), with.clone())), said(Ok::<_, String>(Heard::Nothing)), "too late for the other");
        assert_eq!(said(l.hear(INST, &keys(), (4, 5), a.clone(), with.clone())), said(Ok::<_, String>(Heard::New(vec![name(1)]))));
        assert_eq!(said(l.hear(INST, &keys(), (4, 5), a, with)), said(Ok::<_, String>(Heard::Nothing)));
        assert_eq!(l.missing(5, &[]).len(), 2);
    }

    #[test]
    fn a_member_with_two_lists_demands_nothing_also_when_the_second_is_late() {
        let mut l = Lists::default();
        let ((a, with), (b, other)) = (list(1, 4, &[name(1)]), list(1, 4, &[name(2)]));
        l.hear(INST, &keys(), (4, 5), a.clone(), with).unwrap();
        assert_eq!(said(l.hear(INST, &keys(), (5, 6), b.clone(), other.clone())), said(Ok::<_, String>(Heard::Twice(Box::new([a, b.clone()])))));
        assert!(l.missing(5, &[]).is_empty());
        assert_eq!(said(l.hear(INST, &keys(), (5, 6), b, other)), said(Ok::<_, String>(Heard::Nothing)));
    }

    #[test]
    fn a_solana_message_pays_for_its_required_signature() {
        // Legacy header, one signer, recent block hash, no instructions.
        let raw = [&[1, 0, 0, 1][..], &[7; 32], &[8; 32], &[0]].concat();
        let item = MempoolAction::Message { message_hex: hex::encode(raw), signatures_hex: vec![] };
        let e = listed(&item).unwrap();
        assert_eq!(e.fee_rate, 5_000 / e.bytes);
        assert!(e.fee_rate > 0);
    }

    #[test]
    fn a_seat_cannot_supply_the_fee_rate_or_size() {
        let action = name(4);
        let mut entry = listed(&action).unwrap();
        entry.fee_rate = u64::MAX;
        let list = FocilInclusionList::sign(&key(0), INST, 5, 0, vec![entry]);
        let mut lists = Lists::default();
        lists.hear(INST, &keys(), (4, 5), list, vec![action]).unwrap();
        assert!(lists.missing(5, &[]).is_empty());
    }

    #[cfg(feature = "litesvm-backend")]
    #[test]
    fn only_a_better_order_can_hold_the_listed_account() {
        use panzk_zkvm::solana_squared::fission::{Ask, Order};
        use panzk_zkvm::solana_squared::step::wide;
        let (mut n, user, other) = crate::markets::tests::two();
        let venue = n.e().clmm;
        let order = |u: &crate::markets::tests::User, fee, amount| {
            let owner_key = u.at(0);
            let nonce = n.state.ledger.get(&owner_key).unwrap().as_vk().unwrap().nonce;
            let o = Order { pool: wide(&venue), asset: n.e().asset, ask: Ask { sell: false, amount, least: 1 }, fee, until: n.slot() };
            let signature_hex = u.sign(&o.signed_digest(&n.member.inst, &owner_key, nonce));
            MempoolAction::Market { act: MarketAct::Order {
                venue, owner_key, signer_pubkey_hex: u.hex(), sell: false, amount, least: 1, limit: None, fee, until: n.slot(), signature_hex,
            }}
        };
        let low = order(&user, 500, 100_000_000);
        let high = order(&user, 50_000, 100_000_000);
        let unrelated = order(&other, 90_000, 100_000_000);
        let tie = order(&user, 500, 100_000_001);
        let e = listed(&high).unwrap();
        assert_eq!(e.fee_rate, 50_000 / e.bytes);
        let seq = n.state.seq;
        let mut all = |asked: &[MempoolAction], included: &[MempoolAction]| {
            let (l, a) = list(0, seq - 1, asked);
            let mut lists = Lists::default();
            lists.hear(INST, &keys(), (seq, seq), l, a).unwrap();
            let p = PublicPart { inbox: n.state.ledger.inbox, items: included.iter().cloned().map(Into::into).collect(), ..Default::default() };
            lists.check(&mut n.member, Some(&n.state), seq, &p).is_ok()
        };
        let mut accepts = |asked: &MempoolAction, included: &[MempoolAction]| all(std::slice::from_ref(asked), included);
        assert!(!accepts(&high, &[]));
        assert!(!accepts(&high, &[low.clone(), unrelated]));
        assert!(accepts(&low, &[high]));
        let (first, second) = if listed(&low).unwrap().digest < listed(&tie).unwrap().digest { (low, tie) } else { (tie, low) };
        // At an equal rate what no list names holds the account against neither: a digest is its maker's to choose.
        assert!(!accepts(&first, std::slice::from_ref(&second)));
        assert!(!accepts(&second, std::slice::from_ref(&first)));
        // Of two demands for one account the lower digest is owed, and the other is excused for it.
        let both = [first.clone(), second.clone()];
        assert!(all(&both, &[first]));
        assert!(!all(&both, &[second]));
    }

    #[test]
    fn what_the_sequencer_alone_can_make_is_not_listed() {
        assert!(listed(&MempoolAction::ShieldedFaucet { payment_address_hex: String::new() }).is_err());
        assert!(listed(&MempoolAction::Name { tx_hex: "00".repeat(1 << 20) }).is_err());
    }
}
