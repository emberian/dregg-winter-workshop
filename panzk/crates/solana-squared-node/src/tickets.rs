// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tickets that are used once, and the envelopes sealed under them ([`SingleUseTicketEnvelope`]).
//!
//! The manifest names one slab of tickets ([`SlabConfig`]): for each member the root of its public keys, one key a ticket. Whoever seals an envelope asks the sequencer for a ticket
//! ([`Tickets::told`]), and checks each member's key against the root that it pinned. So a sequencer that answers with other keys gets nothing sealed to them.
//!
//! A member gives out its key of a ticket for an envelope in the inputs that a quorum sealed ([`crate::anchor`]), and then has it no more. The log has which tickets those are, so a member that
//! starts again takes them out of its keys first ([`Keys::open`]). The keys of a ticket whose envelope is in no sealed inputs are never given.

use std::collections::BTreeSet;

use dsig_solana_wire::bridge_vault::Handoff;
use panzk_zkvm::solana_squared::slot_encrypt::{
    GgmEnvelopeError, GgmTicketMaster, Hash, Release, Setup, SingleUseTicketColumn, SingleUseTicketEnvelope, TicketSlab, TicketSlabTree, open_single_use_ticket, verify_all_ticket_columns,
    verify_single_use_column,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::config::{NetworkManifest, decode_hex_exact};
use crate::wire::{BinReader, BinWriter, WireMsg};

/// The slab of the first epoch. A network has no other yet.
const SLAB: u32 = 0;
/// Tickets that a maker of batches takes from the slab at a time, at the most. The log has them before anybody gets one, so none is given to two after a restart.
pub(crate) const TAKES: u32 = 32;

/// Whom envelopes are sealed to, as the manifest has it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlabConfig {
    pub seed_hex: String,
    pub epoch: u64,
    /// A power of two.
    pub tickets: u32,
    /// How many members open an envelope.
    pub threshold: u32,
    /// The root of each member's keys, in the roster's order.
    pub roots_hex: Vec<String>,
}

impl SlabConfig {
    pub fn slab(&self) -> Result<TicketSlab, String> {
        let roots = self.roots_hex.iter().map(|r| decode_hex_exact("ticket_slab.roots_hex", r)).collect::<Result<_, _>>()?;
        Ok(TicketSlab { seed: decode_hex_exact("ticket_slab.seed_hex", &self.seed_hex)?, epoch: self.epoch, slab_id: SLAB, tickets: self.tickets, threshold: self.threshold, roots })
    }
}

/// A member's tree of keys for the epoch of `r`, from the one secret of its votes and tickets.
fn master(r: &Handoff, member: u32, secret: &[u8; 32]) -> GgmTicketMaster {
    let mut h = blake3::Hasher::new_derive_key("solana-squared-node single-use ggm master v1");
    h.update(secret).update(&r.instance).update(&r.epoch.to_le_bytes()).update(&member.to_le_bytes());
    GgmTicketMaster::from_seed(member as usize, r.epoch, h.finalize().into())
}

fn bad(e: GgmEnvelopeError) -> String {
    format!("tickets: {e:?}")
}

/// Whether a committee can have tickets: an envelope is sealed to four at the least, and two or more open it.
pub fn takes(r: &Handoff) -> bool {
    r.committee_size >= 4 && r.committee_size - r.fault_bound >= 2
}

/// Make the slab of `tickets` tickets of the members whose secrets these are.
pub fn keygen(r: &Handoff, secrets: &[[u8; 32]], seed: Hash, tickets: u32) -> Result<SlabConfig, String> {
    let setup = Setup::new_single_use(seed, secrets.len()).map_err(|e| format!("tickets: {e:?}"))?;
    let roots = std::thread::scope(|s| {
        let work: Vec<_> = (0..).zip(secrets).map(|(i, x)| (i, x, &setup)).map(|(i, x, setup)| s.spawn(move || master(r, i, x).build_slab_tree(setup, SLAB, tickets).map(|t| t.root()))).collect();
        work.into_iter().map(|w| w.join().map_err(|_| "a member's tickets".to_string())?.map_err(bad)).collect::<Result<Vec<_>, _>>()
    })?;
    Ok(SlabConfig { seed_hex: hex::encode(seed), epoch: r.epoch, tickets, threshold: r.committee_size - r.fault_bound, roots_hex: roots.iter().map(hex::encode).collect() })
}

/// What everybody knows of the network's tickets.
pub struct Tickets {
    setup: Setup,
    pub slab: TicketSlab,
}

impl Tickets {
    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let Some(c) = &m.ticket_slab else { return Ok(None) };
        let (slab, r) = (c.slab()?, m.handoff()?);
        if slab.roots.len() != r.committee_size as usize || slab.epoch != r.epoch || !takes(&r) || !slab.tickets.is_power_of_two() || !(2..=r.committee_size).contains(&slab.threshold) {
            return Err("ticket_slab: not of this committee".into());
        }
        Ok(Some(Tickets { setup: Setup::new_single_use(slab.seed, slab.roots.len()).map_err(|e| format!("tickets: {e:?}"))?, slab }))
    }

    /// Whether `e` is sealed under a ticket of this slab.
    pub fn names(&self, e: &SingleUseTicketEnvelope) -> bool {
        (e.epoch, e.slab_id) == (self.slab.epoch, self.slab.slab_id) && e.ticket_j < self.slab.tickets
    }

    /// Whether this is the key of `ticket` that the member's root has.
    pub fn is_key(&self, ticket: u32, c: &SingleUseTicketColumn) -> bool {
        let s = &self.slab;
        s.roots.get(c.member).is_some_and(|root| verify_single_use_column(&self.setup, s.epoch, s.slab_id, ticket, s.tickets, root, c).is_ok())
    }

    /// What the sequencer answers to whoever asks for a ticket.
    pub fn told(&self, ticket: u32, columns: &[SingleUseTicketColumn]) -> Value {
        let s = &self.slab;
        json!({
            "slab": { "seed": hex::encode(s.seed), "epoch": s.epoch.to_string(), "slab": s.slab_id, "tickets": s.tickets, "threshold": s.threshold, "roots": s.roots.iter().map(hex::encode).collect::<Vec<_>>() },
            "ticket": ticket,
            "columns": columns.iter().map(|c| json!({ "member": c.member, "key": hex::encode(&c.u_bytes), "path": hex::encode(c.path.as_flattened()) })).collect::<Vec<_>>(),
        })
    }

    /// Open `e` with the members' keys and what they gave out for its ticket. What is not such a member's is left out. `Err`: too few are left. `Ok(None)`: enough are, and the
    /// envelope holds nothing, which whoever has the same finds as well.
    pub fn open(&self, e: &SingleUseTicketEnvelope, by: &Opening) -> Result<Option<Vec<u8>>, String> {
        let s = &self.slab;
        if !self.names(e) {
            return Err("an envelope under no ticket of this network".into());
        }
        let keys = verify_all_ticket_columns(&self.setup, s.epoch, s.slab_id, e.ticket_j, s.tickets, &s.roots, &by.columns).map_err(bad)?;
        let mut given = by.releases.clone();
        loop {
            match open_single_use_ticket(&self.setup, s.threshold as usize, &keys, e, &given) {
                Ok((_, holds)) => return Ok(Some(holds)),
                Err(GgmEnvelopeError::Ciphertext) => return Ok(None),
                Err(GgmEnvelopeError::InvalidRelease(m) | GgmEnvelopeError::DuplicateMember(m)) => {
                    let at = given.iter().rposition(|r| r.member == m).ok_or("a member that gave nothing")?;
                    given.remove(at);
                }
                Err(e) => return Err(bad(e)),
            }
        }
    }
}

/// What opens the envelope of one ticket: every member's key of it, and what enough of them gave out.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
    pub columns: Vec<SingleUseTicketColumn>,
    pub releases: Vec<Release>,
}

pub fn write_column(w: &mut BinWriter, c: &SingleUseTicketColumn) {
    w.u32(c.member as u32);
    w.u32(c.slab_id);
    w.u32(c.ticket_j);
    w.bytes(&c.u_bytes);
    w.bytes(c.path.as_flattened());
}

/// What shows somebody a member's key of a ticket.
pub fn column_msg(c: &SingleUseTicketColumn) -> WireMsg {
    let mut w = BinWriter::new();
    write_column(&mut w, c);
    WireMsg::TicketColumn { ticket: c.ticket_j, column_hex: hex::encode(w.finish()) }
}

pub fn read_column(r: &mut BinReader<'_>) -> Option<SingleUseTicketColumn> {
    let (member, slab_id, ticket_j, u_bytes) = (r.u32()? as usize, r.u32()?, r.u32()?, r.vec(1 << 14)?);
    let path = r.vec(32 * 32)?;
    let (path, rest) = path.as_chunks::<32>();
    rest.is_empty().then(|| SingleUseTicketColumn { member, slab_id, ticket_j, u_bytes, path: path.to_vec() })
}

impl Opening {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(self.columns.len() as u32);
        self.columns.iter().for_each(|c| write_column(&mut w, c));
        w.bytes(&encode_releases(&self.releases));
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let n = r.u32().filter(|n| *n <= 2_048)?;
        let of = Opening { columns: (0..n).map(|_| read_column(&mut r)).collect::<Option<_>>()?, releases: decode_releases(r.slice(1 << 24)?)? };
        r.is_empty().then_some(of)
    }
}

/// What members gave out, each of one ticket.
pub fn encode_releases(all: &[Release]) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(all.len() as u32);
    for r in all {
        w.u32(r.member as u32);
        w.bytes(&r.bytes);
    }
    w.finish()
}

pub fn decode_releases(b: &[u8]) -> Option<Vec<Release>> {
    let mut r = BinReader::new(b);
    let n = r.u32().filter(|n| *n <= 4_096)?;
    let all = (0..n).map(|_| Some(Release { member: r.u32()? as usize, bytes: r.vec(1 << 14)? })).collect::<Option<_>>()?;
    r.is_empty().then_some(all)
}

/// A member's keys of the slab.
pub struct Keys {
    master: GgmTicketMaster,
    /// What it shows of them, of all: it is made before any is taken out.
    tree: TicketSlabTree,
    /// Those that it can give out no more.
    used: BTreeSet<(u32, u32)>,
}

impl Keys {
    /// The keys of `member`, without those that the log says it gave out.
    pub fn open(t: &Tickets, r: &Handoff, member: u32, secret: &[u8; 32], used: &BTreeSet<(u32, u32)>) -> Result<Self, String> {
        let mut master = master(r, member, secret);
        let tree = master.build_slab_tree(&t.setup, t.slab.slab_id, t.slab.tickets).map_err(bad)?;
        if t.slab.roots.get(member as usize) != Some(&tree.root()) {
            return Err("the manifest names other keys of tickets than this member's".into());
        }
        for &(slab, j) in used {
            master.puncture_excluded(slab, j);
        }
        Ok(Keys { master, tree, used: used.clone() })
    }

    pub fn column(&self, ticket: u32) -> Result<SingleUseTicketColumn, String> {
        self.tree.open_column(ticket).map_err(bad)
    }

    pub fn is_used(&self, ticket: u32) -> bool {
        self.used.contains(&(SLAB, ticket))
    }

    /// Give out the keys of these tickets, in their order. After this the member has them no more: the log is to have what this returns before anybody else.
    pub fn give(&mut self, t: &Tickets, tickets: &[u32]) -> Result<Vec<Release>, String> {
        if let Some(j) = tickets.iter().find(|j| self.is_used(**j)) {
            return Err(format!("the keys of ticket {j} were given out before"));
        }
        tickets
            .iter()
            .map(|&j| {
                self.used.insert((SLAB, j));
                self.master.release_and_puncture(&t.setup, SLAB, j).map(|r| r.into_release()).map_err(bad)
            })
            .collect()
    }
}

/// The tickets that a maker of batches has to give. Where there are many producers the slab is shared out among them by runs, one after another, so no two of them give one ticket and none asks another.
pub struct Stock {
    /// Which of how many producers it is, and how many tickets a run has.
    of: (u32, u32),
    run: u32,
    /// How many of its runs the log has as taken, the next ticket of the last one, and where that ends.
    runs: u32,
    next: u32,
    end: u32,
}

impl Stock {
    /// After a restart it goes on behind all of its own that the log says were taken.
    pub fn after(t: Option<&Tickets>, of: (u32, u32), taken: &BTreeSet<(u32, u32)>) -> Self {
        let tickets = t.map_or(0, |t| t.slab.tickets);
        // Everybody has some of a small slab.
        let run = if of.1 > 1 { TAKES.min(tickets / (4 * of.1)).max(1) } else { TAKES };
        let own = |j: u32| (j / run % of.1 == of.0).then_some(j / run / of.1 + 1);
        let runs = taken.iter().filter(|t| t.0 == SLAB).filter_map(|t| own(t.1)).max().unwrap_or(0);
        Stock { of, run, runs, next: 0, end: 0 }
    }

    fn first(&self, run: u32) -> u32 {
        run.saturating_mul(self.of.1).saturating_add(self.of.0).saturating_mul(self.run)
    }

    /// Its run `n`, as the log has it.
    fn at(&self, t: &Tickets, n: u32) -> Option<(u32, u32, u32)> {
        let first = Some(self.first(n)).filter(|f| *f < t.slab.tickets)?;
        Some((SLAB, first, (first + self.run).min(t.slab.tickets) - 1))
    }

    /// What is to be in the log before [`Self::take`] gives another ticket: from which to which. `None`: it has some.
    pub fn wants(&self, t: &Tickets) -> Result<Option<(u32, u32, u32)>, String> {
        if self.next < self.end {
            return Ok(None);
        }
        self.at(t, self.runs).map(Some).ok_or_else(|| "every ticket that this node has of the network's slab is given out: no envelope can be sealed with one of its own any more".into())
    }

    /// The log has the run that [`Self::wants`] named.
    pub fn has(&mut self, run: (u32, u32, u32)) {
        (self.next, self.end) = (run.1, run.2 + 1);
        self.runs += 1;
    }

    pub fn take(&mut self) -> Option<u32> {
        let j = Some(self.next).filter(|j| *j < self.end)?;
        self.next += 1;
        Some(j)
    }

    /// The next `n` tickets that it will give: the members' keys of them can be here before somebody asks, when a member may be away.
    pub fn ahead(&self, t: &Tickets, n: usize) -> Vec<u32> {
        (self.next..self.end).chain((self.runs..).map_while(|r| self.at(t, r)).flat_map(|r| r.1..=r.2)).take(n).collect()
    }

    /// All that were taken, for a log that is written anew.
    pub fn taken(&self, t: &Tickets) -> Vec<(u32, u32, u32)> {
        (0..self.runs).filter_map(|r| self.at(t, r)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::slot_encrypt::seal_single_use_ticket;

    fn roster() -> Handoff {
        Handoff { instance: [7; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: [0; 32], committee_size: 4, fault_bound: 1, quorum: 3 }
    }

    /// A ticket's keys are given out once, also by a member that has forgotten all but its log, and those of another ticket open nothing.
    #[test]
    fn a_ticket_is_used_once_and_opens_its_own_envelope() {
        let (r, secrets) = (roster(), [[1; 32], [2; 32], [3; 32], [4; 32]]);
        let c = keygen(&r, &secrets, [9; 32], 8).unwrap();
        let slab = c.slab().unwrap();
        let t = Tickets { setup: Setup::new_single_use(slab.seed, 4).unwrap(), slab };
        let open = |used: &BTreeSet<_>| -> Vec<Keys> { (0..).zip(&secrets).map(|(i, s)| Keys::open(&t, &r, i, s, used).unwrap()).collect() };
        let mut keys = open(&BTreeSet::new());
        let columns = |keys: &[Keys], j: u32| keys.iter().map(|k| k.column(j).unwrap()).collect::<Vec<_>>();
        let sealed = |j: u32, what: &[u8]| {
            let u = verify_all_ticket_columns(&t.setup, 0, SLAB, j, 8, &t.slab.roots, &columns(&keys, j)).unwrap();
            seal_single_use_ticket(&t.setup, 0, SLAB, j, 3, &u, None, what, &[j as u8 + 1; 32]).unwrap().0
        };
        let (one, two) = (sealed(3, b"one"), sealed(5, b"two"));
        let mut by = Opening { columns: columns(&keys, 3), releases: vec![] };
        for k in &mut keys[..3] {
            by.releases.extend(k.give(&t, &[3]).unwrap());
            assert!(k.give(&t, &[3]).is_err());
        }
        assert_eq!(Opening::from_bytes(&by.to_bytes()).unwrap(), by);
        assert_eq!(t.open(&one, &by).unwrap().unwrap(), b"one");
        // Two members are too few, and one that gives something else counts for nothing.
        let mut few = by.clone();
        few.releases[1].bytes[0] ^= 0x11;
        assert!(t.open(&one, &few).is_err());
        // The envelope of another ticket stays shut, whichever columns come with it.
        assert!(t.open(&two, &by).is_err());
        assert!(t.open(&two, &Opening { columns: columns(&keys, 5), releases: by.releases.clone() }).is_err());
        // One that was bent holds nothing, and says so to everybody.
        let mut bent = one.clone();
        *bent.ciphertext.last_mut().unwrap() ^= 1;
        assert_eq!(t.open(&bent, &by), Ok(None));
        // After a restart by the log.
        let mut again = open(&BTreeSet::from([(SLAB, 3)]));
        assert!(again[0].give(&t, &[3]).is_err() && again[0].give(&t, &[5]).is_ok());
        assert_eq!(again[1].column(3).unwrap(), by.columns[1]);
    }

    /// No ticket is given to two, whenever the sequencer goes down.
    #[test]
    fn the_sequencer_gives_each_ticket_to_one() {
        let c = keygen(&roster(), &[[1; 32], [2; 32], [3; 32], [4; 32]], [9; 32], 64).unwrap();
        let slab = c.slab().unwrap();
        let t = Tickets { setup: Setup::new_single_use(slab.seed, 4).unwrap(), slab };
        for makers in [1, 3] {
            let (mut logs, mut given) = (vec![BTreeSet::new(); makers as usize], BTreeSet::new());
            for life in 0..2 {
                for i in 0..makers {
                    let log = &mut logs[i as usize];
                    let mut s = Stock::after(Some(&t), (i, makers), log);
                    for _ in 0..3 {
                        let ahead = s.ahead(&t, 1);
                        if let Some(run) = s.wants(&t).unwrap() {
                            log.extend((run.1..=run.2).map(|j| (run.0, j)));
                            s.has(run);
                        }
                        let j = s.take().unwrap();
                        assert!(given.insert(j), "maker {i} of {makers}, life {life}");
                        assert_eq!(ahead, [j]);
                    }
                    // A log that is written anew has the same of it, and what others gave does not count as its own.
                    let own = s.taken(&t).iter().flat_map(|r| (r.1..=r.2).map(|j| (r.0, j))).collect::<BTreeSet<_>>();
                    assert_eq!(own, *log);
                }
            }
            let all = logs.iter().flatten().copied().collect();
            for (i, log) in (0..makers).zip(&logs) {
                let [mine, with] = [log, &all].map(|l| Stock::after(Some(&t), (i, makers), l).ahead(&t, 64));
                assert_eq!(mine, with);
                assert_eq!(mine.is_empty(), makers == 1);
            }
        }
    }
}
