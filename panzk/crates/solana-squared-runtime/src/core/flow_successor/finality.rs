// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement of the headers in a proposed Flow grant, on the independent
//! staker bridge. A successful SETTLE has no field for the grant commitment.
//! It cannot authorize the reshare, even with an exact execution replay.
//!
//! This reader is limited to the fixture's single-bank LiteSVM. Its successful
//! transaction history is available directly. An arbitrary RPC's transaction
//! search is only a source of candidates, not a proof of successful execution.
#![cfg(feature = "litesvm-backend")]

use super::{CheckedGrantCandidate, Common, Cut, Hash, Header, HostKeccak256, NetworkManifest, Policy};
use crate::l1::{FinalizedTx, InMemoryLiteSvmL1, L1Account, L1Rpc};
use dsig_solana_wire::{
    bridge_vault as vault,
    finality::{self, Final, certified_with},
    samasika::{self, Staker, Tip},
};
use panzk_zkvm::solana_squared::blind_seq::Phase;
use solana_address::Address as Pubkey;

/// The two certified positions, not a Finalized. Borrow the candidate to
/// keep the local comparison distinct from what the bridge actually wrote.
pub(super) struct SettledExecution<'a> {
    candidate: &'a CheckedGrantCandidate,
    history: &'a [Header],
    at_cut: Final,
    through: Final,
    anchor_public: Option<panzk_zkvm::solana_squared::Digest>,
}

impl SettledExecution<'_> {
    pub(super) fn candidate(&self) -> &CheckedGrantCandidate { self.candidate }
    pub(super) fn at_cut(&self) -> Final { self.at_cut }
    pub(super) fn anchor_public(&self) -> Option<panzk_zkvm::solana_squared::Digest> { self.anchor_public }
    pub(super) fn through(&self) -> Final { self.through }

    /// Zero-based. The header at the boundary's next number is the first
    /// later settlement. Its before and after states can be compared with
    /// an independent transition witness. Its existence is no such witness.
    pub(super) fn header(&self, seq: u64) -> Option<&Header> {
        self.history.get(usize::try_from(seq).ok()?)
    }
}

const LOADER: Pubkey = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");

fn program_data(id: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[id.as_ref()], &LOADER).0
}

fn record(program: &Pubkey, instance: &Hash, seq: u64) -> Pubkey {
    Pubkey::find_program_address(&[vault::BATCH_SEED, instance, &seq.to_le_bytes()], program).0
}

fn word(v: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(v[at..at + 8].try_into().expect("fixed-size bridge vault"))
}

struct Bank<'a> {
    data: &'a [u8],
    voters: Vec<Staker>,
}

impl<'a> Bank<'a> {
    // One finalized read includes the executable, its immutable backing
    // account, the vault and the actual owners' staker accounts. The usual
    // observe_vault/program_bytes calls can read different confirmed banks.
    fn check(
        m: &NetworkManifest, p: &Policy, expected: &[u8], accounts: &'a [Option<L1Account>],
    ) -> Result<Self, String> {
        let [Some(program), Some(held), Some(v), stakers @ ..] = accounts else {
            return Err("missing bridge program or vault".into());
        };
        let id = Pubkey::new_from_array(m.program_id()?);
        let pointer = program.data.strip_prefix(&2u32.to_le_bytes());
        // LiteSVM installs the immutable program at genesis. Require its
        // exact image, not a source tag, a prefix or an upgradeable account.
        if !program.executable || program.owner != LOADER.to_bytes()
            || pointer != Some(program_data(&id).as_ref())
            || held.executable || held.owner != program.owner
            || held.data.get(..4) != Some(&3u32.to_le_bytes()[..])
            || held.data.get(4..12) != Some(&litesvm::MAINNET_DEFAULT_SLOT.to_le_bytes()[..])
            || held.data.get(12..45) != Some(&[0; 33][..])
            || expected.is_empty() || held.data.get(45..) != Some(expected)
        {
            return Err("wrong immutable bridge program".into());
        }
        let authority = m.authority_pubkey()?;
        let namespace = m.namespace()?;
        let (key, bump) = Pubkey::find_program_address(&[vault::VAULT_SEED, &authority, &namespace], &id);
        let data = v.data.as_slice();
        if key.to_bytes() != p.roster.instance || key.to_bytes() != m.vault_address()?
            || v.executable || v.owner != id.to_bytes() || data.len() != vault::VAULT_SPACE
            || !data.starts_with(vault::VAULT_SEED)
            || data[vault::V_AUTHORITY..vault::V_NAMESPACE] != authority
            || data[vault::V_NAMESPACE..vault::V_BUMP] != namespace || data[vault::V_BUMP] != bump
            || !vault::of_stakers(data) || data[vault::V_COMMITTEE..vault::V_STATE] != p.vault_header.body()
            || data[vault::V_ENTRIES] != 0 || data[vault::V_FROZEN] != 0
            || data[vault::V_EXECUTION..vault::V_WINDOW] != p.execution
            || word(data, vault::V_INBOX) > word(data, vault::V_RESOLVED)
            || word(data, vault::V_RESOLVED) > word(data, vault::V_DEPOSITS)
            || word(data, vault::V_SLOT_LEN) != m.slot_len
        {
            return Err("wrong independent bridge vault".into());
        }
        if stakers.len() != p.owners.len() {
            return Err("missing Flow stakers".into());
        }
        let voters = stakers.iter().zip(&p.owners).map(|(account, owner)| {
            account.as_ref().filter(|a| !a.executable && a.owner == v.owner)
                .and_then(|a| Staker::from_bytes(&a.data))
                .filter(|s| s.key == *owner).ok_or("wrong Flow staker")
        }).collect::<Result<_, _>>()?;
        Ok(Self { data, voters })
    }

    fn table(&self, p: &Policy, epoch: u64) -> Result<crate::core::finals::Weights, String> {
        let t = samasika::table_at(self.data, epoch).ok_or("missing historical stake table")?;
        let total = p.stakes.iter().try_fold(0u64, |a, b| a.checked_add(*b)).ok_or("stake overflow")?;
        if t.root != p.stake_root || t.total != total || samasika::left_at(self.data, epoch) != Some(total)
            || self.voters.iter().zip(&p.stakes).any(|(v, &w)| v.weight_at(epoch) != Some(w))
        {
            return Err("changed Flow voting snapshot".into());
        }
        Ok(crate::core::finals::Weights {
            total, of: p.owners.iter().copied().zip(p.stakes.iter().copied()).collect(),
        })
    }
}

fn accounts(l1: &InMemoryLiteSvmL1, p: &Policy) -> Result<Vec<Option<L1Account>>, String> {
    let id = Pubkey::new_from_array(l1.program_id);
    let mut keys = vec![id, program_data(&id), l1.vault()];
    keys.extend(p.owners.iter().map(|owner| {
        Pubkey::find_program_address(&[samasika::STAKER_SEED, &p.roster.instance, owner], &id).0
    }));
    l1.rpc.finalized_accounts(&keys)
}

// A span writes intermediate digests too, but checks only its aggregate
// endpoints. Require an actual single-batch SETTLE at *each* position. The
// batch PDA is named even with no exits or after its last claim closed it.
fn settled_slot(program: &Pubkey, h: &Header, block: &Hash, history: &[FinalizedTx]) -> Result<u64, String> {
    let instance = Pubkey::new_from_array(h.instance);
    let batch = record(program, &h.instance, h.seq);
    let expected = [&[vault::SETTLE][..], &h.to_bytes(), block].concat();
    let mut found = None;
    for row in history {
        let keys = row.tx.message.static_account_keys();
        for ix in row.tx.message.instructions() {
            let key = |n: usize| ix.accounts.get(n).and_then(|&i| keys.get(i as usize));
            if keys.get(ix.program_id_index as usize) == Some(program) && ix.accounts.len() == 8
                && key(1) == Some(&instance) && key(2) == Some(&batch) && ix.data == expected
            {
                if found.replace(row.slot).is_some() {
                    return Err("ambiguous Flow settlement".into());
                }
            }
        }
    }
    found.ok_or_else(|| "no single-header Flow settlement in retained history".into())
}

/// The caller supplies the whole retained line from genesis, including any
/// suffix. Neither a later root nor a saved L1VaultSnapshot fills a hole.
/// Reopen the certificates and recheck the candidate before calling again.
pub(super) fn settled<'a>(
    candidate: &'a CheckedGrantCandidate, headers: &'a [Header], c: &Common,
    l1: &InMemoryLiteSvmL1, expected_program: &[u8],
) -> Result<SettledExecution<'a>, String> {
    let g = candidate.claim();
    let p = &g.policy;
    let m = &c.manifest;
    if l1.program_id != m.program_id()? || l1.vault_address != p.roster.instance
        || c.execution != p.execution || Cut::at(&c.genesis) != p.genesis
        || &Policy::of(m, c.env.pool.as_ref().ok_or("no Flow pool")?)? != p
    {
        return Err("another independent Flow network".into());
    }
    let read = accounts(l1, p)?;
    let bank = Bank::check(m, p, expected_program, &read)?;
    let v = bank.data;
    let n = word(v, vault::V_SEQ);
    let last = finality::last(v, p.roster.instance);
    if n != headers.len() as u64 || n > vault::HISTORY as u64 || last.number != n
        || finality::table_epoch(v) != certified_with(&last)
    {
        return Err("incomplete settled and certified Flow history".into());
    }
    let cuts = p.genesis.through(&p.roster, headers)?;
    let start = usize::try_from(g.start.next).map_err(|_| "invalid Flow start")?;
    let end = usize::try_from(g.boundary.next).map_err(|_| "invalid Flow end")?;
    if start >= end || headers.get(start..end) != Some(candidate.headers())
        || cuts.get(start) != Some(&g.start) || cuts.get(end) != Some(&g.boundary)
        || g.parent.first != g.start.next || g.parent.end != g.boundary.next
        || g.successor.first != g.boundary.next
    {
        return Err("grant is not at this settled Flow cut".into());
    }
    let tip = cuts.last().ok_or("no settled cut")?;
    if v[vault::V_STATE..vault::V_LAST_BATCH] != tip.state || v[vault::V_LAST_BATCH..vault::V_SEQ] != tip.trail
        || word(v, vault::V_INBOX) != tip.inbox || v[vault::V_INBOX_CHAIN..vault::V_TAKEN] != tip.link
    {
        return Err("different settled Flow state".into());
    }

    let f = c.finals.as_ref().ok_or("no Flow statements")?;
    let chain = c.chain.as_ref().ok_or("no producer chain")?;
    let program = Pubkey::new_from_array(l1.program_id);
    let mut before = Final::genesis(p.roster.instance, finality::genesis_digest(&HostKeccak256, &p.genesis.state));
    let mut at_cut = None;
    let mut anchor_public = None;
    let mut previous_slot = word(v, vault::V_GENESIS);
    let mut clock = Tip::GENESIS;
    for h in headers {
        let digest = h.digest(&HostKeccak256);
        if vault::settled_digest(v, h.seq) != Some(digest) || clock.block(h.tip.slot) != Some(h.tip) {
            return Err("wrong header at settled Flow position".into());
        }
        let epoch = certified_with(&before);
        let by = bank.table(p, epoch)?;
        let cert = f.certified(h.seq + 1).ok_or("missing historical Flow certificate")?;
        let block = chain.block(h.seq).ok_or("missing historical Flow block")?;
        if chain.weights(epoch).as_ref() != Some(&by) || block.seq != h.seq || block.slot() != h.tip.slot
            || block.parent != chain.header_before(h.seq)?.root() || chain.signed_digest(block) != cert.named.block
            || !cert.named.holds() || cert.named.header != digest || cert.named.statement.slot != h.tip.slot
        {
            return Err("another certified Flow branch".into());
        }
        cert.check(&before, &by)?;
        // The scheduled blocks in this fixture each have their own lock.
        // Chain::read_locks restores the records by batch name. Recheck
        // every vote against the unchanged historical voting snapshot.
        let (lock, above) = chain.lock_of(h.seq).ok_or("missing historical Flow lock")?;
        let votes = chain.votes_of(epoch, &p.owners).ok_or("missing historical Flow voters")?;
        if !p.permits(&votes) || c.com.roster != p.roster || !above.is_empty()
            || lock.ballot.phase != Phase::Precommit || lock.ballot.lane.seq != h.seq
            || lock.ballot.batch != block.batch
        {
            return Err("wrong historical Flow lock".into());
        }
        c.com.certified_by(&lock, &|members| votes.reached(members)).map_err(crate::book::why)?;
        if h.seq == g.boundary.next {
            // Bind the original public part to the locked batch. Only
            // the no-order, no-reservation form is an anchor candidate.
            let (prev, pair) = chain.before(h.seq).ok_or("missing anchor predecessor")?;
            let named = crate::core::producers::proposed_by(&block.public, &block.producer, block.slot(), block.fast_view);
            let (empty, _) = panzk_zkvm::solana_squared::blind_seq::BlindBatch::new(
                c.com.lane(h.seq, 0), prev, pair, vec![], vec![], named,
            ).map_err(crate::book::why)?;
            if block.names(&empty) { anchor_public = Some(block.public); }
        }
        before = cert.named.statement;
        if before.number == g.boundary.next {
            at_cut = Some(before);
        }
        // LiteSVM already bounds its in-memory transaction log. Look at
        // every retained mention of the batch, including a SETTLE that
        // predates recent claims or unrelated transfers.
        let history = l1.rpc.finalized_naming(&record(&program, &h.instance, h.seq), usize::MAX)?;
        let slot = settled_slot(&program, h, &cert.named.block, &history)?;
        if slot < previous_slot || samasika::slot_at(word(v, vault::V_GENESIS), m.slot_len, slot).is_none_or(|s| s < h.tip.slot) {
            return Err("out-of-order Flow settlement".into());
        }
        previous_slot = slot;
        clock = h.tip;
    }
    if before != last || samasika::tip(v) != clock || previous_slot != word(v, vault::V_SETTLED) {
        return Err("different finalized Flow history".into());
    }
    Ok(SettledExecution { candidate, anchor_public, history: headers, at_cut: at_cut.ok_or("missing Flow cut")?, through: last })
}

#[path = "finality/tests.rs"]
mod tests;
