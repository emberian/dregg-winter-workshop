// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settling a batch, which may stop anywhere and be begun again.
//!
//! What follows what is decided by [`program`], which is made from `activities/Settlement.lean`; that file has what holds of it however
//! often it is interrupted. Here is what each operation asks of L1 or does there. An operation answers yes or no only when L1 did: a
//! transaction or a read without an answer ends the attempt ([`Unlanded::Unanswered`], [`Unlanded::Expired`]) and leaves the account of the work as it is, for the next one.
//!
//! A different producer can prepare one certified batch while the preceding ones settle. The same serial L1 worker runs both
//! attempts. Preparation stops at DONE. CHECK_FLOWS takes the current sequence and inbox from the vault, so even an empty
//! list of flows waits for the ordinary settlement, which checks the predecessor, certificate and clock again.
//!
//! Clean proof custody uses the separate generated `program::clean` driver
//! in `l1_external.rs`. Upload and verifier rent are refunded independently.
//!
//! In legacy custody a proof goes to L1 all at once: its pieces may land in any order, and so may the calls that check them, each of which goes on from whichever ran before it
//! (`dsig_solana_wire::semvm::pieces`). The settlement goes out behind them, before the last of them is seen ([`Settling::rush`]), and it is what is waited for until it is
//! confirmed. It is one transaction with the end of the work: a batch's deposits and exits are told, and the vault settles.
//!
//! The check of a batch proof is in one account at an address that the payer and the vault
//! determine. Whoever restarts with the payer's key finds it there without having kept anything. One who settles batch after batch keeps the account of the check, and the
//! next proof is written over the last one; whoever settles one batch closes it with the settlement. The claims that a batch leaves are shown in another account like
//! it ([`Settling::claims`]), as the first part of the same work: it goes on from what is shown there, and is closed with the check.

use dsig_solana_wire::bridge_vault::members_root;
use dsig_solana_wire::claim_run;
use dsig_solana_wire::samasika::slot_at;
use panzk_zkvm::solana_squared::evidence::World;

use super::*;
use crate::rehearse_config::Part;

#[rustfmt::skip]
#[path = "l1_settlement.rs"]
pub(super) mod program;
use program::{SettlementOp, kept, worked};

/// Deposits or exits told in one `CHECK_FLOWS`.
const FLOWS: usize = 20;
/// Calls a check may take. The largest rooms take some eighty.
const MAX_CRANKS: usize = 512;
/// Compute units of a transaction that writes one piece of a proof. A block has so many for one account, and counts what is asked for.
pub(super) const WRITE_UNITS: u32 = 30_000;
/// Lamports for the leader beside each, so that the pieces are taken before the calls that go out with them.
const WRITE_TIP: u64 = 100;
/// Calls sent beside those a check takes, when they go out with its pieces: some come before the piece they wait for, and do less.
const SPARE_CRANKS: usize = 4;
/// Calls that one block has room for: it takes 24 million units of transactions that write one account. The settlement goes out when a block has all but so many of the calls it
/// comes after, for by the time that is seen and the settlement is with a leader, a block more has gone by.
const CRANKS_A_BLOCK: usize = 16;
/// Bytes by which one instruction may make an account longer. The account of a check that stays for the next proof has the rent of as many more.
const GROWTH: usize = 10_240;
/// How long a blockhash is used for. It is good for 150 slots.
const HASH_FOR: Duration = Duration::from_secs(10);
/// How often an attempt looks at what a check lacks and sends it. More than twice is of blocks that were lost with what they had.
const ROUNDS: usize = 16;
/// The first bytes of a check: how far it is, and the batch.
pub(super) const HEAD: usize = 8 * machine::c::LEN + size_of::<settle::Batch>();
/// Records of deposits closed by one transaction.
pub(super) const CLOSED_AT_ONCE: usize = 16;

/// What L1 does before the vault settles.
pub(super) enum Work<'a> {
    Check(Check<'a>),
    #[cfg(feature = "last-proof")]
    Last(LastCheck<'a>),
}

impl<'a> Work<'a> {
    fn check(&self) -> Option<Check<'a>> {
        match self {
            Self::Check(c) => Some(*c),
            #[cfg(feature = "last-proof")]
            Self::Last(_) => None,
        }
    }
}

/// A last proof, and what its batch took in and paid.
#[cfg(feature = "last-proof")]
#[derive(Clone, Copy)]
pub(super) struct LastCheck<'a> {
    pub proof: &'a LastProof,
    pub flows: [&'a [Crossing]; 2],
}

/// Whether the transaction that settles a batch holds what a committee of `members` says of it: the header, the whole roster and the signatures of `quorum`. Beside them is what the
/// longest way of settling has ([`Settling::finish`]). A vault whose committee is larger opens and takes deposits, and no batch of it ever settles.
pub fn word_fits(members: u32, quorum: u32) -> Result<(), String> {
    word_with(members, quorum, 0)
}

/// How many batches a vault with such a committee can settle at once: the digests of all but the last are in that transaction too.
pub fn most_at_once(members: u32, quorum: u32) -> usize {
    (1..=vault::MOST_AT_ONCE).rev().find(|n| word_with(members, quorum, n - 1).is_ok()).unwrap_or(1)
}

fn word_with(members: u32, quorum: u32, between: usize) -> Result<(), String> {
    let by = Keypair::new_from_array([1; 32]);
    let key = |n: u32| Pubkey::new_from_array(std::array::from_fn(|i| if i < 4 { n.to_le_bytes()[i] } else { 7 }));
    let signed: Vec<_> = (0..quorum).map(|i| (key(i).to_bytes(), [0; 64], cert_message(&[0; 32]).to_vec())).collect();
    let data = [&[vault::SETTLE][..], &[0; vault::HEADER_BYTES], &[0], &vec![0; 32 * (members as usize + between)]].concat();
    let (program, vault, check, claims) = (key(1 << 16), key(1 << 17), key(1 << 18), key(1 << 19));
    let accounts = vec![signer(&by), rw(vault), rw(key(1 << 20)), ro(key(1 << 21)), ro(key(1 << 22)), ro(SYSVAR_INSTRUCTIONS), ro(SYSTEM), ro(check)];
    let ix = |accounts, data: &[u8]| Instruction { program_id: program, accounts, data: data.to_vec() };
    let all = [ed25519_ix(&signed)?, ix(accounts, &data), ix(vec![signer(&by), rw(check)], &[vault::CHECK_CLOSE]), ix(vec![signer(&by), rw(claims)], &[vault::CLAIMS_CLOSE])];
    let fits = |e| format!("a committee of {members} with a quorum of {quorum} could settle no batch: its word on one goes into one transaction of Solana, and is {e}");
    encode_transaction(&signed_tx(&all, &[&by], HEAVY_UNITS, Hash::default())?).map(|_| ()).map_err(fits)
}

/// There is one check and one claims account per payer. Different payers may
/// work concurrently, but each may be ahead by only one check. Losing this
/// hint costs no safety on restart: both attempts read the same L1 accounts.
#[derive(Default)]
pub(crate) struct Ahead {
    candidate: Option<(u64, u64)>,
    pub(crate) sent: Option<u64>,
}

impl Ahead {
    /// Only the first uncovered batch after an uninterrupted run of other
    /// producers' words. Give competing announcements one Solana slot to arrive.
    /// The delay applies only to preparation. A current batch never waits here.
    pub(crate) fn ready(&mut self, first: u64, now: u64, mut covered: impl FnMut(u64) -> bool, mine: impl FnOnce(u64) -> bool) -> Option<u64> {
        if self.sent.is_some() {
            return None;
        }
        // Bound the search even if a remote word claims an arbitrarily long span.
        // Leave room for four preceding settlements, each covering many batches.
        let next = (first..=first.saturating_add(4 * vault::MOST_AT_ONCE as u64)).find(|s| !covered(*s));
        let Some(seq) = next.filter(|s| *s > first && mine(*s)) else {
            self.candidate = None;
            return None;
        };
        if let Some((waiting, since)) = self.candidate.filter(|c| c.0 == seq) {
            return (now.saturating_sub(since) >= 400).then_some(waiting);
        }
        self.candidate = Some((seq, now));
        None
    }
}

impl L1Action {
    /// Preserve the exact proof and the span it covers. Earlier batches are
    /// only a prediction, never part of the proof or an instruction to settle.
    pub(crate) fn prepare_after(self, prefix: Vec<[u8; 32]>) -> Option<Self> {
        let Self::SettleTrustlessProof { header, cert, vk_words, book_words, proof_words, shown, between, keep: true, .. } = self else { return None };
        (between.len() < vault::MOST_AT_ONCE && !prefix.is_empty()).then_some(Self::PrepareTrustlessProof { prefix, between, header, cert, vk_words, book_words, proof_words, shown })
    }
}

/// Keep only predecessors still outstanding when a queued request reaches
/// the worker. The proof covers first..=last. Its own intervening headers
/// are never dropped, even if someone else settled part of that span.
fn outstanding(prefix: &[[u8; 32]], last: u64, between: usize, cursor: u64) -> Option<&[[u8; 32]]> {
    let first = last.checked_sub(between as u64)?;
    let start = first.checked_sub(prefix.len() as u64)?;
    let skipped = cursor.checked_sub(start)?.min(prefix.len() as u64);
    Some(&prefix[skipped as usize..])
}

#[test]
fn a_queued_check_keeps_only_the_outstanding_predecessors() {
    let prefix = [[4; 32], [5; 32], [6; 32]];
    // Batch 7 alone, and a span covering 7, 8, 9.
    for last in [7, 9] {
        let at = |seq| outstanding(&prefix, last, (last - 7) as usize, seq);
        assert_eq!(at(3), None);
        assert_eq!(at(4), Some(&prefix[..]));
        assert_eq!(at(5), Some(&prefix[1..]));
        assert_eq!(at(6), Some(&prefix[2..]));
        for cursor in [7, 8, 10, u64::MAX] {
            assert_eq!(at(cursor), Some(&prefix[3..]));
        }
    }
    assert!(outstanding(&prefix, 3, 1, 0).is_none());
}

/// The check of a proof.
#[derive(Clone, Copy)]
pub(super) struct Check<'a> {
    /// The digests of the batches that settle with the header's, before it. The rest here is of all of them.
    pub between: &'a [[u8; 32]],
    pub vk_words: &'a [u64],
    /// The rows of the circuits the key runs over.
    pub book_words: &'a [u64],
    pub proof_words: &'a [u64],
    /// The deposits the batch took in, and the exits it paid.
    pub flows: [&'a [Crossing]; 2],
    /// What shows L1 the claims it leaves.
    pub shown: Option<&'a Shown>,
}

impl Check<'_> {
    /// Bytes of its account.
    fn space(&self) -> Result<usize, String> {
        Ok(8 * (machine::state_words(self.vk_words).ok_or("the words are not a proof's key")? + self.proof_words.len()))
    }

    /// What is to be written of the proof. The words before are the key's, and the check takes them from it.
    fn own(&self) -> Result<&[u8], String> {
        Ok(machine::bytes(self.proof_words).get(8 * machine::written_from(self.vk_words)..).ok_or("a proof shorter than its header")?)
    }

    /// The account when all of the proof is there and none of it is read.
    fn begun(&self) -> Result<Vec<u64>, String> {
        let mut w = vec![0; self.space()? / 8];
        let from = w.len() - self.proof_words.len();
        w[from..].copy_from_slice(self.proof_words);
        (w[machine::c::MAGIC], w[machine::c::PHASE], w[machine::c::PROOF]) = (machine::CHECK_MAGIC, machine::PROGRAM, self.proof_words.len() as u64);
        w[machine::c::ABSORBED] = self.vk_words[machine::k::ABSORBED];
        Ok(w)
    }

    /// How many calls the check in `w` takes to its end, or until L1 refuses the proof.
    fn calls(&self, mut w: Vec<u64>) -> Option<usize> {
        let there = self.proof_words.len() as u64;
        (1..=MAX_CRANKS).find(|_| machine::crank(&HostKeccak256, self.vk_words, self.book_words, &mut w, CRANK_UNITS as u64, there).unwrap_or(true))
    }

    /// What the payer calls this proof, as the `turn`th in its account. Of two proofs the later has the greater name, and the pieces of one that is over come to nothing.
    fn named(&self, turn: u64) -> Result<u64, String> {
        Ok(turn << 32 | u64::from(self.mark()?))
    }

    fn mark(&self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(pieces::id(self.own()?)[..4].try_into().expect("4 bytes")))
    }

    /// Whether the check whose account begins with `w` is of this proof.
    fn holds(&self, w: &[u64]) -> Result<bool, String> {
        Ok(w[machine::c::ID] as u32 == self.mark()?)
    }

    /// Whether this proof's check can be begun in `held`, the account of a check that this payer has: it is under the same key, and long enough or soon made so.
    fn goes_in(&self, held: &L1Account, rent: impl FnOnce(usize) -> Result<u64, String>) -> Result<bool, String> {
        let w = words(&held.data);
        if held.data.len() != HEAD || w[machine::c::MAGIC] != machine::CHECK_MAGIC || machine::bytes(&w[machine::c::KEY..machine::c::PHASE]) != sealed_key_digest(self.vk_words) {
            return Ok(false);
        }
        let more = self.proof_words.len().saturating_sub(w[machine::c::PROOF] as usize);
        Ok(8 * more <= GROWTH && held.lamports >= rent(self.space()?.next_multiple_of(GROWTH))?)
    }

    /// Whether the check whose account begins with `head` is of this proof for batch `h`, as far as it went.
    pub(super) fn fits(&self, head: &[u8], h: &Header) -> Result<bool, String> {
        let mut w = words(head);
        if head.len() != HEAD
            || w[machine::c::MAGIC] != machine::CHECK_MAGIC
            || machine::bytes(&w[machine::c::KEY..machine::c::PHASE]) != sealed_key_digest(self.vk_words)
            || !self.holds(&w)?
        {
            return Ok(false);
        }
        if w[machine::c::PHASE] < machine::DONE {
            return Ok(true);
        }
        let b = settle::batch(&mut w).ok_or("a check shorter than its layout")?;
        Ok(b.told().is_none() || (settle::digest(&b.vault), b.seq + self.between.len() as u64) == (h.instance, h.seq))
    }
}

pub(super) fn words(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes"))).collect()
}

/// A transaction of the work, with the compute units it asks for.
pub(super) struct Call {
    pub instructions: Vec<Instruction>,
    pub units: u32,
    pub tip: u64,
}

impl Call {
    pub fn new(instructions: Vec<Instruction>, units: u32) -> Self {
        Call { instructions, units, tip: 0 }
    }
}

/// What a check lacks until it is done.
struct Lacks {
    /// What brings pieces of its proof, and then the calls.
    calls: Vec<Call>,
    pieces: usize,
    /// How many of the calls it takes.
    needed: usize,
}

/// One attempt.
pub(super) struct Settling<'a, R> {
    pub(super) l1: &'a VaultClient<R>,
    pub(super) h: &'a Header,
    cert: &'a Warrant,
    /// Signs the settlement.
    by: &'a Keypair,
    pub(super) work: Work<'a>,
    /// The account of a check stays for the next batch.
    keep: bool,
    /// The settlement's calls so far, for no two are alike.
    calls: u32,
    /// How often the vault was told to settle in this attempt. One that came too early is sent again as another transaction, a lamport dearer: the same one was answered.
    told: u64,
    /// Transactions sent in this attempt, and how often it waited for some of them.
    sent: (usize, usize),
    /// What went out before the settlement and may not have landed.
    flying: Vec<VersionedTransaction>,
    units: u64,
    /// The last slot with something of this attempt.
    slot: u64,
    /// The vault and the clock as [`SettlementOp::Next`] saw them.
    seen: Option<(Vec<u8>, L1Account)>,
    /// The last blockhash there was, and when.
    hash: Option<(Hash, Instant)>,
    /// This attempt has just seen that L1 was shown all the claims, before it made the account of the check.
    claimed: bool,
    /// Why the answers that were no were.
    refused: Vec<String>,
}

pub(super) fn clean_current(head: &clean::Head, batch: u64, predecessor: &[u8]) -> bool {
    !head.frozen && batch == head.batch && predecessor == head.state
}

impl<R: L1Rpc> VaultClient<R> {
    /// Bind an external proof to the supplied header before selecting
    /// settlement or cleanup. No old inbox records are needed for cleanup.
    pub(super) fn settle_clean_header(
        &self,
        h: &Header,
        exits: &[Crossing],
        proof: Option<(&[u8], usize, vault::SettleKeyV3)>,
    ) -> Result<u64, String> {
        let head = self.head()?;
        if h.instance != self.vault_address {
            return Err("batch is for another proof vault".into());
        }
        let leaves = clean::leaves(&exits.iter().map(Exit::of).collect::<Vec<_>>())?;
        let post = *h.post_state.first_chunk().expect("state");
        if !clean_current(&head, h.seq, &h.prev_state[..32]) {
            // A different predecessor at the same height also invalidates
            // the prefix. Even a future proof may have been staged already.
            // Refund only that exact proof, requiring restaging if it becomes
            // current later. Never turn this failed read into a new payment.
            if let Some((bytes, size, pair)) = proof {
                let statement = vault::SettleStatementV3::from_bytes(bytes.first_chunk().ok_or("short proof")?)
                    .ok_or("invalid proof statement")?;
                if statement.instance_id == h.instance && statement.pre_root == h.prev_state[..32]
                    && statement.post_root == post && statement.consumed_to == h.inbox
                    && statement.next_committee_or_enc_update == [0; 32]
                    && statement.exits_count as usize == leaves.len()
                    && statement.exits_merkle_root == clean::root(&h.instance, &leaves)?
                {
                    let old = clean::Frame { batch: h.seq, statement, rotation: None };
                    return self.verify_and_settle_at(&old, bytes, size, Some(head), Some(pair));
                }
            }
            return Err("batch does not follow the proof vault".into());
        }
        let frame = self.settlement_frame(post, &leaves, h.inbox, None)?;
        if frame.batch != h.seq || frame.statement.pre_root != h.prev_state[..32] {
            return Err("proof vault advanced while preparing settlement".into());
        }
        if let Some((proof, size, pair)) = proof {
            let mut prepared = frame;
            // This reference was chosen before proving. Later entries may
            // change the live boundary but never the proof's statement.
            prepared.statement.l1_ref_slot = u64_at(proof, 248)?;
            prepared.statement.proved_committee_root = bytes_at(proof, 176)?;
            return self.verify_and_settle_at(&prepared, proof, size, None, Some(pair));
        }
        // A step proof and a last proof have different transcripts. Only a
        // verified receipt can settle the former on a custody program.
        self.settle_prepared(&frame)
    }

    fn attempt<'a>(&'a self, h: &'a Header, cert: &'a Warrant, work: Work<'a>, keep: bool) -> Result<Settling<'a, R>, String> {
        let by = self.payer()?;
        let keep = keep && matches!(work, Work::Check(_));
        Ok(Settling { l1: self, h, cert, by, work, keep, calls: 0, told: 0, sent: (0, 0), flying: vec![], units: 0, slot: 0, seen: None, hash: None, claimed: false, refused: vec![] })
    }

    fn resume_stages(&self, shown: Option<&Shown>) {
        if let Err(e) = self.begins_with(shown.map_or(&[], |s| &s.checks)) {
            eprintln!("the accounts of proofs that this settler has left stay for now: {e}");
        }
    }

    /// The prefix is a prediction, never part of the proof. A stale request or an unsealed key
    /// costs nothing. Only after all three reads may we reclaim obsolete verifier stages.
    pub(super) fn prepare(&self, h: &Header, cert: &Warrant, check: Check<'_>, prefix: &[[u8; 32]]) -> Result<u64, String> {
        let mut s = self.attempt(h, cert, Work::Check(check), true)?;
        let begun = Instant::now();
        let ready = program::prepare(|op| {
            if op == SettlementOp::Ahead {
                if prefix.is_empty() || !s.follows(prefix)? {
                    return Ok(false);
                }
                // Sealing a missing key would leave long-lived rent even if the proof is never used.
                if self.key_cost(check.vk_words)? != 0 || self.key_cost(check.book_words)? != 0 {
                    return Ok(false);
                }
                for c in check.shown.into_iter().flat_map(|s| &s.checks) {
                    if self.circuit_at(&c.verifier, &c.proof.vk_digest)?.is_none() {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            if op == SettlementOp::Held {
                self.resume_stages(check.shown);
            }
            s.ask(op)
        }).map_err(|e| format!("preparing batch {} stopped: {e}", h.seq))?;
        if ready {
            eprintln!("batch {} checked ahead on L1 in {} ms, by {} transactions in {} turns", h.seq, begun.elapsed().as_millis(), s.sent.0, s.sent.1);
        } else if !s.refused.is_empty() {
            return Err(s.refused.join("; ") + &self.lacks_for(check.shown, true));
        }
        Ok(s.units)
    }

    /// Settle batch `h`, going on from wherever an earlier attempt with this payer stopped: the compute units it took. An error is
    /// L1's reasons not to have it, or that L1 did not answer, and then it is to be tried again.
    pub(super) fn settle(&self, h: &Header, cert: &Warrant, work: Work<'_>, keep: bool) -> Result<u64, String> {
        if self.clean.is_some() {
            let (exits, proof) = match work {
                Work::Check(c) if c.between.is_empty() => (c.flows[1], None::<(&[u8], usize, vault::SettleKeyV3)>),
                #[cfg(feature = "last-proof")]
                Work::Last(c) => (c.flows[1], Some((c.proof.bytes.as_slice(), c.proof.state, (c.proof.program, c.proof.circuit)))),
                _ => return Err("a proof vault requires one verified batch".into()),
            };
            return self.settle_clean_header(h, exits, proof);
        }
        let (shown, lends) = work.check().map_or((None, false), |c| (c.shown, true));
        let mut s = self.attempt(h, cert, work, keep)?;
        self.resume_stages(shown);
        let (begun, mut times) = (Instant::now(), String::new());
        let ask = |op: SettlementOp| {
            if op == SettlementOp::Settle && s.sent.0 > 0 {
                eprintln!("{}", Part::Settlement.line(h.seq, &format!(": {} transactions are with L1, and the one that settles is not", s.sent.0)));
            }
            let asked = Instant::now();
            let r = s.ask(op).map_err(|e| format!("the settlement of batch {} stopped at {:?}: {e}", h.seq, op.name()));
            times += &format!(" {} {}", op.name(), asked.elapsed().as_millis());
            r
        };
        let settled = if keep { kept(ask) } else { worked(ask) };
        // Solana says of a purse that is empty no more than the number 1.
        let settled = settled.map_err(|e| e + &self.lacks_for(shown, lends))?;
        if settled {
            let n = s.between().len();
            let with = if n == 0 { String::new() } else { format!(" and the {n} before it") };
            eprintln!("batch {}{with} settled on L1 in {} ms, by {} transactions in {} turns:{times}", h.seq, begun.elapsed().as_millis(), s.sent.0, s.sent.1);
        }
        if settled {
            return Ok(s.units);
        }
        let why = s.refused.join("; ") + &self.lacks_for(shown, lends);
        // Where somebody else settled it, or it is refused for good, nobody asks for it again: its proofs' rent comes back now and not with the next batch.
        if self.vault_data().and_then(|v| u64_at(&v, vault::V_SEQ)).is_ok_and(|seq| seq > h.seq)
            && let Err(e) = self.begins_with(&[])
        {
            eprintln!("the accounts of proofs that this settler has left stay for now: {e}");
        }
        Err(why)
    }

    /// What to say of an attempt that failed where this payer has less than a settlement asks for, with what is in the accounts of its own: nothing where it has enough.
    fn lacks_for(&self, shown: Option<&Shown>, lends: bool) -> String {
        // The account of claims is longer than that where nobody touched the private notes for days.
        let most = MOST_LENT.max(MOST_OF_NOTES + shown.map_or(0, |s| s.space));
        let lent = if lends { self.rpc.rent_exempt_minimum(most) } else { Ok(0) };
        let (Ok(lent), Ok((liquid, held)), Ok(by)) = (lent, self.settler_funds(), self.payer()) else { return String::new() };
        let (has, needs) = (liquid.saturating_add(held), lent + SETTLING_FEES / 10);
        if has >= needs {
            return String::new();
        }
        format!("; {SHORT}: {} has {liquid} lamports and {held} in the accounts of its settlements, and a batch can ask for {needs}. Send it {} at the least", by.pubkey(), needs - has)
    }

    /// The payer's account for checks of this vault's proofs, and the seed it has under the payer's key.
    pub(super) fn check_address(&self) -> Result<(Pubkey, String), String> {
        let seed = hex::encode(&self.vault_address[..16]);
        let at = Pubkey::create_with_seed(&self.payer()?.pubkey(), &seed, &self.program()).map_err(|e| format!("the address of a check: {e:?}"))?;
        Ok((at, seed))
    }

    /// The payer's account for the claims of this vault's batches.
    pub(super) fn claims_address(&self) -> Result<(Pubkey, String), String> {
        // No seed of a check, which is hex.
        let seed = hex::encode(&self.vault_address[..15]) + "-c";
        let at = Pubkey::create_with_seed(&self.payer()?.pubkey(), &seed, &self.program()).map_err(|e| format!("the address of claims: {e:?}"))?;
        Ok((at, seed))
    }

    /// Deterministic seed account for a child batch proof check (`CLAIMS_STEP`).
    pub(super) fn child_check_address(&self, idx: usize) -> Result<(Pubkey, String), String> {
        let seed = format!("{}-s{idx}", hex::encode(&self.vault_address[..13]));
        let at = Pubkey::create_with_seed(&self.payer()?.pubkey(), &seed, &self.program()).map_err(|e| format!("the address of child check: {e:?}"))?;
        Ok((at, seed))
    }

    /// Deterministic seed account for a child batch's nested claims account (`CLAIMS_STEP`).
    pub(super) fn child_claims_address(&self, idx: usize) -> Result<(Pubkey, String), String> {
        let seed = format!("{}-k{idx}", hex::encode(&self.vault_address[..13]));
        let at = Pubkey::create_with_seed(&self.payer()?.pubkey(), &seed, &self.program()).map_err(|e| format!("the address of child claims: {e:?}"))?;
        Ok((at, seed))
    }

    /// Make an account of `space` bytes, with the rent of `paid`, at an address that `seed` gives the payer. Not by `create_account_with_seed`, which refuses an address that somebody has sent a
    /// lamport.
    fn made_at(&self, at: Pubkey, seed: &str, space: usize, paid: usize) -> Result<Vec<Instruction>, String> {
        use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};
        let (me, program) = (self.payer()?.pubkey(), self.program());
        let missing = self.rpc.rent_exempt_minimum(paid)?.saturating_sub(self.balance(&at.to_bytes())?);
        Ok(vec![transfer(&me, &at, missing), allocate_with_seed(&at, &me, seed, space as u64, &program), assign_with_seed(&at, &me, seed, &program)])
    }

    /// Let the accounts of the programs that the ledger of `m` runs cross to the vault (`crossing::MOVER`). That it runs them, with the code that they have on L1, L1 reads in an account of claims that is
    /// opened for the vault and has no claim yet: the vault names the ledger that such an account computes. Begun again, it goes on with the programs that have no record.
    pub(super) fn let_cross(&self, m: &NetworkManifest) -> Result<u64, String> {
        use panzk_zkvm::solana_squared::step::l1_claims::{Script, opening};
        let Some(chain) = m.solana_chain()? else { return Ok(0) };
        let programs: Vec<Pubkey> = chain.programs.deployed.iter().map(|p| Pubkey::new_from_array(p.0)).collect();
        let records: Vec<Pubkey> = programs.iter().map(|p| self.pda(&[crossing::MOVER_SEED, &self.vault_address, p.as_ref()])).collect();
        let there = self.rpc.accounts(&records)?;
        let lacks: Vec<usize> = (0..records.len()).filter(|i| there[*i].as_ref().is_none_or(|a| a.owner != self.program_id)).collect();
        if lacks.is_empty() {
            return Ok(0);
        }
        let (of, sealed, payer) = (m.step_chain()?, self.seal_programs_cached(false)?, self.payer()?);
        let mut world = World::default();
        world.chains.insert(chain.digest(), chain);
        let space = (claim_run::HEAD + claim_run::MESSAGE).next_multiple_of(8);
        let opening = opening(&world, &of, &Script { shows: vec![], stack: 0, heap: 0, space })?;

        let (claims, seed) = self.claims_address()?;
        let close = self.ix(vec![signer(payer), rw(claims)], vec![vault::CLAIMS_CLOSE]);
        let mut units = 0;
        if self.account(&claims)?.is_some_and(|a| a.owner == self.program_id) {
            units += self.send(std::slice::from_ref(&close), &[payer], CALL_UNITS)?;
        }
        let mut open = self.made_at(claims, &seed, space, space)?;
        let accounts = [signer(payer), ro(self.vault()), rw(claims)].into_iter().chain(sealed.iter().map(|s| ro(s.1))).collect();
        open.push(self.ix(accounts, [&[vault::CLAIMS_OPEN][..], &opening].concat()));
        units += self.send(&open, &[payer], CALL_UNITS).map_err(|e| format!("what the ledger runs, for L1: {e}"))?;
        let named = [&[crossing::MOVER][..], m.execution.keys()?.as_flattened()].concat();
        for i in lacks {
            let program = programs[i];
            let loader = self.account(&program)?.ok_or_else(|| format!("no program at {program} on this L1"))?.owner;
            let code = Pubkey::find_program_address(&[program.as_ref()], &Pubkey::new_from_array(loader)).0;
            let accounts = vec![signer(payer), ro(self.vault()), ro(claims), ro(sealed[i].0), ro(program), ro(code), rw(records[i]), ro(SYSTEM)];
            units += self.send(&[self.ix(accounts, named.clone())], &[payer], HEAVY_UNITS).map_err(|e| format!("the accounts of {program} do not cross: {e}"))?;
        }
        Ok(units + self.send(&[close], &[payer], CALL_UNITS)?)
    }

    /// Where the accounts of a settlement's work are that this payer has, and what closes each.
    pub(super) fn of_settling(&self) -> Result<[(Pubkey, u8); 3], String> {
        Ok([
            (self.check_address()?.0, vault::CHECK_CLOSE),
            (self.claims_address()?.0, vault::CLAIMS_CLOSE),
            // Recover rent from an interrupted settlement made by an older client.
            (self.run_address(u64::MAX)?, vault::RUN_CLOSE),
        ])
    }

    /// Close the accounts of a settlement's work that this payer has, and the records of the deposits that were taken in ([`L1Action::Tidy`]).
    pub(super) fn tidy(&self) -> Result<u64, String> {
        let (payer, mut units) = (self.payer()?, 0);
        for (at, op) in self.of_settling()? {
            if self.account(&at)?.is_some_and(|a| a.owner == self.program_id) {
                units += self.send(&[self.ix(vec![signer(payer), rw(at)], vec![op])], &[payer], CALL_UNITS)?;
            }
        }
        for some in self.deposits_to_close(u64_at(&self.vault_data()?, vault::V_INBOX)?)?.chunks(CLOSED_AT_ONCE) {
            units += self.send(some, &[payer], HEAVY_UNITS)?;
        }
        Ok(units)
    }

    /// What closes the records of deposits before `inbox`, which batches took in: their rent goes back to who paid it. Those that an earlier
    /// attempt left are next to the last. They go from the first on, so what an interruption leaves is still next to the last.
    fn deposits_to_close(&self, inbox: u64) -> Result<Vec<Instruction>, String> {
        let (mut closing, mut end) = (Vec::new(), inbox);
        while end > 0 {
            let some = end.saturating_sub(MOST_ACCOUNTS as u64)..end;
            let records: Vec<Pubkey> = some.clone().map(|i| self.record(vault::DEPOSIT_SEED, i)).collect();
            let mut found = Vec::new();
            for (record, held) in records.iter().zip(self.rpc.accounts(&records)?) {
                let Some(held) = held.filter(|r| r.owner == self.program_id && r.data.len() >= vault::DEPOSIT_LEN) else { continue };
                let payer = Pubkey::new_from_array(bytes_at(&held.data, vault::D_PAYER)?);
                found.push(self.ix(vec![ro(self.vault()), rw(*record), rw(payer)], vec![vault::DEPOSIT_CLOSE]));
            }
            if found.is_empty() {
                break;
            }
            closing.splice(..0, found);
            end = some.start;
        }
        Ok(closing)
    }
}

impl<R: L1Rpc> VaultClient<R> {
    /// What makes the account of the check `c` at `at`, which `seed` gives the payer, with rent for longer proofs after it if it is to stay.
    pub(super) fn check_opened(&self, c: &Check<'_>, at: Pubkey, seed: &str, keep: bool) -> Result<Vec<Instruction>, String> {
        let (vk, _) = (self.seal_key(c.vk_words)?, self.seal_key(c.book_words)?);
        let mut all = self.made_at(at, seed, c.space()?, if keep { c.space()?.next_multiple_of(GROWTH) + GROWTH } else { c.space()? })?;
        all.push(self.ix(vec![signer(self.payer()?), ro(vk), rw(at)], [&[vault::CHECK_OPEN][..], &c.named(1)?.to_le_bytes()].concat()));
        Ok(all)
    }
}

impl<R: L1Rpc> Settling<'_, R> {
    pub(super) fn last_refusal(&self) -> Option<&str> {
        self.refused.last().map(String::as_str)
    }

    fn no(&mut self, why: impl Into<String>) -> Result<bool, String> {
        self.refused.push(why.into());
        Ok(false)
    }

    /// Send a transaction: whether L1 took it.
    pub(super) fn sent(&mut self, instructions: &[Instruction], by: &[&Keypair], units: u32) -> Result<bool, String> {
        match self.l1.try_send(instructions, by, units) {
            Ok(n) => {
                self.units += n;
                Ok(true)
            }
            Err(Unlanded::Refused(why)) => self.no(why),
            Err(Unlanded::Unanswered(why) | Unlanded::Expired(why)) => Err(why),
        }
    }

    /// Send transactions that may land in any order: whether all did, in a block or, if it is to be `sure`, in confirmed ones.
    pub(super) fn sent_all(&mut self, all: &[Call], sure: bool) -> Result<bool, String> {
        // Those that others wait for are first, and have a tip.
        let ahead = all.iter().take_while(|c| c.tip > 0).count();
        let until = if sure { Until::Confirmed } else { Until::Block { ahead, behind: all.len() - ahead } };
        Ok(self.sent_until(all, until)?.is_some())
    }

    /// Send transactions that may land in any order, and wait for what `until` says: the transactions, if L1 took them.
    fn sent_until(&mut self, all: &[Call], until: Until) -> Result<Option<Vec<VersionedTransaction>>, String> {
        if all.is_empty() {
            return Ok(Some(vec![]));
        }
        let txs = self.signed(all)?;
        self.sent = (self.sent.0 + txs.len(), self.sent.1 + 1);
        let landed = self.l1.rpc.submit_all(&txs, until);
        Ok(self.took(landed)?.then_some(txs))
    }

    fn signed(&mut self, all: &[Call]) -> Result<Vec<VersionedTransaction>, String> {
        let (hash, at) = match self.hash.filter(|h| h.1.elapsed() < HASH_FOR) {
            Some(h) => h,
            None => (self.l1.rpc.latest_blockhash()?, Instant::now()),
        };
        self.hash = Some((hash, at));
        all.iter().map(|c| tipped_tx(&c.instructions, &[self.by], c.units, c.tip, hash)).collect()
    }

    fn took(&mut self, landed: Result<Landed, Unlanded>) -> Result<bool, String> {
        match landed {
            Ok(l) => {
                self.units += l.units;
                self.slot = self.slot.max(l.slot);
                Ok(true)
            }
            Err(Unlanded::Refused(why)) => self.no(why),
            Err(Unlanded::Unanswered(why) | Unlanded::Expired(why)) => Err(why),
        }
    }

    /// The first `len` bytes of an account now, after all that this attempt did.
    pub(super) fn now(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        Ok(self.l1.rpc.latest_head(account, len, self.slot)?.map(|a| a.data).filter(|d| !d.is_empty()))
    }

    /// What writes the pieces of `bytes`, the proof called `id`, that `account` has no mark of, by instructions `op`.
    pub(super) fn upload(&self, account: Pubkey, op: u8, id: [u8; 8], marks: &[u64], bytes: &[u8]) -> Result<Vec<Call>, String> {
        let l1 = self.l1;
        let accounts = vec![signer(l1.payer()?), rw(account)];
        let missing = bytes.chunks(pieces::PIECE).enumerate().filter(|(i, _)| !pieces::marked(marks, *i));
        let write = |(i, piece): (usize, &[u8])| Call {
            instructions: vec![l1.ix(accounts.clone(), [&[op][..], &id, &(i as u32).to_le_bytes(), piece].concat())],
            units: WRITE_UNITS,
            tip: WRITE_TIP,
        };
        Ok(missing.map(write).collect())
    }

    /// The vault, and the clock, as this attempt found them.
    fn seen(&self) -> Result<&(Vec<u8>, L1Account), String> {
        self.seen.as_ref().ok_or_else(|| "a settlement that did not look at the vault".into())
    }

    /// Where the work's account is.
    fn address(&self) -> Result<Pubkey, String> {
        Ok(self.l1.check_address()?.0)
    }

    /// The normal driver always passes an empty prefix. Ahead must also
    /// connect every earlier, still-unsettled header to the current trail.
    fn follows(&mut self, prefix: &[[u8; 32]]) -> Result<bool, String> {
        let (l1, h) = (self.l1, self.h);
        let mut read = l1.rpc.accounts(&[l1.vault(), SYSVAR_CLOCK])?.into_iter();
        let v = l1.of_vault(read.next().flatten())?;
        self.seen = Some((v.clone(), read.next().flatten().ok_or("no clock on this L1")?));
        let seq = u64_at(&v, vault::V_SEQ)?;
        if v[vault::V_FROZEN] == 1 {
            return self.no("the vault is frozen");
        }
        let epoch = self.committee(&v)?.epoch;
        let between = self.between();
        let prefix = if prefix.is_empty() {
            // Next must check the exact frontier even if the request waited in the queue.
            prefix
        } else {
            match outstanding(prefix, h.seq, between.len(), seq) {
                Some([]) => return Ok(false), // Already current or past. Leave it to Next.
                Some(left) => left,
                None => return self.no("the pending headers do not reach back to the vault"),
            }
        };
        let distance = prefix.len() + between.len();
        let trail = prefix.iter().chain(between).fold(bytes_at(&v, vault::V_LAST_BATCH)?, |t, d| vault::trail(&HostKeccak256, &t, d));
        let from = distance != 0 || h.prev_state[..] == v[vault::V_STATE..vault::V_LAST_BATCH];
        if (h.instance, h.epoch, Some(h.seq), h.trail) != (l1.vault_address, epoch, seq.checked_add(distance as u64), trail) || !from {
            let with = if distance == 0 { String::new() } else { format!(", with the {distance} before it,") };
            return self.no(format!("batch {} of epoch {}{with} does not follow the vault, which is at batch {seq} of epoch {epoch}", h.seq, h.epoch));
        }
        Ok(true)
    }

    fn ask(&mut self, op: SettlementOp) -> Result<bool, String> {
        let (l1, h) = (self.l1, self.h);
        #[cfg(feature = "last-proof")]
        if let Work::Last(LastCheck { proof, .. }) = self.work {
            match op {
                SettlementOp::Held => return Ok(self.last_held(proof)?.any()),
                SettlementOp::Fits => return self.last_fits(proof),
                SettlementOp::Clear => return self.last_clear(proof),
                SettlementOp::Make => return self.last_make(proof),
                SettlementOp::Work => return self.last(proof),
                _ => {}
            }
        }
        match op {
            SettlementOp::Ahead => Err("a settlement cannot substitute a predicted predecessor".into()),
            SettlementOp::Next => self.follows(&[]),
            SettlementOp::Certified => {
                let v = &self.seen()?.0;
                let cert = match self.cert {
                    Warrant::Committee(cert) => cert,
                    Warrant::Stake { block } => {
                        let of = finality::certified(&HostKeccak256, block, &h.digest(&HostKeccak256));
                        return if finality::certified_at(v, h.seq) == Some(of) { Ok(true) } else { self.no("the stake has not certified this batch on L1") };
                    }
                };
                let c = self.committee(v)?;
                if members_root(&HostKeccak256, cert.members.as_flattened()) != c.members_root {
                    return self.no("a certificate of another committee");
                }
                match self.signatures(cert, &c) {
                    Ok(_) => Ok(true),
                    Err(why) => self.no(why),
                }
            }
            SettlementOp::Due => {
                let (v, clock) = self.seen()?;
                let now = slot_at(u64_at(v, vault::V_GENESIS)?, u64_at(v, vault::V_SLOT_LEN)?, u64_at(&clock.data, 0)?);
                if now.is_some_and(|n| h.tip.slot <= n) {
                    return Ok(true);
                }
                self.no(format!("batch {} is of slot {}, which has not begun: L1 is in {now:?}", h.seq, h.tip.slot))
            }
            SettlementOp::Held => Ok(self.now(&self.address()?, HEAD)?.is_some()),
            SettlementOp::Fits => {
                if let Some(c) = self.work.check() {
                    let Some(held) = l1.rpc.latest_head(&self.address()?, HEAD, self.slot)? else { return Ok(false) };
                    // The account of a check can hold the rent that the next proof about private notes needs: then it is closed, and made again when all of them are read.
                    let space = c.shown.map_or(0, |s| s.space);
                    let room = || Ok::<_, String>(!self.claims_wait()? || l1.balance(&self.by.pubkey().to_bytes())? >= SETTLING_FEES + l1.rpc.rent_exempt_minimum(MOST_OF_NOTES + space)?);
                    return Ok((c.fits(&held.data, h)? || self.keep && c.goes_in(&held, |n| l1.rpc.rent_exempt_minimum(n))?) && room()?);
                }
                Ok(false)
            }
            SettlementOp::Clear => {
                let op = vault::CHECK_CLOSE;
                let payer = l1.payer()?;
                self.sent(&[l1.ix(vec![signer(payer), rw(self.address()?)], vec![op])], &[payer], CALL_UNITS)
            }
            // The accounts of the proofs about private notes are there and gone before that of the check is, so that a settler lends the rent of the larger and not of both.
            SettlementOp::Make => {
                self.claimed = self.claims()?;
                Ok(self.claimed && self.make()?)
            }
            SettlementOp::Rush => self.rush(),
            SettlementOp::Work => Ok((std::mem::take(&mut self.claimed) || self.claims()?) && self.check()?),
            SettlementOp::Settle => self.finish(),
            SettlementOp::Ours => {
                let v = l1.vault_data()?;
                let after = h.seq.checked_add(1) == Some(u64_at(&v, vault::V_SEQ)?);
                Ok(h.instance == l1.vault_address && after && v[vault::V_LAST_BATCH..vault::V_SEQ] == h.leaves(&HostKeccak256))
            }
            // Nothing depends on the answer, and what is left the next batch's settlement finds.
            SettlementOp::Tidy => {
                let Ok(closing) = l1.deposits_to_close(h.inbox) else { return Ok(false) };
                let all: Vec<Call> = closing.chunks(CLOSED_AT_ONCE).map(|some| Call::new(some.to_vec(), HEAVY_UNITS)).collect();
                if !all.is_empty() {
                    l1.rpc.submit_unwatched(&self.signed(&all)?);
                }
                Ok(true)
            }
        }
    }

    fn committee(&self, v: &[u8]) -> Result<Handoff, String> {
        Ok(Handoff::from_body(self.l1.vault_address, &bytes_at(v, vault::V_COMMITTEE)?))
    }

    fn signatures(&self, cert: &Certificate, c: &Handoff) -> Result<Instruction, String> {
        signatures_of(cert, &cert_message(&self.h.digest(&HostKeccak256)), c.quorum as usize)
    }

    fn between(&self) -> &[[u8; 32]] {
        if let Some(c) = self.work.check() { c.between } else { &[] }
    }

    /// Make the work's account and begin it, in one transaction.
    fn make(&mut self) -> Result<bool, String> {
        let l1 = self.l1;
        let Some(c) = self.work.check() else { return Ok(false) };
        let (at, seed) = l1.check_address()?;
        let all = l1.check_opened(&c, at, &seed, self.keep)?;
        // Whatever is made after this goes on from it, so a block that has it is enough. But one that is refused is refused for good.
        self.sent_all(&[Call::new(all, CALL_UNITS)], false)
    }

    /// Whether one transaction has room for these.
    fn fit(&self, all: &[Instruction]) -> bool {
        signed_tx(all, &[self.by], HEAVY_UNITS, Hash::default()).is_ok_and(|tx| encode_transaction(&tx).is_ok())
    }

    /// Show L1 the claims that the batch leaves, from the first that its account does not have on. An account with others in it is an earlier batch's.
    fn claims(&mut self) -> Result<bool, String> {
        let Work::Check(Check { shown: Some(shown), .. }) = self.work else { return Ok(true) };
        let (at, seed) = self.l1.claims_address()?;
        self.show(shown, &self.h.instance, at, &seed)
    }

    /// Whether there are proofs of the batch's claims that its account has not read.
    fn claims_wait(&self) -> Result<bool, String> {
        let Work::Check(Check { shown: Some(shown), .. }) = self.work else { return Ok(false) };
        if shown.checks.is_empty() {
            return Ok(false);
        }
        let room_key = if shown.steps.is_empty() { None } else { Some(crate::core::room_key(self.l1.profile, &self.l1.room_name)?) };
        let ctx = l1_shown::ReplayCtx {
            progs: &self.l1.programs,
            vault_exec: self.l1.execution_digest,
            step_key: room_key.as_ref().map(|[k, b]| (k.as_slice(), b.as_slice())),
        };
        let held = self.now(&self.l1.claims_address()?.0, shown.space)?;
        let read = held.map(|h| shown.resume_with(&self.by.pubkey().to_bytes(), &self.h.instance, Some(&h), &ctx)).transpose()?.flatten().map_or(0, |(_, spent, _)| spent);
        Ok(read < shown.checks.len())
    }

    /// Upload and crank a transparent child batch proof into its deterministic check account until `DONE`.
    fn prove_child_check(&mut self, idx: usize, vk_words: &[u64], book_words: &[u64], proof_words: &[u64]) -> Result<Option<Pubkey>, String> {
        let (l1, payer) = (self.l1, self.l1.payer()?);
        let (at, seed) = l1.child_check_address(idx)?;
        let c = Check { between: &[], vk_words, book_words, proof_words, flows: [&[], &[]], shown: None };
        if let Some(held) = self.now(&at, HEAD)? {
            let head = words(&held);
            if c.holds(&head)? {
                if head[machine::c::PHASE] >= machine::DONE {
                    return Ok(Some(at));
                }
            } else if !self.sent_all(&[Call::new(vec![l1.ix(vec![signer(payer), rw(at)], vec![vault::CHECK_CLOSE])], CALL_UNITS)], true)? {
                return Ok(None);
            }
        }
        if self.now(&at, HEAD)?.is_none() {
            let open = l1.check_opened(&c, at, &seed, false)?;
            if !self.sent_all(&[Call::new(open, CALL_UNITS)], false)? {
                return Ok(None);
            }
        }
        if !self.check_at(c, at, false)? {
            return Ok(None);
        }
        Ok(Some(at))
    }

    /// Show L1 what `shown` has, for the ledger that `who` stands for, in the account at `at`, which `seed` gives the payer.
    pub(super) fn show(&mut self, shown: &Shown, who: &Address, at: Pubkey, seed: &str) -> Result<bool, String> {
        let (l1, payer) = (self.l1, self.l1.payer()?);
        let (key, space) = (payer.pubkey().to_bytes(), shown.space);
        let ours = vec![signer(payer), rw(at)];
        let sealed_progs = if shown.has_solana() { l1.seal_programs_cached(self.keep)? } else { Vec::new() };
        let room_key = if shown.steps.is_empty() { None } else { Some(crate::core::room_key(l1.profile, &l1.room_name)?) };
        let ctx = l1_shown::ReplayCtx {
            progs: &l1.programs,
            vault_exec: l1.execution_digest,
            step_key: room_key.as_ref().map(|[k, b]| (k.as_slice(), b.as_slice())),
        };
        let wants = if shown.has_solana() { shown.wants_with(&key, who, &ctx)? } else { vec![None; shown.calls.len()] };
        let resumed = {
            let held = self.now(&at, space)?;
            let resumed = shown.resume_with(&key, who, held.as_deref(), &ctx)?;
            if held.is_some() && resumed.is_none()
                && !self.sent_all(&[Call::new(vec![l1.ix(ours.clone(), vec![vault::CLAIMS_CLOSE])], CALL_UNITS)], true)?
            {
                return Ok(false);
            }
            resumed
        };
        let mut done = resumed.map(|(n, _, _)| n);
        let mut spent = resumed.map_or(0, |(_, spent, _)| spent);
        let mut step_spent = resumed.map_or(0, |(_, _, s)| s);
        self.close(&shown.checks[..spent]);
        // The accounts of the proofs that are checked, of the first of all on.
        let mut stages: Vec<Pubkey> = shown.checks[..spent].iter().map(|c| self.l1.stage(c)).collect::<Result<_, _>>()?;
        // Pieces that are written take any order, and so do the calls that carry one leg on, which are alike: those go out together.
        let any = |c: &l1_shown::Call| matches!(c.data[0], vault::CLAIMS_WRITE | vault::CLAIMS_NOTES_GO).then_some(c.data[0]);
        while done != Some(shown.calls.len()) {
            let (mut txs, mut n) = (vec![], done.unwrap_or(0));
            // What closes the accounts of the proofs that this turn has read. They go before any that is not checked yet has one.
            let mut read: Vec<Instruction> = vec![];
            // The kind that all of this turn is of, once it has more than one transaction.
            let mut kind = None;
            loop {
                let (from, mut all) = (n, vec![]);
                if done.is_none() {
                    all = l1.made_at(at, seed, space, space)?;
                    let mut open_accts = vec![signer(payer), ro(Pubkey::new_from_array(*who)), rw(at)];
                    if shown.has_solana() {
                        open_accts.extend(sealed_progs.iter().map(|(_, rec)| ro(*rec)));
                    }
                    all.push(l1.ix(open_accts, [&[vault::CLAIMS_OPEN][..], &shown.opening].concat()));
                }
                let (first, mut units) = (all.len(), 100_000);
                while let Some(call) = shown.calls.get(n).filter(|c| kind.is_none() || any(c) == kind) {
                    let mut more = Vec::new();
                    let mut accounts = ours.clone();
                    let mut data = call.data.clone();
                    let mut reads = vec![];
                    if data[0] == vault::CLAIMS_SPENT {
                        let which = spent;
                        let check = shown.checks.get(which).ok_or("a proof that nobody gave")?;
                        if which == stages.len() {
                            if !read.is_empty() {
                                break;
                            }
                            let Some(more) = self.checked(&shown.checks[which..])? else { return Ok(false) };
                            stages.extend(more);
                        }
                        accounts.push(ro(stages[which]));
                        reads = self.unchecked(std::slice::from_ref(check))?;
                    } else if data[0] == vault::CLAIMS_STEP {
                        if !read.is_empty() || n > from || done.is_none() {
                            break;
                        }
                        let which = step_spent;
                        let step = shown.steps.get(which).ok_or("a child proof that nobody gave")?;
                        let child_claims_at = if let Some(child_shown) = &step.child {
                            let (c_at, c_seed) = l1.child_claims_address(which)?;
                            if !self.show(child_shown, who, c_at, &c_seed)? {
                                return Ok(false);
                            }
                            Some(c_at)
                        } else {
                            None
                        };
                        let [vk_w, book_w] = room_key.as_ref().ok_or("missing room key for child step")?;
                        let Some(child_check_at) = self.prove_child_check(which, vk_w, book_w, &step.proof)? else {
                            return Ok(false);
                        };
                        accounts = vec![signer(payer), ro(Pubkey::new_from_array(*who)), rw(at), ro(child_check_at)];
                        reads.push(l1.ix(vec![signer(payer), rw(child_check_at)], vec![vault::CHECK_CLOSE]));
                        if let Some(c_at) = child_claims_at {
                            accounts.push(ro(c_at));
                            reads.push(l1.ix(vec![signer(payer), rw(c_at)], vec![vault::CLAIMS_CLOSE]));
                        }
                    } else if data[0] == vault::CLAIMS_GO {
                        if let Some(pidx) = wants[n] {
                            let (sealed_acct, _) = sealed_progs.get(pidx).ok_or("missing sealed program account")?;
                            accounts.push(ro(*sealed_acct));
                        }
                    }
                    if !call.signed.is_empty() {
                        // The signatures are the instruction before it.
                        data[1] = all.len() as u8;
                        more.push(ed25519_ix(&call.signed)?);
                        accounts.push(ro(SYSVAR_INSTRUCTIONS));
                    } else if data[0] == vault::CLAIMS_BEGIN {
                        accounts.push(ro(SYSVAR_INSTRUCTIONS));
                    }
                    more.push(l1.ix(accounts, data));
                    let (len, more_units) = (all.len(), l1_shown::units(call));
                    all.extend(more);
                    if units + more_units > HEAVY_UNITS && n > from || !self.fit(&all) {
                        all.truncate(len);
                        break;
                    }
                    (units, n) = (units + more_units, n + 1);
                    // Charge a proof only after its call fits. A truncated call
                    // is retried in the next transaction at the same index.
                    spent += usize::from(call.data[0] == vault::CLAIMS_SPENT);
                    step_spent += usize::from(call.data[0] == vault::CLAIMS_STEP);
                    read.extend(reads);
                    if call.data[0] == vault::CLAIMS_STEP {
                        break;
                    }
                }
                if all.len() == first && done.is_some() {
                    return self.no(format!("claim {n} is longer than a transaction"));
                }
                // Two calls that go on with one leg are the same bytes, and L1 takes two transactions that are one for one: each asks for units by its place. A block has so many for one account, so a
                // piece asks for no more than it takes.
                let of = done.and_then(|_| any(&shown.calls[from])).filter(|k| shown.calls[from..n].iter().all(|c| any(c) == Some(*k)));
                let asks = if of == Some(vault::CLAIMS_WRITE) { units } else { HEAVY_UNITS };
                txs.push(Call::new(all, asks - n as u32));
                // Bound both instruction data and the corresponding signed transactions.
                // After each window, done is the exact prefix to compare on a failed send.
                const WINDOW: usize = 128;
                if txs.len() == WINDOW || of.is_none() || shown.calls.get(n).and_then(any) != of {
                    break;
                }
                kind = of;
            }
            if !self.sent_all(&txs, false)? {
                // One of an earlier attempt landed after all: the next goes on from what is there.
                let there = self.now(&at, space)?;
                let before = done.map(|d| shown.after_with(&key, who, d, &ctx)).transpose()?;
                if there.as_deref() != before.as_deref().map(l1_shown::bytes) {
                    return Err(format!("the claims of batch {} moved on under this attempt: {}", self.h.seq, self.refused.join("; ")));
                }
                return Ok(false);
            }
            done = Some(n);
            // What the claims' account has read of a proof it keeps. Its rent is lent again for the next, so a batch of many proofs asks no more of a settler than one of one ([`MOST_LENT`]).
            for some in read.chunks(CLOSED_AT_ONCE) {
                if !self.sent_all(&[Call::new(some.to_vec(), CALL_UNITS)], false)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Send what the check lacks, and come back when a block has so much of it that the settlement can go out: the rest lands before that one does. Whether it did is seen by L1's
    /// answer to the settlement.
    fn rush(&mut self) -> Result<bool, String> {
        let Some(c) = self.work.check() else { return Ok(false) };
        // A batch that is told in several transactions is told when its check is seen to be done.
        if !(std::mem::take(&mut self.claimed) || self.claims()?) || self.settlement(true)?.0.len() > 0 {
            return Ok(false);
        }
        let Some(l) = self.lacks(c, self.address()?, self.keep)? else { return Ok(true) };
        let until = Until::Block { ahead: l.pieces, behind: l.needed.saturating_sub(CRANKS_A_BLOCK) };
        let Some(txs) = self.sent_until(&l.calls, until)? else { return Ok(false) };
        self.flying = txs;
        Ok(true)
    }

    /// Write what the check does not have of the proof, and check it.
    fn check(&mut self) -> Result<bool, String> {
        let Some(c) = self.work.check() else { return Ok(false) };
        self.check_at(c, self.address()?, self.keep)
    }

    /// The same of the check `c`, whose account is at `check`.
    pub(super) fn check_at(&mut self, c: Check<'_>, check: Pubkey, keep: bool) -> Result<bool, String> {
        for _ in 0..ROUNDS {
            let Some(l) = self.lacks(c, check, keep)? else { return Ok(true) };
            if !self.sent_all(&l.calls, false)? {
                return Ok(false);
            }
        }
        Err(format!("the check is not done after its proof was sent {ROUNDS} times"))
    }

    /// What the check `c`, whose account is at `check`, lacks until it is done, if it is not. The pieces go out, and right behind them the calls, as many as it takes and a few more: a
    /// call goes on over the pieces that are there, whichever landed first, and one too many does nothing. Where the account stays (`keep`), one that has an earlier proof is begun
    /// anew by whichever piece comes first.
    fn lacks(&mut self, c: Check<'_>, check: Pubkey, keep: bool) -> Result<Option<Lacks>, String> {
        let Check { vk_words, book_words, proof_words, .. } = c;
        let l1 = self.l1;
        let (payer, own) = (l1.payer()?, c.own()?);
        let accounts = vec![signer(payer), ro(l1.seal_key(vk_words)?), ro(l1.seal_key(book_words)?), rw(check)];
        let head = words(&self.now(&check, HEAD)?.ok_or("the check's account is gone")?);
        let there = c.holds(&head)?;
        if there && head[machine::c::PHASE] >= machine::DONE {
            return Ok(None);
        }
        if !there && !keep {
            return Err("the check's account has another proof in it".into());
        }
        let name = if there { head[machine::c::ID] } else { c.named((head[machine::c::ID] >> 32) + 1)? };
        let marks = if there { &head[machine::c::MARKS..machine::c::LEN] } else { &[0; machine::c::LEN - machine::c::MARKS] };
        let mut calls = self.upload(check, vault::CHECK_WRITE, name.to_le_bytes(), marks, own)?;
        if keep {
            let data = [&[vault::CHECK_AGAIN][..], &name.to_le_bytes(), &(proof_words.len() as u32).to_le_bytes()].concat();
            let again = l1.ix(vec![signer(payer), rw(check)], data);
            calls.iter_mut().for_each(|c| c.instructions.insert(0, again.clone()));
        }
        let account = if !there || head[machine::c::PHASE] == machine::UPLOAD {
            c.begun()?
        } else {
            let mut w = words(&self.now(&check, c.space()?)?.ok_or("the check's account is gone")?);
            // As it will be with the pieces that are on their way.
            let from = w.len() - proof_words.len();
            let first = machine::there(&w) as usize;
            w[from + first..].copy_from_slice(&proof_words[first..]);
            w
        };
        let needed = c.calls(account).ok_or_else(|| format!("the check of the proof is not done after {MAX_CRANKS} calls"))?;
        let pieces = calls.len();
        let (from, n) = (self.calls, if pieces == 0 { needed } else { needed + SPARE_CRANKS } as u32);
        calls.extend((from..from + n).map(|i| {
            Call::new(vec![l1.ix(accounts.clone(), [&[vault::CHECK_CRANK][..], &CRANK_UNITS.to_le_bytes(), &i.to_le_bytes()].concat())], CRANK_UNITS)
        }));
        self.calls += n;
        Ok(Some(Lacks { calls, pieces, needed }))
    }

    /// The transaction that settles by the work that is done, and closes its account unless that stays: what the check is to be told of the batch goes in it as well, as much of it as
    /// there is room for, and the rest is before it. Last what closes accounts afterwards. `fresh`: the check was told nothing yet, and may not be done.
    fn settlement(&self, fresh: bool) -> Result<(Vec<Instruction>, Vec<Instruction>, Vec<Instruction>), String> {
        let (l1, h) = (self.l1, self.h);
        let head = [&[vault::SETTLE][..], &h.to_bytes()].concat();
        let (signatures, mut data) = match self.cert {
            Warrant::Committee(c) => (Some(self.signatures(c, &self.committee(&self.seen()?.0)?)?), [&head[..], &[0], c.members.as_flattened()].concat()),
            Warrant::Stake { block } => (None, [&head[..], block].concat()),
        };
        data.extend(self.between().as_flattened());
        let last = if h.inbox == 0 { SYSTEM } else { l1.record(vault::DEPOSIT_SEED, h.inbox - 1) };
        let (batch, next) = (l1.record(vault::BATCH_SEED, h.seq - self.between().len() as u64), l1.record(vault::DEPOSIT_SEED, h.inbox));
        let at = self.address()?;
        let accounts = vec![signer(self.by), rw(l1.vault()), rw(batch), ro(last), ro(next), ro(SYSVAR_INSTRUCTIONS), ro(SYSTEM), ro(at)];
        let mut close = Vec::new();
        if !self.keep {
            close.push(l1.ix(vec![signer(self.by), rw(at)], vec![vault::CHECK_CLOSE]));
        }
        let (mut tells, checks) = match &self.work {
            Work::Check(c) => {
                let claims = c.shown.map(|_| l1.claims_address()).transpose()?.map(|a| a.0);
                close.extend(claims.map(|a| l1.ix(vec![signer(self.by), rw(a)], vec![vault::CLAIMS_CLOSE])));
                let checks = c.shown.map(|s| self.unchecked(&s.checks)).transpose()?.unwrap_or_default();
                (self.tells(at, c.flows, &sealed_key_digest(c.vk_words), claims, fresh)?, checks)
            }
            #[cfg(feature = "last-proof")]
            Work::Last(c) => (self.tells(at, c.flows, &c.proof.key()?, None, fresh)?, Vec::new()),
        };
        let whole = |tells: &[Instruction]| -> Vec<Instruction> {
            let settle = l1.ix(accounts.clone(), data.clone());
            signatures.clone().into_iter().chain(tells.iter().cloned()).chain([settle]).chain(close.clone()).collect()
        };
        let mut before = 0;
        while before < tells.len() && !self.fit(&whole(&tells[before..])) {
            before += 1;
        }
        let all = whole(&tells[before..]);
        tells.truncate(before);
        Ok((tells, all, checks))
    }

    /// Settle, behind what is still on its way if there is anything.
    fn finish(&mut self) -> Result<bool, String> {
        let flying = std::mem::take(&mut self.flying);
        let (before, whole, checks) = self.settlement(!flying.is_empty())?;
        for tell in before {
            if !self.sent_all(&[Call::new(vec![tell], HEAVY_UNITS)], true)? {
                return Ok(false);
            }
        }
        let tx = self.signed(&[Call { instructions: whole, units: HEAVY_UNITS, tip: self.told }])?.remove(0);
        self.told += 1;
        self.sent = (self.sent.0 + 1, self.sent.1 + 1);
        let landed = self.l1.rpc.submit_behind(&tx, &flying);
        if self.took(landed)? {
            // The batch is settled whatever comes of these: what is left is rent, and a check of the same proof finds it. Most were closed when they had been read, but an attempt can have stopped before that.
            let at: Vec<Pubkey> = checks.iter().map(|c| c.accounts[1].pubkey).collect();
            let there = self.l1.rpc.heads(&at, 0).unwrap_or_default();
            let left: Vec<Instruction> = checks.into_iter().zip(there).filter(|(_, a)| a.is_some()).map(|(c, _)| c).collect();
            for some in left.chunks(CLOSED_AT_ONCE) {
                let _ = self.sent_all(&[Call::new(some.to_vec(), CALL_UNITS)], false);
            }
            return Ok(true);
        }
        // It was sent as soon as a block had the end of the check. If that block is gone it was refused for that, and the work is still to be gone on with.
        if flying.is_empty() {
            let there = self.l1.rpc.data_prefix(&self.address()?, HEAD)?.map(|d| words(&d));
            if !there.is_some_and(|w| w.len() * 8 == HEAD && w[machine::c::PHASE] >= machine::DONE) {
                return Err(format!("the block with the end of batch {}'s check was lost: {}", self.h.seq, self.refused.join("; ")));
            }
        }
        Ok(false)
    }

    /// What the finished check at `check` is not told yet: what the batch took in and paid, and that the vault settles by its key `key`, with the vault's others beside it, beside the account `claims` where
    /// the batch leaves some.
    fn tells(&self, check: Pubkey, flows: [&[Crossing]; 2], key: &[u8; 32], claims: Option<Pubkey>, fresh: bool) -> Result<Vec<Instruction>, String> {
        let l1 = self.l1;
        let mut told = None;
        if !fresh {
            let mut head = words(&self.now(&check, HEAD)?.ok_or("the check's account is gone")?);
            if head[machine::c::PHASE] == machine::SETTLED {
                return Ok(vec![]);
            }
            told = settle::batch(&mut head).ok_or("a check shorter than its layout")?.told();
        }
        let first = u64_at(&self.seen()?.0, vault::V_INBOX)?;
        let (deposits, exits) = told.map_or((0, 0), |(inbox, exits)| (inbox.saturating_sub(first) as usize, exits as usize));
        let left = [(settle::DEPOSIT, flows[0], deposits), (settle::EXIT, flows[1], exits)];
        let mut parts: Vec<(u8, &[Crossing])> =
            left.iter().flat_map(|(kind, list, told)| list.get(*told..).unwrap_or_default().chunks(FLOWS).map(|part| (*kind, part))).collect();
        // The first call names the vault's batch, so one of no flows has one too.
        if told.is_none() && parts.is_empty() {
            parts.push((settle::DEPOSIT, &[]));
        }
        let accounts = vec![signer(l1.payer()?), ro(l1.vault()), rw(check)];
        let flows = parts.into_iter().map(|(kind, part)| [vault::CHECK_FLOWS, kind].into_iter().chain(part.iter().flat_map(Crossing::to_bytes)).collect());
        let beside = accounts.iter().cloned().chain(claims.map(ro)).collect();
        let keys = if l1.proven_by.as_chunks::<32>().0.contains(key) { &l1.proven_by[..] } else { key };
        Ok(flows.map(|data| l1.ix(accounts.clone(), data)).chain([l1.ix(beside, [&[vault::CHECK_SETTLE][..], keys].concat())]).collect())
    }
}
