// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the L1 bridge vault of a SolanaSquared instance and its off-chain engine
//! (`panzk_zkvm::solana_squared`) agree on: accounts, instruction data, signed bytes and hashes.
//!
//! The vault keeps the instance's bridged lamports, the digest of its settled state, its committee
//! ([`Handoff`], Lean `FractalSolanaSquared.HandoffEntry`), how far its chain is and who has staked `$DREGG` on it ([`crate::samasika`]).
//!
//! * A deposit extends a hash chain ([`deposit_link`]); a batch names how many it took and the
//!   chain's value there.
//! * A batch ([`Header`]) settles on a quorum of the committee over its digest, in order, from the
//!   settled state. The vault itself checks that its lamports cover what the batch pays out.
//! * A deposit may carry a message ([`POST`]), which runs below as its signers' own or goes back. No batch settles that leaves behind an entry older than
//!   the vault's window ([`V_WINDOW`]; Lean `Boundary.taken_or_returned`). Its waiting is counted from the slot it was made in, or [`V_GAP`] slots after the
//!   entry before it is counted from: so many entries wait longer, and do not stop the batches (Lean `Boundary.many_entries_stop_nobody`).
//! * An exit may be a call ([`INVOKE`], [`Call`]), made once, signed for the account that asked and never by the vault. [`READ`] says what the
//!   settled ledger has.
//! * An exit is claimed with a path under the batch's exit root ([`exit_leaf`]). One addressed to [`SETTLER`] is for the work of
//!   settling: it is paid to whoever carried the run or the check beside which the batch settled, every call of which that key signed,
//!   and not to who signed the settlement (Lean `settler_is_who_carried`, `paying_the_signer_robs`).
//! * A vault opened without a committee ([`of_stakers`]) is its stakers': it settles what they certified ([`CERTIFY`]) and nothing else, whatever run or
//!   proof there is of another batch.
//! * Whoever has a batch's certificate, or its proof, settles it: no staker has a turn on L1 that another could wait for. A batch names the
//!   chain's tip after its blocks, in a later slot than the vault's and in none that L1's clock has not come to ([`crate::samasika::Tip`]).
//!
//! * A vault may name a step ledger ([`V_EXECUTION`]): the instance as its accounts' signatures name it.
//!   A batch then settles only with the quorum and a run of its items by this program
//!   ([`crate::ledger_run`]), from the vault's state to the header's, taking the header's deposits and
//!   paying its exits. The quorum still says that the batch's data was published; it cannot say what the
//!   batch did.
//! * Or it may name a step ledger and the keys of its proofs ([`crate::semvm::settle::name`]). A batch then
//!   settles with a proof this program has checked under one of them. A run costs L1 work for every action;
//!   a check costs nearly the same for three actions and for twenty.
//! * What such a proof leaves to be checked, this program establishes itself ([`crate::claim_run`]), or the batch does not settle:
//!   the quorum's word is not taken for it.
//!
//! A vault that names neither trusts a quorum to have verified the batch.
//!
//! * A vault whose state is a step ledger's ends when its committee is gone ([`WIND_OUT`]). One that names a step ledger always does; one
//!   that names none does when whoever opened it named a time for it, whose word it is that the state is such a ledger's. Once no batch
//!   has settled for the lease and [`V_WIND_SLOTS`] more, anybody may freeze it, for good. Nothing is deposited or settled after that. The
//!   deposits no batch took go back ([`RECLAIM`]), the exits of settled batches are claimed as before, and each account's lamports leave
//!   with a path to it under the settled state ([`ESCAPE`], [`crate::wind_out`]): all at once, but a treasury's by updates its floor allows.
//!   An account of a ledger below the vault's, at any depth to [`crate::wind_out::MAX_WAY`], leaves by its path under that ledger's state ([`ESCAPE_BELOW`]).
//!   Lamports at the address of a key whose account was not made leave as that account's would ([`ESCAPE_UNMADE`]).

use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::{Crossing, Dg, bytes};
use crate::samasika::{TIP_BYTES, Tip, V_FINAL};
use dsig_field::keccak::digest50_framed;

pub const OPEN: u8 = 32;
pub const DEPOSIT: u8 = 33;
pub const SETTLE: u8 = 34;
pub const CLAIM: u8 = 35;
pub const HANDOFF: u8 = 36;
/// Stake `$DREGG`, or more of it; take some out of the table; pay back what waited out its window; and convict a staker of what it signed
/// ([`crate::samasika`]).
pub const STAKER_BOND: u8 = 37;
pub const STAKER_UNBOND: u8 = 38;
pub const STAKER_RELEASE: u8 = 39;
pub const STAKER_SLASH: u8 = 40;
/// Take the stakers' certificate of the next block; or, with no data, have the next one certified by the stakes of these days, when those of the last block's are too old
/// ([`crate::finality`]).
pub const CERTIFY: u8 = 41;
/// Take what a staker's stake shares of the conviction of another, behind whom it stood ([`crate::samasika::Staker::shares`]).
pub const STAKER_SHARE: u8 = 69;
/// Begin a run at the vault's state, add items to it, and give its rent back.
pub const RUN_OPEN: u8 = 42;
pub const RUN_ITEMS: u8 = 43;
pub const RUN_CLOSE: u8 = 44;

/// A batch's proof, checked in as many transactions as it takes ([`crate::semvm`]): the account made for it, the proof written into
/// it, the check, and the account closed.
pub const CHECK_OPEN: u8 = 45;
pub const CHECK_WRITE: u8 = 46;
pub const CHECK_CRANK: u8 = 47;
pub const CHECK_CLOSE: u8 = 48;
/// What a checked batch took in and paid, and then that it is the vault's ([`crate::semvm::settle`]).
pub const CHECK_FLOWS: u8 = 49;
pub const CHECK_SETTLE: u8 = 50;
/// Begin a check anew in the account of an earlier one of the same payer and key, for a proof that the payer calls by a greater number ([`crate::semvm::machine::again`]).
/// Each transaction that brings a piece does it first, so the pieces may still land in any order, and no block is waited for that has the account. One that names the proof
/// that is there does nothing, and one that names an earlier one is refused with its piece.
pub const CHECK_AGAIN: u8 = 105;

/// The claims of a batch, established by this program ([`crate::claim_run`]): an account for them made, a transaction and its accounts
/// written into it, a leg, a consent or a floor shown, a transaction begun and carried on, the account closed, and a program
/// hashed so that ledgers may name it.
pub const CLAIMS_OPEN: u8 = 51;
pub const CLAIMS_WRITE: u8 = 52;
pub const CLAIMS_LEG: u8 = 53;
pub const CLAIMS_CONSENT: u8 = 54;
pub const CLAIMS_FLOOR: u8 = 55;
pub const CLAIMS_BEGIN: u8 = 56;
pub const CLAIMS_GO: u8 = 57;
pub const CLAIMS_CLOSE: u8 = 58;
pub const CLAIMS_PROGRAM: u8 = 59;
/// A treasury's floor, by a finished check of its circuit's certificate; and the digest of a large number of that statement, made
/// first ([`crate::vault_floor`]).
pub const CLAIMS_ADMITTED: u8 = 64;
pub const CLAIMS_NUMBER: u8 = 65;
/// That a call which went back does not run: said, or begun to be carried out, and then an account of its message opened
/// ([`crate::claim_run::stuck`]).
pub const CLAIMS_STUCK: u8 = 86;
pub const CLAIMS_OPENED: u8 = 87;
/// A leg under a book's key, by a finished check of a proof of it ([`crate::claim_run::proven_leg`]).
pub const CLAIMS_PROVED: u8 = 89;
/// A leg of a child ledger's account, by a finished check of the child's own batch ([`crate::claim_run::child`]).
pub const CLAIMS_CHILD: u8 = 95;
/// A leg of an account of private notes ([`crate::claim_run::shielded`]): begin it, go on with it, take a finished check of one of its proofs from the verifier's program,
/// and show the leg of the pool that it gave an order.
pub const CLAIMS_NOTES: u8 = 101;
pub const CLAIMS_NOTES_GO: u8 = 102;
pub const CLAIMS_SPENT: u8 = 103;
pub const CLAIMS_POOL: u8 = 104;

/// The end of a vault whose committee is gone.
pub const WIND_OUT: u8 = 60;
pub const RECLAIM: u8 = 61;
pub const ESCAPE: u8 = 62;
/// Begin to read the one-time signature of the holder of an account on where its lamports go.
pub const ESCAPE_CONSENT: u8 = 63;
/// Pay an account of a ledger below that of a frozen vault, in it or in one of those inside it ([`crate::wind_out::Way`]).
pub const ESCAPE_BELOW: u8 = 83;
/// Pay the lamports that wait in a frozen vault at the address of an account of a key that was not made ([`crate::wind_out::Unmade`], Lean `Takes.unmade`). Data:
/// [`crate::wind_out::Escape::unmade`]'s; for an Ed25519 key the index of the signature's instruction, then what [`crate::wind_out::Escape::asks`] reads. Accounts: payer (signer),
/// vault, the record of the places paid, the record of what left the place ([`WENT_SEED`]; made only if a treasury's update leaves something there), the recipient, system
/// program; and the run that read a one-time signature ([`ESCAPE_CONSENT`]), or the instructions sysvar. The holder signs what they would for the account.
pub const ESCAPE_UNMADE: u8 = 94;

/// Close the record of a deposit that a batch took in, for whoever paid for it.
pub const DEPOSIT_CLOSE: u8 = 66;
// 67 and 68 are `crate::vault_order`'s, 70 to 76 `crate::crossing`'s, 90 to 93 `crate::note_out`'s, 94 [`ESCAPE_UNMADE`].

/// Send a message into the ledger: an entry whose signers sign it by signing this ([`Post`]).
pub const POST: u8 = 80;
/// Make the call that an exit is ([`Call`]).
pub const INVOKE: u8 = 81;
/// What the settled ledger has: an account ([`crate::wind_out::Escape`]'s record and path), or that a message ran.
pub const READ: u8 = 82;

/// A state or account digest of the engine.
pub type Digest50 = [u8; 50];

pub const VAULT_SEED: &[u8; 8] = b"SSQVAULT";
pub const DEPOSIT_SEED: &[u8; 8] = b"SSQDEPST";
pub const BATCH_SEED: &[u8; 8] = b"SSQBATCH";
/// The places of the ledger whose Solana accounts have left a frozen vault, 2,048 to a record, at `[ESCAPE_SEED, vault, place >> 11]`.
pub const ESCAPE_SEED: &[u8; 8] = b"SSQESCAP";
pub const ESCAPE_BITS: u32 = 11;
pub const ESCAPE_LEN: usize = 8 + (1 << ESCAPE_BITS) / 8;
/// What an account of a key was paid since the freeze and where it stands ([`crate::wind_out::Went`]), at `[WENT_SEED, vault, place]`. Every way out of the account reads it and
/// writes it, that of the accounts below it too, where it is an instance's.
pub const WENT_SEED: &[u8; 8] = b"SSQWENT1";
pub const WENT_LEN: usize = 8 + crate::wind_out::WENT;

// The vault account. Integers are little-endian.
pub const V_AUTHORITY: usize = 8;
pub const V_NAMESPACE: usize = 40;
pub const V_BUMP: usize = 72;
/// The root of the table of stakes ([`crate::samasika`]). The byte after it, and the one before [`V_WIND_SLOTS`], are zero.
pub const V_TABLE: usize = 73;
pub const V_MINT: usize = 106;
/// The token account that holds every staker's bond, owned by the vault.
pub const V_BOND_ACCOUNT: usize = 138;
/// The current committee: [`Handoff::to_bytes`] without the instance, which is the vault's address.
pub const V_COMMITTEE: usize = 170;
pub const V_STATE: usize = V_COMMITTEE + HANDOFF_BODY;
/// Which batches settled ([`trail`]), up to the last; zero before the first.
pub const V_LAST_BATCH: usize = V_STATE + 50;
pub const V_SEQ: usize = V_LAST_BATCH + 32;
/// Deposits recorded, their chain and their sum.
pub const V_DEPOSITS: usize = V_SEQ + 8;
pub const V_CHAIN: usize = V_DEPOSITS + 8;
pub const V_DEPOSITED: usize = V_CHAIN + 32;
/// Deposits batches took in, the chain there and their sum.
pub const V_INBOX: usize = V_DEPOSITED + 8;
pub const V_INBOX_CHAIN: usize = V_INBOX + 8;
pub const V_TAKEN: usize = V_INBOX_CHAIN + 32;
/// Paid out by settled batches, and what of it was claimed.
pub const V_EXITED: usize = V_TAKEN + 8;
pub const V_CLAIMED: usize = V_EXITED + 8;
/// Slots of L1 within which a batch is expected after the last; [`V_WIND_SLOTS`] counts from there.
pub const V_LEASE_SLOTS: usize = V_CLAIMED + 8;
/// The slot of L1 in which slot 0 of the ledger begins, and how many of L1's slots one of the ledger's has.
pub const V_GENESIS: usize = V_LEASE_SLOTS + 8;
pub const V_SLOT_LEN: usize = V_GENESIS + 8;
/// The least stake a staker has in the table, and the slots of L1 one that left it stays at risk ([`crate::samasika::released_after`]).
pub const V_MIN_BOND: usize = V_SLOT_LEN + 8;
pub const V_UNBOND_WINDOW: usize = V_MIN_BOND + 8;
/// The stake in the table, how many places of it were ever given, and one more than the last that was given up (its page names the one before).
pub const V_STAKED: usize = V_UNBOND_WINDOW + 8;
pub const V_PLACES: usize = V_STAKED + 8;
pub const V_VACANT: usize = V_PLACES + 4;
/// Slots past the lease without a settled batch after which the vault may be frozen. Zero: never, for its state is not one that L1 can open. Only
/// a vault without [`V_EXECUTION`] may have zero, and one that has more says that its state is a step ledger's.
pub const V_WIND_SLOTS: usize = V_VACANT + 5;
/// The slot of L1 of the last settled batch, or of the opening, or the genesis where that is later.
pub const V_SETTLED: usize = V_WIND_SLOTS + 8;
pub const V_FROZEN: usize = V_SETTLED + 8;
/// Paid back of the deposits no batch took, and paid to accounts of the last state.
pub const V_RECLAIMED: usize = V_FROZEN + 1;
pub const V_ESCAPED: usize = V_RECLAIMED + 8;
/// The step ledger's name as its signatures have it (Lean `Cx.inst`), whose batches this program runs before
/// they settle; or the name of that and the keys of its proofs. Zero: neither.
pub const V_EXECUTION: usize = V_ESCAPED + 8;
/// Slots an entry of the queue may wait while batches settle: none settles that leaves an older one behind (Lean `Acts.settle`).
pub const V_WINDOW: usize = V_EXECUTION + 32;
/// How many entries of the queue are resolved ([`crate::sealed`]): the chain is of those, and a batch takes no other. All of them, but behind one that is
/// sealed.
pub const V_RESOLVED: usize = V_WINDOW + 8;
/// Slots a sealed entry may wait for its keys; zero for a vault that takes none.
pub const V_KEYS: usize = V_RESOLVED + 8;
/// The key holders ([`crate::sealed::holders_root`]), how many, and how many of them open an entry.
pub const V_HOLDERS: usize = V_KEYS + 8;
pub const V_HOLDERS_N: usize = V_HOLDERS + 32;
pub const V_HOLDERS_T: usize = V_HOLDERS_N + 1;
/// 1 for a vault whose batches are entries of the queue alone (Lean `Mempool`): it settles on a proof that says so, by whoever brings it, and has no use for the
/// committee, the stakers or the published data, and its tip stays where it began. Its state is a function of what Solana holds.
pub const V_ENTRIES: usize = V_HOLDERS_T + 1;
/// The part of the vault that every instruction reads whole.
pub const VAULT_LEN: usize = V_ENTRIES + 1;
/// The digests of the last [`HISTORY`] settled batches follow, batch `seq` at [`settled_at`]: what a promise is judged by ([`crate::samasika::Preconf::broken`]).
/// A batch's own record is no such evidence: it is there only when the batch pays an exit, and the last claim closes it. In a vault of the stakers the digest certified
/// for a batch is at its place until the batch settles ([`crate::finality::certified_at`]).
pub const HISTORY: usize = 256;
/// After the digests is its ledger's consensus ([`crate::samasika::V_TIP`]), and then what the slots of its queue are counted by: how many lie between those of
/// two entries at least, and the first that the next entry can be counted from ([`counts`]).
pub const V_GAP: usize = crate::samasika::VAULT_END;
pub const V_NEXT: usize = V_GAP + 8;
/// The size of the vault's account.
pub const VAULT_SPACE: usize = V_NEXT + 8;

/// The slot that an entry made in slot `now` is counted from, and the vault's [`V_NEXT`] after it (Lean `Port.counts`).
pub fn counts(gap: u64, next: u64, now: u64) -> (u64, u64) {
    let from = now.max(next);
    (from, from.saturating_add(gap))
}

pub fn settled_at(seq: u64) -> usize {
    VAULT_LEN + 32 * (seq % HISTORY as u64) as usize
}

/// The digest of the batch that a vault settled at `seq`, of the last [`HISTORY`] (Lean `History.at_settled`).
pub fn settled_digest(vault: &[u8], seq: u64) -> Option<Digest> {
    let next = u64::from_le_bytes(vault.get(V_SEQ..V_SEQ + 8)?.try_into().ok()?);
    // Certified batches have taken places ahead of the settled ones.
    let first = u64::from_le_bytes(vault.get(V_FINAL..V_FINAL + 8)?.try_into().ok()?).max(next).saturating_sub(HISTORY as u64);
    if !(first..next).contains(&seq) {
        return None;
    }
    vault.get(settled_at(seq)..settled_at(seq) + 32)?.try_into().ok()
}

// A deposit's record, at `[DEPOSIT_SEED, vault, index]`.
pub const D_INDEX: usize = 8;
pub const D_AMOUNT: usize = 16;
pub const D_TO: usize = 24;
/// The chain and the sum with this deposit.
pub const D_CHAIN: usize = D_TO + 50; // zero until the entry is resolved
pub const D_SUM: usize = D_CHAIN + 32;
/// Who gets it back from a frozen vault: whom the depositor named, or the address it was for.
pub const D_BACK: usize = D_SUM + 8;
/// Who paid for the record, and gets that back: nothing reads a record once a batch took the deposit in.
pub const D_PAYER: usize = D_BACK + 32;
/// The kind of the entry ([`crate::ledger_run::Crossing::kind`]) and its data ([`crate::ledger_run::carried`]).
pub const D_KIND: usize = D_PAYER + 32;
pub const D_DATA: usize = D_KIND + 8;
/// The slot its waiting is counted from ([`counts`]).
pub const D_SLOT: usize = D_DATA + 32;
/// The message of a call follows.
pub const DEPOSIT_LEN: usize = D_SLOT + 8;
/// The most bytes of one.
pub const MAX_MESSAGE: usize = crate::claim_run::MESSAGE;

// A settled batch that pays exits, at `[BATCH_SEED, vault, seq]`. The claim that leaves nothing to claim closes it.
pub const B_DIGEST: usize = 8;
pub const B_EXITS: usize = B_DIGEST + 32;
/// Whom an exit to [`SETTLER`] is paid to: who opened the run or the check the batch settled by, or who settled it on a quorum alone.
pub const B_SETTLER: usize = B_EXITS + 32;
/// Who paid for the record, and gets that back.
pub const B_PAYER: usize = B_SETTLER + 32;
/// Lamports of its exits that are not claimed.
pub const B_LEFT: usize = B_PAYER + 32;
/// One bit an exit claimed.
pub const B_CLAIMED: usize = B_LEFT + 8;
pub const BATCH_LEN: usize = B_CLAIMED + MAX_EXITS / 8;

pub const EXIT_DEPTH: usize = 8;
pub const MAX_EXITS: usize = 1 << EXIT_DEPTH;
/// The certificate counts members in one word.
pub const MAX_MEMBERS: usize = 64;

/// `OPEN` data after the opcode: namespace, mint, genesis state, committee body (zero: the stakers certify), lease slots,
/// unbonding window, least bond, slots to the wind-out ([`V_WIND_SLOTS`]), the step ledger's name, slots an entry may wait, the [`Mempool`], and the slot
/// of L1 in which the ledger's slot 0 begins (zero: this one) with the slots of L1 one of the ledger's has, and the slots between two entries ([`V_GAP`]): as many as
/// the vault's settler needs for one, for it is asked for no more than that.
pub const OPEN_DATA: usize = 32 + 32 + 50 + HANDOFF_BODY + 32 + 32 + 8 + MEMPOOL + 16 + 8;
pub const MEMPOOL: usize = 8 + 32 + 1 + 1 + 1;

/// What of a vault is about its queue: the vault's bytes from [`V_KEYS`] to [`VAULT_LEN`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Mempool {
    pub keys: u64,
    pub holders: Digest,
    pub n: u8,
    pub t: u8,
    pub entries: bool,
}

impl Mempool {
    pub fn to_bytes(&self) -> [u8; MEMPOOL] {
        let (mut b, mut at) = ([0; MEMPOOL], 0);
        put(&mut b, &mut at, self.keys.to_le_bytes());
        put(&mut b, &mut at, self.holders);
        put(&mut b, &mut at, [self.n, self.t, u8::from(self.entries)]);
        b
    }

    /// Of a vault's bytes from [`V_KEYS`] on, if they are sound: holders where there is a time for them, and no more to open an entry than there are.
    pub fn read(b: &[u8; MEMPOOL]) -> Option<Self> {
        let mut at = 0;
        let (keys, holders, [n, t, entries]) = (u64::from_le_bytes(get(b, &mut at)), get(b, &mut at), get(b, &mut at));
        let sound = entries <= 1
            && if keys == 0 { (n, t, holders) == (0, 0, [0; 32]) } else { keys <= MAX_WIND_SLOTS && n as usize <= crate::sealed::MAX_HOLDERS && (1..=n).contains(&t) };
        sound.then_some(Mempool { keys, holders, n, t, entries: entries == 1 })
    }
}
/// The most slots a vault that ends may take, lease and all, before it can be frozen: 186 days at 0.24 s a slot, 310 at 0.4 s. Nobody deposits into one
/// that never ends.
pub const MAX_WIND_SLOTS: u64 = 1 << 26;

fn put<const N: usize>(out: &mut [u8], at: &mut usize, bytes: [u8; N]) {
    out[*at..*at + N].copy_from_slice(&bytes);
    *at += N;
}

fn get<const N: usize>(b: &[u8], at: &mut usize) -> [u8; N] {
    let v = b[*at..*at + N].try_into().expect("N bytes");
    *at += N;
    v
}

/// Whether the vault has no committee: its stakers certify its batches.
pub fn of_stakers(vault: &[u8]) -> bool {
    vault[V_COMMITTEE..V_STATE] == [0; HANDOFF_BODY]
}

// --- The committee ---

pub const HANDOFF_BODY: usize = 8 + 3 * 32 + 3 * 4;
pub const HANDOFF_TAG: &[u8; 8] = b"SSQHAND1";
pub const HANDOFF_BYTES: usize = 8 + 32 + HANDOFF_BODY;

/// A hand-off entry as the outgoing roster signs it: every field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handoff {
    /// The vault's address.
    pub instance: [u8; 32],
    pub epoch: u64,
    pub prev_entry: Digest,
    pub prev_closing_batch: Digest,
    pub members_root: Digest,
    pub committee_size: u32,
    pub fault_bound: u32,
    pub quorum: u32,
}

impl Handoff {
    /// The signed bytes (Lean `HandoffEntry.signedBytes`).
    pub fn to_bytes(&self) -> [u8; HANDOFF_BYTES] {
        let mut out = [0; HANDOFF_BYTES];
        out[..8].copy_from_slice(HANDOFF_TAG);
        out[8..40].copy_from_slice(&self.instance);
        out[40..].copy_from_slice(&self.body());
        out
    }

    pub fn body(&self) -> [u8; HANDOFF_BODY] {
        let (mut out, mut at) = ([0; HANDOFF_BODY], 0);
        put(&mut out, &mut at, self.epoch.to_le_bytes());
        put(&mut out, &mut at, self.prev_entry);
        put(&mut out, &mut at, self.prev_closing_batch);
        put(&mut out, &mut at, self.members_root);
        put(&mut out, &mut at, self.committee_size.to_le_bytes());
        put(&mut out, &mut at, self.fault_bound.to_le_bytes());
        put(&mut out, &mut at, self.quorum.to_le_bytes());
        out
    }

    pub fn from_body(instance: [u8; 32], b: &[u8; HANDOFF_BODY]) -> Self {
        let mut at = 0;
        Handoff {
            instance,
            epoch: u64::from_le_bytes(get(b, &mut at)),
            prev_entry: get(b, &mut at),
            prev_closing_batch: get(b, &mut at),
            members_root: get(b, &mut at),
            committee_size: u32::from_le_bytes(get(b, &mut at)),
            fault_bound: u32::from_le_bytes(get(b, &mut at)),
            quorum: u32::from_le_bytes(get(b, &mut at)),
        }
    }

    pub fn digest(&self, h: &impl Keccak256Oracle) -> Digest {
        h.keccak256(&self.to_bytes())
    }

    /// Two quorums share more than `fault_bound` members (Lean `NumbersSound`).
    pub fn numbers_sound(&self) -> bool {
        let (n, f, q) = (self.committee_size as u64, self.fault_bound as u64, self.quorum as u64);
        q <= n && n + f < 2 * q
    }

    /// Whether `next` is recorded as this entry's successor (Lean `Follows`), after `closing`.
    pub fn followed_by(&self, h: &impl Keccak256Oracle, next: &Handoff, closing: &Digest) -> bool {
        next.instance == self.instance
            && Some(next.epoch) == self.epoch.checked_add(1)
            && next.prev_entry == self.digest(h)
            && next.prev_closing_batch == *closing
            && next.numbers_sound()
    }
}

/// The least quorum of `n` members with `f` corrupt (Lean `twoThirdsRule`).
pub fn two_thirds_rule(n: u32, f: u32) -> u32 {
    (n + f + 2) / 2
}

/// The root of a roster: its keys in order, each 32 bytes.
pub fn members_root(h: &impl Keccak256Oracle, members: &[u8]) -> Digest {
    h.keccak256_slices(&[b"SSQMEMB1", members])
}

// --- Batches ---

pub const HEADER_BYTES: usize = 32 + 8 + 8 + 50 + 50 + 144 + 8 + 32 + 32 + 8 + TIP_BYTES + 32;
/// Batches that one settlement takes, at most: a check of one proof of all of them. The digests of all but the last are in the settlement's transaction.
pub const MOST_AT_ONCE: usize = 64;
pub const CERT_TAG: &[u8; 8] = b"SSQCERT1";
pub const CERT_BYTES: usize = 40;

/// What L1 holds of a batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub instance: [u8; 32],
    /// The committee's epoch.
    pub epoch: u64,
    pub seq: u64,
    pub prev_state: Digest50,
    pub post_state: Digest50,
    /// The three roots of the batch's published data.
    pub zoda: [u8; 144],
    /// Deposits taken in by the end of the batch, and the deposit chain there.
    pub inbox: u64,
    pub inbox_chain: Digest,
    pub exits_root: Digest,
    pub exits_total: u64,
    /// The chain's tip after the batch's blocks. Of a batch of entries alone, which has no block of a producer: the vault's.
    pub tip: Tip,
    /// Every batch before this one ([`trail`]). So whoever certifies a header certifies all of them.
    pub trail: Digest,
}

impl Header {
    pub fn to_bytes(&self) -> [u8; HEADER_BYTES] {
        let (mut out, mut at) = ([0; HEADER_BYTES], 0);
        put(&mut out, &mut at, self.instance);
        put(&mut out, &mut at, self.epoch.to_le_bytes());
        put(&mut out, &mut at, self.seq.to_le_bytes());
        put(&mut out, &mut at, self.prev_state);
        put(&mut out, &mut at, self.post_state);
        put(&mut out, &mut at, self.zoda);
        put(&mut out, &mut at, self.inbox.to_le_bytes());
        put(&mut out, &mut at, self.inbox_chain);
        put(&mut out, &mut at, self.exits_root);
        put(&mut out, &mut at, self.exits_total.to_le_bytes());
        put(&mut out, &mut at, self.tip.to_bytes());
        put(&mut out, &mut at, self.trail);
        out
    }

    pub fn from_bytes(b: &[u8; HEADER_BYTES]) -> Self {
        let mut at = 0;
        Header {
            instance: get(b, &mut at),
            epoch: u64::from_le_bytes(get(b, &mut at)),
            seq: u64::from_le_bytes(get(b, &mut at)),
            prev_state: get(b, &mut at),
            post_state: get(b, &mut at),
            zoda: get(b, &mut at),
            inbox: u64::from_le_bytes(get(b, &mut at)),
            inbox_chain: get(b, &mut at),
            exits_root: get(b, &mut at),
            exits_total: u64::from_le_bytes(get(b, &mut at)),
            tip: Tip::from_bytes(&get(b, &mut at)),
            trail: get(b, &mut at),
        }
    }

    pub fn digest(&self, h: &impl Keccak256Oracle) -> Digest {
        h.keccak256_slices(&[b"SSQHEAD3", &self.to_bytes()])
    }

    /// The trail of the batch after this one.
    pub fn leaves(&self, h: &impl Keccak256Oracle) -> Digest {
        trail(h, &self.trail, &self.digest(h))
    }
}

/// The name of all batches up to one: of those before it, `before`, which is zero for the first, and of its header's digest. A vault has that of all that it settled
/// ([`V_LAST_BATCH`]).
pub fn trail(h: &impl Keccak256Oracle, before: &Digest, batch: &Digest) -> Digest {
    h.keccak256_slices(&[b"SSQTRAIL", before, batch])
}

/// What a member signs of a batch.
pub fn cert_message(batch: &Digest) -> [u8; CERT_BYTES] {
    let mut m = [0; CERT_BYTES];
    m[..8].copy_from_slice(CERT_TAG);
    m[8..].copy_from_slice(batch);
    m
}

/// [`CLAIM`]'s data after the opcode: batch, exit index, amount, kind and data of the exit ([`Crossing`]), path.
pub const CLAIM_DATA: usize = CLAIM_PATH + 32 * EXIT_DEPTH;
/// Where the kind is in it, the data, and the path.
pub const CLAIM_KIND: usize = 20;
pub const CLAIM_WHAT: usize = CLAIM_KIND + 8;
pub const CLAIM_PATH: usize = CLAIM_WHAT + 32;

/// The chain of the queue with one more entry.
pub fn deposit_link(h: &impl Keccak256Oracle, chain: &Digest, index: u64, amount: u64, to: &Digest50, kind: u64, data: &Digest) -> Digest {
    h.keccak256_slices(&[b"SSQDLNK2", chain, &index.to_le_bytes(), &amount.to_le_bytes(), to, &kind.to_le_bytes(), data])
}

pub fn exit_leaf(h: &impl Keccak256Oracle, instance: &[u8; 32], seq: u64, index: u32, x: &Crossing) -> Digest {
    let (n, kind) = (x.n.to_le_bytes(), x.kind.to_le_bytes());
    h.keccak256_slices(&[b"SSQEXIT2", instance, &seq.to_le_bytes(), &index.to_le_bytes(), &bytes(&x.to), &n, &kind, &bytes(&x.data)])
}

// --- Calls ---

/// The salt of the transaction of a Solana message, which is what an entry that is a call carries.
pub fn message_salt(message: &[u8]) -> Dg {
    crate::claim_run::dg(&digest50_framed(b"solana-squared.tx/v1", &[message])[..32])
}

/// The accounts whose word a legacy message is, first who pays for it, each 32 bytes; `None` for no such message.
pub fn message_signers(message: &[u8]) -> Option<&[[u8; 32]]> {
    // One byte says how many keys there are: a message this short has fewer than 128.
    let [signers, _, _, keys, rest @ ..] = message else { return None };
    let (keys, _) = rest.get(..32 * *keys as usize).filter(|_| *keys < 0x80)?.as_chunks::<32>();
    (*signers != 0 && *signers < 0x80).then_some(())?;
    keys.get(..*signers as usize)
}

/// Who signs, on this side, for the account `from` of the ledger of `vault`: the program address of `[CALLER_SEED, vault, from]`. The vault signs no
/// call itself, for it owns the stakers' bonds.
pub const CALLER_SEED: &[u8; 8] = b"SSQCALLR";

/// An instruction that an account of the ledger asks for here, as the bytes that the ledger's exit names: the program, whether
/// the call says whose it is ([`ORIGIN`]), how many accounts, each an address and whether it is written, and the instruction's data.
///
/// An account that is the address `[CALLER_SEED, vault, from]` signs. So a program that has never heard of the ledger knows its accounts by
/// their signatures, and tokens held by that address are the account's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Call<'a> {
    pub program: &'a [u8; 32],
    pub told: bool,
    accounts: &'a [[u8; 33]],
    pub data: &'a [u8],
}

/// What follows the data of a call that says whose it is: a tag, the batch, the exit's number in it, lamports, and the account that asked.
pub const ORIGIN: usize = 8 + 8 + 8 + 8 + 32;
pub const ORIGIN_TAG: &[u8; 8] = b"SSQCALL1";
pub const MAX_CALL_ACCOUNTS: usize = 16;
pub const MAX_CALL_DATA: usize = 512;

pub fn origin(seq: u64, index: u32, amount: u64, from: &[u8; 32]) -> [u8; ORIGIN] {
    let (mut o, mut at) = ([0; ORIGIN], 0);
    put(&mut o, &mut at, *ORIGIN_TAG);
    put(&mut o, &mut at, seq.to_le_bytes());
    put(&mut o, &mut at, (index as u64).to_le_bytes());
    put(&mut o, &mut at, amount.to_le_bytes());
    put(&mut o, &mut at, *from);
    o
}

impl<'a> Call<'a> {
    pub fn read(b: &'a [u8]) -> Option<Self> {
        let (program, rest) = b.split_first_chunk::<32>()?;
        let [told @ 0..=1, n, rest @ ..] = rest else { return None };
        let (accounts, data) = rest.split_at_checked(33 * *n as usize)?;
        let accounts = accounts.as_chunks::<33>().0;
        (*n as usize <= MAX_CALL_ACCOUNTS && data.len() <= MAX_CALL_DATA && accounts.iter().all(|a| a[32] <= 1))
            .then_some(Call { program, told: *told == 1, accounts, data })
    }

    /// Its accounts: each address, and whether it is written.
    pub fn accounts(&self) -> impl ExactSizeIterator<Item = (&'a [u8; 32], bool)> + use<'a> {
        self.accounts.iter().map(|a| (a.first_chunk().expect("32 bytes"), a[32] == 1))
    }
}

/// The data of an exit that is the call with the bytes `call`, asked for by the account `from`.
pub fn call_digest(from: &[u8; 32], call: &[u8]) -> Dg {
    crate::claim_run::dg(&digest50_framed(b"solana-squared.call/v1", &[from, call])[..32])
}

/// The name an exit for the work of settling its batch is addressed to (Lean `settlerName`). It is nobody's address.
pub const SETTLER: [u8; 32] = *b"SSQ exit to whoever settled this";

/// Whom an exit addressed to `name` is paid to, by its batch's record (Lean `Desk.payee`).
pub fn paid_to(batch: &[u8; BATCH_LEN], name: &[u8; 32]) -> [u8; 32] {
    if *name == SETTLER { batch[B_SETTLER..B_PAYER].try_into().expect("32 bytes") } else { *name }
}

pub fn exit_node(h: &impl Keccak256Oracle, l: &Digest, r: &Digest) -> Digest {
    h.keccak256_slices(&[b"SSQENOD1", l, r])
}

/// The root over the path of leaf `index`; empty places are zero.
pub fn exit_root_of_path(h: &impl Keccak256Oracle, mut node: Digest, index: u32, path: &[[u8; 32]; EXIT_DEPTH]) -> Digest {
    for (level, sibling) in path.iter().enumerate() {
        node = if index >> level & 1 == 0 { exit_node(h, &node, sibling) } else { exit_node(h, sibling, &node) };
    }
    node
}

// --- The end of a vault, and of a bond ---

/// Whether a vault whose last batch settled in slot `settled` may be frozen at `now` (Lean `Vault.windOut`).
pub fn abandoned(settled: u64, lease: u64, wind: u64, now: u64) -> bool {
    wind != 0 && now > settled.saturating_add(lease).saturating_add(wind)
}

/// What a slash of `s` burns and pays (Lean `burnOf`, `bountyOf`).
pub fn burn_and_bounty(s: u64) -> (u64, u64) {
    (s - s / 10, s / 10)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    /// Lean `tooth_fixed_count_split_quorum`, `twoThirdsRule_sound`.
    #[test]
    fn numbers() {
        assert_eq!(two_thirds_rule(100, 33), 67);
        let e = |committee_size, fault_bound, quorum| Handoff {
            instance: [1; 32],
            epoch: 3,
            prev_entry: [2; 32],
            prev_closing_batch: [3; 32],
            members_root: [4; 32],
            committee_size,
            fault_bound,
            quorum,
        };
        assert!(!e(100, 33, 21).numbers_sound());
        for n in 1..40 {
            for f in 0..n {
                assert!(e(n, f, two_thirds_rule(n, f)).numbers_sound());
                assert!(!e(n, f, two_thirds_rule(n, f) - 1).numbers_sound());
            }
        }
        let a = e(100, 33, 67);
        assert_eq!(Handoff::from_body(a.instance, &a.body()), a);
        let next = Handoff { epoch: 4, prev_entry: a.digest(&H), ..a };
        assert!(a.followed_by(&H, &next, &[3; 32]));
        assert!(!a.followed_by(&H, &next, &[9; 32]));
        assert!(!a.followed_by(&H, &Handoff { epoch: 5, ..next }, &[3; 32]));
        assert!(!a.followed_by(&H, &Handoff { quorum: 21, ..next }, &[3; 32]));
    }

    #[test]
    fn codecs_and_split() {
        let h = Header {
            instance: [1; 32],
            epoch: 2,
            seq: 3,
            prev_state: [4; 50],
            post_state: [5; 50],
            zoda: [6; 144],
            inbox: 7,
            inbox_chain: [8; 32],
            exits_root: [9; 32],
            exits_total: 10,
            tip: Tip { length: 11, slot: 12, counts: [13; 11] },
            trail: [14; 32],
        };
        assert_eq!(Header::from_bytes(&h.to_bytes()), h);
        // What the vault has after a batch names it and all before it.
        let next = Header { seq: 4, trail: h.leaves(&H), ..h };
        assert_eq!(next.leaves(&H), trail(&H, &trail(&H, &h.trail, &h.digest(&H)), &next.digest(&H)));
        assert_ne!(next.leaves(&H), Header { trail: Header { exits_total: 11, ..h }.leaves(&H), ..next }.leaves(&H));
        for s in [0, 9, 10, 99, 100, u64::MAX] {
            let (burn, bounty) = burn_and_bounty(s);
            assert!(burn + bounty == s && 9 * s as u128 <= 10 * burn as u128);
        }
        let mut leaf = exit_leaf(&H, &[1; 32], 0, 5, &Crossing::value([2; 4], 7));
        let path = [[0; 32]; EXIT_DEPTH];
        let root = exit_root_of_path(&H, leaf, 5, &path);
        leaf[0] ^= 1;
        assert_ne!(root, exit_root_of_path(&H, leaf, 5, &path));
    }
}
