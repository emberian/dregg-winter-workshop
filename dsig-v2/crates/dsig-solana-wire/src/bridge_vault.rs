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
use crate::ledger_run::{Crossing, Dg, ZERO, bytes, chain_from};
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
/// Anchor an `< 150 ms` off-chain micro-batch `(inputs_root, zoda_da_root)` into the unified `fall`-free log under `> 2/3` raw unmasked stake (`SSQRTFY1`).
pub const ANCHOR: u8 = 41;
pub const CERTIFY: u8 = ANCHOR;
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
/// A leg of a child ledger settled by a transparent batch proof and optional child claims ([`crate::claim_run::step_child`]).
pub const CLAIMS_STEP: u8 = 88;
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
/// vault, the record that it was paid, the record of what left the account ([`WENT_SEED`]; made only if a treasury's update leaves something there), the recipient, system
/// program; and the run that read a one-time signature ([`ESCAPE_CONSENT`]), or the instructions sysvar. The holder signs what they would for the account.
pub const ESCAPE_UNMADE: u8 = 94;

/// Close the record of a deposit that a batch took in, for whoever paid for it.
pub const DEPOSIT_CLOSE: u8 = 66;
// 67 and 68 are `crate::vault_order`'s, 70 to 76 `crate::crossing`'s, 90 to 93 `crate::note_out`'s, 94 [`ESCAPE_UNMADE`].

/// Send a message into the ledger: an entry whose signers sign it by signing this ([`Post`]).
pub const POST: u8 = 80;
/// Stateless external call-exit execution (`trampoline.so` only — zero self-CPI in `vault_node.so`).
pub const TRAMPOLINE_OP: u8 = 81;
pub const INVOKE: u8 = TRAMPOLINE_OP;
/// What the settled ledger has: an account ([`crate::wind_out::Escape`]'s record and path), or that a message ran.
pub const READ: u8 = 82;
/// Append a single-tx `2.1–2.4 kB` silent GGM envelope or Hint-MLWE flow curve directly to the unified `fall`-free log.
pub const SEAL: u8 = crate::sealed::SEAL;
/// Token port crossing (`Tokens.send` / `Tokens.fetch`).
pub const TOKEN_SEND: u8 = 77;
pub const TOKEN_FETCH: u8 = 78;
/// Consume a Direct Lean sBPF Binary Decider receipt account into a check over [`RootPublicFrame`].
pub const TAKE_DECIDER: u8 = crate::semvm::last_proof::TAKE;

/// Clean-slate 7-instruction `vault_node.so` opcodes (`SolanaLift.Vault.Clean`).
pub const OP_INIT_VAULT: u8 = 1;
pub const OP_ENQUEUE: u8 = 2;
pub const OP_SETTLE: u8 = 3;
pub const OP_CLAIM_EXIT: u8 = 4;
pub const OP_CLOSE_CONSUMED_INBOX: u8 = 5;
pub const OP_RECLAIM_UNCONSUMED_INBOX: u8 = 6;
pub const OP_ESCAPE_FROZEN: u8 = 7;

/// Exact sorted opcode table of the clean-slate 7-instruction Lean `vault_node.so` (`SolanaLift.Vault.Clean`).
pub const VAULT_NODE_OPCODES: [u8; 7] = [
    OP_INIT_VAULT,
    OP_ENQUEUE,
    OP_SETTLE,
    OP_CLAIM_EXIT,
    OP_CLOSE_CONSUMED_INBOX,
    OP_RECLAIM_UNCONSUMED_INBOX,
    OP_ESCAPE_FROZEN,
];

/// Standalone 4-instruction `stake.so` opcodes (`SolanaLift.Vault.Stake`).
pub const OP_BOND: u8 = 1;
pub const OP_UNBOND: u8 = 2;
pub const OP_WITHDRAW_STAKE: u8 = 3;
pub const OP_SLASH_EQUIVOCATION: u8 = 4;
pub const OP_STAKE_BOND: u8 = OP_BOND;
pub const OP_STAKE_UNBOND: u8 = OP_UNBOND;
pub const OP_STAKE_WITHDRAW: u8 = OP_WITHDRAW_STAKE;
pub const OP_STAKE_SLASH_EQUIVOCATION: u8 = OP_SLASH_EQUIVOCATION;

/// Exact sorted opcode table of the standalone 4-instruction Lean `stake.so` (`SolanaLift.Vault.Stake`).
pub const STAKE_OPCODES: [u8; 4] = [
    OP_BOND,
    OP_UNBOND,
    OP_WITHDRAW_STAKE,
    OP_SLASH_EQUIVOCATION,
];

/// Stateless `trampoline.so` PDA seed `[TRAMPOLINE_SEED, vault]` derived under `trampoline_pid` to authorize `CLAIM (35)` on `kCall` exits.
pub const TRAMPOLINE_SEED: &[u8; 8] = b"SSQTRAMP";
/// Domain tag signed by `> 2/3` raw unmasked stake on `< 150 ms` micro-batch `ANCHOR (41)` (`SSQRTFY1`).
pub const RATIFY_TAG: &[u8; 8] = b"SSQRTFY1";
/// Domain tag hashing `(inputs_root, zoda_da_root)` into the unified `fall`-free log entry payload.
pub const ANCHOR_PAYLOAD_TAG: &[u8; 8] = b"SSQANCH1";
/// Signed `ANCHOR` Witness Seal length: `SSQRTFY1 (8) || vault (32) || log_seq_le (8) || inputs_root (32) || zoda_da_root (32)`.
pub const ANCHOR_SEAL_BYTES: usize = 8 + 32 + 8 + 32 + 32;
/// Maximum Ed25519 `SSQRTFY1` seats verified directly in one L1 `ANCHOR` transaction (`100..1,000+` PQ seats verify in-circuit via `QAxCert` against `V_ROSTER_OR_QAX_ROOT`).
pub const MAX_L1_ANCHOR_SEATS: usize = 27;

/// Unified `fall`-free log entry kinds.
pub const KIND_VALUE: u64 = 0;
pub const KIND_CALL: u64 = 1;
pub const KIND_ACCOUNT: u64 = 2;
pub const KIND_BACK: u64 = 3;
pub const KIND_SEAL: u64 = 4;
pub const KIND_ANCHOR: u64 = 5;

/// A state or account digest of the engine.
pub type Digest50 = [u8; 50];

pub const VAULT_SEED: &[u8; 8] = b"SSQVAULT";
pub const DEPOSIT_SEED: &[u8; 8] = b"SSQDEPST";
/// PDA seed for zero-lamport `ANCHOR (41)` and `SEAL (84)` input-log records (`[ULOG_SEED, vault, log_seq]`), kept
/// disjoint from `SSQDEPST` crossing entries (`VALUE`, `CALL`, `ACCOUNT`) so `SolanaSquaredBook` crossing chains never diverge.
pub const ULOG_SEED: &[u8; 8] = b"SSQULOG1";
pub const BATCH_SEED: &[u8; 8] = b"SSQBATCH";
/// That the Solana account of an address has left a frozen vault, at `[ESCAPE_SEED, vault, address]`: the record is the word [`ESCAPE_SEED`].
pub const ESCAPE_SEED: &[u8; 8] = b"SSQESCAP";
pub const ESCAPE_LEN: usize = 8;
/// What an account of a key was paid since the freeze and where it stands ([`crate::wind_out::Went`]), at `[WENT_SEED, vault, address]`. Every way out of the account reads it and
/// writes it, that of the accounts below it too, where it is an instance's.
pub const WENT_SEED: &[u8; 8] = b"SSQWENT1";
pub const WENT_LEN: usize = 8 + crate::wind_out::WENT;

// The vault account. Integers are little-endian.
pub const V_AUTHORITY: usize = 8;
pub const V_NAMESPACE: usize = 40;
pub const V_BUMP: usize = 72;
/// The root of the table of stakes / active `QAxCert` PQ voter roster (`roster_or_qax_root`).
pub const V_TABLE: usize = 73;
pub const V_ROSTER_OR_QAX_ROOT: usize = V_TABLE;
pub const V_MINT: usize = 106;
/// The token account that holds every staker's bond, owned by the vault.
pub const V_BOND_ACCOUNT: usize = 138;
/// The current committee: [`Handoff::to_bytes`] without the instance, which is the vault's address.
/// The following offsets describe the old unified log layout. Use [`VaultV3`]
/// for the current `vault_node.so` account. In the unified log layout, `[V_COMMITTEE..V_COMMITTEE + 8)` holds `epoch` (`0`),
/// `[V_TRAMPOLINE_PROGRAM..V_TRAMPOLINE_PROGRAM + 32)` pins the authorized stateless `trampoline.so` program ID,
/// `[V_LOG_SEQ..V_LOG_SEQ + 8)` counts `SSQULOG1` (`ANCHOR 41` + `SEAL 84`) entries,
/// `[V_INPUTS_CHAIN..V_INPUTS_CHAIN + 32)` holds their rolling Keccak `SSQDLNK2` chain, and
/// `[V_CONSUMED_LOG_SEQ..V_CONSUMED_LOG_SEQ + 8)` tracks the prefix consumed by settled `SSQBDEC1` batches.
pub const V_COMMITTEE: usize = 170;
pub const V_TRAMPOLINE_PROGRAM: usize = V_COMMITTEE + 8;
pub const V_LOG_SEQ: usize = V_COMMITTEE + 40;
pub const V_INPUTS_CHAIN: usize = V_COMMITTEE + 48;
pub const V_CONSUMED_LOG_SEQ: usize = V_COMMITTEE + 80;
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
    pub sweep: Option<ReturnSweep>,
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

/// Appended to the authenticated preimage, never passed to the venue.
/// The frozen-vault recovery key is independent of the rent sponsor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReturnSweep {
    pub out_mint: [u8; 32],
    pub min_out: u64,
    pub stealth_out_recipient: [u8; 32],
    pub stealth_refund_recipient: [u8; 32],
    pub recovery: [u8; 32],
}

impl ReturnSweep {
    pub const LEN: usize = 136;

    /// Turn an ordinary call (without origin trailer) into a swept call.
    /// Venue accounts 0 and 1 must be the caller and its SPL output account.
    #[cfg(feature = "std")]
    pub fn bind(&self, call: &[u8]) -> Option<alloc::vec::Vec<u8>> {
        let parsed = Call::read_trampoline(call)?;
        if parsed.told || parsed.sweep.is_some() { return None; }
        let mut body = call.to_vec();
        body[32] = 2;
        body.extend(self.out_mint);
        body.extend(self.min_out.to_le_bytes());
        body.extend(self.stealth_out_recipient);
        body.extend(self.stealth_refund_recipient);
        body.extend(self.recovery);
        Call::read_trampoline(&body)?;
        Some(body)
    }

    fn read(bytes: &[u8]) -> Option<Self> {
        let terms = Self {
            out_mint: bytes[..32].try_into().ok()?,
            min_out: u64::from_le_bytes(bytes[32..40].try_into().ok()?),
            stealth_out_recipient: bytes[40..72].try_into().ok()?,
            stealth_refund_recipient: bytes[72..104].try_into().ok()?,
            recovery: bytes[104..].try_into().ok()?,
        };
        [terms.out_mint, terms.stealth_out_recipient, terms.stealth_refund_recipient, terms.recovery]
            .iter().all(|k| *k != [0; 32]).then_some(terms)
    }
}

impl<'a> Call<'a> {
    pub fn read(b: &'a [u8]) -> Option<Self> {
        Self::read_trampoline(b).filter(|c| c.sweep.is_none())
    }

    /// Only the stateless trampoline implements the authenticated return path.
    pub fn read_trampoline(b: &'a [u8]) -> Option<Self> {
        let (program, rest) = b.split_first_chunk::<32>()?;
        let [told @ 0..=2, n, rest @ ..] = rest else { return None };
        let (accounts, data) = rest.split_at_checked(33 * *n as usize)?;
        let accounts = accounts.as_chunks::<33>().0;
        let (data, sweep) = if *told == 2 {
            if accounts.len() < 2 || accounts[0][32] != 1 || accounts[1][32] != 1 { return None; }
            let (payload, tail) = data.split_last_chunk::<{ ReturnSweep::LEN }>()?;
            (payload, Some(ReturnSweep::read(tail)?))
        } else {
            (data, None)
        };
        (*n as usize <= MAX_CALL_ACCOUNTS && data.len() <= MAX_CALL_DATA && accounts.iter().all(|a| a[32] <= 1))
            .then_some(Call { program, told: *told == 1, sweep, accounts, data })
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

// --- Lock B: Unified `fall`-free log, `< 150 ms` `ANCHOR` Witness Seal & Locked Root Public Frame ---

/// The lease, wind and execution checks of `vault_handlers.so` [`OPEN`] (32).
/// The v3 `vault_node.so` interface uses [`encode_init_vault_v3`] (1) instead.
pub fn strict_open_valid(lease_slots: u64, wind_slots: u64, execution: &[u8; 32]) -> bool {
    lease_slots != 0
        && wind_slots != 0
        && lease_slots <= MAX_WIND_SLOTS
        && wind_slots <= MAX_WIND_SLOTS
        && lease_slots.saturating_add(wind_slots) <= MAX_WIND_SLOTS
        && *execution != [0; 32]
}

/// Construct the 112-byte Witness `Seal` message signed under `SignsOnce` (WAL-before-sign) for `< 150 ms` `ANCHOR (41)`:
/// `SSQRTFY1 (8) || vault (32) || log_seq_le (8) || inputs_root (32) || zoda_da_root (32)`.
pub fn anchor_seal_message(vault: &[u8; 32], log_seq: u64, inputs_root: &[u8; 32], zoda_da_root: &[u8; 32]) -> [u8; ANCHOR_SEAL_BYTES] {
    let (mut out, mut at) = ([0u8; ANCHOR_SEAL_BYTES], 0);
    put(&mut out, &mut at, *RATIFY_TAG);
    put(&mut out, &mut at, *vault);
    put(&mut out, &mut at, log_seq.to_le_bytes());
    put(&mut out, &mut at, *inputs_root);
    put(&mut out, &mut at, *zoda_da_root);
    out
}

/// Parse a 112-byte `SSQRTFY1` Witness `Seal` message into `(vault, log_seq, inputs_root, zoda_da_root)`.
pub fn parse_anchor_seal(msg: &[u8]) -> Option<([u8; 32], u64, [u8; 32], [u8; 32])> {
    let b: &[u8; ANCHOR_SEAL_BYTES] = msg.try_into().ok()?;
    (&b[..8] == RATIFY_TAG).then_some(())?;
    let mut at = 8;
    let vault = get::<32>(b, &mut at);
    let log_seq = u64::from_le_bytes(get::<8>(b, &mut at));
    let inputs_root = get::<32>(b, &mut at);
    let zoda_da_root = get::<32>(b, &mut at);
    Some((vault, log_seq, inputs_root, zoda_da_root))
}

/// Self-proving `DoubleSeal` equivocation predicate for `SLASH (40)` / `SHARE (69)`:
/// two `SSQRTFY1` seals for the same `(vault, log_seq)` signing distinct `(inputs_root, zoda_da_root)` pairs.
/// An honest voter obeying `SignsOnce` (WAL-before-sign) never signs two distinct pairs at one `(vault, log_seq)`.
pub fn conflicts_double_seal(a: &[u8; ANCHOR_SEAL_BYTES], b: &[u8; ANCHOR_SEAL_BYTES]) -> bool {
    &a[..8] == RATIFY_TAG && &b[..8] == RATIFY_TAG && a[8..48] == b[8..48] && a[48..] != b[48..]
}

/// Digest of an `ANCHOR (41)` micro-batch's `(inputs_root, zoda_da_root)` pair inside the unified `fall`-free log.
pub fn anchor_payload_digest(h: &impl Keccak256Oracle, inputs_root: &Digest, zoda_da_root: &Digest) -> Digest {
    h.keccak256_slices(&[ANCHOR_PAYLOAD_TAG, inputs_root, zoda_da_root])
}

/// Append an `< 150 ms` `ANCHOR (41)` micro-batch `(inputs_root, zoda_da_root)` at `log_seq` to the unified `fall`-free `inputs_chain`.
pub fn anchor_log_link(
    h: &impl Keccak256Oracle,
    prev_chain: &Digest,
    log_seq: u64,
    inputs_root: &Digest,
    zoda_da_root: &Digest,
) -> Digest {
    let payload = anchor_payload_digest(h, inputs_root, zoda_da_root);
    deposit_link(h, prev_chain, log_seq, 0, &[0u8; 50], KIND_ANCHOR, &payload)
}

/// Append a single-tx `2.1–2.4 kB` `SEAL (84)` silent GGM envelope / Hint-MLWE flow-curve commitment at `log_seq`
/// directly to the unified `fall`-free `inputs_chain` (`0` queue stall behind `RESOLVE`).
pub fn seal_log_link(
    h: &impl Keccak256Oracle,
    prev_chain: &Digest,
    log_seq: u64,
    amount: u64,
    sender: &[u8; 32],
    _back: &[u8; 32],
    commitment: &Digest,
) -> Digest {
    let mut to = [0u8; 50];
    to[..32].copy_from_slice(sender);
    deposit_link(h, prev_chain, log_seq, amount, &to, KIND_SEAL, commitment)
}

/// Construct the 80-byte `FLOWS (49)` [`Crossing`] for a `SEAL (84)` entry (`kSealed = 4`):
/// in `Node.enqueueUnifiedF`, `eData := eWhat` (`commitment` directly, without `carried`), so `FLOWS (49)`
/// updates both `bTold[0..32)` (TurboSHAKE `chain_from`) and `bChain` (Keccak [`seal_log_link`]) from this [`Crossing`].
pub fn seal_crossing(amount: u64, sender: &[u8; 32], commitment: &Digest) -> Crossing {
    let words4 = |b: &[u8; 32]| -> Dg {
        core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
    };
    Crossing {
        to: words4(sender),
        n: amount,
        kind: KIND_SEAL,
        data: words4(commitment),
    }
}

/// Construct the 80-byte `FLOWS (49)` [`Crossing`] for an `ANCHOR (41)` entry (`kAnchor = 5`):
/// in `Node.enqueueUnifiedF`, `eAmount = 0`, `eTo = [0; 50]`, and `eData = Keccak256("SSQANCH1" || inputs_root || zoda_da_root)`,
/// so `FLOWS (49)` updates both `bTold[0..32)` (TurboSHAKE `chain_from`) and `bChain` (Keccak [`anchor_log_link`]) from this [`Crossing`].
pub fn anchor_crossing(h: &impl Keccak256Oracle, inputs_root: &Digest, zoda_da_root: &Digest) -> Crossing {
    let payload = anchor_payload_digest(h, inputs_root, zoda_da_root);
    let data: Dg = core::array::from_fn(|i| u64::from_le_bytes(payload[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    Crossing {
        to: ZERO,
        n: 0,
        kind: KIND_ANCHOR,
        data,
    }
}

/// Pack `(ulog_chain, ulog_seq)` into the 6-word `slot_or_evm_evidence_root` slice (`words[26..32)`, `s[344..392)`)
/// of an `SSQBDEC1` Decider State Account, projected by `TAKE_DECIDER (100)` into `bw 0..4` (`bUlogChain`) and `bw 10` (`bUlogSeq`).
pub fn ulog_evidence(ulog_chain: &Digest, ulog_seq: u64) -> [u64; 6] {
    let mut out = [0u64; 6];
    for i in 0..4 {
        out[i] = u64::from_le_bytes(ulog_chain[8 * i..8 * i + 8].try_into().expect("8 bytes"));
    }
    out[4] = ulog_seq;
    out
}

/// Exact 12-round TurboSHAKE (`keccak_p12`) sponge digest accumulated by `Settle.flow` (`FLOWS = 49`) in `bw bTold[0..32)`
/// over consumed crossing entries (`tag = 1`: `KIND_VALUE = 0`, `KIND_CALL = 1`, `KIND_ACCOUNT = 2`), compared bit-for-bit
/// against `s[232..264]` (`RootPublicFrame::inputs_chain`) in `CHECK_SETTLE (50)` (`same 444 64 check check (bw bTold) (bw bDigests)`).
pub fn told_inputs_chain(entries: &[Crossing]) -> Dg {
    entries.iter().fold(ZERO, |acc, x| chain_from(acc, &x.blocks(1)))
}

/// Exact 12-round TurboSHAKE (`keccak_p12`) sponge digest accumulated by `Settle.flow` (`FLOWS = 49`) in `bw bTold[32..64)`
/// over batch exits (`tag = 2`), compared bit-for-bit against `s[264..296]` (`RootPublicFrame::exits_root`)
/// in `CHECK_SETTLE (50)` (`same 444 64 check check (bw bTold) (bw bDigests)`).
pub fn told_exits_chain(exits: &[Crossing]) -> Dg {
    exits.iter().fold(ZERO, |acc, x| chain_from(acc, &x.blocks(2)))
}

/// Domain tag for the Direct Lean sBPF Binary Decider (`SSQBDEC1`) verification key:
/// `vk = Keccak256("SSQBDEC1" || decider_prog_id || decider_key_id || ledger_instance_id)`.
pub const DECIDER_KEY_TAG: &[u8; 8] = b"SSQBDEC1";

/// Locked 5-digest Root Public Input Frame verified by the Direct Lean sBPF Binary Decider (`TAKE_DECIDER = 100`)
/// and consumed by `CHECK_SETTLE (50)` / `SETTLE (34)`:
/// `(pre_root, post_root, inputs_chain, exits_root, roster_or_qax_root)` + payout counters `(exits_total, exits_count)`.
///
/// Note on sponge vs L1 Keccak weld in `FLOWS (49)` / `CHECK_SETTLE (50)` / `SETTLE (34)`:
/// - `inputs_chain` (`s[232..264)`, `bw bDigests`) and `exits_root` (`s[264..296)`, `bw bDigests + 4`) hold the in-circuit
///   12-round TurboSHAKE sponge chains ([`told_inputs_chain`], [`told_exits_chain`]) accumulated by `Settle.flow` in `bw bTold[0..64)`
///   and checked by `same 444 64 check check (bw bTold) (bw bDigests)`.
/// - From those exact same `FLOWS (49)` [`Crossing`] streams, `Settle.flow` simultaneously builds the L1 Keccak `SSQDLNK2`
///   unified log chain `bw bChain` ([`deposit_link`] / [`seal_log_link`] / [`anchor_log_link`]) and the L1 Keccak `SSQEXIT2`/`SSQENOD1`
///   Merkle tree `bw bFrontier` (+ `bw bTotal == s[304..312]` and `bw bCount == lo32(s[296..304])`), which `SETTLE (34)` verifies
///   against `vault.vChain` / `SSQDEPST.dChain` and `header.exits_root` / `header.exits_total`.
///
/// Exact 448-byte `SSQBDEC1` Binary Decider State Account layout (`s[0..448)`):
/// - `s[0..8)`: `u64 status = 2` (`DECIDER_CHECKED`)
/// - `s[8..40)`: `[u8; 32] decider_key_id`
/// - `s[40..72)`: `[u8; 32] proof_account`
/// - `s[72..104)`: `[u8; 32] proof_sha256`
/// - `s[104..136)`: `[u8; 32] opener` (signer `acct 0`)
/// - `s[136..392)`: 32 little-endian `u64` words of Locked Root Public Frame (followed by 7 zero guard words `[392..448)`):
///   * `words 0..4`   (`s[136..168)`): `ledger_instance_id: [u64; 4]` (pinned into `SSQBDEC1` `vk`)
///   * `words 4..8`   (`s[168..200)`): `pre_root: [u64; 4]`
///   * `words 8..12`  (`s[200..232)`): `post_root: [u64; 4]`
///   * `words 12..16` (`s[232..264)`): `inputs_chain: [u64; 4]`
///   * `words 16..20` (`s[264..296)`): `exits_root: [u64; 4]`
///   * `word 20`      (`s[296..304)`): `exits_count_and_span: u64` (`lo32 = exits_count`, `hi32 = log_entries_consumed`)
///   * `word 21`      (`s[304..312)`): `exits_total_lamports: u64`
///   * `words 22..26` (`s[312..344)`): `roster_or_qax_root: [u64; 4]`
///   * `words 26..32` (`s[344..392)`): `slot_or_evm_evidence_root: [u64; 6]`
///
/// Projected by `TAKE_DECIDER (100)` (`SolanaLift.Vault.Node.takeDecider` / [`crate::semvm::last_proof::take_decider`])
/// into `check` (`SSQCHK04`)'s `bw` batch statement slots:
/// - `bw 4..8` (`bPre = 4`): `pre_root` (`<- s[168..200]`)
/// - `bw 8..10` (`bTotal = 8`, `bExitsCount = 9`): `(exits_total, exits_count)` (`<- s[304..312], lo32(s[296..304])`)
/// - `bw 11..15` (`bPost = 11`): `post_root` (`<- s[200..232]`)
/// - `bw 15..19` (`bInstance = 15`): `ledger_instance_id` (`<- s[136..168]`)
/// - `bw 19` (`bActs = 19`): `log_entries_consumed` (`<- hi32(s[296..304])`)
/// - `bw 20..24` (`bRosterOrQax = 20`): `roster_or_qax_root` (`<- s[312..344]`)
/// - `bw 24..28` (`bDigests = 24`): `inputs_chain` (`<- s[232..264]`)
/// - `bw 28..32` (`bDigests + 4 = 28`): `exits_root` (`<- s[264..296]`)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RootPublicFrame {
    pub pre_root: [u64; 4],
    pub post_root: [u64; 4],
    pub inputs_chain: [u64; 4],
    pub exits_root: [u64; 4],
    pub exits_total: u64,
    pub exits_count: u64,
    pub roster_or_qax_root: [u64; 4],
}

impl RootPublicFrame {
    /// Encode into the exact 32-word (`s[136..392)`) `SSQBDEC1` Binary Decider State Account frame.
    pub fn to_decider_words(
        &self,
        ledger_instance_id: [u64; 4],
        log_entries_consumed: u32,
        slot_or_evm_evidence_root: [u64; 6],
    ) -> [u64; 32] {
        let mut w = [0u64; 32];
        w[0..4].copy_from_slice(&ledger_instance_id);
        w[4..8].copy_from_slice(&self.pre_root);
        w[8..12].copy_from_slice(&self.post_root);
        w[12..16].copy_from_slice(&self.inputs_chain);
        w[16..20].copy_from_slice(&self.exits_root);
        w[20] = u64::from(self.exits_count as u32) | (u64::from(log_entries_consumed) << 32);
        w[21] = self.exits_total;
        w[22..26].copy_from_slice(&self.roster_or_qax_root);
        w[26..32].copy_from_slice(&slot_or_evm_evidence_root);
        w
    }

    /// Decode the exact 32-word (`s[136..392)`) `SSQBDEC1` Binary Decider State Account frame into
    /// `(ledger_instance_id, frame, log_entries_consumed, slot_or_evm_evidence_root)`.
    pub fn from_decider_words(w: &[u64; 32]) -> ([u64; 4], Self, u32, [u64; 6]) {
        let dg4 = |at: usize| -> [u64; 4] { w[at..at + 4].try_into().expect("4 words") };
        let evidence: [u64; 6] = w[26..32].try_into().expect("6 words");
        let exits_count = (w[20] & 0xffff_ffff) as u32;
        let log_entries_consumed = (w[20] >> 32) as u32;
        let frame = RootPublicFrame {
            pre_root: dg4(4),
            post_root: dg4(8),
            inputs_chain: dg4(12),
            exits_root: dg4(16),
            exits_count: u64::from(exits_count),
            exits_total: w[21],
            roster_or_qax_root: dg4(22),
        };
        (dg4(0), frame, log_entries_consumed, evidence)
    }

    /// Project into `check` (`SSQCHK04`)'s 32-word `bw` batch statement slots.
    pub fn write_to_statement(&self, instance: [u64; 4], acts: u64, stmt: &mut [u64; 32]) {
        stmt[4..8].copy_from_slice(&self.pre_root);
        stmt[8] = self.exits_total;
        stmt[9] = u64::from(self.exits_count as u32);
        stmt[11..15].copy_from_slice(&self.post_root);
        stmt[15..19].copy_from_slice(&instance);
        stmt[19] = u64::from(acts as u32);
        stmt[20..24].copy_from_slice(&self.roster_or_qax_root);
        stmt[24..28].copy_from_slice(&self.inputs_chain);
        stmt[28..32].copy_from_slice(&self.exits_root);
    }

    /// Recover from `check` (`SSQCHK04`)'s 32-word `bw` batch statement slots.
    pub fn from_statement(stmt: &[u64; 32]) -> Self {
        let dg4 = |at: usize| -> [u64; 4] { stmt[at..at + 4].try_into().expect("4 words") };
        RootPublicFrame {
            pre_root: dg4(4),
            exits_total: stmt[8],
            exits_count: stmt[9],
            post_root: dg4(11),
            roster_or_qax_root: dg4(20),
            inputs_chain: dg4(24),
            exits_root: dg4(28),
        }
    }
}

// ============================================================================
// Clean-Slate v3 L1 Custody (`vault_node.so`), Stake (`stake.so`) & Trampoline
// ============================================================================

pub const INBOX_V3_SEED: &[u8; 8] = b"SSQINBOX";
pub const RESERVE_V3_SEED: &[u8; 8] = b"SSQRESRV";
pub const OUTBOX_V3_SEED: &[u8; 8] = b"SSQOUTBX";
pub const STAKE_POOL_V3_SEED: &[u8; 8] = b"SSQSTPOL";
pub const STAKE_BOND_V3_SEED: &[u8; 8] = b"SSQSTBND";
pub const STAKER_V3_SEED: &[u8; 8] = b"SSQSTAKR";

pub const SETTLE_VK_TAG_V3: &[u8; 8] = b"SSQVVK01";
pub const ESCAPE_VK_TAG_V3: &[u8; 8] = b"SSQEVK01";
pub const ROTATION_TAG_V3: &[u8; 8] = b"SSQROT01";
pub const PAYLOAD_TAG_V3: &[u8; 8] = b"SSQPLD01";
pub const INBOX_LINK_TAG_V3: &[u8; 8] = b"SSQILNK1";
pub const EXIT_LEAF_TAG_V3: &[u8; 8] = b"SSQEXIT3";
pub const EXIT_NODE_TAG_V3: &[u8; 8] = b"SSQENOD3";
pub const STAKE_ROSTER_TAG_V3: &[u8; 8] = b"SSQROSTR";

/// Sentinel recipient on value exits and direct call recovery, paying `BatchOutboxV3::opener`.
pub const SETTLER_SENTINEL_V3: [u8; 32] = [0xFF; 32];

/// Forced / deposit L1 inbox record kinds (`InboxRecordV3::kind`).
pub const INBOX_KIND_DEPOSIT: u32 = 0;
pub const INBOX_KIND_FORCED_PUBLIC_TX: u32 = 1;
pub const INBOX_KIND_FORCED_FLOW_ORDER: u32 = 2;
pub const INBOX_KIND_FORCED_EPOCH_ENVELOPE: u32 = 3;

/// Fixed account & instruction byte sizes for clean v3 programs.
/// Shorter than [`VERIFIED_RECEIPT_V3_MIN_LEN`], so no vault is taken for a receipt.
pub const VAULT_V3_LEN: usize = 424;
pub const INBOX_V3_HEADER_LEN: usize = 200;
/// A sealed body of about 1.6 kB with its envelope: the enqueue then fits one 4,096-byte transaction.
pub const MAX_INBOX_V3_PAYLOAD: usize = 3584;
/// What a forced entry pays is at most so many lamports, and the window that a sealed entry names at most `2^8` slots long.
pub const MAX_FORCED_FEE_V3: u64 = 1 << 32;
pub const MAX_SEAL_WINDOW_LOG2_V3: u8 = 8;
pub const OUTBOX_V3_LEN: usize = 344;
pub const EXIT_V3_DEPTH: usize = 11;
pub const MAX_EXITS_V3: usize = 1 << EXIT_V3_DEPTH;
pub const ESCAPE_NULLIFIER_V3_LEN: usize = 16;
pub const VERIFIED_RECEIPT_V3_MIN_LEN: usize = 448;
pub const STAKE_POOL_V3_LEN: usize = 136;
pub const STAKER_RECORD_V3_LEN: usize = 184;

pub const INIT_VAULT_V3_IX_LEN: usize = 290;
pub const ENQUEUE_V3_HEADER_IX_LEN: usize = 113;
pub const SETTLE_ROTATION_V3_IX_LEN: usize = 65;
pub const CLAIM_EXIT_V3_IX_LEN: usize = 481;
pub const STAKE_BOND_V3_IX_LEN: usize = 105;
pub const STAKE_UNBOND_V3_IX_LEN: usize = 9;

// Byte offsets in `VaultV3` (424 bytes).
pub const V3_MAGIC: usize = 0;
pub const V3_AUTHORITY: usize = 8;
pub const V3_NAMESPACE: usize = 40;
pub const V3_DECIDER_PROGRAM: usize = 72;
pub const V3_TRAMPOLINE_PROGRAM: usize = 104;
pub const V3_VK_HASH: usize = 136;
pub const V3_ESCAPE_VK_HASH: usize = 168;
pub const V3_COMMITTEE_ROOT: usize = 200;
pub const V3_EPOCH_ENC_KEY_HASH: usize = 232;
pub const V3_STATE_ROOT: usize = 264;
pub const V3_EPOCH: usize = 296;
pub const V3_BATCH_SEQ: usize = 304;
pub const V3_INBOX_SEQ: usize = 312;
pub const V3_INBOX_CHAIN: usize = 320;
pub const V3_CONSUMED_SEQ: usize = 352;
pub const V3_LAST_L1_REF_SLOT: usize = 360;
pub const V3_LAST_SETTLE_SLOT: usize = 368;
pub const V3_LAG_SLOTS: usize = 376;
/// High bit (bit 63) of the `V3_LAG_SLOTS` word: when set at `OP_INIT_VAULT` (immutable
/// thereafter), `OP_ENQUEUE` admits native (`mint == [0; 32]`) forced public calls (`kind == 1`).
/// Zero on default and existing vaults (closed by default until `Claim::Stuck` has a closing lane).
pub const VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX: u64 = 1u64 << 63;
pub const VAULT_LAG_SLOTS_MASK: u64 = !VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX;
pub const V3_FORCE_WINDOW: usize = 384;
pub const V3_WIND_SLOTS: usize = 392;
pub const V3_SOL_RESERVE: usize = 400;
pub const V3_BUMP: usize = 408;
pub const V3_FROZEN: usize = 409;
/// The low seven bytes of the word here; the last is [`V3_SEAL_WINDOW_LOG2`].
pub const V3_FORCED_FEE: usize = 416;
pub const V3_SEAL_WINDOW_LOG2: usize = 423;

// Byte offsets in `InboxRecordV3` (200 + payload_len bytes).
pub const INBOX_V3_SEQ: usize = 8;
pub const INBOX_V3_POSTED_SLOT: usize = 16;
pub const INBOX_V3_MINT: usize = 24;
pub const INBOX_V3_AMOUNT: usize = 56;
pub const INBOX_V3_REFUND_TO: usize = 64;
pub const INBOX_V3_L2_RECIPIENT: usize = 96;
pub const INBOX_V3_KIND_AND_DECIMALS: usize = 128;
pub const INBOX_V3_PAYLOAD_HASH: usize = 136;
pub const INBOX_V3_CHAIN: usize = 168;
pub const INBOX_V3_PAYLOAD: usize = 200;

// Byte offsets in `BatchOutboxV3` (344 bytes).
pub const OUTBOX_V3_MERKLE_ROOT: usize = 8;
pub const OUTBOX_V3_OPENER: usize = 40;
pub const OUTBOX_V3_EXITS_COUNT: usize = 72;
pub const OUTBOX_V3_CLAIMED_COUNT: usize = 80;
pub const OUTBOX_V3_BITMAP: usize = 88;

// Byte offsets in `StakePoolV3` (136 bytes).
pub const POOL_V3_VAULT: usize = 8;
pub const POOL_V3_MINT: usize = 40;
pub const POOL_V3_UNBOND_SLOTS: usize = 72;
pub const POOL_V3_MIN_BOND: usize = 80;
pub const POOL_V3_TOTAL_ACTIVE_STAKE: usize = 88;
pub const POOL_V3_COMMITTEE_ROOT: usize = 96;
pub const POOL_V3_BUMP: usize = 128;
pub const POOL_V3_DECIMALS: usize = 129;

// Byte offsets in `StakerRecordV3` (184 bytes).
pub const STAKER_V3_POOL: usize = 8;
pub const STAKER_V3_OPERATOR_OWNER: usize = 40;
pub const STAKER_V3_VOTER_ED25519: usize = 72;
pub const STAKER_V3_QAX_OR_ENC_PUBKEY: usize = 104;
pub const STAKER_V3_BONDED_AMOUNT: usize = 136;
pub const STAKER_V3_UNBONDING_AMOUNT: usize = 144;
pub const STAKER_V3_RELEASE_SLOT: usize = 152;
pub const STAKER_V3_TEE_DOMAIN_TAG: usize = 160;
pub const STAKER_V3_CONVICTED: usize = 176;
pub const STAKER_V3_BUMP: usize = 177;

/// SDK-independent account-meta descriptor for clean v3 instruction builders.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V3AccountMeta {
    pub pubkey: [u8; 32],
    pub is_signer: bool,
    pub is_writable: bool,
}

impl V3AccountMeta {
    pub const fn signer_writable(pubkey: [u8; 32]) -> Self {
        Self { pubkey, is_signer: true, is_writable: true }
    }
    pub const fn signer_readonly(pubkey: [u8; 32]) -> Self {
        Self { pubkey, is_signer: true, is_writable: false }
    }
    pub const fn writable(pubkey: [u8; 32]) -> Self {
        Self { pubkey, is_signer: false, is_writable: true }
    }
    pub const fn readonly(pubkey: [u8; 32]) -> Self {
        Self { pubkey, is_signer: false, is_writable: false }
    }
}

/// Clean 424-byte `Vault` PDA (`[b"SSQVAULT", authority, namespace]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VaultV3 {
    pub authority: [u8; 32],
    pub namespace: [u8; 32],
    pub decider_program: [u8; 32],
    pub trampoline_program: [u8; 32],
    pub vk_hash: [u8; 32],
    pub escape_vk_hash: [u8; 32],
    pub committee_root: [u8; 32],
    pub epoch_enc_key_hash: [u8; 32],
    pub state_root: [u8; 32],
    pub epoch: u64,
    pub batch_seq: u64,
    pub inbox_seq: u64,
    pub inbox_chain: [u8; 32],
    pub consumed_seq: u64,
    pub last_l1_ref_slot: u64,
    pub last_settle_slot: u64,
    pub lag_slots: u64,
    /// Immutable creation-time flag (bit 63 of `V3_LAG_SLOTS`) gating native `kind == 1` posts.
    pub allow_forced_public_tx: bool,
    pub force_window: u64,
    pub wind_slots: u64,
    pub sol_reserve: u64,
    pub bump: u8,
    pub frozen: bool,
    /// Last settlement that advanced or emptied the inbox, or the creation slot.
    pub last_inbox_progress_slot: u64,
    /// Lamports that a forced entry pays beside what it deposits. Its record holds them for whoever closes it once a settlement took the entry.
    pub forced_fee: u64,
    /// A sealed entry begins with the window `Clock::slot >> seal_window_log2` and the vault's epoch. Zero asks for neither.
    pub seal_window_log2: u8,
}

impl VaultV3 {
    pub fn to_bytes(&self) -> [u8; VAULT_V3_LEN] {
        let (mut b, mut at) = ([0u8; VAULT_V3_LEN], 0);
        put(&mut b, &mut at, *VAULT_SEED);
        put(&mut b, &mut at, self.authority);
        put(&mut b, &mut at, self.namespace);
        put(&mut b, &mut at, self.decider_program);
        put(&mut b, &mut at, self.trampoline_program);
        put(&mut b, &mut at, self.vk_hash);
        put(&mut b, &mut at, self.escape_vk_hash);
        put(&mut b, &mut at, self.committee_root);
        put(&mut b, &mut at, self.epoch_enc_key_hash);
        put(&mut b, &mut at, self.state_root);
        put(&mut b, &mut at, self.epoch.to_le_bytes());
        put(&mut b, &mut at, self.batch_seq.to_le_bytes());
        put(&mut b, &mut at, self.inbox_seq.to_le_bytes());
        put(&mut b, &mut at, self.inbox_chain);
        put(&mut b, &mut at, self.consumed_seq.to_le_bytes());
        put(&mut b, &mut at, self.last_l1_ref_slot.to_le_bytes());
        put(&mut b, &mut at, self.last_settle_slot.to_le_bytes());
        assert!(self.lag_slots & VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX == 0, "lag_slots exceeds 63 bits");
        let raw_lag = self.lag_slots | if self.allow_forced_public_tx { VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX } else { 0 };
        put(&mut b, &mut at, raw_lag.to_le_bytes());
        put(&mut b, &mut at, self.force_window.to_le_bytes());
        put(&mut b, &mut at, self.wind_slots.to_le_bytes());
        put(&mut b, &mut at, self.sol_reserve.to_le_bytes());
        assert!(self.last_inbox_progress_slot < 1 << 48, "inbox progress slot exceeds u48");
        let mut tail = (self.last_inbox_progress_slot << 16).to_le_bytes();
        tail[0] = self.bump;
        tail[1] = u8::from(self.frozen);
        put(&mut b, &mut at, tail);
        assert!(self.forced_fee < 1 << 56, "forced fee exceeds seven bytes");
        let mut fee = self.forced_fee.to_le_bytes();
        fee[7] = self.seal_window_log2;
        put(&mut b, &mut at, fee);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; VAULT_V3_LEN] = b.try_into().ok()?;
        (&b[..8] == VAULT_SEED).then_some(())?;
        let mut at = 8;
        let authority = get(b, &mut at);
        let namespace = get(b, &mut at);
        let decider_program = get(b, &mut at);
        let trampoline_program = get(b, &mut at);
        let vk_hash = get(b, &mut at);
        let escape_vk_hash = get(b, &mut at);
        let committee_root = get(b, &mut at);
        let epoch_enc_key_hash = get(b, &mut at);
        let state_root = get(b, &mut at);
        let epoch = u64::from_le_bytes(get(b, &mut at));
        let batch_seq = u64::from_le_bytes(get(b, &mut at));
        let inbox_seq = u64::from_le_bytes(get(b, &mut at));
        let inbox_chain = get(b, &mut at);
        let consumed_seq = u64::from_le_bytes(get(b, &mut at));
        let last_l1_ref_slot = u64::from_le_bytes(get(b, &mut at));
        let last_settle_slot = u64::from_le_bytes(get(b, &mut at));
        let raw_lag = u64::from_le_bytes(get(b, &mut at));
        let lag_slots = raw_lag & VAULT_LAG_SLOTS_MASK;
        let allow_forced_public_tx = (raw_lag & VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX) != 0;
        let force_window = u64::from_le_bytes(get(b, &mut at));
        let wind_slots = u64::from_le_bytes(get(b, &mut at));
        let sol_reserve = u64::from_le_bytes(get(b, &mut at));
        let tail: [u8; 8] = get(b, &mut at);
        let mut fee: [u8; 8] = get(b, &mut at);
        let seal_window_log2 = core::mem::take(&mut fee[7]);
        let forced_fee = u64::from_le_bytes(fee);
        // A packed word can represent fees and window lengths that OP_INIT_VAULT refuses.
        (tail[1] <= 1 && forced_fee <= MAX_FORCED_FEE_V3 && seal_window_log2 <= MAX_SEAL_WINDOW_LOG2_V3).then_some(Self {
            authority,
            namespace,
            decider_program,
            trampoline_program,
            vk_hash,
            escape_vk_hash,
            committee_root,
            epoch_enc_key_hash,
            state_root,
            epoch,
            batch_seq,
            inbox_seq,
            inbox_chain,
            consumed_seq,
            last_l1_ref_slot,
            last_settle_slot,
            lag_slots,
            allow_forced_public_tx,
            force_window,
            wind_slots,
            sol_reserve,
            bump: tail[0],
            frozen: tail[1] == 1,
            last_inbox_progress_slot: u64::from_le_bytes(tail) >> 16,
            forced_fee,
            seal_window_log2,
        })
    }
}

/// Clean 200-byte `InboxRecord` header (`[b"SSQINBOX", vault, seq_le8]`), followed by `0..=3584` payload bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InboxRecordV3 {
    pub seq: u64,
    pub posted_slot: u64,
    pub mint: [u8; 32],
    pub amount: u64,
    pub refund_to: [u8; 32],
    pub l2_recipient: [u8; 32],
    pub kind: u32,
    pub decimals: u8,
    pub payload_hash: [u8; 32],
    pub chain: [u8; 32],
}

impl InboxRecordV3 {
    pub fn kind_and_decimals_u64(kind: u32, decimals: u8) -> u64 {
        u64::from(kind) | (u64::from(decimals) << 32)
    }

    pub fn header_to_bytes(&self) -> [u8; INBOX_V3_HEADER_LEN] {
        let (mut b, mut at) = ([0u8; INBOX_V3_HEADER_LEN], 0);
        put(&mut b, &mut at, *INBOX_V3_SEED);
        put(&mut b, &mut at, self.seq.to_le_bytes());
        put(&mut b, &mut at, self.posted_slot.to_le_bytes());
        put(&mut b, &mut at, self.mint);
        put(&mut b, &mut at, self.amount.to_le_bytes());
        put(&mut b, &mut at, self.refund_to);
        put(&mut b, &mut at, self.l2_recipient);
        put(&mut b, &mut at, Self::kind_and_decimals_u64(self.kind, self.decimals).to_le_bytes());
        put(&mut b, &mut at, self.payload_hash);
        put(&mut b, &mut at, self.chain);
        b
    }

    pub fn from_account_bytes(b: &[u8]) -> Option<(Self, &[u8])> {
        if b.len() < INBOX_V3_HEADER_LEN || b.len() > INBOX_V3_HEADER_LEN + MAX_INBOX_V3_PAYLOAD {
            return None;
        }
        (&b[..8] == INBOX_V3_SEED).then_some(())?;
        let mut at = 8;
        let seq = u64::from_le_bytes(get(b, &mut at));
        let posted_slot = u64::from_le_bytes(get(b, &mut at));
        let mint = get(b, &mut at);
        let amount = u64::from_le_bytes(get(b, &mut at));
        let refund_to = get(b, &mut at);
        let l2_recipient = get(b, &mut at);
        let kd = get::<8>(b, &mut at);
        (kd[5..8] == [0; 3]).then_some(())?;
        let kind = u32::from_le_bytes(kd[0..4].try_into().expect("4 bytes"));
        let decimals = kd[4];
        let payload_hash = get(b, &mut at);
        let chain = get(b, &mut at);
        Some((
            Self {
                seq,
                posted_slot,
                mint,
                amount,
                refund_to,
                l2_recipient,
                kind,
                decimals,
                payload_hash,
                chain,
            },
            &b[INBOX_V3_HEADER_LEN..],
        ))
    }
}

/// Clean 344-byte `BatchOutbox` PDA (`[b"SSQOUTBX", vault, batch_seq_le8]`, using `batch_seq` BEFORE increment).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchOutboxV3 {
    pub exits_merkle_root: [u8; 32],
    pub opener: [u8; 32],
    pub exits_count: u64,
    pub claimed_count: u64,
    pub claimed_bitmap: [u8; 256],
}

impl BatchOutboxV3 {
    pub fn to_bytes(&self) -> [u8; OUTBOX_V3_LEN] {
        let (mut b, mut at) = ([0u8; OUTBOX_V3_LEN], 0);
        put(&mut b, &mut at, *OUTBOX_V3_SEED);
        put(&mut b, &mut at, self.exits_merkle_root);
        put(&mut b, &mut at, self.opener);
        put(&mut b, &mut at, self.exits_count.to_le_bytes());
        put(&mut b, &mut at, self.claimed_count.to_le_bytes());
        put(&mut b, &mut at, self.claimed_bitmap);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; OUTBOX_V3_LEN] = b.try_into().ok()?;
        (&b[..8] == OUTBOX_V3_SEED).then_some(())?;
        let mut at = 8;
        let exits_merkle_root = get(b, &mut at);
        let opener = get(b, &mut at);
        let exits_count = u64::from_le_bytes(get(b, &mut at));
        let claimed_count = u64::from_le_bytes(get(b, &mut at));
        let claimed_bitmap = get(b, &mut at);
        Some(Self {
            exits_merkle_root,
            opener,
            exits_count,
            claimed_count,
            claimed_bitmap,
        })
    }

    pub fn is_claimed(&self, exit_idx: usize) -> bool {
        exit_idx < MAX_EXITS_V3 && (self.claimed_bitmap[exit_idx >> 3] >> (exit_idx & 7)) & 1 == 1
    }
}

/// Clean 136-byte `StakePool` PDA (`[b"SSQSTPOL", vault, mint]` under `stake.so`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StakePoolV3 {
    pub vault: [u8; 32],
    pub mint: [u8; 32],
    pub unbond_slots: u64,
    pub min_bond: u64,
    pub total_active_stake: u64,
    pub committee_root: [u8; 32],
    pub bump: u8,
    pub decimals: u8,
}

impl StakePoolV3 {
    pub fn to_bytes(&self) -> [u8; STAKE_POOL_V3_LEN] {
        let (mut b, mut at) = ([0u8; STAKE_POOL_V3_LEN], 0);
        put(&mut b, &mut at, *STAKE_POOL_V3_SEED);
        put(&mut b, &mut at, self.vault);
        put(&mut b, &mut at, self.mint);
        put(&mut b, &mut at, self.unbond_slots.to_le_bytes());
        put(&mut b, &mut at, self.min_bond.to_le_bytes());
        put(&mut b, &mut at, self.total_active_stake.to_le_bytes());
        put(&mut b, &mut at, self.committee_root);
        put(&mut b, &mut at, [self.bump, self.decimals, 0, 0, 0, 0, 0, 0]);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; STAKE_POOL_V3_LEN] = b.try_into().ok()?;
        (&b[..8] == STAKE_POOL_V3_SEED).then_some(())?;
        let mut at = 8;
        let vault = get(b, &mut at);
        let mint = get(b, &mut at);
        let unbond_slots = u64::from_le_bytes(get(b, &mut at));
        let min_bond = u64::from_le_bytes(get(b, &mut at));
        let total_active_stake = u64::from_le_bytes(get(b, &mut at));
        let committee_root = get(b, &mut at);
        let tail: [u8; 8] = get(b, &mut at);
        (tail[2..] == [0; 6]).then_some(Self {
            vault,
            mint,
            unbond_slots,
            min_bond,
            total_active_stake,
            committee_root,
            bump: tail[0],
            decimals: tail[1],
        })
    }
}

/// Clean 184-byte `StakerRecord` PDA (`[b"SSQSTAKR", stake_pool, voter_ed25519]` under `stake.so`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StakerRecordV3 {
    pub stake_pool: [u8; 32],
    pub operator_owner: [u8; 32],
    pub voter_ed25519: [u8; 32],
    pub qax_or_enc_pubkey: [u8; 32],
    pub bonded_amount: u64,
    pub unbonding_amount: u64,
    pub release_slot: u64,
    pub tee_domain_tag: [u8; 16],
    pub convicted: bool,
    pub bump: u8,
}

impl StakerRecordV3 {
    pub fn to_bytes(&self) -> [u8; STAKER_RECORD_V3_LEN] {
        let (mut b, mut at) = ([0u8; STAKER_RECORD_V3_LEN], 0);
        put(&mut b, &mut at, *STAKER_V3_SEED);
        put(&mut b, &mut at, self.stake_pool);
        put(&mut b, &mut at, self.operator_owner);
        put(&mut b, &mut at, self.voter_ed25519);
        put(&mut b, &mut at, self.qax_or_enc_pubkey);
        put(&mut b, &mut at, self.bonded_amount.to_le_bytes());
        put(&mut b, &mut at, self.unbonding_amount.to_le_bytes());
        put(&mut b, &mut at, self.release_slot.to_le_bytes());
        put(&mut b, &mut at, self.tee_domain_tag);
        put(&mut b, &mut at, [u8::from(self.convicted), self.bump, 0, 0, 0, 0, 0, 0]);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; STAKER_RECORD_V3_LEN] = b.try_into().ok()?;
        (&b[..8] == STAKER_V3_SEED).then_some(())?;
        let mut at = 8;
        let stake_pool = get(b, &mut at);
        let operator_owner = get(b, &mut at);
        let voter_ed25519 = get(b, &mut at);
        let qax_or_enc_pubkey = get(b, &mut at);
        let bonded_amount = u64::from_le_bytes(get(b, &mut at));
        let unbonding_amount = u64::from_le_bytes(get(b, &mut at));
        let release_slot = u64::from_le_bytes(get(b, &mut at));
        let tee_domain_tag = get(b, &mut at);
        let tail: [u8; 8] = get(b, &mut at);
        (tail[0] <= 1 && tail[2..] == [0; 6]).then_some(Self {
            stake_pool,
            operator_owner,
            voter_ed25519,
            qax_or_enc_pubkey,
            bonded_amount,
            unbonding_amount,
            release_slot,
            tee_domain_tag,
            convicted: tail[0] == 1,
            bump: tail[1],
        })
    }
}

/// One exit item in a clean v3 batch (`EXIT_V3_DEPTH = 11`, up to `2,048` exits per batch).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitV3 {
    pub mint: [u8; 32],
    pub amount: u64,
    pub decimals: u64,
    pub recipient: [u8; 32],
    pub call_hash: [u8; 32],
}

/// Verified 32-word (`256`-byte) statement slice `[136..392)` inside `VerifiedReceipt` for `OP_SETTLE (3)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettleStatementV3 {
    pub instance_id: [u8; 32],
    pub pre_root: [u8; 32],
    pub post_root: [u8; 32],
    pub next_committee_or_enc_update: [u8; 32],
    pub exits_merkle_root: [u8; 32],
    pub exits_count: u32,
    pub exits_sol_total: u64,
    pub proved_committee_root: [u8; 32],
    pub consumed_inbox_chain: [u8; 32],
    pub consumed_to: u64,
    pub l1_ref_slot: u64,
}

impl SettleStatementV3 {
    pub fn to_bytes(&self) -> [u8; 256] {
        let (mut b, mut at) = ([0u8; 256], 0);
        put(&mut b, &mut at, self.instance_id);
        put(&mut b, &mut at, self.pre_root);
        put(&mut b, &mut at, self.post_root);
        put(&mut b, &mut at, self.next_committee_or_enc_update);
        put(&mut b, &mut at, self.exits_merkle_root);
        put(&mut b, &mut at, u64::from(self.exits_count).to_le_bytes());
        put(&mut b, &mut at, self.exits_sol_total.to_le_bytes());
        put(&mut b, &mut at, self.proved_committee_root);
        put(&mut b, &mut at, self.consumed_inbox_chain);
        put(&mut b, &mut at, self.consumed_to.to_le_bytes());
        put(&mut b, &mut at, self.l1_ref_slot.to_le_bytes());
        b
    }

    pub fn to_words(&self) -> [u64; 32] {
        let b = self.to_bytes();
        core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
    }

    pub fn from_bytes(b: &[u8; 256]) -> Option<Self> {
        let mut at = 0;
        let instance_id = get(b, &mut at);
        let pre_root = get(b, &mut at);
        let post_root = get(b, &mut at);
        let next_committee_or_enc_update = get(b, &mut at);
        let exits_merkle_root = get(b, &mut at);
        let w20 = u64::from_le_bytes(get(b, &mut at));
        ((w20 >> 32) == 0 && (w20 & 0xffff_ffff) <= MAX_EXITS_V3 as u64).then_some(())?;
        let exits_count = w20 as u32;
        let exits_sol_total = u64::from_le_bytes(get(b, &mut at));
        let proved_committee_root = get(b, &mut at);
        let consumed_inbox_chain = get(b, &mut at);
        let consumed_to = u64::from_le_bytes(get(b, &mut at));
        let l1_ref_slot = u64::from_le_bytes(get(b, &mut at));
        Some(Self {
            instance_id,
            pre_root,
            post_root,
            next_committee_or_enc_update,
            exits_merkle_root,
            exits_count,
            exits_sol_total,
            proved_committee_root,
            consumed_inbox_chain,
            consumed_to,
            l1_ref_slot,
        })
    }

    pub fn to_verified_receipt(
        &self,
        circuit_or_key_id: &[u8; 32],
        proof_account: &[u8; 32],
        proof_sha256: &[u8; 32],
        opener: &[u8; 32],
    ) -> [u8; VERIFIED_RECEIPT_V3_MIN_LEN] {
        let mut out = [0u8; VERIFIED_RECEIPT_V3_MIN_LEN];
        out[0..8].copy_from_slice(&crate::semvm::last_proof::CHECKED.to_le_bytes());
        out[8..40].copy_from_slice(circuit_or_key_id);
        out[40..72].copy_from_slice(proof_account);
        out[72..104].copy_from_slice(proof_sha256);
        out[104..136].copy_from_slice(opener);
        out[136..392].copy_from_slice(&self.to_bytes());
        out
    }
}

/// Verified 32-word (`256`-byte) statement slice `[136..392)` inside `VerifiedReceipt` for `OP_ESCAPE_FROZEN (7)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EscapeStatementV3 {
    pub instance_id: [u8; 32],
    pub frozen_state_root: [u8; 32],
    pub escape_item_id: [u8; 32],
    pub mint: [u8; 32],
    pub recipient: [u8; 32],
    pub decimals: u64,
    pub amount: u64,
}

impl EscapeStatementV3 {
    pub fn to_bytes(&self) -> [u8; 256] {
        let (mut b, mut at) = ([0u8; 256], 0);
        put(&mut b, &mut at, self.instance_id);
        put(&mut b, &mut at, self.frozen_state_root);
        put(&mut b, &mut at, self.escape_item_id);
        put(&mut b, &mut at, self.mint);
        put(&mut b, &mut at, self.recipient);
        put(&mut b, &mut at, self.decimals.to_le_bytes());
        put(&mut b, &mut at, self.amount.to_le_bytes());
        b
    }

    pub fn to_words(&self) -> [u64; 32] {
        let b = self.to_bytes();
        core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
    }

    pub fn to_verified_receipt(
        &self,
        circuit_or_key_id: &[u8; 32],
        proof_account: &[u8; 32],
        proof_sha256: &[u8; 32],
        opener: &[u8; 32],
    ) -> [u8; VERIFIED_RECEIPT_V3_MIN_LEN] {
        let mut out = [0u8; VERIFIED_RECEIPT_V3_MIN_LEN];
        out[0..8].copy_from_slice(&crate::semvm::last_proof::CHECKED.to_le_bytes());
        out[8..40].copy_from_slice(circuit_or_key_id);
        out[40..72].copy_from_slice(proof_account);
        out[72..104].copy_from_slice(proof_sha256);
        out[104..136].copy_from_slice(opener);
        out[136..392].copy_from_slice(&self.to_bytes());
        out
    }
}

// --- Clean v3 Keccak256 domain hashes & 11-level exit Merkle tree ---

/// `vk_hash = Keccak256(b"SSQVVK01" || decider_program (32) || circuit_or_key_id (32) || vault_key (32))`.
pub fn settle_vk_hash_v3(
    h: &impl Keccak256Oracle,
    decider_program: &[u8; 32],
    circuit_or_key_id: &[u8; 32],
    vault_key: &[u8; 32],
) -> Digest {
    h.keccak256_slices(&[SETTLE_VK_TAG_V3, decider_program, circuit_or_key_id, vault_key])
}

/// A settlement key is indivisible: an approved circuit cannot be moved to a different owner.
pub type SettleKeyV3 = (Digest, Digest);
pub const MAX_SETTLE_KEYS_V3: usize = 8;
pub const SETTLE_SET_TAG_V3: &[u8; 8] = b"SSQVKS03";

/// Membership in a one- or eight-leaf tree. Repeat the final live leaf for padding.
/// This keeps every opening the same size except the original singleton (no suffix).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettlePinV3 {
    pub root: Digest,
    path: Option<(u64, [Digest; 3])>,
}

impl SettlePinV3 {
    pub fn new(h: &impl Keccak256Oracle, vault: &Digest, keys: &[SettleKeyV3], selected: SettleKeyV3) -> Option<Self> {
        if keys.is_empty() || keys.len() > MAX_SETTLE_KEYS_V3 || keys.iter().enumerate().any(|(i, key)| keys[..i].contains(key)) {
            return None;
        }
        let index = keys.iter().position(|key| *key == selected)?;
        let mut level = [[0; 32]; MAX_SETTLE_KEYS_V3];
        for (dst, (program, circuit)) in level.iter_mut().zip(keys) {
            *dst = settle_vk_hash_v3(h, program, circuit, vault);
        }
        if keys.len() == 1 {
            return Some(Self { root: level[0], path: None });
        }
        let last = level[keys.len() - 1];
        level[keys.len()..].fill(last);
        let mut siblings = [[0; 32]; 3];
        for (depth, sibling) in siblings.iter_mut().enumerate() {
            *sibling = level[(index >> depth) ^ 1];
            for i in 0..(MAX_SETTLE_KEYS_V3 >> (depth + 1)) {
                level[i] = h.keccak256_slices(&[SETTLE_SET_TAG_V3, &level[2*i], &level[2*i+1]]);
            }
        }
        Some(Self { root: level[0], path: Some((index as u64, siblings)) })
    }

    /// The rotation, if any, retains its original offsets. The path ends immediately before the program ID.
    #[cfg(feature = "std")]
    pub fn encode(&self, rotation: Option<(Digest, Digest)>) -> alloc::vec::Vec<u8> {
        let mut data = encode_settle_v3(rotation);
        if let Some((index, siblings)) = &self.path {
            data.extend_from_slice(&index.to_le_bytes());
            data.extend_from_slice(siblings.as_flattened());
        }
        data
    }
}

/// `escape_vk_hash = Keccak256(b"SSQEVK01" || decider_program (32) || circuit_or_key_id (32) || vault_key (32))`.
pub fn escape_vk_hash_v3(
    h: &impl Keccak256Oracle,
    decider_program: &[u8; 32],
    circuit_or_key_id: &[u8; 32],
    vault_key: &[u8; 32],
) -> Digest {
    h.keccak256_slices(&[ESCAPE_VK_TAG_V3, decider_program, circuit_or_key_id, vault_key])
}

/// `next_committee_or_enc_update = Keccak256(b"SSQROT01" || new_committee_root (32) || new_epoch_enc_key_hash (32))`.
pub fn rotation_update_hash_v3(
    h: &impl Keccak256Oracle,
    new_committee_root: &[u8; 32],
    new_epoch_enc_key_hash: &[u8; 32],
) -> Digest {
    h.keccak256_slices(&[ROTATION_TAG_V3, new_committee_root, new_epoch_enc_key_hash])
}

/// `payload_hash = Keccak256(b"SSQPLD01" || payload)`.
pub fn inbox_payload_hash_v3(h: &impl Keccak256Oracle, payload: &[u8]) -> Digest {
    h.keccak256_slices(&[PAYLOAD_TAG_V3, payload])
}

/// `chain = Keccak256(b"SSQILNK1" || prev_inbox_chain (32) || record[8..168] (160))`.
pub fn inbox_chain_link_v3(
    h: &impl Keccak256Oracle,
    prev_inbox_chain: &Digest,
    seq: u64,
    posted_slot: u64,
    mint: &[u8; 32],
    amount: u64,
    refund_to: &[u8; 32],
    l2_recipient: &[u8; 32],
    kind: u32,
    decimals: u8,
    payload_hash: &Digest,
) -> Digest {
    let kd = InboxRecordV3::kind_and_decimals_u64(kind, decimals).to_le_bytes();
    h.keccak256_slices(&[
        INBOX_LINK_TAG_V3,
        prev_inbox_chain,
        &seq.to_le_bytes(),
        &posted_slot.to_le_bytes(),
        mint,
        &amount.to_le_bytes(),
        refund_to,
        l2_recipient,
        &kd,
        payload_hash,
    ])
}

/// 160-byte exit leaf hash:
/// `Keccak256(b"SSQEXIT3" || vault (32) || exit_idx_le8 (8) || mint (32) || amount_le8 (8) || decimals_le8 (8) || recipient (32) || call_hash (32))`.
/// A leaf does not name its batch. The outbox whose root it is compared with is the batch's own, and a
/// settlement's statement has no word that could say which number its tree was made for.
pub fn exit_v3_leaf(
    h: &impl Keccak256Oracle,
    vault: &[u8; 32],
    exit_idx: u64,
    exit: &ExitV3,
) -> Digest {
    h.keccak256_slices(&[
        EXIT_LEAF_TAG_V3,
        vault,
        &exit_idx.to_le_bytes(),
        &exit.mint,
        &exit.amount.to_le_bytes(),
        &exit.decimals.to_le_bytes(),
        &exit.recipient,
        &exit.call_hash,
    ])
}

/// Internal node in the 11-level exit Merkle tree: `Keccak256(b"SSQENOD3" || left (32) || right (32))`.
pub fn exit_v3_node(h: &impl Keccak256Oracle, left: &Digest, right: &Digest) -> Digest {
    h.keccak256_slices(&[EXIT_NODE_TAG_V3, left, right])
}

/// Climb an 11-level `SSQENOD3` binary Merkle path from `leaf` at `exit_idx`.
pub fn exit_v3_root_of_path(
    h: &impl Keccak256Oracle,
    mut node: Digest,
    exit_idx: u64,
    siblings: &[[u8; 32]; EXIT_V3_DEPTH],
) -> Digest {
    for (level, sib) in siblings.iter().enumerate() {
        node = if (exit_idx >> level) & 1 == 0 {
            exit_v3_node(h, &node, sib)
        } else {
            exit_v3_node(h, sib, &node)
        };
    }
    node
}

/// Compute the canonical depth-11 (`2,048`-leaf, `[0u8; 32]` empty leaves) `exits_merkle_root` for `exits`
/// (`[0u8; 32]` when `exits.is_empty()`).
pub fn exit_v3_root(h: &impl Keccak256Oracle, vault: &[u8; 32], exits: &[ExitV3]) -> Digest {
    assert!(exits.len() <= MAX_EXITS_V3, "exits exceed MAX_EXITS_V3 (2048)");
    if exits.is_empty() {
        return [0u8; 32];
    }
    let mut layer = [[0u8; 32]; MAX_EXITS_V3];
    for (i, x) in exits.iter().enumerate() {
        layer[i] = exit_v3_leaf(h, vault, i as u64, x);
    }
    let mut width = MAX_EXITS_V3;
    for _ in 0..EXIT_V3_DEPTH {
        let half = width / 2;
        for i in 0..half {
            layer[i] = exit_v3_node(h, &layer[2 * i], &layer[2 * i + 1]);
        }
        width = half;
    }
    layer[0]
}

/// Compute `(exits_merkle_root, merkle_siblings)` for `target_idx` in the depth-11 exit tree over `exits`.
pub fn exit_v3_proof(
    h: &impl Keccak256Oracle,
    vault: &[u8; 32],
    exits: &[ExitV3],
    target_idx: usize,
) -> (Digest, [[u8; 32]; EXIT_V3_DEPTH]) {
    assert!(!exits.is_empty() && exits.len() <= MAX_EXITS_V3 && target_idx < exits.len());
    let mut layer = [[0u8; 32]; MAX_EXITS_V3];
    for (i, x) in exits.iter().enumerate() {
        layer[i] = exit_v3_leaf(h, vault, i as u64, x);
    }
    let mut siblings = [[0u8; 32]; EXIT_V3_DEPTH];
    let mut idx = target_idx;
    let mut width = MAX_EXITS_V3;
    for sib in &mut siblings {
        *sib = layer[idx ^ 1];
        let half = width / 2;
        for i in 0..half {
            layer[i] = exit_v3_node(h, &layer[2 * i], &layer[2 * i + 1]);
        }
        idx >>= 1;
        width = half;
    }
    (layer[0], siblings)
}

/// Rolling stake-pool roster commitment:
/// `Keccak256(b"SSQROSTR" || prev_committee_root (32) || voter_ed25519 (32) || qax_or_enc_pubkey (32) || new_bonded_le8 (8))`.
pub fn stake_roster_link_v3(
    h: &impl Keccak256Oracle,
    prev_committee_root: &Digest,
    voter_ed25519: &[u8; 32],
    qax_or_enc_pubkey: &[u8; 32],
    new_bonded: u64,
) -> Digest {
    h.keccak256_slices(&[
        STAKE_ROSTER_TAG_V3,
        prev_committee_root,
        voter_ed25519,
        qax_or_enc_pubkey,
        &new_bonded.to_le_bytes(),
    ])
}

// --- Clean v3 Instruction Calldata & Account-List Builders ---

/// Encode `OP_INIT_VAULT (1)` (`290` bytes). A forced entry pays `forced_fee` lamports (at most `2^32`), and a sealed one names the
/// window of `2^seal_window_log2` slots (at most `2^8`) that it is of; with 0 it names none.
#[allow(clippy::too_many_arguments)]
pub fn encode_init_vault_v3(
    namespace: &[u8; 32],
    decider_program: &[u8; 32],
    trampoline_program: &[u8; 32],
    vk_hash: &[u8; 32],
    escape_vk_hash: &[u8; 32],
    committee_root: &[u8; 32],
    epoch_enc_key_hash: &[u8; 32],
    genesis_state_root: &[u8; 32],
    lag_slots: u64,
    force_window: u64,
    wind_slots: u64,
    forced_fee: u64,
    seal_window_log2: u8,
) -> [u8; INIT_VAULT_V3_IX_LEN] {
    let (mut b, mut at) = ([0u8; INIT_VAULT_V3_IX_LEN], 0);
    put(&mut b, &mut at, [OP_INIT_VAULT]);
    put(&mut b, &mut at, *namespace);
    put(&mut b, &mut at, *decider_program);
    put(&mut b, &mut at, *trampoline_program);
    put(&mut b, &mut at, *vk_hash);
    put(&mut b, &mut at, *escape_vk_hash);
    put(&mut b, &mut at, *committee_root);
    put(&mut b, &mut at, *epoch_enc_key_hash);
    put(&mut b, &mut at, *genesis_state_root);
    put(&mut b, &mut at, lag_slots.to_le_bytes());
    put(&mut b, &mut at, force_window.to_le_bytes());
    put(&mut b, &mut at, wind_slots.to_le_bytes());
    put(&mut b, &mut at, forced_fee.to_le_bytes());
    put(&mut b, &mut at, [seal_window_log2]);
    b
}

/// Encode `OP_INIT_VAULT (1)` with explicit `allow_forced_public_tx` creation-time flag (bit 63 of `lag_slots`).
#[allow(clippy::too_many_arguments)]
pub fn encode_init_vault_v3_with_flags(
    namespace: &[u8; 32],
    decider_program: &[u8; 32],
    trampoline_program: &[u8; 32],
    vk_hash: &[u8; 32],
    escape_vk_hash: &[u8; 32],
    committee_root: &[u8; 32],
    epoch_enc_key_hash: &[u8; 32],
    genesis_state_root: &[u8; 32],
    lag_slots: u64,
    allow_forced_public_tx: bool,
    force_window: u64,
    wind_slots: u64,
    forced_fee: u64,
    seal_window_log2: u8,
) -> [u8; INIT_VAULT_V3_IX_LEN] {
    assert!(lag_slots & VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX == 0, "lag_slots exceeds 63 bits");
    let raw_lag = lag_slots | if allow_forced_public_tx { VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX } else { 0 };
    encode_init_vault_v3(
        namespace,
        decider_program,
        trampoline_program,
        vk_hash,
        escape_vk_hash,
        committee_root,
        epoch_enc_key_hash,
        genesis_state_root,
        raw_lag,
        force_window,
        wind_slots,
        forced_fee,
        seal_window_log2,
    )
}

pub fn init_vault_v3_accounts(
    authority_payer: [u8; 32],
    vault_pda: [u8; 32],
    system_program: [u8; 32],
) -> [V3AccountMeta; 3] {
    [
        V3AccountMeta::signer_writable(authority_payer),
        V3AccountMeta::writable(vault_pda),
        V3AccountMeta::readonly(system_program),
    ]
}

/// Encode the fixed 113-byte header of `OP_ENQUEUE (2)` (followed by `payload[0..=3584]`).
pub fn encode_enqueue_v3_header(
    mint: &[u8; 32],
    amount: u64,
    refund_to: &[u8; 32],
    l2_recipient: &[u8; 32],
    kind: u32,
    decimals: u8,
) -> [u8; ENQUEUE_V3_HEADER_IX_LEN] {
    let (mut b, mut at) = ([0u8; ENQUEUE_V3_HEADER_IX_LEN], 0);
    put(&mut b, &mut at, [OP_ENQUEUE]);
    put(&mut b, &mut at, *mint);
    put(&mut b, &mut at, amount.to_le_bytes());
    put(&mut b, &mut at, *refund_to);
    put(&mut b, &mut at, *l2_recipient);
    put(&mut b, &mut at, kind.to_le_bytes());
    put(&mut b, &mut at, [decimals, 0, 0, 0]);
    b
}

#[cfg(feature = "std")]
pub fn encode_enqueue_v3(
    mint: &[u8; 32],
    amount: u64,
    refund_to: &[u8; 32],
    l2_recipient: &[u8; 32],
    kind: u32,
    decimals: u8,
    payload: &[u8],
) -> alloc::vec::Vec<u8> {
    assert!(payload.len() <= MAX_INBOX_V3_PAYLOAD, "payload exceeds MAX_INBOX_V3_PAYLOAD");
    let hdr = encode_enqueue_v3_header(mint, amount, refund_to, l2_recipient, kind, decimals);
    let mut out = alloc::vec::Vec::with_capacity(ENQUEUE_V3_HEADER_IX_LEN + payload.len());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(payload);
    out
}

pub fn enqueue_sol_v3_accounts(
    payer: [u8; 32],
    vault: [u8; 32],
    inbox_record_pda: [u8; 32],
    system_program: [u8; 32],
) -> [V3AccountMeta; 4] {
    [
        V3AccountMeta::signer_writable(payer),
        V3AccountMeta::writable(vault),
        V3AccountMeta::writable(inbox_record_pda),
        V3AccountMeta::readonly(system_program),
    ]
}

#[allow(clippy::too_many_arguments)]
pub fn enqueue_spl_v3_accounts(
    payer: [u8; 32],
    vault: [u8; 32],
    inbox_record_pda: [u8; 32],
    system_program: [u8; 32],
    user_source_ata: [u8; 32],
    mint_acct: [u8; 32],
    vault_reserve_ata: [u8; 32],
    token_program: [u8; 32],
) -> [V3AccountMeta; 8] {
    [
        V3AccountMeta::signer_writable(payer),
        V3AccountMeta::writable(vault),
        V3AccountMeta::writable(inbox_record_pda),
        V3AccountMeta::readonly(system_program),
        V3AccountMeta::writable(user_source_ata),
        V3AccountMeta::readonly(mint_acct),
        V3AccountMeta::writable(vault_reserve_ata),
        V3AccountMeta::readonly(token_program),
    ]
}

/// Encode `OP_SETTLE (3)`: `[3]` without rotation, or `65` bytes `[3, new_committee_root, new_epoch_enc_key_hash]` with rotation.
pub fn encode_settle_plain_v3() -> [u8; 1] {
    [OP_SETTLE]
}

pub fn encode_settle_rotation_v3(
    new_committee_root: &[u8; 32],
    new_epoch_enc_key_hash: &[u8; 32],
) -> [u8; SETTLE_ROTATION_V3_IX_LEN] {
    let (mut b, mut at) = ([0u8; SETTLE_ROTATION_V3_IX_LEN], 0);
    put(&mut b, &mut at, [OP_SETTLE]);
    put(&mut b, &mut at, *new_committee_root);
    put(&mut b, &mut at, *new_epoch_enc_key_hash);
    b
}

#[cfg(feature = "std")]
pub fn encode_settle_v3(rotation: Option<([u8; 32], [u8; 32])>) -> alloc::vec::Vec<u8> {
    match rotation {
        None => alloc::vec![OP_SETTLE],
        Some((comm, enc)) => encode_settle_rotation_v3(&comm, &enc).to_vec(),
    }
}

/// Uniform 7-account list for `OP_SETTLE (3)`.
/// Pass `vault` as placeholder for `boundary_consumed_inbox_or_vault` when `consumed_to == 0 || consumed_to == inbox_seq`,
/// and `vault` as placeholder for `next_unconsumed_inbox_or_vault` when `consumed_to == inbox_seq`.
pub fn settle_v3_accounts(
    settler_payer: [u8; 32],
    vault: [u8; 32],
    verified_receipt: [u8; 32],
    batch_outbox_pda: [u8; 32],
    system_program: [u8; 32],
    boundary_consumed_inbox_or_vault: [u8; 32],
    next_unconsumed_inbox_or_vault: [u8; 32],
) -> [V3AccountMeta; 7] {
    [
        V3AccountMeta::signer_writable(settler_payer),
        V3AccountMeta::writable(vault),
        V3AccountMeta::readonly(verified_receipt),
        V3AccountMeta::writable(batch_outbox_pda),
        V3AccountMeta::readonly(system_program),
        V3AccountMeta::readonly(boundary_consumed_inbox_or_vault),
        V3AccountMeta::readonly(next_unconsumed_inbox_or_vault),
    ]
}

/// Encode `OP_CLAIM_EXIT (4)` (`481` bytes).
pub fn encode_claim_exit_v3(
    batch_seq: u64,
    exit_idx: u64,
    exit: &ExitV3,
    merkle_siblings: &[[u8; 32]; EXIT_V3_DEPTH],
) -> [u8; CLAIM_EXIT_V3_IX_LEN] {
    let (mut b, mut at) = ([0u8; CLAIM_EXIT_V3_IX_LEN], 0);
    put(&mut b, &mut at, [OP_CLAIM_EXIT]);
    put(&mut b, &mut at, batch_seq.to_le_bytes());
    put(&mut b, &mut at, exit_idx.to_le_bytes());
    put(&mut b, &mut at, exit.mint);
    put(&mut b, &mut at, exit.amount.to_le_bytes());
    put(&mut b, &mut at, exit.decimals.to_le_bytes());
    put(&mut b, &mut at, exit.recipient);
    put(&mut b, &mut at, exit.call_hash);
    for sib in merkle_siblings {
        put(&mut b, &mut at, *sib);
    }
    b
}

pub fn claim_exit_sol_v3_accounts(
    vault: [u8; 32],
    batch_outbox: [u8; 32],
    recipient: [u8; 32],
    opener_rent_dest: [u8; 32],
) -> [V3AccountMeta; 4] {
    [
        V3AccountMeta::writable(vault),
        V3AccountMeta::writable(batch_outbox),
        V3AccountMeta::writable(recipient),
        V3AccountMeta::writable(opener_rent_dest),
    ]
}

#[allow(clippy::too_many_arguments)]
pub fn claim_exit_spl_v3_accounts(
    vault: [u8; 32],
    batch_outbox: [u8; 32],
    recipient_ata: [u8; 32],
    opener_rent_dest: [u8; 32],
    vault_reserve_ata: [u8; 32],
    mint_acct: [u8; 32],
    token_program: [u8; 32],
) -> [V3AccountMeta; 8] {
    [
        V3AccountMeta::writable(vault),
        V3AccountMeta::writable(batch_outbox),
        V3AccountMeta::writable(recipient_ata),
        V3AccountMeta::writable(opener_rent_dest),
        V3AccountMeta::writable(vault_reserve_ata),
        V3AccountMeta::readonly(mint_acct),
        V3AccountMeta::readonly(token_program),
        V3AccountMeta::readonly(vault),
    ]
}

pub fn encode_close_consumed_inbox_v3() -> [u8; 1] {
    [OP_CLOSE_CONSUMED_INBOX]
}

/// `taker` has the fee of a forced entry, and may be `refund_to`, which has the rest of the record's lamports.
pub fn close_consumed_inbox_v3_accounts(
    vault: [u8; 32],
    inbox_record: [u8; 32],
    refund_to: [u8; 32],
    taker: [u8; 32],
) -> [V3AccountMeta; 4] {
    [
        V3AccountMeta::readonly(vault),
        V3AccountMeta::writable(inbox_record),
        V3AccountMeta::writable(refund_to),
        V3AccountMeta::writable(taker),
    ]
}

pub fn encode_reclaim_unconsumed_inbox_v3() -> [u8; 1] {
    [OP_RECLAIM_UNCONSUMED_INBOX]
}

pub fn reclaim_unconsumed_sol_v3_accounts(
    vault: [u8; 32],
    inbox_record: [u8; 32],
    refund_to: [u8; 32],
) -> [V3AccountMeta; 3] {
    [
        V3AccountMeta::writable(vault),
        V3AccountMeta::writable(inbox_record),
        V3AccountMeta::writable(refund_to),
    ]
}

pub fn reclaim_unconsumed_spl_v3_accounts(
    vault: [u8; 32],
    inbox_record: [u8; 32],
    refund_to: [u8; 32],
    vault_reserve_ata: [u8; 32],
    mint_acct: [u8; 32],
    refund_dest_ata: [u8; 32],
    token_program: [u8; 32],
) -> [V3AccountMeta; 7] {
    [
        V3AccountMeta::writable(vault),
        V3AccountMeta::writable(inbox_record),
        V3AccountMeta::writable(refund_to),
        V3AccountMeta::writable(vault_reserve_ata),
        V3AccountMeta::readonly(mint_acct),
        V3AccountMeta::writable(refund_dest_ata),
        V3AccountMeta::readonly(token_program),
    ]
}

pub fn encode_escape_frozen_v3() -> [u8; 1] {
    [OP_ESCAPE_FROZEN]
}

pub fn escape_frozen_sol_v3_accounts(
    payer: [u8; 32],
    vault: [u8; 32],
    escape_receipt: [u8; 32],
    escape_nullifier_pda: [u8; 32],
    recipient: [u8; 32],
    system_program: [u8; 32],
) -> [V3AccountMeta; 6] {
    [
        V3AccountMeta::signer_writable(payer),
        V3AccountMeta::writable(vault),
        V3AccountMeta::readonly(escape_receipt),
        V3AccountMeta::writable(escape_nullifier_pda),
        V3AccountMeta::writable(recipient),
        V3AccountMeta::readonly(system_program),
    ]
}

#[allow(clippy::too_many_arguments)]
pub fn escape_frozen_spl_v3_accounts(
    payer: [u8; 32],
    vault: [u8; 32],
    escape_receipt: [u8; 32],
    escape_nullifier_pda: [u8; 32],
    recipient_ata: [u8; 32],
    system_program: [u8; 32],
    vault_reserve_ata: [u8; 32],
    mint_acct: [u8; 32],
    token_program: [u8; 32],
) -> [V3AccountMeta; 10] {
    [
        V3AccountMeta::signer_writable(payer),
        V3AccountMeta::writable(vault),
        V3AccountMeta::readonly(escape_receipt),
        V3AccountMeta::writable(escape_nullifier_pda),
        V3AccountMeta::writable(recipient_ata),
        V3AccountMeta::readonly(system_program),
        V3AccountMeta::writable(vault_reserve_ata),
        V3AccountMeta::readonly(mint_acct),
        V3AccountMeta::readonly(token_program),
        V3AccountMeta::readonly(vault),
    ]
}

/// Encode `trampoline.so` `TRAMPOLINE_OP (81)`: `[81, claim_exit_481[1..481], from (32), call_bytes..]`.
#[cfg(feature = "std")]
pub fn encode_trampoline_v3(
    claim_exit_ix: &[u8; CLAIM_EXIT_V3_IX_LEN],
    from: &[u8; 32],
    call_bytes: &[u8],
) -> alloc::vec::Vec<u8> {
    let mut out = alloc::vec::Vec::with_capacity(CLAIM_EXIT_V3_IX_LEN + 32 + call_bytes.len());
    out.push(TRAMPOLINE_OP);
    out.extend_from_slice(&claim_exit_ix[1..]);
    out.extend_from_slice(from);
    out.extend_from_slice(call_bytes);
    out
}

/// Encode `stake.so` `OP_BOND (1)` (`105` bytes).
pub fn encode_stake_bond_v3(
    amount: u64,
    unbond_slots: u64,
    min_bond: u64,
    voter_ed25519: &[u8; 32],
    qax_or_enc_pubkey: &[u8; 32],
    tee_domain_tag: &[u8; 16],
) -> [u8; STAKE_BOND_V3_IX_LEN] {
    let (mut b, mut at) = ([0u8; STAKE_BOND_V3_IX_LEN], 0);
    put(&mut b, &mut at, [OP_BOND]);
    put(&mut b, &mut at, amount.to_le_bytes());
    put(&mut b, &mut at, unbond_slots.to_le_bytes());
    put(&mut b, &mut at, min_bond.to_le_bytes());
    put(&mut b, &mut at, *voter_ed25519);
    put(&mut b, &mut at, *qax_or_enc_pubkey);
    put(&mut b, &mut at, *tee_domain_tag);
    b
}

/// Base accounts for a bond. At pool creation append the vault authority
/// signer when distinct from the operator. At record creation a separate
/// voter must sign as well. These read-only signers may follow in either order.
#[allow(clippy::too_many_arguments)]
pub fn stake_bond_v3_accounts(
    operator_payer: [u8; 32],
    vault: [u8; 32],
    stake_pool_pda: [u8; 32],
    staker_record_pda: [u8; 32],
    operator_source_ata: [u8; 32],
    pool_bond_ata_pda: [u8; 32],
    mint_acct: [u8; 32],
    token_program: [u8; 32],
    system_program: [u8; 32],
) -> [V3AccountMeta; 9] {
    [
        V3AccountMeta::signer_writable(operator_payer),
        V3AccountMeta::readonly(vault),
        V3AccountMeta::writable(stake_pool_pda),
        V3AccountMeta::writable(staker_record_pda),
        V3AccountMeta::writable(operator_source_ata),
        V3AccountMeta::writable(pool_bond_ata_pda),
        V3AccountMeta::readonly(mint_acct),
        V3AccountMeta::readonly(token_program),
        V3AccountMeta::readonly(system_program),
    ]
}

/// Encode `stake.so` `OP_UNBOND (2)` (`9` bytes).
pub fn encode_stake_unbond_v3(amount: u64) -> [u8; STAKE_UNBOND_V3_IX_LEN] {
    let (mut b, mut at) = ([0u8; STAKE_UNBOND_V3_IX_LEN], 0);
    put(&mut b, &mut at, [OP_UNBOND]);
    put(&mut b, &mut at, amount.to_le_bytes());
    b
}

pub fn stake_unbond_v3_accounts(
    operator_owner: [u8; 32],
    stake_pool_pda: [u8; 32],
    staker_record_pda: [u8; 32],
) -> [V3AccountMeta; 3] {
    [
        V3AccountMeta::signer_readonly(operator_owner),
        V3AccountMeta::writable(stake_pool_pda),
        V3AccountMeta::writable(staker_record_pda),
    ]
}

/// Encode `stake.so` `OP_WITHDRAW_STAKE (3)` (`1` byte).
pub fn encode_stake_withdraw_v3() -> [u8; 1] {
    [OP_WITHDRAW_STAKE]
}

/// Operator-signed withdrawal to a named token owner. The short instruction
/// remains payable only to the operator.
pub fn encode_stake_withdraw_to_v3(payee: &[u8; 32]) -> [u8; 33] {
    let mut bytes = [OP_WITHDRAW_STAKE; 33];
    bytes[1..].copy_from_slice(payee);
    bytes
}

pub fn stake_withdraw_v3_accounts(
    operator_owner: [u8; 32],
    stake_pool_pda: [u8; 32],
    staker_record_pda: [u8; 32],
    pool_bond_ata_pda: [u8; 32],
    dest_ata: [u8; 32],
    mint_acct: [u8; 32],
    token_program: [u8; 32],
) -> [V3AccountMeta; 7] {
    [
        V3AccountMeta::signer_writable(operator_owner),
        V3AccountMeta::readonly(stake_pool_pda),
        V3AccountMeta::writable(staker_record_pda),
        V3AccountMeta::writable(pool_bond_ata_pda),
        V3AccountMeta::writable(dest_ata),
        V3AccountMeta::readonly(mint_acct),
        V3AccountMeta::readonly(token_program),
    ]
}

/// Encode `stake.so` `OP_SLASH_EQUIVOCATION (4)` (`2` bytes).
pub fn encode_stake_slash_equivocation_v3(ed25519_ix_index: u8) -> [u8; 2] {
    [OP_SLASH_EQUIVOCATION, ed25519_ix_index]
}

pub fn stake_slash_equivocation_v3_accounts(
    stake_pool_pda: [u8; 32],
    staker_record_pda: [u8; 32],
    pool_bond_ata_pda: [u8; 32],
    finder_bounty_ata: [u8; 32],
    mint_acct: [u8; 32],
    token_program: [u8; 32],
    instructions_sysvar: [u8; 32],
) -> [V3AccountMeta; 7] {
    [
        V3AccountMeta::writable(stake_pool_pda),
        V3AccountMeta::writable(staker_record_pda),
        V3AccountMeta::writable(pool_bond_ata_pda),
        V3AccountMeta::writable(finder_bounty_ata),
        V3AccountMeta::writable(mint_acct),
        V3AccountMeta::readonly(token_program),
        V3AccountMeta::readonly(instructions_sysvar),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    #[cfg(feature = "std")]
    #[test]
    fn clean_settle_pin_authenticates_each_pair_and_vault() {
        let vault = [42; 32];
        let keys: [SettleKeyV3; 9] = core::array::from_fn(|i| ([i as u8 + 1; 32], [i as u8 + 10; 32]));
        let pin = |keys: &[SettleKeyV3], selected| SettlePinV3::new(&H, &vault, keys, selected);
        assert!(pin(&[], keys[0]).is_none());
        assert!(pin(&keys, keys[0]).is_none());
        assert!(pin(&[keys[0]; 2], keys[0]).is_none());
        assert!(pin(&keys[..2], (keys[0].0, keys[1].1)).is_none());
        for k in 1..=8 {
            let keys = &keys[..k];
            let root = pin(keys, keys[0]).unwrap().root;
            assert_ne!(root, SettlePinV3::new(&H, &[43; 32], keys, keys[0]).unwrap().root);
            for (i, &(program, circuit)) in keys.iter().enumerate() {
                let path = pin(keys, keys[i]).unwrap();
                assert_eq!(path.root, root);
                for rotation in [None, Some(([5; 32], [6; 32]))] {
                    let data = path.encode(rotation);
                    let prefix = encode_settle_v3(rotation);
                    let suffix = data.strip_prefix(prefix.as_slice()).unwrap();
                    assert_eq!(suffix.len(), if k == 1 { 0 } else { 104 });
                    let mut node = settle_vk_hash_v3(&H, &program, &circuit, &vault);
                    if k != 1 {
                        assert_eq!(suffix[..8], (i as u64).to_le_bytes());
                        for (j, sibling) in suffix[8..].chunks_exact(32).enumerate() {
                            let (l, r) = if i & (1 << j) == 0 { (node.as_slice(), sibling) } else { (sibling, node.as_slice()) };
                            node = H.keccak256_slices(&[b"SSQVKS03", l, r]);
                        }
                    }
                    assert_eq!(node, root);
                }
            }
        }
    }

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

    #[test]
    fn unified_log_anchor_double_seal_and_root_frame() {
        assert!(VAULT_NODE_OPCODES.is_sorted());
        assert!(!VAULT_NODE_OPCODES.contains(&OPEN));
        assert!(!VAULT_NODE_OPCODES.contains(&SETTLE));
        assert!(!VAULT_NODE_OPCODES.contains(&HANDOFF));
        assert!(!VAULT_NODE_OPCODES.contains(&TRAMPOLINE_OP));
        assert!(!strict_open_valid(100, 0, &[1; 32]));
        assert!(!strict_open_valid(100, 50, &[0; 32]));
        assert!(strict_open_valid(100, 50, &[1; 32]));

        let s1 = anchor_seal_message(&[7; 32], 42, &[1; 32], &[2; 32]);
        let s2 = anchor_seal_message(&[7; 32], 42, &[1; 32], &[3; 32]);
        let s3 = anchor_seal_message(&[7; 32], 43, &[1; 32], &[3; 32]);
        assert_eq!(parse_anchor_seal(&s1), Some(([7; 32], 42, [1; 32], [2; 32])));
        assert!(!conflicts_double_seal(&s1, &s1));
        assert!(conflicts_double_seal(&s1, &s2));
        assert!(!conflicts_double_seal(&s1, &s3));

        let c0 = [0u8; 32];
        let c1 = anchor_log_link(&H, &c0, 0, &[1; 32], &[2; 32]);
        let c2 = seal_log_link(&H, &c1, 1, 500, &[8; 32], &[9; 32], &[4; 32]);
        assert_ne!(c1, c0);
        assert_ne!(c2, c1);

        let frame = RootPublicFrame {
            pre_root: [10, 11, 12, 13],
            post_root: [20, 21, 22, 23],
            inputs_chain: [30, 31, 32, 33],
            exits_root: [40, 41, 42, 43],
            exits_total: 999,
            exits_count: 3,
            roster_or_qax_root: [50, 51, 52, 53],
        };
        let instance = [60, 61, 62, 63];
        let evidence = [70, 71, 72, 73, 74, 75];
        let decider_words = frame.to_decider_words(instance, 17, evidence);
        assert_eq!(RootPublicFrame::from_decider_words(&decider_words), (instance, frame, 17, evidence));

        // Verify exact SSQBDEC1 448-byte Binary Decider State Account layout & TAKE_DECIDER (100) projection.
        use crate::semvm::last_proof::{CHECK_WORDS, CHECKED, DECIDER_TAG, S_DIGEST, S_NAME, S_OPENER, S_PROOF, S_STATEMENT, S_WORK, decider_key, take_decider};
        use crate::semvm::machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, bytes as word_bytes, c};
        let decider_prog = [0xAB; 32];
        let decider_key_id = [0xCD; 32];
        let opener = [0xEF; 32];
        let mut s = [0u8; S_WORK];
        assert_eq!(S_WORK, 448);
        s[0..8].copy_from_slice(&CHECKED.to_le_bytes());
        s[S_NAME..S_PROOF].copy_from_slice(&decider_key_id);
        s[S_PROOF..S_DIGEST].copy_from_slice(&[0x11; 32]);
        s[S_DIGEST..S_OPENER].copy_from_slice(&[0x22; 32]);
        s[S_OPENER..S_STATEMENT].copy_from_slice(&opener);
        s[136..392].copy_from_slice(word_bytes(&decider_words));
        assert!(s[392..448].iter().all(|b| *b == 0));

        // Check exact byte slices of s[136..392) against locked Q1 #50 offsets:
        assert_eq!(&s[136..168], word_bytes(&instance));
        assert_eq!(&s[168..200], word_bytes(&frame.pre_root));
        assert_eq!(&s[200..232], word_bytes(&frame.post_root));
        assert_eq!(&s[232..264], word_bytes(&frame.inputs_chain));
        assert_eq!(&s[264..296], word_bytes(&frame.exits_root));
        assert_eq!(u32::from_le_bytes(s[296..300].try_into().unwrap()), 3);
        assert_eq!(u32::from_le_bytes(s[300..304].try_into().unwrap()), 17);
        assert_eq!(u64::from_le_bytes(s[304..312].try_into().unwrap()), 999);
        assert_eq!(&s[312..344], word_bytes(&frame.roster_or_qax_root));
        assert_eq!(&s[344..392], word_bytes(&evidence));

        let expected_vk = H.keccak256_slices(&[DECIDER_TAG, &decider_prog, &decider_key_id, &s[136..168]]);
        assert_eq!(decider_key(&H, &decider_prog, &decider_key_id, s[136..168].try_into().unwrap()), expected_vk);

        let mut check = [0u64; CHECK_WORDS];
        take_decider(&H, &decider_prog, &s, &opener, &mut check).expect("valid SSQBDEC1 account");
        assert_eq!((check[c::MAGIC], check[c::PHASE], check[c::PROOF]), (CHECK_MAGIC, DONE, 1));
        assert_eq!(word_bytes(&check[c::KEY..c::PHASE]), &expected_vk);
        let mapped: &[u64; STATEMENT_WORDS] = (&check[c::LEN..c::LEN + STATEMENT_WORDS]).try_into().unwrap();
        assert_eq!(RootPublicFrame::from_statement(mapped), frame);
        assert_eq!(&mapped[15..19], &instance);
        assert_eq!(mapped[19], 17);
        let mut batch_view = check;
        let b = crate::semvm::settle::batch(&mut batch_view).unwrap();
        assert_eq!(b.root_public_frame(), frame);

        // End-to-end weld test: SSQBDEC1 -> TAKE_DECIDER (100) -> FLOWS (49) (crossing SSQDEPST entries + exits)
        // -> CHECK_SETTLE (50) with BOTH pure crossing (`ulog_seq = 0`) and unified `SSQULOG1` (`ANCHOR` + `SEAL`) binding.
        let e0 = Crossing::value([0xA1, 0xA2, 0xA3, 0xA4], 250);
        let e1 = Crossing::value([0xA5, 0xA6, 0xA7, 0xA8], 750);
        let entries = [e0, e1];
        let x0 = Crossing::value([0xB1, 0xB2, 0xB3, 0xB4], 300);
        let x1 = Crossing::value([0xC1, 0xC2, 0xC3, 0xC4], 699);
        let exits = [x0, x1];

        let mut e0_to50 = [0u8; 50];
        e0_to50[..32].copy_from_slice(&bytes(&e0.to));
        let mut e1_to50 = [0u8; 50];
        e1_to50[..32].copy_from_slice(&bytes(&e1.to));
        let l1_cross_0 = deposit_link(&H, &[0u8; 32], 0, 250, &e0_to50, KIND_VALUE, &[0u8; 32]);
        let l1_cross_1 = deposit_link(&H, &l1_cross_0, 1, 750, &e1_to50, KIND_VALUE, &[0u8; 32]);

        // Separate `SSQULOG1` chain for zero-lamport `ANCHOR (41)` + `SEAL (84)` — never mutates `l1_cross_1`!
        let ulog_0 = anchor_log_link(&H, &[0u8; 32], 0, &[1; 32], &[2; 32]);
        let ulog_1 = seal_log_link(&H, &ulog_0, 1, 0, &[8; 32], &[9; 32], &[4; 32]);

        let qax_bytes = [0x77u8; 32];
        let qax_words: Dg = core::array::from_fn(|i| u64::from_le_bytes(qax_bytes[8 * i..8 * i + 8].try_into().unwrap()));
        let e2e_frame = RootPublicFrame {
            pre_root: [10, 11, 12, 13],
            post_root: [20, 21, 22, 23],
            inputs_chain: told_inputs_chain(&entries),
            exits_root: told_exits_chain(&exits),
            exits_total: 999,
            exits_count: 2,
            roster_or_qax_root: qax_words,
        };
        let e2e_words = e2e_frame.to_decider_words(instance, 2, ulog_evidence(&ulog_1, 2));
        s[136..392].copy_from_slice(word_bytes(&e2e_words));

        let mut e2e_check = [0u64; CHECK_WORDS];
        take_decider(&H, &decider_prog, &s, &opener, &mut e2e_check).unwrap();
        let vk_words: [u64; 4] = e2e_check[c::KEY..c::PHASE].try_into().unwrap();
        let v_exec = crate::semvm::settle::name(&H, &instance, &expected_vk);
        let vault_pk = [0x55u8; 32];
        {
            let b_e2e = crate::semvm::settle::batch(&mut e2e_check).unwrap();
            assert_eq!(b_e2e.ulog_seq(), 2);
            assert_eq!(crate::semvm::settle::digest(&b_e2e.ulog_chain()), ulog_1);
            b_e2e.begin(&vault_pk, 0, 0, &[0u8; 32]);
            let entry_buf = entries.map(|x| x.to_bytes());
            let exit_buf = exits.map(|x| x.to_bytes());
            b_e2e.flows(&H, crate::semvm::settle::DEPOSIT, entry_buf.as_flattened()).unwrap();
            b_e2e.flows(&H, crate::semvm::settle::EXIT, exit_buf.as_flattened()).unwrap();
            assert_eq!(crate::semvm::settle::digest(&b_e2e.inbox_chain), l1_cross_1);
            // Tip match (`v_log_seq = 2`, `matched = ulog_1`) and prefix match (`v_log_seq = 5`, `matched = ulog_1`) both pass.
            assert_eq!(
                b_e2e.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 2, Some(&ulog_1), &vk_words, &expected_vk),
                Ok(false)
            );
            assert_eq!(
                b_e2e.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 5, Some(&ulog_1), &vk_words, &expected_vk),
                Ok(false)
            );
            // Wrong ulog digest or out-of-range ulog_seq must be refused.
            assert_eq!(
                b_e2e.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 2, Some(&ulog_0), &vk_words, &expected_vk),
                Err(crate::semvm::machine::Refused::Flows)
            );
            assert_eq!(
                b_e2e.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_1), &vk_words, &expected_vk),
                Err(crate::semvm::machine::Refused::Flows)
            );
        }
        // Pure crossing batch (`ulog_seq = 0`, `ulog_chain = 0`) settles cleanly even when `v_log_seq = 2`!
        let pure_words = e2e_frame.to_decider_words(instance, 2, [0u64; 6]);
        s[136..392].copy_from_slice(word_bytes(&pure_words));
        let mut pure_check = [0u64; CHECK_WORDS];
        take_decider(&H, &decider_prog, &s, &opener, &mut pure_check).unwrap();
        {
            let b_pure = crate::semvm::settle::batch(&mut pure_check).unwrap();
            b_pure.begin(&vault_pk, 0, 0, &[0u8; 32]);
            let entry_buf = entries.map(|x| x.to_bytes());
            let exit_buf = exits.map(|x| x.to_bytes());
            b_pure.flows(&H, crate::semvm::settle::DEPOSIT, entry_buf.as_flattened()).unwrap();
            b_pure.flows(&H, crate::semvm::settle::EXIT, exit_buf.as_flattened()).unwrap();
            assert_eq!(
                b_pure.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 2, None, &vk_words, &expected_vk),
                Ok(false)
            );
        }
        // Tampering with s[304..312] (bStmtTotal), lo32(s[296..304]) (bStmtExitsCount), bUlogChain, or bUlogSeq must be refused!
        for bad_slot in [c::LEN + 0, c::LEN + 8, c::LEN + 9, c::LEN + 10] {
            let mut tampered = e2e_check;
            tampered[bad_slot] ^= 1;
            let b_bad = crate::semvm::settle::batch(&mut tampered).unwrap();
            assert_eq!(
                b_bad.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 2, Some(&ulog_1), &vk_words, &expected_vk),
                Err(crate::semvm::machine::Refused::Flows)
            );
        }
    }

    #[test]
    fn clean_v3_fee_and_window_match_init_bounds() {
        let mut raw = [0u8; VAULT_V3_LEN];
        raw[..8].copy_from_slice(VAULT_SEED);
        raw[416..424].copy_from_slice(&(1u64 << 32).to_le_bytes());
        raw[423] = 8;
        let at_limit = VaultV3::from_bytes(&raw).unwrap();
        assert_eq!((at_limit.forced_fee, at_limit.seal_window_log2), (1u64 << 32, 8));
        assert_eq!(at_limit.to_bytes(), raw);
        assert!(VaultV3::from_bytes(&raw[..416]).is_none());
        raw[423] = 9;
        assert!(VaultV3::from_bytes(&raw).is_none());
        raw[423] = 8;
        raw[416] = 1;
        assert!(VaultV3::from_bytes(&raw).is_none());
    }

    #[test]
    fn clean_v3_layouts_merkle_and_builders_roundtrip() {
        assert_eq!(VAULT_NODE_OPCODES, [1, 2, 3, 4, 5, 6, 7]);
        assert!(VAULT_NODE_OPCODES.is_sorted());
        assert_eq!(STAKE_OPCODES, [1, 2, 3, 4]);
        assert!(STAKE_OPCODES.is_sorted());

        let v = VaultV3 {
            authority: [0x11; 32],
            namespace: [0x22; 32],
            decider_program: [0x33; 32],
            trampoline_program: [0x44; 32],
            vk_hash: [0x55; 32],
            escape_vk_hash: [0x66; 32],
            committee_root: [0x77; 32],
            epoch_enc_key_hash: [0x88; 32],
            state_root: [0x99; 32],
            epoch: 3,
            batch_seq: 12,
            inbox_seq: 45,
            inbox_chain: [0xAA; 32],
            consumed_seq: 40,
            last_l1_ref_slot: 1000,
            last_settle_slot: 1005,
            last_inbox_progress_slot: 1001,
            lag_slots: 64,
            allow_forced_public_tx: false,
            force_window: 128,
            wind_slots: 512,
            sol_reserve: 9_000_000,
            bump: 253,
            frozen: false,
            forced_fee: 5_000,
            seal_window_log2: 6,
        };
        assert_eq!(VaultV3::from_bytes(&v.to_bytes()), Some(v));
        let forced = VaultV3 { allow_forced_public_tx: true, ..v };
        let forced_bytes = forced.to_bytes();
        assert_eq!(u64::from_le_bytes(forced_bytes[V3_LAG_SLOTS..V3_LAG_SLOTS + 8].try_into().unwrap()), 64 | VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX);
        assert_eq!(VaultV3::from_bytes(&forced_bytes), Some(forced));
        let high = VaultV3 { frozen: true, last_inbox_progress_slot: 0xfedc_ba98_7654, ..v };
        let mut bytes = high.to_bytes();
        assert_eq!(&bytes[408..416], &[253, 1, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe]);
        assert_eq!((bytes.len(), V3_SEAL_WINDOW_LOG2, &bytes[V3_FORCED_FEE..]), (424, 423, &[0x88, 0x13, 0, 0, 0, 0, 0, 6][..]));
        assert_eq!(VaultV3::from_bytes(&bytes), Some(high));
        bytes[409] = 2;
        assert!(VaultV3::from_bytes(&bytes).is_none());

        let payload = [0x42u8; 37];
        let ph = inbox_payload_hash_v3(&H, &payload);
        let ch = inbox_chain_link_v3(&H, &[0; 32], 0, 777, &[0xBB; 32], 500, &[0xCC; 32], &[0xDD; 32], INBOX_KIND_FORCED_FLOW_ORDER, 6, &ph);
        let rec = InboxRecordV3 {
            seq: 0,
            posted_slot: 777,
            mint: [0xBB; 32],
            amount: 500,
            refund_to: [0xCC; 32],
            l2_recipient: [0xDD; 32],
            kind: INBOX_KIND_FORCED_FLOW_ORDER,
            decimals: 6,
            payload_hash: ph,
            chain: ch,
        };
        let mut rec_bytes = [0u8; INBOX_V3_HEADER_LEN + 37];
        rec_bytes[..INBOX_V3_HEADER_LEN].copy_from_slice(&rec.header_to_bytes());
        rec_bytes[INBOX_V3_HEADER_LEN..].copy_from_slice(&payload);
        let (parsed_rec, parsed_pl) = InboxRecordV3::from_account_bytes(&rec_bytes).unwrap();
        assert_eq!(parsed_rec, rec);
        assert_eq!(parsed_pl, &payload);
        // The chain is over bytes 8..168 of the record.
        assert_eq!(ch, H.keccak256_slices(&[INBOX_LINK_TAG_V3, &[0; 32], &rec_bytes[8..168]]));
        for pad in 133..136 {
            let mut odd = rec_bytes;
            odd[pad] = 1;
            assert!(InboxRecordV3::from_account_bytes(&odd).is_none());
        }

        // The fee and the window are the end of `OP_INIT_VAULT`.
        let init = encode_init_vault_v3(&[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], &[6; 32], &[7; 32], &[8; 32], 50, 100, 300, 5_000, 6);
        assert_eq!((init.len(), &init[281..289], init[289]), (290, &5_000u64.to_le_bytes()[..], 6));

        let exits = [
            ExitV3 { mint: [0; 32], amount: 123, decimals: 0, recipient: [0xA1; 32], call_hash: [0; 32] },
            ExitV3 { mint: [0xB2; 32], amount: 456, decimals: 6, recipient: [0xC3; 32], call_hash: [0; 32] },
            ExitV3 { mint: [0; 32], amount: 789, decimals: 0, recipient: SETTLER_SENTINEL_V3, call_hash: [0; 32] },
        ];
        let vault_pk = [0xEE; 32];
        let root = exit_v3_root(&H, &vault_pk, &exits);
        for (idx, x) in exits.iter().enumerate() {
            let (p_root, sibs) = exit_v3_proof(&H, &vault_pk, &exits, idx);
            assert_eq!(p_root, root);
            let leaf = exit_v3_leaf(&H, &vault_pk, idx as u64, x);
            assert_eq!(exit_v3_root_of_path(&H, leaf, idx as u64, &sibs), root);
        }

        let mut ob = BatchOutboxV3 {
            exits_merkle_root: root,
            opener: [0xF1; 32],
            exits_count: 3,
            claimed_count: 1,
            claimed_bitmap: [0; 256],
        };
        ob.claimed_bitmap[0] = 0b0000_0010;
        let ob2 = BatchOutboxV3::from_bytes(&ob.to_bytes()).unwrap();
        assert_eq!(ob2, ob);
        assert!(!ob2.is_claimed(0) && ob2.is_claimed(1) && !ob2.is_claimed(2));

        let pool = StakePoolV3 {
            vault: vault_pk,
            mint: [0x12; 32],
            unbond_slots: 100,
            min_bond: 1_000,
            total_active_stake: 5_000,
            committee_root: [0x34; 32],
            bump: 254,
            decimals: 9,
        };
        assert_eq!(StakePoolV3::from_bytes(&pool.to_bytes()), Some(pool));

        let staker = StakerRecordV3 {
            stake_pool: [0x56; 32],
            operator_owner: [0x78; 32],
            voter_ed25519: [0x9A; 32],
            qax_or_enc_pubkey: [0xBC; 32],
            bonded_amount: 5_000,
            unbonding_amount: 0,
            release_slot: 0,
            tee_domain_tag: *b"dregg-tee-snp-v1",
            convicted: false,
            bump: 251,
        };
        assert_eq!(StakerRecordV3::from_bytes(&staker.to_bytes()), Some(staker));

        let stmt = SettleStatementV3 {
            instance_id: vault_pk,
            pre_root: [1; 32],
            post_root: [2; 32],
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: root,
            exits_count: 3,
            exits_sol_total: 912,
            proved_committee_root: [3; 32],
            consumed_inbox_chain: ch,
            consumed_to: 1,
            l1_ref_slot: 900,
        };
        assert_eq!(SettleStatementV3::from_bytes(&stmt.to_bytes()), Some(stmt));
    }

    #[test]
    fn vault_program_opcodes_are_disjoint() {
        let mut seen = [None::<&'static str>; 256];
        let mut claim = |name: &'static str, op: u8| {
            if let Some(prev) = seen[op as usize] {
                panic!("opcode {op} assigned to both {prev} and {name}");
            }
            seen[op as usize] = Some(name);
        };
        for (name, op) in [
            ("wire::OP_INIT_VK", crate::wire::OP_INIT_VK),
            ("wire::OP_WRITE_VK", crate::wire::OP_WRITE_VK),
            ("wire::OP_FREEZE_VK", crate::wire::OP_FREEZE_VK),
            ("wire::OP_INIT_STAGE", crate::wire::OP_INIT_STAGE),
            ("wire::OP_WRITE_STAGE", crate::wire::OP_WRITE_STAGE),
            ("wire::OP_FREEZE_STAGE", crate::wire::OP_FREEZE_STAGE),
            ("wire::OP_VERIFY_CRANK", crate::wire::OP_VERIFY_CRANK),
            ("wire::OP_FINALIZE_EPHEMERAL_CLOSE", crate::wire::OP_FINALIZE_EPHEMERAL_CLOSE),
            ("wire::OP_CLOSE_STAGE", crate::wire::OP_CLOSE_STAGE),
            ("wire::OP_KEEP_VK", crate::wire::OP_KEEP_VK),
            ("wire::OP_SLIM_VK", crate::wire::OP_SLIM_VK),
            ("wire::OP_CLOSE_VK", crate::wire::OP_CLOSE_VK),
            ("wire::OP_SHRINK_VERIFIED", crate::wire::OP_SHRINK_VERIFIED),
            ("OPEN", OPEN),
            ("DEPOSIT", DEPOSIT),
            ("SETTLE", SETTLE),
            ("CLAIM", CLAIM),
            ("HANDOFF", HANDOFF),
            ("STAKER_BOND", STAKER_BOND),
            ("STAKER_UNBOND", STAKER_UNBOND),
            ("STAKER_RELEASE", STAKER_RELEASE),
            ("STAKER_SLASH", STAKER_SLASH),
            ("ANCHOR", ANCHOR),
            ("RUN_OPEN", RUN_OPEN),
            ("RUN_ITEMS", RUN_ITEMS),
            ("RUN_CLOSE", RUN_CLOSE),
            ("CHECK_OPEN", CHECK_OPEN),
            ("CHECK_WRITE", CHECK_WRITE),
            ("CHECK_CRANK", CHECK_CRANK),
            ("CHECK_CLOSE", CHECK_CLOSE),
            ("CHECK_FLOWS", CHECK_FLOWS),
            ("CHECK_SETTLE", CHECK_SETTLE),
            ("CLAIMS_OPEN", CLAIMS_OPEN),
            ("CLAIMS_WRITE", CLAIMS_WRITE),
            ("CLAIMS_LEG", CLAIMS_LEG),
            ("CLAIMS_CONSENT", CLAIMS_CONSENT),
            ("CLAIMS_FLOOR", CLAIMS_FLOOR),
            ("CLAIMS_BEGIN", CLAIMS_BEGIN),
            ("CLAIMS_GO", CLAIMS_GO),
            ("CLAIMS_CLOSE", CLAIMS_CLOSE),
            ("CLAIMS_PROGRAM", CLAIMS_PROGRAM),
            ("WIND_OUT", WIND_OUT),
            ("RECLAIM", RECLAIM),
            ("ESCAPE", ESCAPE),
            ("ESCAPE_CONSENT", ESCAPE_CONSENT),
            ("CLAIMS_ADMITTED", CLAIMS_ADMITTED),
            ("CLAIMS_NUMBER", CLAIMS_NUMBER),
            ("DEPOSIT_CLOSE", DEPOSIT_CLOSE),
            ("vault_order::FILL", crate::vault_order::FILL),
            ("vault_order::EXPIRE", crate::vault_order::EXPIRE),
            ("STAKER_SHARE", STAKER_SHARE),
            ("crossing::TAKE", crate::crossing::TAKE),
            ("crossing::SEAL", crate::crossing::SEAL),
            ("crossing::LAND", crate::crossing::LAND),
            ("crossing::BACK", crate::crossing::BACK),
            ("crossing::ESCAPE", crate::crossing::ESCAPE),
            ("crossing::RECLAIM", crate::crossing::RECLAIM),
            ("crossing::MOVER", crate::crossing::MOVER),
            ("crossing::SEND_TOKEN", crate::crossing::SEND_TOKEN),
            ("crossing::FETCH_TOKEN", crate::crossing::FETCH_TOKEN),
            ("crossing::OPEN", crate::crossing::OPEN),
            ("POST", POST),
            ("INVOKE", INVOKE),
            ("READ", READ),
            ("ESCAPE_BELOW", ESCAPE_BELOW),
            ("sealed::SEAL", crate::sealed::SEAL),
            ("sealed::RESOLVE", crate::sealed::RESOLVE),
            ("CLAIMS_STUCK", CLAIMS_STUCK),
            ("CLAIMS_OPENED", CLAIMS_OPENED),
            ("CLAIMS_STEP", CLAIMS_STEP),
            ("CLAIMS_PROVED", CLAIMS_PROVED),
            ("note_out::OPEN", crate::note_out::OPEN),
            ("note_out::ITEMS", crate::note_out::ITEMS),
            ("note_out::OUT", crate::note_out::OUT),
            ("note_out::CLOSE", crate::note_out::CLOSE),
            ("ESCAPE_UNMADE", ESCAPE_UNMADE),
            ("note_out::OPEN_LEG", crate::note_out::OPEN_LEG),
            ("last_proof::PROOF_OPEN", crate::semvm::last_proof::PROOF_OPEN),
            ("last_proof::PROOF_WRITE", crate::semvm::last_proof::PROOF_WRITE),
            ("last_proof::PROOF_CLOSE", crate::semvm::last_proof::PROOF_CLOSE),
            ("last_proof::PROOF_WHOLE", crate::semvm::last_proof::PROOF_WHOLE),
            ("last_proof::TAKE", crate::semvm::last_proof::TAKE),
            ("CLAIMS_NOTES", CLAIMS_NOTES),
            ("CLAIMS_NOTES_GO", CLAIMS_NOTES_GO),
            ("CLAIMS_SPENT", CLAIMS_SPENT),
            ("CLAIMS_POOL", CLAIMS_POOL),
            ("CHECK_AGAIN", CHECK_AGAIN),
            ("rights::QUOTE", crate::wind_out::rights::QUOTE),
            ("rights::REDEEM", crate::wind_out::rights::REDEEM),
            ("rights::OPEN_NOTE", crate::wind_out::rights::OPEN_NOTE),
            ("rights::CLOSE", crate::wind_out::rights::CLOSE),
        ] {
            claim(name, op);
        }
    }
}
