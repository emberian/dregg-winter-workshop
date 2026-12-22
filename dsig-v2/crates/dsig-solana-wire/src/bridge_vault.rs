// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the L1 bridge vault of a SolanaSquared instance and its off-chain engine
//! (`panzk_zkvm::solana_squared`) agree on: accounts, instruction data, signed bytes and hashes.
//!
//! The vault keeps the instance's bridged lamports, the digest of its settled state, its committee
//! ([`Handoff`], Lean `FractalSolanaSquared.HandoffEntry`) and its operator's `$DREGG` bond.
//!
//! * A deposit extends a hash chain ([`deposit_link`]); a batch names how many it took and the
//!   chain's value there.
//! * A batch ([`Header`]) settles on a quorum of the committee over its digest, in order, from the
//!   settled state. The vault itself checks that its lamports cover what the batch pays out.
//! * An exit is claimed with a path under the batch's exit root ([`exit_leaf`]).
//! * The operator holds a lease on the next batch ([`may_prove`]). Two pre-confirmations of one
//!   sequence number, or a lapsed lease, take the whole bond: nine tenths burned, a tenth to whoever
//!   showed it ([`burn_and_bounty`]).
//!
//! * A vault may name the key of an execution circuit ([`V_EXECUTION`]). A batch then settles only with
//!   the quorum and a proof under that key which this program verified, of the batch's own statement
//!   ([`execution_words`]): the two states, the deposits taken and the exits.
//!
//! A vault without such a key checks no proof of a batch's execution, and trusts a quorum to have
//! verified it. What a vault with one trusts besides is the circuit. The engine's batch proofs
//! (`panzk_zkvm::solana_squared::step`) are not in the form this program verifies; a circuit that checks
//! one and states [`execution_words`] is what the key is for.

use crate::keccak::{Digest, Keccak256Oracle};

pub const OPEN: u8 = 32;
pub const DEPOSIT: u8 = 33;
pub const SETTLE: u8 = 34;
pub const CLAIM: u8 = 35;
pub const HANDOFF: u8 = 36;
pub const BOND: u8 = 37;
pub const UNBOND: u8 = 38;
pub const RELEASE: u8 = 39;
pub const SLASH_EQUIVOCATION: u8 = 40;
pub const SLASH_LEASE: u8 = 41;

/// A state or account digest of the engine.
pub type Digest50 = [u8; 50];

pub const VAULT_SEED: &[u8; 8] = b"SSQVAULT";
pub const DEPOSIT_SEED: &[u8; 8] = b"SSQDEPST";
pub const BATCH_SEED: &[u8; 8] = b"SSQBATCH";
/// An operator convicted of equivocation, at `[CONVICTED_SEED, vault, operator]`. It takes no seat again,
/// so its two promises, which stay valid for good, cost one bond.
pub const CONVICTED_SEED: &[u8; 8] = b"SSQCONVD";

// The vault account. Integers are little-endian.
pub const V_AUTHORITY: usize = 8;
pub const V_NAMESPACE: usize = 40;
pub const V_BUMP: usize = 72;
/// Whether an operator holds the lease.
pub const V_SEATED: usize = 73;
pub const V_OPERATOR: usize = 74;
pub const V_MINT: usize = 106;
/// The token account that holds the bond, owned by the vault.
pub const V_BOND_ACCOUNT: usize = 138;
/// The current committee: [`Handoff::to_bytes`] without the instance, which is the vault's address.
pub const V_COMMITTEE: usize = 170;
pub const V_STATE: usize = V_COMMITTEE + HANDOFF_BODY;
/// The digest of the last settled batch, zero before the first.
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
pub const V_LEASE_SLOTS: usize = V_CLAIMED + 8;
/// The last slot of the operator's lease on batch `V_SEQ`.
pub const V_DEADLINE: usize = V_LEASE_SLOTS + 8;
/// Whether a batch was settled after the seated operator's lease on it lapsed.
pub const V_LATE: usize = V_DEADLINE + 8;
pub const V_MIN_BOND: usize = V_LATE + 1;
pub const V_BONDED: usize = V_MIN_BOND + 8;
pub const V_UNBONDING: usize = V_BONDED + 8;
pub const V_UNBOND_WINDOW: usize = V_UNBONDING + 8;
pub const V_RELEASE_SLOT: usize = V_UNBOND_WINDOW + 8;
/// The digest of the execution circuit's key and the security tier its proofs must have. A zero digest:
/// the vault asks for none.
pub const V_EXECUTION: usize = V_RELEASE_SLOT + 8;
pub const V_EXECUTION_TIER: usize = V_EXECUTION + 32;
pub const VAULT_LEN: usize = V_EXECUTION_TIER + 1;

// A deposit's record, at `[DEPOSIT_SEED, vault, index]`.
pub const D_INDEX: usize = 8;
pub const D_AMOUNT: usize = 16;
pub const D_TO: usize = 24;
/// The chain and the sum with this deposit.
pub const D_CHAIN: usize = D_TO + 50;
pub const D_SUM: usize = D_CHAIN + 32;
pub const DEPOSIT_LEN: usize = D_SUM + 8;

// A settled batch, at `[BATCH_SEED, vault, seq]`.
pub const B_DIGEST: usize = 8;
pub const B_EXITS: usize = B_DIGEST + 32;
pub const B_ZODA: usize = B_EXITS + 32;
/// One bit an exit claimed.
pub const B_CLAIMED: usize = B_ZODA + 144;
pub const BATCH_LEN: usize = B_CLAIMED + MAX_EXITS / 8;

pub const EXIT_DEPTH: usize = 8;
pub const MAX_EXITS: usize = 1 << EXIT_DEPTH;
/// The certificate counts members in one word.
pub const MAX_MEMBERS: usize = 64;

/// `OPEN` data after the opcode: namespace, mint, genesis state, committee body, lease slots,
/// unbonding window, least bond, the execution circuit's key digest and tier.
pub const OPEN_DATA: usize = 32 + 32 + 50 + HANDOFF_BODY + 24 + 33;

fn put<const N: usize>(out: &mut [u8], at: &mut usize, bytes: [u8; N]) {
    out[*at..*at + N].copy_from_slice(&bytes);
    *at += N;
}

fn get<const N: usize>(b: &[u8], at: &mut usize) -> [u8; N] {
    let v = b[*at..*at + N].try_into().expect("N bytes");
    *at += N;
    v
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

pub const HEADER_BYTES: usize = 32 + 8 + 8 + 50 + 50 + 144 + 8 + 32 + 32 + 8;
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
        }
    }

    pub fn digest(&self, h: &impl Keccak256Oracle) -> Digest {
        h.keccak256_slices(&[b"SSQHEAD1", &self.to_bytes()])
    }
}

/// What a proof of a batch's execution states, as the first four words of its circuit: that the instance
/// goes from one state to the other, taking the deposits after the first `taken`, whose chain was `chain`,
/// and paying the exits.
pub fn execution_words(h: &impl Keccak256Oracle, batch: &Header, taken: u64, chain: &Digest) -> [u64; 4] {
    let mut counts = [0; 24];
    for (c, n) in counts.chunks_exact_mut(8).zip([taken, batch.inbox, batch.exits_total]) {
        c.copy_from_slice(&n.to_le_bytes());
    }
    // The chain's hash takes eight pieces at most.
    let d = h.keccak256_slices(&[
        b"SSQEXEC1",
        &batch.instance,
        &batch.prev_state,
        &batch.post_state,
        &counts,
        chain,
        &batch.inbox_chain,
        &batch.exits_root,
    ]);
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The statements' root of a verified proof whose only statement is `words` as circuit words `0..4`
/// (`prover::encode_batched_statements` of one statement).
pub fn execution_root(h: &impl Keccak256Oracle, words: &[u64; 4]) -> Digest {
    let mut io = [0; 42];
    io[0] = 4;
    for (i, (slot, w)) in io[2..].chunks_exact_mut(10).zip(words).enumerate() {
        slot[0] = i as u8;
        slot[2..].copy_from_slice(&w.to_le_bytes());
    }
    h.keccak256_slices(&[&1u16.to_le_bytes(), &h.keccak256(&io)])
}

/// What a member signs of a batch.
pub fn cert_message(batch: &Digest) -> [u8; CERT_BYTES] {
    let mut m = [0; CERT_BYTES];
    m[..8].copy_from_slice(CERT_TAG);
    m[8..].copy_from_slice(batch);
    m
}

/// The deposit chain with one more deposit.
pub fn deposit_link(h: &impl Keccak256Oracle, chain: &Digest, index: u64, amount: u64, to: &Digest50) -> Digest {
    h.keccak256_slices(&[b"SSQDLNK1", chain, &index.to_le_bytes(), &amount.to_le_bytes(), to])
}

pub fn exit_leaf(h: &impl Keccak256Oracle, instance: &[u8; 32], seq: u64, index: u32, recipient: &[u8; 32], amount: u64) -> Digest {
    h.keccak256_slices(&[b"SSQEXIT1", instance, &seq.to_le_bytes(), &index.to_le_bytes(), recipient, &amount.to_le_bytes()])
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

// --- The operator ---

pub const PRECONF_TAG: &[u8; 8] = b"SSQPREC1";
pub const PRECONF_BYTES: usize = 80;

/// The operator's promise of the batch digest at a sequence number (Lean `Preconf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Preconf {
    pub instance: [u8; 32],
    pub seq: u64,
    pub digest: Digest,
}

impl Preconf {
    pub fn to_bytes(&self) -> [u8; PRECONF_BYTES] {
        let mut m = [0; PRECONF_BYTES];
        m[..8].copy_from_slice(PRECONF_TAG);
        m[8..40].copy_from_slice(&self.instance);
        m[40..48].copy_from_slice(&self.seq.to_le_bytes());
        m[48..].copy_from_slice(&self.digest);
        m
    }

    pub fn from_bytes(m: &[u8; PRECONF_BYTES]) -> Option<Self> {
        if m[..8] != PRECONF_TAG[..] {
            return None;
        }
        let mut at = 8;
        Some(Preconf { instance: get(m, &mut at), seq: u64::from_le_bytes(get(m, &mut at)), digest: get(m, &mut at) })
    }

    /// Two promises that cannot both be kept (Lean `judge`, `.equivocation`, the signatures apart).
    pub fn conflicts(&self, other: &Preconf) -> bool {
        self.instance == other.instance && self.seq == other.seq && self.digest != other.digest
    }
}

/// Lean `lapsed`: the deadline passed with no settlement by then.
pub fn lapsed(deadline: Option<u64>, settled_at: Option<u64>, now: u64) -> bool {
    deadline.is_some_and(|d| d < now && settled_at.is_none_or(|s| d < s))
}

/// Lean `mayProve`: the lease holder, and anyone once the lease lapsed. With no operator seated
/// there is no lease.
pub fn may_prove(holder: Option<&[u8; 32]>, prover: &[u8; 32], lapsed: bool) -> bool {
    lapsed || holder.is_none_or(|h| h == prover)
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
        };
        assert_eq!(Header::from_bytes(&h.to_bytes()), h);
        let p = Preconf { instance: [1; 32], seq: 9, digest: [2; 32] };
        assert_eq!(Preconf::from_bytes(&p.to_bytes()), Some(p));
        assert!(p.conflicts(&Preconf { digest: [3; 32], ..p }));
        assert!(!p.conflicts(&p) && !p.conflicts(&Preconf { seq: 10, digest: [3; 32], ..p }));
        for s in [0, 9, 10, 99, 100, u64::MAX] {
            let (burn, bounty) = burn_and_bounty(s);
            assert!(burn + bounty == s && 9 * s as u128 <= 10 * burn as u128);
        }
        assert!(lapsed(Some(5), None, 6) && !lapsed(Some(5), None, 5) && !lapsed(Some(5), Some(5), 9) && lapsed(Some(5), Some(6), 9));
        assert!(!lapsed(None, None, 9));
        let mut leaf = exit_leaf(&H, &[1; 32], 0, 5, &[2; 32], 7);
        let path = [[0; 32]; EXIT_DEPTH];
        let root = exit_root_of_path(&H, leaf, 5, &path);
        leaf[0] ^= 1;
        assert_ne!(root, exit_root_of_path(&H, leaf, 5, &path));
    }
}
