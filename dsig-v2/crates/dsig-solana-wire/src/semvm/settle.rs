// SPDX-License-Identifier: AGPL-3.0-or-later
//! From a proof that is checked to a batch a vault settles.
//!
//! A proof says that some actions of an instance take the ledger under one root to the ledger under another, and names what
//! they took in and paid by two digests. The deposits and exits behind those digests are given here, in order; their chains must be
//! the digests, and what the vault compares with a batch's header is made of the same ones: its chain of deposits, and the tree of exits.
//!
//! A vault that settles by proof is opened with a [`name`]: the instance, and the keys whose checks count.
//!
//! A proof also names what it does not check, by the digest of the claims. L1 takes nobody's word for them: a batch that leaves any
//! settles only beside an account in which this program established the same claims, in the same order ([`crate::claim_run`]).

use super::machine::{CHECK_MAGIC, Refused, SETTLED, STATEMENT_WORDS, c, bytes};
use crate::bridge_vault::{EXIT_DEPTH, deposit_link, exit_leaf};
use crate::claim_run::{Head, of_the_queue, shows};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::{BACK, CALL, Crossing, Dg, Frontier, LIMIT, ZERO, chain_from, push_exit, root_of_exits, wide};

/// Lean `inBlocks` and `outBlocks`.
pub const DEPOSIT: u8 = 1;
pub const EXIT: u8 = 2;
/// Bytes of one of either ([`Crossing`]): to whom, lamports, the kind, the data.
pub const FLOW: usize = 80;
/// Words after the statement's.
pub const WORDS: usize = 20 + 4 * (EXIT_DEPTH + 1) + 6;
const TAG: &[u8; 8] = b"SSQKEYS1";
/// Keys a vault may name.
pub const MAX_KEYS: usize = 16;

/// The name of the batches of `instance` proved under one of `keys` (32 bytes each).
pub fn name(h: &impl Keccak256Oracle, instance: &Dg, keys: &[u8]) -> Digest {
    h.keccak256_slices(&[TAG, bytes(instance), keys])
}

/// The statement and what is told of it, in the words of a check past its first [`c::LEN`].
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Batch {
    // The statement: entry, two arguments, the limit; the root before; two words; the outcome; the root after; the instance; how many
    // actions; the digests of the claims, the deposits and the exits.
    _entry: [u64; 4],
    pub pre: Dg,
    _run: [u64; 3],
    pub post: Dg,
    pub instance: Dg,
    pub acts: u64,
    pub claims: Dg,
    deposits: Dg,
    exits: Dg,
    // What is told.
    pub vault: Dg,
    pub seq: u64,
    pub inbox: u64,
    pub inbox_chain: Dg,
    told: [Dg; 2],
    n: u64,
    pub exits_total: u64,
    frontier: [Dg; EXIT_DEPTH + 1],
    begun: u64,
    /// The actions that its entries come to (Lean `owes`), and the kind of the last one told. An exit that gives a call back is told right after its entry; one
    /// told at another time makes this [`NOT_TOLD`].
    owes: u64,
    last: u64,
    /// Whether it is a batch of entries alone ([`Self::is_of_entries`]), once it is settled.
    pub entries: u64,
    _pad: [u64; 2],
}

const NOT_TOLD: u64 = u64::MAX;

const _: () = assert!(size_of::<Batch>() == 8 * (STATEMENT_WORDS + WORDS) && STATEMENT_WORDS == 32);

/// The batch of a check whose words are `w`.
pub fn batch(w: &mut [u64]) -> Option<&mut Batch> {
    let w = w.get_mut(c::LEN..c::LEN + STATEMENT_WORDS + WORDS)?;
    // SAFETY: `repr(C)` of words and arrays of words alone, of this many.
    Some(unsafe { &mut *w.as_mut_ptr().cast() })
}

/// Read-only view of a check's batch statement (available once `CHECK_CRANK` reaches `DONE`).
pub fn batch_ref(w: &[u64]) -> Option<&Batch> {
    let w = w.get(c::LEN..c::LEN + STATEMENT_WORDS + WORDS)?;
    // SAFETY: `repr(C)` of words and arrays of words alone, of this many.
    Some(unsafe { &*w.as_ptr().cast() })
}

impl Batch {
    pub fn deposits_digest(&self) -> Dg {
        self.deposits
    }

    pub fn exits_digest(&self) -> Dg {
        self.exits
    }
}

pub fn digest(x: &Dg) -> Digest {
    let mut d = [0; 32];
    d.copy_from_slice(bytes(x));
    d
}

fn words(d: &[u8]) -> Dg {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

impl Batch {
    /// It is to be the batch `seq` of `vault`, whose ledger took in the first `inbox` deposits.
    pub fn begin(&mut self, vault: &Digest, seq: u64, inbox: u64, inbox_chain: &Digest) {
        if self.begun == 0 {
            (self.vault, self.seq, self.inbox, self.inbox_chain, self.begun) = (words(vault), seq, inbox, words(inbox_chain), 1);
        }
    }

    /// How far its flows are told, once it is known which batch it is: the deposits of the vault's queue up to this one, and so many exits.
    pub fn told(&self) -> Option<(u64, u64)> {
        (self.begun == 1).then_some((self.inbox, self.n))
    }

    fn frontier(&self) -> Frontier {
        self.frontier.map(|x| digest(&x))
    }

    /// The next deposits it took in, or exits it paid.
    pub fn flows(&mut self, h: &impl Keccak256Oracle, kind: u8, list: &[u8]) -> Result<(), Refused> {
        if self.begun != 1 || !matches!(kind, DEPOSIT | EXIT) || list.len() % FLOW != 0 {
            return Err(Refused::State);
        }
        let vault = digest(&self.vault);
        let mut frontier = self.frontier();
        for f in list.chunks_exact(FLOW) {
            let word = |at: usize| u64::from_le_bytes(f[at..at + 8].try_into().expect("8 bytes"));
            let x = Crossing { to: words(f), n: word(32), kind: word(40), data: words(&f[48..]) };
            if x.n >= LIMIT {
                return Err(Refused::Flows);
            }
            let told = &mut self.told[usize::from(kind == EXIT)];
            *told = chain_from(*told, &x.blocks(kind as u64));
            if kind == DEPOSIT {
                self.inbox_chain = words(&deposit_link(h, &digest(&self.inbox_chain), self.inbox, x.n, &wide(&x.to), x.kind, &digest(&x.data)));
                self.inbox += 1;
                self.last = x.kind;
                self.owes = self.owes.saturating_add(1 + u64::from(x.kind == CALL));
            } else {
                if x.kind == BACK {
                    let own = x.data == [self.inbox.wrapping_sub(1), 0, 0, 0] && self.owes != NOT_TOLD;
                    self.owes = if own { self.owes - u64::from(self.last == CALL) } else { NOT_TOLD };
                }
                push_exit(h, &mut frontier, &mut self.n, |i| exit_leaf(h, &vault, self.seq, i, &x)).map_err(|_| Refused::Flows)?;
                self.exits_total = self.exits_total.checked_add(x.n).ok_or(Refused::Flows)?;
            }
        }
        self.frontier = frontier.map(|d| words(&d));
        Ok(())
    }

    /// Everything is told, whatever the proof leaves to be claimed `claims` established, and the vault named `is` settles by the key
    /// `key`, one of `keys`.
    pub fn is_whole(&self, h: &impl Keccak256Oracle, is: &[u8], key: &[u64; 4], keys: &[u8], claims: Option<&Head>) -> Result<(), Refused> {
        if self.begun != 1 || self.told != [self.deposits, self.exits] {
            return Err(Refused::Flows);
        }
        if self.claims != ZERO && !claims.is_some_and(|c| shows(c, &self.vault, &self.instance, &self.claims)) {
            return Err(Refused::Claims);
        }
        if keys.len() > 32 * MAX_KEYS || keys.len() % 32 != 0 || !keys.chunks_exact(32).any(|k| k == bytes(key)) || name(h, &self.instance, keys) != is {
            return Err(Refused::Key);
        }
        Ok(())
    }

    /// `SSQULOG1` Keccak chain tip projected from `SSQBDEC1` `s[344..376)` (`bw 0..4`).
    pub fn ulog_chain(&self) -> Dg {
        self._entry
    }

    /// `SSQULOG1` sequence count projected from `SSQBDEC1` `s[376..384)` (`bw 10`).
    pub fn ulog_seq(&self) -> u64 {
        self._run[2]
    }

    /// `CHECK_SETTLE (50)` over a `TAKE_DECIDER (100)` `SSQBDEC1` check (`SolanaLift.Vault.Node.checkSettle`):
    /// verifies `bTold == bDigests` (`[inputs_chain, exits_root]`), `bTotal == bStmtTotal` (`s[304..312]`),
    /// `bCount == bStmtExitsCount` (`lo32(s[296..304])`), `SSQKEYS1` against `v_execution`,
    /// `bRosterOrQax == 0 || bRosterOrQax == v_roster_or_qax`, and `SSQULOG1` `(bUlogChain, bUlogSeq)` binding
    /// against `matched_ulog_chain` (either `vault.vInputsChain` at tip or `SSQULOG1[bUlogSeq - 1].dChain` for prefix).
    /// Returns `Ok(entries_only)`.
    #[allow(clippy::too_many_arguments)]
    pub fn check_decider_settle(
        &self,
        h: &impl Keccak256Oracle,
        v_execution: &[u8; 32],
        v_roster_or_qax: &[u8; 32],
        v_consumed_log_seq: u64,
        v_log_seq: u64,
        matched_ulog_chain: Option<&[u8; 32]>,
        key: &[u64; 4],
        keys: &[u8],
    ) -> Result<bool, Refused> {
        if self.begun != 1
            || self.told != [self.deposits, self.exits]
            || self.exits_total != self._run[0]
            || self.n != self._run[1]
        {
            return Err(Refused::Flows);
        }
        if keys.is_empty()
            || keys.len() > 32 * MAX_KEYS
            || keys.len() % 32 != 0
            || !keys.chunks_exact(32).any(|k| k == bytes(key))
            || name(h, &self.instance, keys) != *v_execution
        {
            return Err(Refused::Key);
        }
        if self.claims != ZERO && bytes(&self.claims) != v_roster_or_qax {
            return Err(Refused::Claims);
        }
        let ulog_seq = self.ulog_seq();
        let ulog_chain = self.ulog_chain();
        if ulog_seq == 0 {
            if ulog_chain != ZERO || matched_ulog_chain.is_some() {
                return Err(Refused::Flows);
            }
        } else {
            if ulog_chain == ZERO
                || ulog_seq < v_consumed_log_seq
                || ulog_seq > v_log_seq
                || matched_ulog_chain.is_none_or(|c| bytes(&ulog_chain) != c)
            {
                return Err(Refused::Flows);
            }
        }
        Ok(self.owes != 0 && self.owes == self.acts && self.claims == ZERO && ulog_seq == 0)
    }

    /// Whether it is of entries of the queue alone, which it took in, one at least: it has as many actions as they come to (Lean `MempoolBook.entries_alone`), and what it leaves
    /// to be claimed is about calls of the queue.
    pub fn is_of_entries(&self, claims: Option<&Head>) -> bool {
        self.owes != 0 && self.acts == self.owes && claims.is_none_or(of_the_queue)
    }

    pub fn exits_root(&self, h: &impl Keccak256Oracle) -> Digest {
        root_of_exits(h, &self.frontier(), self.n as usize)
    }

    /// Pinned active stake-roster / `QAxCert` root (`words[20..24]` of the 32-word root statement; replaces L1 claims crank).
    pub fn roster_or_qax_root(&self) -> Dg {
        self.claims
    }

    /// Extract the 5-digest [`crate::bridge_vault::RootPublicFrame`] from this batch check.
    pub fn root_public_frame(&self) -> crate::bridge_vault::RootPublicFrame {
        let (exits_total, exits_count) = if self.begun == 1 {
            (self.exits_total, self.n)
        } else {
            (self._run[0], self._run[1])
        };
        crate::bridge_vault::RootPublicFrame {
            pre_root: self.pre,
            post_root: self.post,
            inputs_chain: self.deposits,
            exits_root: self.exits,
            exits_total,
            exits_count,
            roster_or_qax_root: self.claims,
        }
    }
}

/// The batch of a check a vault may settle. The program has accounts that are no checks, and in some of them, as in that of a last proof
/// ([`super::last_proof`]), the bytes are whatever its payer wrote.
pub fn settled(w: &[u64]) -> Option<&Batch> {
    (w.get(c::MAGIC) == Some(&CHECK_MAGIC) && w.get(c::PHASE) == Some(&SETTLED)).then_some(())?;
    let w = w.get(c::LEN..c::LEN + STATEMENT_WORDS + WORDS)?;
    // SAFETY: as in `batch`.
    Some(unsafe { &*w.as_ptr().cast() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bridge_vault::{RootPublicFrame, anchor_log_link, told_exits_chain, told_inputs_chain, ulog_evidence};
    use crate::keccak::HostKeccak256 as H;
    use crate::semvm::last_proof::{CHECK_WORDS, CHECKED, S_NAME, S_OPENER, S_STATEMENT, S_WORK, WORDS as LAST_WORDS, decider_key, key as last_key, take, take_decider};

    #[test]
    fn only_a_check_is_settled() {
        let mut w = [0; c::LEN + STATEMENT_WORDS + WORDS];
        (w[c::MAGIC], w[c::PHASE]) = (CHECK_MAGIC, SETTLED);
        assert!(settled(&w).is_some());
        // The account of a last proof's statement and proof, in which its payer wrote the rest.
        w[c::MAGIC] = u64::from_le_bytes(*crate::semvm::last_proof::PROOF_MAGIC);
        assert!(crate::semvm::last_proof::P_STATEMENT <= 8 * c::PHASE && settled(&w).is_none());
    }

    #[test]
    fn is_whole_refuses_unpinned_key_or_wrong_key_list_and_accepts_exact() {
        let instance: Dg = [21, 22, 23, 24];
        let vault = [0x55u8; 32];
        let payer = [0x44u8; 32];
        let prog = [0x33u8; 32];
        let good_circuit = [0x5Cu8; 32];
        let other_circuit = [0x5Du8; 32];
        let pinned_other = [0x44u8; 32];

        let e0 = Crossing::value([0xA1, 0xA2, 0xA3, 0xA4], 500);
        let x0 = Crossing::value([0xB1, 0xB2, 0xB3, 0xB4], 200);
        let mut stmt = [0u64; LAST_WORDS];
        stmt[0..4].copy_from_slice(&[0, 0, 0, 1 << 32]);
        stmt[4..8].copy_from_slice(&[0x5151; 4]);
        stmt[8..11].copy_from_slice(&[7, 1 << 20, 0]);
        stmt[11..15].copy_from_slice(&[0x6161; 4]);
        stmt[15..19].copy_from_slice(&instance);
        stmt[19] = 1;
        stmt[20..24].copy_from_slice(&ZERO);
        stmt[24..28].copy_from_slice(&told_inputs_chain(&[e0]));
        stmt[28..32].copy_from_slice(&told_exits_chain(&[x0]));

        let make_check = |circuit: &[u8; 32]| -> ([u64; CHECK_WORDS], [u64; 4]) {
            let mut s = [0u8; S_WORK];
            s[..8].copy_from_slice(&CHECKED.to_le_bytes());
            s[S_NAME..S_NAME + 32].copy_from_slice(circuit);
            s[S_OPENER..S_STATEMENT].copy_from_slice(&payer);
            s[S_STATEMENT..].copy_from_slice(bytes(&stmt));
            let mut check = [0u64; CHECK_WORDS];
            take(&H, &prog, &s, &payer, &mut check).unwrap();
            let key_words: [u64; 4] = check[c::KEY..c::PHASE].try_into().unwrap();
            let b = batch(&mut check).unwrap();
            b.begin(&vault, 0, 0, &[0u8; 32]);
            b.flows(&H, DEPOSIT, &e0.to_bytes()).unwrap();
            b.flows(&H, EXIT, &x0.to_bytes()).unwrap();
            (check, key_words)
        };

        let stmt32: &[u64; STATEMENT_WORDS] = stmt[..STATEMENT_WORDS].try_into().unwrap();
        let good_key = last_key(&H, &prog, &good_circuit, stmt32);
        let mut pinned_keys = [0u8; 64];
        pinned_keys[..32].copy_from_slice(&pinned_other);
        pinned_keys[32..].copy_from_slice(&good_key);
        let v_exec = name(&H, &instance, &pinned_keys);

        // Check under an unpinned circuit key with the vault's exact pinned key list (`name == is`, `!any`).
        let (mut other_check, other_key_words) = make_check(&other_circuit);
        let b_other = batch(&mut other_check).unwrap();
        assert_eq!(b_other.is_whole(&H, &v_exec, &other_key_words, &pinned_keys, None), Err(Refused::Key));

        // Check under the pinned key, but given a truncated, reordered, empty, misaligned, or oversized key list (`name != is` / shape).
        let (mut good_check, good_key_words) = make_check(&good_circuit);
        let b_good = batch(&mut good_check).unwrap();
        let mut reordered = [0u8; 64];
        reordered[..32].copy_from_slice(&good_key);
        reordered[32..].copy_from_slice(&pinned_other);
        assert_eq!(b_good.is_whole(&H, &v_exec, &good_key_words, &good_key, None), Err(Refused::Key));
        assert_eq!(b_good.is_whole(&H, &v_exec, &good_key_words, &reordered, None), Err(Refused::Key));
        assert_eq!(b_good.is_whole(&H, &v_exec, &good_key_words, &[], None), Err(Refused::Key));
        assert_eq!(b_good.is_whole(&H, &v_exec, &good_key_words, &pinned_keys[..31], None), Err(Refused::Key));
        assert_eq!(b_good.is_whole(&H, &v_exec, &good_key_words, &[0u8; 32 * (MAX_KEYS + 1)], None), Err(Refused::Key));

        // The exact same check unaltered with the vault's pinned key list is accepted.
        assert_eq!(b_good.is_whole(&H, &v_exec, &good_key_words, &pinned_keys, None), Ok(()));
    }

    #[test]
    fn decider_settle_refuses_wrong_roster_or_qax_root_and_accepts_exact() {
        let decider_prog = [0xABu8; 32];
        let decider_key_id = [0xCDu8; 32];
        let opener = [0xEFu8; 32];
        let vault = [0x55u8; 32];
        let instance: Dg = [60, 61, 62, 63];
        let mut instance_bytes = [0u8; 32];
        instance_bytes.copy_from_slice(bytes(&instance));

        let e0 = Crossing::value([0xA1, 0xA2, 0xA3, 0xA4], 250);
        let x0 = Crossing::value([0xB1, 0xB2, 0xB3, 0xB4], 200);
        let ulog_0 = anchor_log_link(&H, &[0u8; 32], 0, &[1u8; 32], &[2u8; 32]);
        let qax_bytes = [0x77u8; 32];
        let qax_words: Dg = words(&qax_bytes);

        let expected_vk = decider_key(&H, &decider_prog, &decider_key_id, &instance_bytes);
        let mut pinned_keys = [0u8; 64];
        pinned_keys[..32].copy_from_slice(&[0x44u8; 32]);
        pinned_keys[32..].copy_from_slice(&expected_vk);
        let v_exec = name(&H, &instance, &pinned_keys);
        assert_eq!(v_exec, H.keccak256_slices(&[b"SSQKEYS1", bytes(&instance), &pinned_keys]));

        let build = |roster_or_qax_root: Dg, evidence: [u64; 6]| -> ([u64; CHECK_WORDS], [u64; 4]) {
            let frame = RootPublicFrame {
                pre_root: [10, 11, 12, 13],
                post_root: [20, 21, 22, 23],
                inputs_chain: told_inputs_chain(&[e0]),
                exits_root: told_exits_chain(&[x0]),
                exits_total: 200,
                exits_count: 1,
                roster_or_qax_root,
            };
            let mut s = [0u8; S_WORK];
            s[..8].copy_from_slice(&CHECKED.to_le_bytes());
            s[S_NAME..S_NAME + 32].copy_from_slice(&decider_key_id);
            s[S_OPENER..S_STATEMENT].copy_from_slice(&opener);
            s[S_STATEMENT..S_STATEMENT + 256].copy_from_slice(bytes(&frame.to_decider_words(instance, 1, evidence)));
            assert_eq!(&s[312..344], bytes(&roster_or_qax_root));
            let mut check = [0u64; CHECK_WORDS];
            take_decider(&H, &decider_prog, &s, &opener, &mut check).unwrap();
            let vk_words: [u64; 4] = check[c::KEY..c::PHASE].try_into().unwrap();
            let b = batch(&mut check).unwrap();
            b.begin(&vault, 0, 0, &[0u8; 32]);
            b.flows(&H, DEPOSIT, &e0.to_bytes()).unwrap();
            b.flows(&H, EXIT, &x0.to_bytes()).unwrap();
            (check, vk_words)
        };

        let (mut check, vk_words) = build(qax_words, ulog_evidence(&ulog_0, 1));
        let b = batch(&mut check).unwrap();

        // Any mismatch against the vault's roster/QAx root (each word, or zero) is refused with `Claims`.
        for off in [0usize, 8, 16, 24, 31] {
            let mut bad_qax = qax_bytes;
            bad_qax[off] ^= 1;
            assert_eq!(
                b.check_decider_settle(&H, &v_exec, &bad_qax, 0, 1, Some(&ulog_0), &vk_words, &pinned_keys),
                Err(Refused::Claims),
                "flipped byte {off}"
            );
        }
        assert_eq!(
            b.check_decider_settle(&H, &v_exec, &[0u8; 32], 0, 1, Some(&ulog_0), &vk_words, &pinned_keys),
            Err(Refused::Claims)
        );

        // Unpinned verifying key (even with exact `pinned_keys`), wrong key order, misaligned, or oversized list is refused with `Key`.
        let unpinned_key = [0x99u64; 4];
        let mut reordered = [0u8; 64];
        reordered[..32].copy_from_slice(&expected_vk);
        reordered[32..].copy_from_slice(&[0x44u8; 32]);
        assert_eq!(
            b.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &unpinned_key, &pinned_keys),
            Err(Refused::Key)
        );
        assert_eq!(
            b.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &vk_words, &reordered),
            Err(Refused::Key)
        );
        assert_eq!(
            b.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &vk_words, &pinned_keys[..31]),
            Err(Refused::Key)
        );
        assert_eq!(
            b.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &vk_words, &[0u8; 32 * (MAX_KEYS + 1)]),
            Err(Refused::Key)
        );

        // The exact same check unaltered with the vault's matching roster/QAx root is accepted.
        assert_eq!(
            b.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &vk_words, &pinned_keys),
            Ok(false)
        );

        // Isolating `self.claims == ZERO` with the exact same ULog evidence: nonzero `v_roster_or_qax` is accepted (`Ok(false)`),
        // while key/ULog mismatches are still refused; and pure crossing (`ulog_seq == 0`) returns `Ok(true)`.
        let (mut zero_ulog_check, zero_ulog_vk) = build(ZERO, ulog_evidence(&ulog_0, 1));
        let b_zero_ulog = batch(&mut zero_ulog_check).unwrap();
        assert_eq!(
            b_zero_ulog.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &zero_ulog_vk, &pinned_keys),
            Ok(false)
        );
        assert_eq!(
            b_zero_ulog.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, Some(&ulog_0), &unpinned_key, &pinned_keys),
            Err(Refused::Key)
        );
        assert_eq!(
            b_zero_ulog.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, None, &zero_ulog_vk, &pinned_keys),
            Err(Refused::Flows)
        );
        let (mut zero_check, zero_vk) = build(ZERO, [0u64; 6]);
        let b_zero = batch(&mut zero_check).unwrap();
        assert_eq!(
            b_zero.check_decider_settle(&H, &v_exec, &qax_bytes, 0, 1, None, &zero_vk, &pinned_keys),
            Ok(true)
        );
    }
}
