// SPDX-License-Identifier: AGPL-3.0-or-later
//! Advice for the separate answered custody entries. The account, its path,
//! and the balance all come from the ledger. The directory supplies only the
//! preimages of the state commitment. No change to the registered book.

use super::*;
use crate::solana_squared::oblivious_directory_account::Directory;
use crate::solana_squared::step::{closing::directory::{DirectoryMeta, Frame}, short};

fn address() -> Root {
    key(&oblivious_naming::ledger::ACCOUNT)
}

/// Lean `Record.answerBlocks`. Only invoked on records for the directory.
pub fn advance(mut root: Root, records: &[InboxRecordV3]) -> Root {
    for r in records.iter().filter(|r| key(&r.l2_recipient) == address()) {
        root = chain_from(root, &[
            key(&r.mint), key(&r.refund_to), key(&r.payload_hash),
            [r.seq, r.posted_slot, r.amount, InboxRecordV3::kind_and_decimals_u64(r.kind, r.decimals)],
        ]);
    }
    root
}

/// The directory side of an account opening. The ledger and the book check
/// the commitment independently, including the studio, doors and config.
#[derive(Clone, Copy)]
pub struct DirectoryOpening<'a> {
    pub directory: &'a Directory,
    pub meta: DirectoryMeta,
    pub frame: Frame,
}

impl DirectoryOpening<'_> {
    fn append(self, ledger: &Ledger, arena: &mut Vec<u64>) -> Result<u64, StepError> {
        let dir = address();
        let account = ledger.get(&dir).filter(|a| a.as_vk().is_some()).ok_or(StepError::Shape("missing directory account"))?;
        let [_, vk, mode, floor, commitment, port] = record(&dir, account).ok_or(StepError::Refused)?;
        let bytes = short(&self.directory.commitment());
        if self.frame.directory != h(bytes, self.meta.commitment()) || self.frame.commitment() != commitment {
            return Err(StepError::Shape("directory frame does not open the account"));
        }
        arena.resize(arena.len().next_multiple_of(4), 0);
        let start = (arena.len() / 2) as u64;
        arena.extend([
            ledger.acc.root(), ledger.done.root(), ledger.registry.root(),
            [ledger.fees, ledger.inbox, 0, 0], [ledger.vault, ledger.slot, ledger.bond_pool, 0],
            vk, mode, floor, port, bytes, self.frame.studio, self.frame.doors, self.frame.config,
        ].as_flattened());
        arena.extend(self.meta.blocks().as_flattened());
        // At +42 a pointer to the first digit. Each digit has two cells
        // followed by its 32 siblings, low level first. All hash pointers
        // are even cell indices including the first sibling of a nested key.
        arena.extend([start + 44, 0, 0, 0]);
        let way = ledger.acc.way(&dir);
        for (i, siblings) in way.trees.iter().enumerate() {
            let first = (arena.len() / 2) as u64 + 2;
            let more = i + 1 < way.trees.len();
            let next = if more { first + 2 * siblings.len() as u64 } else { 0 };
            arena.extend([first, u64::from(more), next, 0]);
            arena.extend(siblings.as_flattened());
        }
        Ok(start)
    }
}

/// Append at the two reserved words in either settlement header. All other
/// tape pointers stay in place. The span writer reserves names + 21 and
/// the closed writer reserves names + 19.
pub fn append_openings(
    arena: &mut Vec<u64>, cell: usize,
    pre: (&Ledger, DirectoryOpening<'_>), post: (&Ledger, DirectoryOpening<'_>),
) -> Result<(), StepError> {
    let at = cell.checked_mul(2).ok_or(StepError::Refused)?;
    if arena.get(at..).and_then(|tail| tail.first_chunk::<2>()) != Some(&[0, 0]) {
        return Err(StepError::Shape("no cell reserved for the directory openings"));
    }
    let len = arena.len();
    let result = (|| {
        let before = pre.1.append(pre.0, arena)?;
        let after = post.1.append(post.0, arena)?;
        arena[at..at + 2].copy_from_slice(&[before, after]);
        Ok(())
    })();
    if result.is_err() {
        arena.truncate(len);
    }
    result
}

impl Custody {
    /// Provide both authenticated openings to the candidate entry. An
    /// omitted answer is deliberately left for the VM comparison to reject.
    pub fn answered_arena(
        &self, pre: &Ledger, before: DirectoryOpening<'_>, after: DirectoryOpening<'_>,
    ) -> Result<Vec<u64>, StepError> {
        if pre.root() != self.closed.batch.pre {
            return Err(StepError::Shape("directory opening for a different ledger"));
        }
        let mut arena = self.arena();
        let cell = arena[NAMES_AT] as usize + 19;
        if cell + 1 != arena[CLAIMS_AT] as usize {
            return Err(StepError::Shape("unexpected claims tape offset"));
        }
        append_openings(&mut arena, cell, (pre, before), (self.ledger(), after))?;
        Ok(arena)
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::solana_squared::step::account;
    use crate::solana_squared::oblivious_directory_account::FORCE_WINDOW;

    const BOOK: &[u8] = include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_custody_answered.semstate");

    pub(in crate::solana_squared::step::closed::custody) fn run(c: &Custody, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        static PROGRAM: OnceLock<SemVmProgram> = OnceLock::new();
        let book = PROGRAM.get_or_init(|| SemVmProgram::from_lean_state_book_bytes(BOOK).unwrap());
        Custody::check_statement(book, &c.statement(), arena)
    }

    /// Exercise the settlement rule independently of the child using a
    /// fixture account whose transition we sign. The registered directory
    /// instead requires a bound proof. No signature substitutes for it there.
    #[test]
    fn the_settlement_walk_binds_both_roots_and_refuses_omission() {
        let dir = address();
        let vault = [0x72; 32];
        let names = opening(&vault, [0x13; 50]);
        let signer = Keys::new([0x35; 32]);
        let directory = Directory::genesis([4; 50], FORCE_WINDOW);
        let at = |count, root| {
            let meta = DirectoryMeta::of_directory(&directory, count, root, ZERO);
            let frame = Frame {
                directory: Frame::directory_leaf(&directory, meta.commitment()),
                studio: [2; 4], doors: [3; 4], config: [4; 4],
            };
            DirectoryOpening { directory: &directory, meta, frame }
        };
        let before = at(0, ZERO);
        let ledger = Ledger::genesis(vec![(dir, account(&signer.vk(), &before.frame.commitment()))], &[]).unwrap();
        let record = |seq, to: Root| InboxRecordV3 {
            seq, posted_slot: 10, mint: [0; 32], amount: 0, refund_to: [7; 32], l2_recipient: bytes(&to),
            kind: 3, decimals: 0, payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[seq as u8; 3]), chain: [0; 32],
        };
        let records = vec![record(0, dir), record(1, [29; 4]), record(2, dir)];
        let after = at(1, advance(ZERO, &records));
        let batch = |answer: Option<DirectoryOpening<'_>>, tick: bool| {
            let mut b = Batch::new(names.instance(), &ledger);
            for r in &records {
                b.deposit_back(key(&r.l2_recipient), r.amount, key(&r.refund_to)).unwrap();
            }
            if tick { b.tick(); }
            if let Some(answer) = answer {
                let salt = [19; 4];
                let tx = tx_of(&salt, &[], [dir].into_iter());
                let commitment = answer.frame.commitment();
                let moves = Moves::lamports(0);
                let sig = signer.sign(0, &b.leg_digest(&tx, &dir, &commitment, &moves).unwrap()).unwrap();
                let leg = StepLeg { key: dir, commitment, moves, auth: Auth::Signed(sig) };
                b.transaction(&Transaction { salt, legs: vec![leg], ..Transaction::default() }).unwrap();
            }
            let closed = Closed::new(b, names.clone(), &[]).unwrap();
            Custody::new(closed, vault, records.clone(), [0; 32], 10).unwrap()
        };
        let good = batch(Some(after), false);
        let arena = good.answered_arena(&ledger, before, after).unwrap();
        assert_eq!(good.statement().proved_committee_root, [0; 32]);
        run(&good, arena.clone()).unwrap();
        let cell = 2 * (arena[NAMES_AT] as usize + 19);
        for ptr in [cell, cell + 1] {
            for offset in [0, 5 * 4, 9 * 4, 12 * 4, 18 * 4 + 1, 19 * 4, 92] {
                let mut changed = arena.clone();
                let i = 2 * changed[ptr] as usize + offset;
                changed[i] ^= 1;
                assert!(run(&good, changed).is_err(), "accepted changed word {i}");
            }
        }
        let omitted = batch(None, false);
        omitted.run().unwrap();
        assert!(matches!(run(&omitted, omitted.answered_arena(&ledger, before, before).unwrap()), Err(StepError::Refused)));
        let wrong = at(1, advance(ZERO, &records.iter().rev().cloned().collect::<Vec<_>>()));
        for (end, tick) in [(wrong, false), (at(0, after.meta.mail_root), false), (after, true)] {
            let c = batch(Some(end), tick);
            assert!(matches!(run(&c, c.answered_arena(&ledger, before, end).unwrap()), Err(StepError::Refused)));
        }
    }
}
