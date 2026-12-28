// SPDX-License-Identifier: AGPL-3.0-or-later
//! The collection change of a shared directory account, under the guest
//! request checked by the receiver. Only the public record and tree paths
//! go on the tape. These books cannot stand in for the hiding proof.
//! Their four arguments vary per action and are not a ledger key.

use super::super::{FUEL, Root, chain, short};
use crate::sem_vm::{SemExecution, SemOutcome, SemVmProgram, StateAbi};
use crate::solana_squared::collection::{
    CollectionKey, CollectionLeg, CollectionMove, DEPTH, STUDIO, State, mint_binding, minted, move_binding, moved,
};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{digest50_framed, digest50_to_words};
use std::sync::OnceLock;

/// Roots a mint or handover must preserve, in directory frame order.
#[derive(Clone, Copy, Debug)]
pub struct Beside {
    pub directory: Root,
    pub doors: Root,
    pub config: Root,
}

impl Beside {
    pub fn commitment(self, studio: &State) -> Root {
        chain(&[self.directory, short(&studio.commitment()), self.doors, self.config])
    }
}

fn book(mint: bool) -> &'static SemVmProgram {
    static BOOKS: [OnceLock<SemVmProgram>; 2] = [const { OnceLock::new() }; 2];
    BOOKS[usize::from(mint)].get_or_init(|| {
        let bytes: &[u8] = if mint {
            include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/studio_mint.semstate")
        } else {
            include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/studio_move.semstate")
        };
        let program = SemVmProgram::from_lean_state_book_bytes(bytes).expect("Studio book");
        assert_eq!(program.state_abi(), Some(StateAbi { nargs: 4, nouts: 3 }));
        program
    })
}

/// A checked guest request and the witness of its collection update.
pub struct Update {
    mint: bool,
    before: Root,
    after: Root,
    studio: Root,
    request: Root,
    tape: Vec<u64>,
}

impl Update {
    /// The Studio handover signs the zero payment transaction. A sale
    /// through a separate collection account has a different binding.
    pub fn checked(inst: &Root, beside: Beside, leg: &CollectionLeg, profile: BinZkProfile) -> Result<Self, String> {
        if leg.key != CollectionKey::new(STUDIO) {
            return Err("not this ledger's Studio".into());
        }
        let account = oblivious_naming::kept::studio(&super::super::wide(inst)[..32].try_into().unwrap());
        let tx = [0; 50];
        let state = leg.check(&account, &tx, profile)?;
        let key = leg.key.digest();
        let mint = matches!(leg.action, CollectionMove::Mint(_));
        let mut tape = Vec::with_capacity(if mint { 1088 } else { 436 });
        tape.extend([beside.directory, beside.doors, beside.config].into_iter().flatten());
        for d in [&key, &account, &leg.before.processes, &leg.before.pieces] {
            tape.extend(digest50_to_words(d));
        }
        let (record, envelope, path, program, io, binding) = match &leg.action {
            CollectionMove::Mint(m) => {
                let p = &m.piece;
                let (r, _) = minted(p.kind, &p.written, p.shown, p.holder);
                let b = mint_binding(&leg.key, &account, &r, &p.envelope);
                (r, &p.envelope, &m.path, u64::from(p.kind), p.written.to_vec(), b)
            }
            CollectionMove::Transfer(t) => {
                let p = &t.piece;
                let r = moved(&p.before, p.holder)?;
                let b = move_binding(&leg.key, &account, &tx, p.number, [&p.before, &r], &p.envelope);
                (r, &p.envelope, &t.path, 3, p.public_words().into_iter().flat_map(u64::to_le_bytes).collect(), b)
            }
        };
        let request = short(&digest50_framed(b"solana-squared.studio.request/v1", &[&program.to_le_bytes(), &key, &account, &io, &binding]));
        tape.extend([leg.before.count, u64::from(record.kind), u64::from(record.shown)]);
        for d in [&record.art, &record.traits, &record.cipher, &record.content, &record.holder] {
            tape.extend(digest50_to_words(d));
        }
        let mut bytes = Vec::new();
        envelope.write(&mut bytes);
        tape.extend(bytes.as_chunks::<8>().0.iter().map(|b| u64::from_le_bytes(*b)));
        tape.extend(path.iter().flat_map(digest50_to_words));
        match &leg.action {
            CollectionMove::Mint(m) => {
                let [head, tail] = m.process.updates.as_slice() else { return Err("expected a single gap split".into()) };
                if head.siblings.len() != DEPTH || tail.siblings.len() != DEPTH {
                    return Err("Studio gap path depth".into());
                }
                tape.extend(digest50_to_words(&m.piece.process()));
                tape.push(head.idx);
                for d in [&head.old_leaf.lo, &head.old_leaf.hi].into_iter().chain(&head.siblings).chain(&tail.siblings) {
                    tape.extend(digest50_to_words(d));
                }
                tape.extend_from_slice(&m.piece.canvas[..]);
                // The bound mint checks two climbs per update with identical
                // siblings. These are advice, including the intermediate root
                // shared by the head and tail of the gap split.
                tape.push(0);
                for d in [&head.new_root, &tail.new_root, &state.pieces] {
                    tape.extend(digest50_to_words(d));
                }
            }
            CollectionMove::Transfer(t) => {
                tape.push(t.piece.number);
                tape.extend(digest50_to_words(&t.piece.before.holder));
                tape.push(t.piece.before.moves);
                tape.extend(crate::solana_squared::collection::words4(&t.piece.recipient));
            }
        }
        tape.resize(tape.len().next_multiple_of(4), 0);
        Ok(Self { mint, before: beside.commitment(&leg.before), after: beside.commitment(&state), studio: short(&state.commitment()), request, tape })
    }

    pub(super) fn into_parts(self) -> (bool, Root, Root, Vec<u64>) {
        (self.mint, self.studio, self.request, self.tape)
    }

    /// Check all rows again under the typed request and compare both
    /// commitments. No tape is accepted as a guest verification result.
    pub fn run(&self) -> Result<SemExecution, String> {
        let exec = book(self.mint).execute_with_args(0, 0, 0, &self.request, FUEL, self.before, self.tape.clone())
            .map_err(|e| format!("Studio update: {e:?}"))?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after || s.outs != [0; 3] {
            return Err(format!("Studio {} disagrees with the collection ({:?}, {} frame hashes)",
                if self.mint { "mint" } else { "handover" }, s.outcome, exec.hash_ops.len()));
        }
        Ok(exec)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::collection::{Book, Secret};
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;

    #[test]
    fn studio_checks_both_trees_and_the_guest_request() {
        let inst = [17; 4];
        let beside = Beside { directory: [19; 4], doors: [21; 4], config: [23; 4] };
        let account = oblivious_naming::kept::studio(&super::super::super::wide(&inst)[..32].try_into().unwrap());
        let profile = BinZkProfile::Everyday80;
        let sk = [4; 32];
        let pk = pool5_pk_prf(&sk);
        let wallet = Wallet::from_seed(&[5; 32], &pk);
        let to = wallet.address(&wallet.index(&[6; 8]));
        let mut studio = Book::new(CollectionKey::new(STUDIO));
        let take = |studio: &mut Book, mut leg: CollectionLeg, changes: &[usize]| {
            let mut u = Update::checked(&inst, beside, &leg, profile).unwrap();
            assert_eq!(u.before, beside.commitment(&studio.state()));
            let exec = u.run().unwrap();
            studio.take(&account, &[0; 50], &leg, profile).unwrap();
            assert_eq!(exec.statement.settled_root, beside.commitment(&studio.state()));
            // Prove a private mint and a handover. Changing the public
            // guest request after proving must invalidate each proof.
            if !u.mint || leg.before.count == 0 {
                use crate::sem_vm::SemTileCounts;
                use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof};
                let mut room = SemTileCounts::of(&exec);
                room.arena_words = room.arena_words.max(4096);
                let mut proof = LastWireProof::of(book(u.mint), exec, LastOpening::ROOM, &room, [97; 32]).unwrap();
                proof.verify().unwrap();
                proof.statement.args[0] ^= 1;
                assert!(proof.verify().is_err());
            }
            for &i in changes {
                u.tape[i] ^= 1;
                assert!(u.run().is_err(), "word {i}");
                u.tape[i] ^= 1;
            }
            u.request[0] ^= 1;
            assert!(u.run().is_err());
            match &mut leg.action {
                CollectionMove::Mint(m) => m.piece.envelope.body[0] ^= 1,
                CollectionMove::Transfer(t) => t.piece.envelope.body[0] ^= 1,
            }
            assert!(Update::checked(&inst, beside, &leg, profile).is_err());
        };
        for i in 0..2 {
            let secret = Secret { seed: [1, 2, 3, 4 + i], settings: 19 };
            let leg = studio.mint(&account, 1, &secret, i == 1, &to, profile, &[10+i as u8; 32], [20+i as u8; 32]).unwrap();
            take(&mut studio, leg, &[0, 4, 8, 12, 19, 40, 42, 71, 276, 285, 425, 432, 440, 447, 587, 727]);
        }
        let held = studio.envelopes[1].open(&wallet, &pk, &studio.records[1]).unwrap();
        let leg = studio.transfer(&account, &[0; 50], 1, &held, &sk, &to, profile, &[12; 32], [22; 32]).unwrap();
        take(&mut studio, leg, &[0, 4, 8, 43, 71, 78, 285, 425, 426, 433, 434, 437]);
    }
}
