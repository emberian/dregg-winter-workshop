// SPDX-License-Identifier: AGPL-3.0-or-later
//! The witness of Lean's ReverseOrderLeg. A receipt is relative to an
//! authenticated block. Its public argument must come from the receiver's
//! followed chain independently of the proof.
use super::{Descriptor, LastWireProof, Place, ProgramCall, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, SemVmStatement, StateAbi, TableOpening};
use crate::solana_squared::{
    market_evidence::Seen,
    reverse_order::{Move, ReverseLeg, Stage, Terms},
    shielded_note::words,
    step::{
        LIMIT, Moves, Root, ZERO,
        claims::{Claim, key_of},
        h, home_of,
        last_wire::LastOpening,
        tx_of,
    },
};
use dreggference_wire::solana_fill::evidence::state::header;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::ledger_run::Crossing;

pub const NAME: &str = "reverse_order_leg";

/// The order terms stay fixed from funding through settlement. The
/// receiver pins the local descriptor independently of the proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReverseTerms(pub Terms);

impl ReverseTerms {
    pub fn proven_key(&self, shape: Root) -> ProvenKey {
        ProvenKey { terms: self.0.commitment(Stage::Open), shapes: vec![shape], asset: 0 }
    }

    pub fn address(&self, shape: Root) -> Root {
        let key = self.proven_key(shape);
        home_of(&key.bound_vk(), None, &key.terms, 0)
    }
}

/// One public block statement and its private opening. The block never
/// comes from the solver's JSON or the transcript of the prover.
pub struct ReverseOrderLeg {
    place: Place,
    before: Root,
    after: Root,
    moved: i64,
    action: u64,
    refund: Option<(Root, i64)>,
    key: ProvenKey,
    tape: Vec<u64>,
}

fn raw(tape: &mut Vec<u64>, bytes: &[u8]) {
    for chunk in bytes.chunks(8) {
        let mut word = [0; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        tape.push(u64::from_le_bytes(word));
    }
}

fn blob(tape: &mut Vec<u64>, bytes: &[u8]) -> Result<(), String> {
    if bytes.is_empty() || bytes.len() > 4096 {
        return Err("invalid reverse order proof field".into());
    }
    tape.push(bytes.len() as u64);
    raw(tape, bytes);
    Ok(())
}

impl ReverseOrderLeg {
    /// Funding opens the transaction salt of the note payment. Payouts
    /// already carry a salt. The refund's salt is derived in the book.
    pub fn new(shape: Root, leg: &ReverseLeg, place: Place, seen: &Seen, fund_salt: Option<Root>) -> Result<Self, String> {
        let ([before, after], moved) = leg.moves()?;
        if leg.terms.lamports >= LIMIT {
            return Err("reverse order exceeds the ledger limit".into());
        }
        let terms = ReverseTerms(leg.terms);
        let key = terms.proven_key(shape);
        if place.key != terms.address(shape) {
            return Err("different reverse order account".into());
        }
        let mut tape = Vec::new();
        raw(&mut tape, &leg.terms.to_bytes());
        tape.extend(place.outs());
        let mut anchor = ZERO;
        let (action, salt, claimant, proof) = match (&leg.action, fund_salt) {
            (Move::Fund, Some(salt)) => {
                if tx_of(&salt, &[], [leg.terms.notes, place.key].into_iter()) != place.tx {
                    return Err("another reverse order funding transaction".into());
                }
                (0, salt, ZERO, None)
            }
            (Move::Paid { block, salt, claimant, account, storage }, None) => {
                let exit = Crossing::value(key_of(claimant), leg.terms.pays().ok_or("invalid payout")?);
                if tx_of(salt, &[exit], [place.key].into_iter()) != place.tx {
                    return Err("another reverse order payout".into());
                }
                (1, *salt, words(claimant), Some((*block, None, account, storage)))
            }
            (Move::Unpaid { header: bytes, account, storage }, None) => {
                let hash = HostKeccak256.keccak256(bytes);
                let n = header(bytes, &hash)?.number;
                (2, ZERO, ZERO, Some((n, Some((bytes, hash)), account, storage)))
            }
            _ => return Err("a funding salt is required only to fund an order".into()),
        };
        tape.extend(salt);
        tape.extend(claimant);
        tape.push(action);
        if let Some((n, block_header, account, storage)) = proof {
            let chain = leg.terms.chain_id;
            let b = seen.evm.get(&chain).and_then(|blocks| blocks.block(n)).ok_or("unfollowed order block")?;
            let (hash, root) = (words(&b.hash), words(&b.state_root));
            anchor = h([chain, n, 0, 0], h(hash, root));
            tape.push(n);
            tape.extend(hash);
            tape.extend(root);
            if let Some((bytes, expected)) = block_header {
                if expected != b.hash {
                    return Err("another reverse order block".into());
                }
                blob(&mut tape, bytes)?;
            }
            for path in [account, storage] {
                if path.len() > 65 {
                    return Err("reverse order trie path too long".into());
                }
                tape.push(path.len() as u64);
                for node in path {
                    blob(&mut tape, node)?;
                }
            }
        } else {
            tape.resize(62, 0);
        }
        // The final absorption reads through a complete rate block.
        tape.resize(tape.len().next_multiple_of(2) + 18, 0);
        let refund = if action == 2 { Some((leg.terms.notes, leg.terms.pays().ok_or("invalid refund")? as i64)) } else { None };
        let after = if action == 0 { after } else { h(after, anchor) };
        Ok(Self { place, before, after, moved, action, refund, key, tape })
    }

    const OPENING: LastOpening = LastOpening::paths(TableOpening { log_inv_rate: 6, final_vars: 7, grinding: 24, first_fold: 6, fold: 5 });

    /// Give all three moves one verifier shape. A path that exceeds these
    /// bounds needs a larger room, never a truncated witness.
    fn room() -> SemTileCounts {
        SemTileCounts { activations: vec![1, 96, 80, 32, 32, 128, 40], arena_words: 8192, hash_ops: 64 }
    }

    /// A transparent proof of the transition under the selected block.
    /// This proof alone neither authenticates that block nor discharges
    /// the refund's separate notes leg.
    pub fn record(&self, book: &'static SemVmProgram, seed: [u8; 32]) -> Result<LastWireProof, String> {
        let exec = self.execute(book)?;
        let opening = Self::OPENING;
        let room = Self::room();
        let used = SemTileCounts::of(&exec);
        if !used.fits(&room) {
            return Err(format!("reverse order exceeds room: {used:?} vs {room:?}"));
        }
        let proof = LastWireProof::of(book, exec, opening, &room, seed).map_err(|e| format!("reverse order proof: {e:?}"))?;
        proof.verify().map_err(|e| format!("reverse order verification: {e:?}"))?;
        Ok(proof)
    }

    pub fn execute(&self, program: &SemVmProgram) -> Result<SemExecution, String> {
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
            return Err("wrong reverse order state ABI".into());
        }
        let exec = program.execute_with_args(0, 0, 0, &self.key.terms, 1 << 32, self.before, self.tape.clone()).map_err(|e| format!("reverse order: {e:?}"))?;
        self.check_statement(&exec.statement)?;
        Ok(exec)
    }

    fn check_statement(&self, s: &SemVmStatement) -> Result<(), String> {
        if s.entry_region != 0
            || s.arg0 != 0
            || s.arg1 != 0
            || s.fuel_limit != 1 << 32
            || s.outcome != SemOutcome::Ok
            || s.pre_root != self.before
            || s.settled_root != self.after
            || s.args != self.key.terms
            || s.outs.len() != 17
            || s.outs[..3] != [self.action, self.moved as u64, 0]
            || s.outs[3..] != self.place.outs()
        {
            return Err("reverse order book disagrees with the ledger".into());
        }
        Ok(())
    }

    pub fn claim(&self) -> Claim {
        let Place { tx, key, nonce, slot, .. } = self.place;
        Claim::Leg { key, tx, nonce, slot, vk: self.key.bound_vk(), before: self.before, commitment: self.after, moves: Moves::lamports(self.moved) }
    }

    /// Match the batch at the order's position. The refund's transaction
    /// digest names the two accounts but does not say how much the second
    /// gained. Its own notes proof is still required.
    fn check_claims(&self, claims: &[Claim]) -> Result<(), String> {
        if claims.first() != Some(&self.claim()) {
            return Err("another reverse order claim".into());
        }
        if let Some((notes, gain)) = self.refund {
            if !matches!(claims.get(1), Some(Claim::Leg { key, tx, slot, moves, .. })
                if *key == notes && *tx == self.place.tx && *slot == self.place.slot && *moves == Moves::lamports(gain))
            {
                return Err("missing reverse order refund credit".into());
            }
        }
        Ok(())
    }

    /// Build a single-shape lane-18 proof, under this order's bound key.
    pub fn prove(&self, book: &'static SemVmProgram, shape: Descriptor, seed: [u8; 32]) -> Result<ProvenLeg, String> {
        if self.key.shapes != [shape.digest()] {
            return Err("unregistered reverse order proof".into());
        }
        Ok(ProvenLeg { key: self.key.clone(), shape, proof: self.record(book, seed)? })
    }

    fn check_companion(&self, claims: &[Claim], notes: Option<&ProgramCall>) -> Result<(), String> {
        self.check_claims(claims)?;
        match (self.refund, notes) {
            (None, None) => Ok(()),
            (Some(_), Some(proof)) => proof.check_node(&self.place.inst, &claims[1]),
            _ => Err("missing or unexpected reverse order notes proof".into()),
        }
    }

    /// Verify the order against the receiver's Seen and authenticate the
    /// companion credit under the notes account's own key on refund.
    pub fn check_call(&self, call: &ProgramCall, claims: &[Claim], notes: Option<&ProgramCall>) -> Result<(), String> {
        self.check_companion(claims, notes)?;
        if call.shapes()? != self.key.shapes {
            return Err("unexpected reverse order descriptor".into());
        }
        call.check_node(&self.place.inst, &claims[0])
    }

    /// Check a transparent proof against an independently constructed
    /// witness and the local book. The caller supplies the batch claims
    /// starting at this order and must verify the notes leg separately.
    pub fn verify(&self, book: &'static SemVmProgram, proof: &LastWireProof, claims: &[Claim]) -> Result<(), String> {
        if !std::ptr::eq(book, proof.program) || proof.opening != Self::OPENING || proof.proof.trace_shape != book.shape_in_room(&Self::room()) {
            return Err("another reverse order book".into());
        }
        self.check_claims(claims)?;
        self.check_statement(&proof.statement)?;
        proof.verify().map_err(|e| format!("reverse order verification: {e:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::{
        canonical_markets::fixtures::{Ethereum, followed},
        shielded_note::hash32,
    };

    const INST: Root = [3, 4, 5, 6];
    const SALT: Root = [17, 18, 19, 20];

    #[test]
    fn reverse_order_checks_the_transaction_and_the_followed_block() {
        check(false);
    }

    #[test]
    #[ignore = "three transparent proofs"]
    fn reverse_order_proves_all_three_moves() {
        check(true);
    }

    fn check(prove: bool) {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/reverse_order_leg.semstate");
        let descriptor = prove.then(|| super::super::descriptor(&path.parent().unwrap().join("verifier"), NAME).unwrap());
        let bytes = std::fs::read(path).expect("scripts/emit-all panzk/reverse-order");
        let program = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap()));
        let accept = |leg: &ReverseOrderLeg| {
            let exec = leg.execute(program).unwrap();
            // A single absence path can exclude slots in several ledgers.
            // The statement must still be for this particular instance.
            let mut other = exec.statement.clone();
            other.outs[13] ^= 1;
            assert!(leg.check_statement(&other).is_err());
            let mut foreign = exec.statement.clone();
            foreign.args[0] ^= 1;
            assert!(leg.check_statement(&foreign).is_err());
            let used = SemTileCounts::of(&exec);
            assert!(used.fits(&ReverseOrderLeg::room()), "{used:?}");
            let mut claims = vec![leg.claim()];
            let mut unbound = leg.claim();
            if let Claim::Leg { vk, .. } = &mut unbound { *vk = leg.key.vk(); }
            assert!(leg.check_claims(&[unbound]).is_err());
            if let Some((key, gain)) = leg.refund {
                assert!(leg.check_claims(&claims).is_err());
                let credit = |n| Claim::Leg {
                    key,
                    tx: leg.place.tx,
                    slot: leg.place.slot,
                    moves: Moves::lamports(n),
                    vk: [5; 4],
                    before: [6; 4],
                    commitment: [7; 4],
                    nonce: 17,
                };
                claims.push(credit(gain - 1));
                assert!(leg.check_claims(&claims).is_err());
                claims[1] = credit(gain);
                assert!(leg.check_companion(&claims, None).is_err());
            }
            leg.check_claims(&claims).unwrap();
            if let Some(shape) = &descriptor {
                let by = leg.prove(program, shape.clone(), [7; 32]).unwrap();
                let call = ProgramCall::from_node_bytes(&by.node_bytes().unwrap()).unwrap();
                if leg.refund.is_some() {
                    assert!(leg.check_call(&call, &claims, None).is_err());
                    assert!(leg.check_call(&call, &claims, Some(&call)).is_err());
                    call.check_node(&leg.place.inst, &claims[0]).unwrap();
                } else {
                    leg.check_call(&call, &claims, None).unwrap();
                }
                let mut proof = by.proof;
                leg.verify(program, &proof, &claims).unwrap();
                proof.statement.args[0] ^= 1;
                assert!(proof.verify().is_err());
            }
        };
        let t = Terms {
            chain_id: 8453,
            delivery: [0xd1; 20],
            recipient: [0x22; 20],
            asset: [0x54; 20],
            amount: (1 << 80) + 1234,
            expiry: 120,
            lamports: 9_876,
            fee: 21,
            notes: [6, 7, 8, 9],
            refund: [0x4b; 32],
            memo: [0x35; 32],
            nonce: [0xab; 32],
        };
        let shape = descriptor.as_ref().map(|d| d.digest()).unwrap_or([41, 42, 43, 44]);
        let terms = ReverseTerms(t);
        let key = terms.address(shape);
        assert_ne!(key, t.address());
        assert_ne!(key, terms.address([42; 4]));
        let make = |action| ReverseLeg { terms: t, action };
        let place = |tx, nonce| Place { tx, nonce, slot: 7, inst: INST, key };
        let tx = tx_of(&SALT, &[], [t.notes, key].into_iter());
        let fund = ReverseOrderLeg::new(shape, &make(Move::Fund), place(tx, 0), &Seen::default(), Some(SALT)).unwrap();
        assert!(ReverseOrderLeg::new(shape, &make(Move::Fund), place(tx, 0), &Seen::default(), Some(ZERO)).is_err());
        accept(&fund);
        // Exercise the actual VM, bypassing both the host's parser and the
        // comparison with the expected statement on the way out.
        let refuses = |leg: &ReverseOrderLeg, i: usize| {
            let mut tape = leg.tape.clone();
            tape[i] ^= 1;
            let result = program.execute_with_args(0, 0, 0, &leg.key.terms, 1 << 32, leg.before, tape);
            assert!(!result.is_ok_and(|e| e.statement.outcome == SemOutcome::Ok), "word {i}");
        };
        for i in [0, 10, 14, 29, 30, 34, 36, 44, 52] {
            refuses(&fund, i);
        }
        let mut claimant = [0x6d; 32];
        claimant[..3].fill(0);
        let exit = Crossing::value(key_of(&claimant), t.pays().unwrap());
        let paid = place(tx_of(&SALT, &[exit], [key].into_iter()), 1);
        let refund_salt = words(&hash32(b"solana-squared.shield/v1", &[&t.refund, &1u64.to_le_bytes()]));
        let back = place(tx_of(&refund_salt, &[], [key, t.notes].into_iter()), 1);
        for delivered in [false, true] {
            let mut e = Ethereum::default();
            let mut slots = vec![(t.delivery, [9; 32], [5; 32])];
            if delivered {
                slots.push((t.delivery, t.slot(&INST), claimant));
            }
            for n in 10..=11 {
                e.block(n, &slots);
            }
            let seen = Seen { evm: [(t.chain_id, followed(&e))].into(), ..Seen::default() };
            let [account, storage] = e.tries.opening(&e.states[&11], &t.delivery, &t.slot(&INST)).unwrap();
            let collect = make(Move::Paid { block: 11, claimant, account: account.clone(), storage: storage.clone(), salt: SALT });
            assert!(ReverseOrderLeg::new(shape, &collect, paid, &Seen::default(), None).is_err());
            let mut wrong = collect.clone();
            if let Move::Paid { claimant, .. } = &mut wrong.action {
                claimant[0] ^= 1;
            }
            assert!(ReverseOrderLeg::new(shape, &wrong, paid, &seen, None).is_err());
            assert_eq!(collect.shows(&INST, &seen).is_ok(), delivered);
            let proof = ReverseOrderLeg::new(shape, &collect, paid, &seen, None).unwrap();
            assert_eq!(fund.key, proof.key);
            assert_eq!(fund.after, proof.before);
            assert!(ReverseOrderLeg::new([42; 4], &collect, paid, &seen, None).is_err());
            if delivered {
                accept(&proof);
            } else {
                assert!(proof.execute(program).is_err());
            }
            if delivered {
                // Paid opens the state root but has no header. A different
                // height or hash produces a different commitment, which
                // the receiver must reject against its own followed block.
                for i in [53, 54] {
                    let mut tape = proof.tape.clone();
                    tape[i] ^= 1;
                    let exec = program.execute_with_args(0, 0, 0, &proof.key.terms, 1 << 32, proof.before, tape).unwrap();
                    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
                    assert_ne!(exec.statement.settled_root, proof.after);
                    assert!(proof.check_statement(&exec.statement).is_err());
                }
                for i in [30, 34, 36, 40, 44, 48, 58, 64, proof.tape.len() - 20] {
                    refuses(&proof, i);
                }
            }
            for (i, header) in e.headers.iter().enumerate() {
                let refund = make(Move::Unpaid { header: header.clone(), account: account.clone(), storage: storage.clone() });
                let allowed = !delivered && i == 0;
                assert_eq!(refund.shows(&INST, &seen).is_ok(), allowed);
                let proof = ReverseOrderLeg::new(shape, &refund, back, &seen, None).unwrap();
                if allowed {
                    accept(&proof);
                } else {
                    assert!(proof.execute(program).is_err());
                }
                if allowed {
                    for i in [30, 34, 36, 48, 53, 54, 58, 63] {
                        refuses(&proof, i);
                    }
                }
            }
        }
    }
}
