// SPDX-License-Identifier: AGPL-3.0-or-later
//! The account program emitted by `panzk-verifier-emit --cpi-join FILE`.
//!
//! Registration pins an RV64 KV/port descriptor (4/17), its arguments,
//! and a Common128 word circuit descriptor (25 public words, 32 context
//! bytes). Produce both descriptors from the trusted programs. Neither
//! descriptor comes from the submitted proof. The circuit checks the
//! private part of the contract. The guest sees only its public effects.
//! Keep secrets out of the guest's transparent execution and its tape.
//!
//! A KV Bundle owns its transaction manifest. For a pair of port programs,
//! register complementary Caller/Callee routes. The book checks the same
//! ordered transaction on both sides. For more legs emit with
//! `--cpi-join FILE BEFORE AFTER` and register those extra account keys
//! in order on each side of the pair. Append once, then discharge every
//! claim with Discharge::Bound in the same order.
//!
//! The ledger's tx digest omits fees. Register *both* accounts of a
//! payment under complementary joined routes and use pair_salt for the
//! actual tx salt. Supply its free seed to authorize, execute and prove.
//! Each side recomputes the salt from its own gains in the book. A key
//! alone says nothing about a peer's payment policy. Longer manifests
//! permit token movements only. Their salt is the seed itself.

use dsig_binfield::BinExt192;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, machine};

use super::{Claim, Place, ProgramCall, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, SemVmStatement, StateAbi};
use crate::solana_squared::step::{
    Auth, Batch, FUEL, LIMIT, Moves, Root, StepError, StepLeg, Transaction, ZERO, chain, h,
    fold::FOLD_OPENING, last_wire::{LastOpening, LastWireProof, hiding}, span::recursive::Discharge, tx_of, wide,
};
use crate::verifier_machine::Descriptor;

const TAG: u64 = 0x5353514350493031;
const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// Only for a guest that checks the full transaction manifest itself.
    Manifest,
    Caller { callee: Root },
    Callee { caller: Root },
}

impl Route {
    fn words(self) -> (u64, Root) {
        match self {
            Self::Manifest => (0, ZERO),
            Self::Caller { callee } => (1, callee),
            Self::Callee { caller } => (2, caller),
        }
    }
}

/// Salt for two complementary routed legs. Both sides use the caller's
/// orientation. Use this value for tx_of and append, not the free seed.
pub fn pair_salt(seed: Root, caller: Moves) -> Root {
    h(seed, [0x5353515041593031, caller.asset, caller.lamports as u64, caller.amount as u64])
}

/// Everything the client authorizes. Output 0 belongs to the guest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Effect {
    pub pre: Root,
    pub post: Root,
    pub result: u64,
    pub moves: Moves,
    pub place: Place,
}

impl Effect {
    pub fn public(&self) -> [u64; 25] {
        let mut w = [0; 25];
        w[..4].copy_from_slice(&self.pre);
        w[4..8].copy_from_slice(&self.post);
        w[8..11].copy_from_slice(&[self.result, self.moves.lamports as u64, self.moves.amount as u64]);
        w[11..].copy_from_slice(&self.place.outs());
        w
    }

    fn matches(&self, s: &SemVmStatement, args: Root) -> bool {
        s.outcome == SemOutcome::Ok && s.pre_root == self.pre && s.settled_root == self.post
            && s.args == args && s.outs == self.public()[8..]
    }

    fn valid(&self) -> bool {
        (self.moves.asset != 0 || self.moves.amount == 0)
            && [self.moves.lamports, self.moves.amount].iter().all(|&x| (x as u64).wrapping_add(LIMIT) < 2 * LIMIT)
    }
}

/// Only the hiding proof is sent. The receiver reconstructs the public
/// statement, program and context. The client supplies fresh OS entropy.
fn authorize(circuit: &LoadedSlabCircuit, terms: Root, effect: &Effect, witness: &[u64]) -> Result<Vec<u8>, StepError> {
    if !effect.valid() || circuit.pub_io_len() != 25 {
        return Err(StepError::Refused);
    }
    let mut rng = XofRng::from_os().map_err(|_| StepError::Shape("no private randomness"))?;
    let proof = machine::prove(circuit, &effect.public(), witness, &context(terms), &mut rng)
        .map_err(|_| StepError::Shape("private predicate failed"))?;
    Ok(proof.to_wire_bytes())
}

fn context(terms: Root) -> [u8; 32] {
    terms.map(u64::to_le_bytes).as_flattened().try_into().unwrap()
}

fn streams(circuit: &LoadedSlabCircuit, terms: Root, effect: &Effect, bytes: &[u8]) -> Result<[Vec<u64>; 4], StepError> {
    if bytes.len() > SlabCircuitProof::MAX_WIRE_BYTES || circuit.pub_io_len() != 25 {
        return Err(StepError::Refused);
    }
    let proof = SlabCircuitProof::<BinExt192>::decode(bytes).ok_or(StepError::Refused)?;
    if proof.to_wire_bytes() != bytes {
        return Err(StepError::Refused);
    }
    Ok(hiding::streams(circuit, &effect.public(), &context(terms), &proof)?)
}

/// The policy and program are supplied by the deployment. Register only
/// descriptors derived from these exact books, ABI and proof parameters.
pub struct Contract<'a> {
    pub book: &'static SemVmProgram,
    pub guest: &'a Descriptor,
    pub args: Root,
    pub policy: &'a Descriptor,
    pub circuit: &'a LoadedSlabCircuit,
    pub asset: u64,
    pub route: Route,
    pub before: &'a [Root],
    pub after: &'a [Root],
}

impl Contract<'_> {
    pub fn terms(&self) -> Root {
        let (kind, peer) = self.route.words();
        let mut blocks = vec![[TAG, self.asset, kind, 0], peer, self.guest.digest(), self.args, self.policy.digest()];
        blocks.extend_from_slice(self.before);
        blocks.extend_from_slice(self.after);
        chain(&blocks)
    }

    fn check_manifest(&self, effect: &Effect, salt: Root) -> Result<(), StepError> {
        if self.asset != effect.moves.asset || self.before.len() + self.after.len() > 62 {
            return Err(StepError::Refused);
        }
        let me = effect.place.key;
        let pair = match self.route {
            Route::Manifest if self.before.is_empty() && self.after.is_empty() => return Ok(()),
            Route::Manifest => return Err(StepError::Refused),
            Route::Caller { callee } => [me, callee],
            Route::Callee { caller } => [caller, me],
        };
        let salt = if self.before.is_empty() && self.after.is_empty() {
            let mut oriented = effect.moves;
            if matches!(self.route, Route::Callee { .. }) {
                oriented.lamports = oriented.lamports.checked_neg().ok_or(StepError::Refused)?;
                oriented.amount = oriented.amount.checked_neg().ok_or(StepError::Refused)?;
            }
            pair_salt(salt, oriented)
        } else if effect.moves.lamports == 0 {
            salt
        } else {
            return Err(StepError::Refused);
        };
        let keys = self.before.iter().copied().chain(pair).chain(self.after.iter().copied());
        if pair[0] == pair[1] || tx_of(&salt, &[], keys) != effect.place.tx {
            return Err(StepError::Refused);
        }
        Ok(())
    }

    pub fn authorize(&self, effect: &Effect, salt: Root, witness: &[u64]) -> Result<Vec<u8>, StepError> {
        self.check_manifest(effect, salt)?;
        authorize(self.circuit, self.terms(), effect, witness)
    }

    /// `shape` is the descriptor of the joined book in its fixed room.
    pub fn key(&self, shape: &Descriptor) -> ProvenKey {
        ProvenKey { shapes: vec![shape.digest()], terms: self.terms(), asset: self.asset }
    }

    /// The sequencer gets the client's proof bytes, never its private words.
    /// The two childM invocations check both transcripts again in the book.
    pub fn execute(&self, effect: &Effect, salt: Root, guest: &LastWireProof, private: &[u8]) -> Result<SemExecution, StepError> {
        if self.book.name() != "ssq_cpi_join_v1" || self.book.state_abi() != Some(ABI)
            || guest.program.state_abi() != Some(ABI) || !effect.valid() || effect.moves.asset != self.asset
            || !effect.matches(&guest.statement, self.args)
        {
            return Err(StepError::Refused);
        }
        self.check_manifest(effect, salt)?;
        let terms = self.terms();
        let blocks = streams(self.circuit, terms, effect, private)?;
        let (kind, peer) = self.route.words();
        let mut arena = vec![0, 0, self.asset, kind];
        arena.extend(peer);
        arena.extend(salt);
        arena.extend_from_slice(self.before.as_flattened());
        arena.extend_from_slice(self.after.as_flattened());
        arena[0] = self.guest.append_main_block(&mut arena, &guest.streams()?)?;
        arena[1] = self.policy.append_main_block(&mut arena, &blocks)?;
        let exec = self.book.execute_with_args(9, 0, 0, &terms, FUEL, effect.pre, arena)?;
        if !effect.matches(&exec.statement, terms) {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn prove(&self, effect: &Effect, salt: Root, guest: &LastWireProof, private: &[u8],
        room: &SemTileCounts, shape: &Descriptor, seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        self.prove_with_opening(effect, salt, guest, private, room, shape, FOLD_OPENING, seed)
    }

    /// Use the opening selected at registration, with its matching descriptor.
    /// A large guest may need a different final polynomial to fit the tree lanes.
    pub fn prove_with_opening(&self, effect: &Effect, salt: Root, guest: &LastWireProof, private: &[u8],
        room: &SemTileCounts, shape: &Descriptor, opening: LastOpening, seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        let exec = self.execute(effect, salt, guest, private)?;
        if !SemTileCounts::of(&exec).fits(room) {
            return Err(StepError::Shape("CPI room exceeded"));
        }
        let proof = LastWireProof::of(self.book, exec, opening, room, seed)?;
        Ok(ProvenLeg { key: self.key(shape), shape: shape.clone(), proof })
    }
}

fn check_manifest(salt: Root, effects: &[&Effect]) -> Result<(), StepError> {
    if !(2..=64).contains(&effects.len()) {
        return Err(StepError::Refused);
    }
    let first = &effects[0].place;
    let tx = tx_of(&salt, &[], effects.iter().map(|e| e.place.key));
    let mut keys = std::collections::BTreeSet::new();
    let mut asset = None;
    let mut amount = 0i128;
    let small = -(LIMIT as i128)..i128::from(LIMIT);
    let mut lamports = 0i128;
    for e in effects {
        if !e.valid() || !keys.insert(e.place.key) || e.place.tx != tx
            || e.place.inst != first.inst || e.place.slot != first.slot
        {
            return Err(StepError::Refused);
        }
        lamports += i128::from(e.moves.lamports);
        amount += i128::from(e.moves.amount);
        if !small.contains(&lamports) || !small.contains(&amount)
            || (effects.len() > 2 && e.moves.lamports != 0)
            || (e.moves.amount != 0 && *asset.get_or_insert(e.moves.asset) != e.moves.asset)
        {
            return Err(StepError::Refused);
        }
    }
    if lamports != 0 || amount != 0 {
        return Err(StepError::Refused);
    }
    Ok(())
}

/// Append the ordered transaction or none of it. These are pending claims
/// until the returned discharges have been consumed by the closing proof.
pub fn append<'a>(batch: &mut Batch, salt: Root, legs: &[(&Effect, &'a ProvenLeg)]) -> Result<Vec<Discharge<'a>>, StepError> {
    check_manifest(salt, &legs.iter().map(|x| x.0).collect::<Vec<_>>())?;
    let mut tx = Transaction { salt, ..Transaction::default() };
    for &(e, p) in legs {
        let key = e.place.key;
        let account = batch.ledger().get(&key).and_then(|x| x.as_vk()).ok_or(StepError::NoAccount)?;
        if e.place.inst != *batch.instance() || e.place.slot != batch.ledger().slot || e.place.nonce != account.nonce
            || account.commitment != wide(&e.pre) || account.vk != wide(&p.key.bound_vk()) || p.key.asset != e.moves.asset
            || !p.key.shapes.contains(&p.shape.digest()) || !e.matches(&p.proof.statement, p.key.terms)
        {
            return Err(StepError::Refused);
        }
        // Admission replays the actual descriptor, not just the native
        // verifier for the independent program pointer in LastWireProof.
        let claim = Claim::Leg {
            tx: e.place.tx, key, commitment: e.post, moves: e.moves, before: e.pre,
            vk: p.key.bound_vk(), nonce: e.place.nonce, slot: e.place.slot,
        };
        ProgramCall::from_node_bytes(&p.node_bytes()?).and_then(|call| call.check_node(batch.instance(), &claim))
            .map_err(|_| StepError::Shape("joined proof failed node admission"))?;
        tx.legs.push(StepLeg { key, commitment: e.post, moves: e.moves, auth: Auth::Claimed });
    }
    batch.try_append(|b| {
        b.transaction(&tx)?;
        b.tile_counts().map(|_| ())
    })?;
    Ok(legs.iter().map(|&(_, p)| Discharge::Bound(p)).collect())
}

/// Submit a signed KV manifest with one joined proof per contract. Check
/// the exact node bytes under the resulting ledger claims in the same
/// rollback scope as the debit. Keep all snapshots provisional until the
/// returned discharges have been consumed by closing.
#[cfg(not(target_arch = "wasm32"))]
pub fn append_vaults<'a>(
    batch: &mut Batch,
    bundle: &crate::solana_squared::step::span::recursive::mosaic::kv::Bundle,
    signed: &'a [(crate::solana_squared::step::Signature, ProvenLeg)],
) -> Result<Vec<Discharge<'a>>, StepError> {
    batch.try_append(|b| {
        let start = b.claims().len();
        bundle.append(b, signed)?;
        let claims = &b.claims()[start..];
        if claims.len() != signed.len() {
            return Err(StepError::Shape("expected one claim per KV program"));
        }
        for (claim, (_, leg)) in claims.iter().zip(signed) {
            ProgramCall::from_node_bytes(&leg.node_bytes()?)
                .and_then(|call| call.check_node(b.instance(), claim))
                .map_err(|_| StepError::Shape("KV proof failed node admission"))?;
        }
        b.tile_counts().map(|_| ())
    })?;
    Ok(signed.iter().map(|(_, leg)| Discharge::Bound(leg)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pair() -> [Effect; 2] {
        let keys = [[11; 4], [12; 4]];
        let tx = tx_of(&[5; 4], &[], keys.into_iter());
        [0, 1].map(|i| Effect {
            pre: [7 + i as u64; 4], post: [17 + i as u64; 4], result: 0,
            moves: Moves { asset: 9, lamports: 0, amount: if i == 0 { -13 } else { 13 } },
            place: Place { tx, key: keys[i], slot: 77, nonce: i as u64, inst: [33; 4] },
        })
    }

    #[test]
    fn ordered_invocation_has_one_transaction_and_conserves_both_assets() {
        let [a, mut b] = pair();
        let ok = |x: &Effect, y: &Effect| check_manifest([5; 4], &[x, y]).is_ok();
        assert!(ok(&a, &b));
        assert!(!ok(&b, &a));
        assert!(!ok(&a, &a));
        b.moves.amount = 12;
        assert!(!ok(&a, &b));
        b.moves.amount = 13;
        b.moves.lamports = 1;
        assert!(!ok(&a, &b));
        b.moves.lamports = 0;
        b.place.slot += 1;
        assert!(!ok(&a, &b));
        b.place.slot -= 1;
        b.place.inst[0] ^= 1;
        assert!(!ok(&a, &b));
        b.place.inst = a.place.inst;
        assert!(check_manifest([4; 4], &[&a, &b]).is_err());
    }

    #[test]
    fn three_legs_bind_the_order_and_each_asset() {
        let [mut a, mut b] = pair();
        let mut c = b.clone();
        c.place.key = [13; 4];
        c.moves.amount = 3;
        b.moves.amount = 10;
        let tx = tx_of(&[5; 4], &[], [a.place.key, b.place.key, c.place.key].into_iter());
        for e in [&mut a, &mut b, &mut c] { e.place.tx = tx; }
        assert!(check_manifest([5; 4], &[&a, &b, &c]).is_ok());
        assert!(check_manifest([5; 4], &[&a, &c, &b]).is_err());
        assert!(check_manifest([5; 4], &[&a, &b]).is_err());
        c.moves.asset += 1;
        assert!(check_manifest([5; 4], &[&a, &b, &c]).is_err());
    }

    #[test]
    fn salt_rejects_diverting_a_payment_to_the_fee() {
        let seed = [99; 4];
        let debit = Moves { lamports: -100, amount: -3, asset: 7 };
        let pay = pair_salt(seed, debit);
        assert_ne!(pay, pair_salt(seed, Moves { lamports: 0, ..debit }));
        assert_ne!(pay, pair_salt(seed, Moves { amount: -2, ..debit }));
        assert_ne!(pay, pair_salt(seed, Moves { asset: 8, ..debit }));
    }

    #[test]
    fn refuse_two_token_assets_and_a_large_intermediate_total() {
        let ks = [[1; 4], [2; 4], [3; 4], [4; 4]];
        let tx = tx_of(&[5; 4], &[], ks.into_iter());
        let mut es = [0, 1, 2, 3].map(|i| {
            let mut e = pair()[i % 2].clone();
            e.place.key = ks[i];
            e.place.tx = tx;
            e
        });
        let ok = |es: &[Effect; 4]| check_manifest([5; 4], &es.each_ref()).is_ok();
        assert!(ok(&es));
        for e in &mut es[2..] { e.moves.asset = 10; }
        assert!(!ok(&es));
        for (e, n) in es.iter_mut().zip([1i64, 1, -1, -1]) {
            e.moves.asset = 9;
            e.moves.amount = n * (1 << 61);
        }
        assert!(!ok(&es));
    }

    // A private word whose low byte is the approved transfer amount.
    // Encode SLBC v1 with one AND row and 25 explicitly public words.
    fn circuit() -> LoadedSlabCircuit {
        let mut b = b"SLBC".to_vec();
        for n in [1u32, 26, 25, 1, 0, 0, 0].into_iter().chain(0..25) {
            b.extend(n.to_le_bytes());
        }
        for (constant, word) in [(0u64, Some(25u32)), (255, None), (0, Some(10))] {
            b.extend(constant.to_le_bytes());
            b.extend(u32::from(word.is_some()).to_le_bytes());
            if let Some(i) = word {
                b.extend(i.to_le_bytes());
                b.extend([0, 0]);
            }
        }
        LoadedSlabCircuit::from_slbc_bytes(&b).unwrap()
    }

    #[test]
    fn hidden_authorization_pins_all_25_words_and_the_registered_program() {
        let circuit = circuit();
        let terms = [42; 4];
        let [_, b] = pair();
        let mut w = b.public().to_vec();
        w.push(0x838d72034498260d);
        let bytes = authorize(&circuit, terms, &b, &w).unwrap();
        let proof = SlabCircuitProof::<BinExt192>::decode(&bytes).unwrap();
        machine::record(&circuit, &b.public(), &context(terms), &proof).unwrap();
        hiding::files(&circuit, 32).unwrap();
        streams(&circuit, terms, &b, &bytes).unwrap();
        assert!(streams(&circuit, [43; 4], &b, &bytes).is_err());
        assert!(streams(&circuit, terms, &b, &[&bytes[..], &[0]].concat()).is_err());
        for i in 0..25 {
            let mut changed = b.public();
            changed[i] ^= 1;
            assert!(machine::record(&circuit, &changed, &context(terms), &proof).is_err(), "unbound word {i}");
        }
        w[25] ^= 1;
        assert!(authorize(&circuit, terms, &b, &w).is_err());
    }
}
