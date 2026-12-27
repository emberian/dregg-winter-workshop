// SPDX-License-Identifier: AGPL-3.0-or-later
//! Operator-side batch for exact-slot Step leg signatures and PayWord
//! meter advances. The receiver supplies the statements from its ledger.
//! A successful check covers only the hash relations. It grants no funds
//! and cannot discharge a ClosingBook claim on its own.
use dsig_agg::{step_tick::{Advance, Claim as Signed, Opening, Proof, Tick}, symphony_tick::TickError};
use dsig_solana_wire::claim_run::dg;
use panzk_zkvm::solana_squared::{
    Key, payword::{Channel, MAX_TICKS, State, Word},
    step::{Root, Signature, claims::Claim},
};

pub struct Tab {
    pub channel: Channel,
    pub account: Key,
    pub before: State,
    pub tick: u64,
    pub word: Word,
}

pub struct Batch<'a> {
    pub instance: Root,
    pub legs: &'a [Claim],
    pub tabs: &'a [Tab],
}

impl Batch<'_> {
    fn tick(&self) -> Result<Tick, TickError> {
        let mut signatures = Vec::with_capacity(self.legs.len());
        for c in self.legs {
            let Claim::Leg { vk, nonce, .. } = c else { return Err(TickError::Rejected) };
            let message = c.digest(&self.instance).ok_or(TickError::Rejected)?;
            signatures.push(Signed { key: *vk, nonce: *nonce, message });
        }
        let mut advances = Vec::with_capacity(self.tabs.len());
        let mut seen = std::collections::BTreeSet::new();
        for a in self.tabs {
            if !seen.insert(a.account) || a.tick <= a.before.settled || a.tick > a.channel.ticks || a.tick > MAX_TICKS {
                return Err(TickError::Rejected);
            }
            advances.push(Advance {
                tag: dg(&a.channel.tag(&a.account)), word: dg(&a.word), previous: dg(&a.before.anchor),
                steps: (a.tick - a.before.settled).try_into().map_err(|_| TickError::Rejected)?,
            });
        }
        Ok(Tick { anchor: self.instance, signatures, advances })
    }

    pub fn prove(&self, signatures: &[Signature]) -> Result<Proof, TickError> {
        let tick = self.tick()?;
        if signatures.len() != tick.signatures.len() || signatures.iter().zip(&tick.signatures).any(|(s, c)| s.nonce != c.nonce) {
            return Err(TickError::Rejected);
        }
        let openings: Vec<_> = signatures.iter().map(|s| Opening { salt: s.salt, shown: &s.shown, path: &s.path }).collect();
        tick.prove(&openings)
    }

    /// Advance every meter or none. Persist the new states and consumed
    /// nonces together with the ledger transition they authorized.
    pub fn verify(&self, proof: &Proof) -> Result<Vec<State>, TickError> {
        self.tick()?.verify(proof)?;
        Ok(self.tabs.iter().map(|a| State { settled: a.tick, anchor: a.word }).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::{payword::{Meter, Words}, step::{Keys, Moves, sig_ok}};

    #[test]
    fn step_and_payword_use_one_tick() {
        let key = Keys::new([34; 32]);
        let instance = [8; 4];
        let c = Claim::Leg {
            vk: key.vk(), nonce: 3, slot: 9, tx: [11; 4], key: [22; 4], moves: Moves::lamports(-3),
            before: [1; 4], commitment: [2; 4],
        };
        let message = c.digest(&instance).unwrap();
        let signature = key.sign(3, &message).unwrap();
        assert!(sig_ok(&key.vk(), 3, &message, &signature));
        let account = [12; 50];
        let terms = Channel { payer: [1; 32], payee: [2; 32], asset: 0, price: 5, ticks: 64, expiry: 70, root: [0; 32] };
        let (channel, words) = Words::new(terms, &account, [9; 32]).unwrap();
        let mut meter = Meter::new(&channel, &account, channel.open());
        assert!(meter.take(4, words.word(4).unwrap()));
        let mut tabs = [Tab { account, channel, before: meter.last, tick: 11, word: words.word(11).unwrap() }];
        let legs = [c];
        let batch = Batch { instance, legs: &legs, tabs: &tabs };
        let proof = batch.prove(&[signature]).unwrap();
        assert!(meter.take(11, tabs[0].word));
        assert_eq!(batch.verify(&proof).unwrap(), vec![meter.last]);
        assert!(Batch { instance: [9; 4], ..batch }.verify(&proof).is_err());
        tabs[0].word[1] ^= 1;
        assert!(Batch { instance, legs: &legs, tabs: &tabs }.verify(&proof).is_err());
    }
}

#[cfg(test)]
#[test]
fn compare_seven_step_openings() {
    use dsig_agg::step_tick::HASHES;
    use panzk_zkvm::solana_squared::step::{Keys, Moves};
    use std::time::Instant;
    // Identical inputs in both runs. Seven signatures fill 2023 of 2048
    // permutation positions. Do not count signing as proof generation.
    let instance = [13; 4];
    let keys = Keys::new([63; 32]);
    let legs: Vec<_> = (0..7).map(|nonce| Claim::Leg {
        key: [8; 4], vk: keys.vk(), nonce, slot: 14, tx: [19 + nonce; 4],
        before: [nonce; 4], commitment: [nonce + 1; 4], moves: Moves::lamports(-1),
    }).collect();
    let sigs: Vec<_> = legs.iter().enumerate().map(|(i, c)| keys.sign(i as u64, &c.digest(&instance).unwrap()).unwrap()).collect();
    let cost = |leg: &[Claim], sig: &[Signature]| {
        let batch = Batch { instance, legs: leg, tabs: &[] };
        let cells = batch.tick().unwrap().cells().unwrap();
        assert_eq!(cells.active_permutations, leg.len() * HASHES);
        let now = Instant::now();
        let proof = batch.prove(sig).unwrap();
        let elapsed = now.elapsed();
        assert!(batch.verify(&proof).unwrap().is_empty());
        let data = proof.batch.to_bytes().len() + proof.wiring.byte_len() + proof.salts.len() * 8;
        (cells.committed_bits, data, elapsed)
    };
    let together = cost(&legs, &sigs);
    let separate = legs.iter().zip(&sigs).map(|(l, s)| cost(std::slice::from_ref(l), std::slice::from_ref(s)))
        .reduce(|a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2)).unwrap();
    assert_eq!((together.0, separate.0), (8_388_608, 14_680_064));
    println!("seven Step signatures (committed bits, proof components in bytes, prover time): together={together:?} separate={separate:?}");
}

/// Matched ledger transitions. The second path still needs a recursive
/// tick receiver before its claims can be considered closed on L1.
#[cfg(test)]
#[test]
fn compare_inline_step_and_tick() {
    use dsig_binfield::BinZkProfile;
    use dsig_solana_wire::ledger_run::Crossing;
    use panzk_zkvm::solana_squared::step::{self, Auth, Keys, Ledger, Moves, StepLeg, Transaction};
    use std::time::Instant;

    let instance = [21; 4];
    let account = [23; 4];
    let keys = Keys::new([47; 32]);
    let start = Ledger::genesis(vec![(account, step::account(&keys.vk(), &[1; 4]))], &[]).unwrap();
    let profile = BinZkProfile::Standard128;
    let mut inline = step::Batch::new(instance, &start);
    inline.deposit(account, 10).unwrap();
    let mut external = inline.clone();
    let mut signatures = vec![];
    for n in 0..7 {
        let leg = StepLeg { key: account, commitment: [n+2; 4], moves: Moves::lamports(-1), auth: Auth::Claimed };
        let mut tx = Transaction { salt: [n + 17; 4], legs: vec![leg], exits: vec![Crossing::value([31; 4], 1)], ..Transaction::default() };
        external.transaction(&tx).unwrap();
        let claim = external.claims().last().unwrap();
        let m = claim.digest(&instance).unwrap();
        let sig = keys.sign(n, &m).unwrap();
        tx.legs[0].auth = Auth::Signed(sig.clone());
        inline.transaction(&tx).unwrap();
        signatures.push(sig);
    }
    let run = |batch: step::Batch, seed| {
        let deposits = batch.proving_tape().deposits;
        let exits = batch.exits().to_vec();
        let trace = batch.run().unwrap();
        let now = Instant::now();
        let (proved, _) = batch.prove(profile, [seed; 32]).unwrap();
        let elapsed = now.elapsed();
        step::verify_batch_zk(&instance, &start.root(), &deposits, &exits, profile, &proved).unwrap();
        let bits = step::step_book().zk_trace_bits(&proved.proof.trace_shape).unwrap();
        let cost = (trace.activation_counts[2], trace.hash_ops.len(), bits, elapsed);
        (proved, cost)
    };
    let (signed, a) = run(inline, 17);
    let (claimed, b) = run(external, 18);
    assert_eq!(signed.post, claimed.post);
    assert!(signed.claims.is_empty());
    assert_eq!(claimed.claims.len(), 7);
    let tick = Batch { instance, legs: &claimed.claims, tabs: &[] };
    let bits = tick.tick().unwrap().cells().unwrap().committed_bits;
    let started = Instant::now();
    let proof = tick.prove(&signatures).unwrap();
    let time = started.elapsed();
    tick.verify(&proof).unwrap();
    println!("Seven matched payments (signature lanes, hashes, trace bits, proving). Inline {a:?}, claimed {b:?}, tick ({bits}, {time:?})");
    // signedM takes 299 hashes. A claimed leg also pays one hash for
    // appending its digest to the chain of outstanding claims.
    assert_eq!((a.0 - b.0, a.1 - b.1), (7 * 32, 7 * (299 - 1)));
}
