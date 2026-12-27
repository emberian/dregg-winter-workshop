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
