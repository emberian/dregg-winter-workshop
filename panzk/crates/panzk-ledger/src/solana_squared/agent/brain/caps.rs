// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional receiver check before deploying an agent. The deployment
//! chooses a reviewed Lean environment and a predicate about spending
//! under these exact caps. No id, root, or goal comes from the certificate.
//! The node still applies SovereignSpend.spend64 to every proposed act.
//!
//! The predicate has type `Bits → Bits → Bits → Caps → Prop`. Its arguments
//! are the brain digest, terms digest, epoch length and a list of caps in
//! terms order, native first. In that environment mark the five constructors
//! below. All constants are monomorphic. This is an interface for a
//! deployment's own theorem, with no default policy or genesis root.

use dsig_binfield::{BinDigest, BinZkProfile, pcs::BinTarget};
use crate::zolean::{Reflection, ZoleanCert, ZoleanError, expr_app_hash, expr_const_hash};
use super::super::{AssetCap, Brain, Mind, NATIVE, Terms};

type Hash = [u64; 4];

/// Trusted receiver configuration. The environment must give `admits`
/// the intended meaning, e.g. that the proposed budget satisfies SpendOk
/// for every asset. Verify that meaning separately before pinning it.
#[derive(Clone, Copy, Debug)]
pub struct SpendPolicy {
    pub environment: BinDigest,
    pub admits: u64,
    /// Bits.nil, Bits.b0 and Bits.b1, in that order.
    pub bits: [u64; 3],
    /// Caps.nil and Caps.cons. The latter takes asset, reserve, epoch cap
    /// (each a 64-bit Bits) and the tail, in that order.
    pub caps: [u64; 2],
}

fn apply(f: Hash, a: Hash) -> Hash {
    expr_app_hash(f, a, true)
}

impl SpendPolicy {
    // Fixed length, least bit first. Zero high bytes of a digest matter.
    fn string(&self, bytes: &[u8]) -> Hash {
        let [nil, b0, b1] = self.bits.map(|id| expr_const_hash(id, true));
        let mut out = nil;
        for b in bytes.iter().rev() {
            for i in (0..8).rev() {
                out = apply(if b >> i & 1 == 0 { b0 } else { b1 }, out);
            }
        }
        out
    }

    fn limits(&self, native: AssetCap, other: &[AssetCap]) -> Result<Hash, ZoleanError> {
        let [mut tail, cons] = self.caps.map(|id| expr_const_hash(id, true));
        let mut seen = std::collections::BTreeSet::new();
        for c in other.iter().rev().chain([&native]) {
            if !seen.insert(c.asset) {
                return Err(ZoleanError::StatementMismatch("duplicate asset cap"));
            }
            let row = [c.asset, c.reserve, c.epoch_cap].into_iter().fold(cons, |f, n| apply(f, self.string(&n.to_le_bytes())));
            tail = apply(row, tail);
        }
        Ok(tail)
    }

    /// Statement for the registered brain and account. The cap vector
    /// is available to Lean as data even though terms also bind its digest.
    pub fn goal(&self, brain: &Brain, t: &Terms) -> Result<Reflection, ZoleanError> {
        let mut ids = std::collections::BTreeSet::new();
        if !t.fits() || !self.bits.into_iter().chain(self.caps).chain([self.admits]).all(|i| ids.insert(i)) {
            return Err(ZoleanError::StatementMismatch("invalid agent terms or policy ids"));
        }
        let native = AssetCap { asset: NATIVE, reserve: t.reserve, epoch_cap: t.epoch_cap };
        Ok(Reflection { former: self.admits, args: vec![
            self.string(&brain.digest()), self.string(&t.digest()), self.string(&t.epoch_slots.to_le_bytes()),
            self.limits(native, &t.asset_caps)?,
        ] })
    }

    /// Check a closed reflected Lean certificate before returning the mind
    /// to pin. Never pass a prover-selected environment or statement here.
    pub fn admit(&self, brain: &Brain, terms: &Terms, proof: &ZoleanCert) -> Result<Mind, ZoleanError> {
        let goal = self.goal(brain, terms)?;
        proof.verify_reflected(&self.environment, &goal, BinZkProfile::Standard128, BinTarget::Common128)?;
        Ok(Mind::Vk(brain.digest()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{floor_checker::CodeTerm, zolean::expr_hash_to_digest48, zolean_statement::term_hash};

    #[test]
    fn reflected_caps_match_closed_terms_including_zero_bits_and_asset_order() {
        let policy = SpendPolicy { environment: [0; 48], admits: 1, bits: [2, 3, 4], caps: [5, 6] };
        let ctor = |id| CodeTerm::Const(id, vec![]);
        let app = |f, a| CodeTerm::App(Box::new(f), Box::new(a));
        let bits = |x: u64| (0..64).rev().fold(ctor(2), |t, i| app(ctor(3 + (x >> i & 1)), t));
        let row = |c: AssetCap, t| app(app(app(app(ctor(6), bits(c.asset)), bits(c.reserve)), bits(c.epoch_cap)), t);
        let native = AssetCap { asset: 0, reserve: 11, epoch_cap: 15 };
        let a = AssetCap { asset: 7, reserve: 0, epoch_cap: 1 << 50 };
        let b = AssetCap { asset: 8, reserve: 31, epoch_cap: 10 };
        let term = row(native, row(a, row(b, ctor(5))));
        let got = policy.limits(native, &[a, b]).unwrap();
        assert_eq!(expr_hash_to_digest48(got), term_hash(&term, &[2, 3, 4, 5, 6].into_iter().collect()));
        assert_ne!(got, policy.limits(native, &[b, a]).unwrap());
        assert_ne!(got, policy.limits(native, &[a, AssetCap { reserve: 30, ..b }]).unwrap());
        assert_ne!(got, policy.limits(native, &[AssetCap { epoch_cap: 0, ..a }, b]).unwrap());
        assert!(policy.limits(native, &[a, a]).is_err());
        assert!(policy.limits(native, &[native]).is_err());
        assert_ne!(policy.string(&[1]), policy.string(&[1, 0]));
    }

    #[test]
    fn reflected_budget_matches_the_complete_four_argument_goal() {
        // Test environment numbering only. The deployer pins these constants.
        let policy = SpendPolicy { environment: [0; 48], admits: 1, bits: [2, 3, 4], caps: [5, 6] };
        let brain = Brain::letters();
        let mut terms = Terms {
            least: 1, reserve: 0, epoch_cap: 100, epoch_slots: 100, bounty: 0, room: 8, words: 8,
            lapse: 50, delay: 20, asset_caps: vec![AssetCap { asset: 7, reserve: 10, epoch_cap: 16 }],
            soon_vks: vec![], asks: None, beacon: super::super::super::Beacon { depth: 1, roots: vec![[1; 4]] },
        };
        let ctor = |id| CodeTerm::Const(id, vec![]);
        let app = |f, a| CodeTerm::App(Box::new(f), Box::new(a));
        // Build the entire constructor term independently of SpendPolicy.
        let bits = |bytes: &[u8]| (0..8 * bytes.len()).rev().fold(ctor(2), |tail, i| {
            app(ctor(3 + u64::from((bytes[i / 8] >> (i % 8)) & 1)), tail)
        });
        let word = |n: u64| bits(&n.to_le_bytes());
        let row = |a, r, c, tail| app(app(app(app(ctor(6), word(a)), word(r)), word(c)), tail);
        let rows = row(0, 0, 100, row(7, 10, 16, ctor(5)));
        let goal = [bits(&brain.digest()), bits(&terms.digest()), word(100), rows].into_iter().fold(ctor(1), app);
        let expected = term_hash(&goal, &[2, 3, 4, 5, 6].into_iter().collect());
        let digest = |policy: SpendPolicy, terms: &Terms| policy.goal(brain, terms).unwrap().goal_hash();
        assert_eq!(digest(policy, &terms), expected);
        assert_ne!(digest(SpendPolicy { admits: 7, ..policy }, &terms), expected);
        terms.asset_caps[0].epoch_cap = 15;
        assert_ne!(digest(policy, &terms), expected);
        terms.asset_caps[0].epoch_cap = 16;
        terms.epoch_slots = 101;
        assert_ne!(digest(policy, &terms), expected);
    }
}
