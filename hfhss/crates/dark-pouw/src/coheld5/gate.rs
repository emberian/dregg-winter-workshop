// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The type gate: a custodian acts only on values that passed their check.

/// Which checks a verifier runs. Everything but [`Policy::STRICT`] is a deliberately weakened verifier,
/// used only to show that each check is the one that stops its deviation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    /// Check body shares and partial decryptions against the fingerprints.
    pub fingerprint: bool,
    /// Require a published share to be for the current batch.
    pub freshness: bool,
    /// Decrypt only a miner product that passed the public settlement.
    pub settle: bool,
}

impl Policy {
    pub const STRICT: Self = Self { fingerprint: true, freshness: true, settle: true };

    pub fn is_strict(&self) -> bool {
        *self == Self::STRICT
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    Retired,
    Shape,
    Range,
    /// The share is for another batch, ciphertext or weight than the current one.
    Stale,
    Weight,
    BodyFingerprint,
    PartialFingerprint,
    /// The settled product is not for this ciphertext and weight, or the miner's product does not settle.
    Settlement,
    /// A value admitted by a weakened verifier reached a strict consumer.
    WeakenedCheck,
    /// The custodians' releases to the client disagree.
    ReleaseMismatch,
    SampleBudget,
}

/// A published share that passed its check. Only the verifiers in [`super::fp`] construct it, and
/// ciphertext assembly and decryption take nothing else, so a custodian cannot act on a share it did not
/// check.
///
/// ```compile_fail
/// use dark_pouw::coheld5::gate::Checked;
/// fn forge(v: Vec<u64>) -> Checked<Vec<u64>> {
///     Checked { value: v, strict: true }
/// }
/// ```
///
/// ```compile_fail
/// use dark_pouw::coheld5::gate::{Checked, Policy};
/// fn forge(v: Vec<u64>) -> Checked<Vec<u64>> {
///     Checked::issue(v, &Policy::STRICT)
/// }
/// ```
///
/// ```compile_fail
/// use dark_pouw::coheld5::gate::Checked;
/// fn dup(c: &Checked<Vec<u64>>) -> Checked<Vec<u64>> {
///     <Checked<Vec<u64>> as Clone>::clone(c)
/// }
/// ```
pub struct Checked<T> {
    value: T,
    strict: bool,
}

impl<T> Checked<T> {
    pub(crate) fn issue(value: T, policy: &Policy) -> Self {
        Self { value, strict: policy.is_strict() }
    }

    pub fn value(&self) -> &T {
        &self.value
    }

    pub fn into_value(self) -> T {
        self.value
    }

    /// Whether every check ran when this value was admitted.
    pub fn is_strict(&self) -> bool {
        self.strict
    }
}

impl<T> std::fmt::Debug for Checked<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Checked").field("strict", &self.strict).finish_non_exhaustive()
    }
}

/// Refuses checked values that a weakened verifier admitted when the consumer is strict.
pub fn strict_or_weakened<T>(policy: &Policy, items: &[&Checked<T>]) -> Result<(), Reject> {
    if policy.is_strict() && items.iter().any(|c| !c.is_strict()) {
        return Err(Reject::WeakenedCheck);
    }
    Ok(())
}
