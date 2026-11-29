// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The type gate: a custodian acts only on values that passed their check.

use crate::wf::WfError;

/// Which checks a verifier runs. Everything but [`Policy::STRICT`] is a deliberately weakened verifier,
/// used only to show that each check is the one that stops its deviation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    /// Verify the well-formedness proof of every published key share.
    pub wf: bool,
    /// Check every published key share against the co-held components.
    pub coheld: bool,
    /// Check body shares and partial decryptions against the fingerprints.
    pub fingerprint: bool,
    /// Require a published share to be for the current batch.
    pub freshness: bool,
}

impl Policy {
    pub const STRICT: Self = Self { wf: true, coheld: true, fingerprint: true, freshness: true };

    pub fn is_strict(&self) -> bool {
        *self == Self::STRICT
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    Shape,
    Range,
    /// The share is for another batch, ciphertext or weight than the current one.
    Stale,
    Weight,
    KeyShareProof(WfError),
    /// The published key share is not the sum of the co-holders' halves.
    KeyShareComponents,
    BodyFingerprint,
    PartialFingerprint,
    /// The settled product is not for this ciphertext and weight.
    Settlement,
    /// A value admitted by a weakened verifier reached a strict consumer.
    WeakenedCheck,
    /// The custodians' releases to the client disagree.
    ReleaseMismatch,
    SampleBudget,
}

/// A published share that passed its check. Only the verifiers in [`crate::coheld`] construct it, and
/// ciphertext assembly and mask release take nothing else, so a custodian cannot act on a share it did not
/// check.
///
/// ```compile_fail
/// use dark_fhe_active::gate::Checked;
/// fn forge(v: Vec<u64>) -> Checked<Vec<u64>> {
///     Checked { value: v, strict: true }
/// }
/// ```
///
/// ```compile_fail
/// use dark_fhe_active::gate::{Checked, Policy};
/// fn forge(v: Vec<u64>) -> Checked<Vec<u64>> {
///     Checked::issue(v, &Policy::STRICT)
/// }
/// ```
///
/// ```compile_fail
/// use dark_fhe_active::gate::Checked;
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
