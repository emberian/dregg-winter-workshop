//! The two authenticators every deployment shares.

#[allow(unused_imports)]
use crate::prelude::*;
use alloc::collections::BTreeMap;

use dregg_mldsa44::{MLDSA44_PK_LEN, mldsa44_verify};

use crate::grant::{AuthGrant, Digest50, IdCommit, PrincipalGenesis, PrincipalId};
#[cfg(any(test, feature = "test-keyring"))]
use crate::grant::digest50;
use crate::verify::CallAuthenticator;

/// The ML-DSA context string of every tag a [`Mldsa44Keyring`] checks.
pub const MLDSA44_AUTH_CONTEXT: &[u8] = b"panzk-spined/auth/v1";

/// A public-key [`CallAuthenticator`] holding only enrolled ML-DSA-44 verifying keys.
///
/// The same verification authenticates calls, delegation links, rules and discharges. Signing
/// keys remain with clients; no method on this type accepts or returns private key material.
/// `unforgeable` of `TagsBind` is, for this keyring, the unforgeability of ML-DSA-44.
#[derive(Clone, Debug, Default)]
pub struct Mldsa44Keyring {
    keys: BTreeMap<PrincipalId, [u8; MLDSA44_PK_LEN]>,
}

impl Mldsa44Keyring {
    pub fn new() -> Self {
        Self::default()
    }

    /// Enroll a key at an index the embedder chose.
    pub fn enroll(&mut self, principal: PrincipalId, public_key: [u8; MLDSA44_PK_LEN]) {
        self.keys.insert(principal, public_key);
    }

    /// Enroll a key as the principal its bytes name ([`PrincipalGenesis::of_key`]), and say
    /// which that is. `None`, and nothing enrolled, if another key already holds that index.
    pub fn enroll_key(&mut self, public_key: [u8; MLDSA44_PK_LEN]) -> Option<PrincipalId> {
        let principal = PrincipalGenesis::of_key(&public_key).id();
        match self.keys.get(&principal) {
            Some(held) if *held != public_key => None,
            _ => {
                self.keys.insert(principal, public_key);
                Some(principal)
            }
        }
    }

    pub fn key(&self, principal: PrincipalId) -> Option<&[u8; MLDSA44_PK_LEN]> {
        self.keys.get(&principal)
    }
}

impl CallAuthenticator for Mldsa44Keyring {
    type Folded = core::convert::Infallible;

    fn verify_folded(&self, _: PrincipalId, _: PrincipalId, _: &Digest50, proof: &Self::Folded) -> Option<AuthGrant> {
        match *proof {}
    }

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        self.keys.get(&principal).is_some_and(|public_key| mldsa44_verify(public_key, message, MLDSA44_AUTH_CONTEXT, tag))
    }

    fn key_commit(&self, principal: PrincipalId) -> Option<IdCommit> {
        self.key(principal).map(|key| PrincipalGenesis::of_key(key).commit())
    }
}

/// A keyed-hash authenticator for in-memory tests: the verifier holds one symmetric key per
/// principal, so its tags convince this verifier only. It accepts no folded proof. It exists
/// only in tests and under feature `test-keyring`, which only `[dev-dependencies]` enable: no
/// deployment verifies with it.
#[cfg(any(test, feature = "test-keyring"))]
#[derive(Clone, Debug, Default)]
pub struct MacKeyring {
    keys: BTreeMap<PrincipalId, [u8; 32]>,
}

#[cfg(any(test, feature = "test-keyring"))]
impl MacKeyring {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn enroll(&mut self, principal: PrincipalId, key: [u8; 32]) {
        self.keys.insert(principal, key);
    }

    /// The tag `principal` puts on `message`, if the principal is enrolled.
    pub fn tag(&self, principal: PrincipalId, message: &[u8]) -> Option<Vec<u8>> {
        let key = self.keys.get(&principal)?;
        Some(digest50(b"bushel.authmesh.mac", &[key, message])[..32].to_vec())
    }
}

#[cfg(any(test, feature = "test-keyring"))]
impl CallAuthenticator for MacKeyring {
    type Folded = core::convert::Infallible;

    fn verify_folded(&self, _: PrincipalId, _: PrincipalId, _: &Digest50, proof: &Self::Folded) -> Option<AuthGrant> {
        match *proof {}
    }

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        match self.tag(principal, message) {
            // Constant-time comparison of equal-length tags.
            Some(want) => want.len() == tag.len() && want.iter().zip(tag).fold(0u8, |a, (x, y)| a | (x ^ y)) == 0,
            None => false,
        }
    }
}
