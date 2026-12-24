//! Authmesh: who may do what, on which object, on whose authority.
//!
//! An [`AuthGrant`] says that its holder may act for its root on the objects of a scope, for
//! the operations of a mask, spending a slice of the root's budget, until an era, once every
//! third-party caveat is discharged. Delegation only narrows a grant. A caller presents a grant
//! as a chain of tagged links, as a zero-knowledge folded proof that such a chain exists, or as
//! a slot of the verifier's own capability table, and [`Verifier::authorize`] turns the
//! presentation into an [`AuthCtx`] or a reason. That function is the one verifier: a Bushel
//! host, a secrets broker, a gated envelope and a name directory all call it.
//!
//! **Where the rules are.** `PanZk.Bushel.Authmesh` (Lean) defines grants, attenuation,
//! discharge and whom an operation is done for, and proves what they guarantee.
//! `PanZk.Authmesh.Decision` holds each of those decisions on machine words; this crate's
//! build compiles that file and links it, and `decide` is the only caller.
//! `PanZk.Authmesh.DecisionSound` proves each linked function equal to the kernel's
//! definition on every input. This crate holds no copy of a rule. What it does itself is walk
//! lists (`all`, `any`, `contains`, the hops of a chain), encode the bytes principals tag, and
//! check tags.
//!
//! **What is assumed.** That each tag shown which verifies was made by its principal, and that no
//! link shown shares its message with another one that its principal made: `TagsBind` in `DecisionSound`, which for
//! [`Mldsa44Keyring`] is the unforgeability of ML-DSA-44 and collision resistance of the
//! 50-byte TurboSHAKE256 digest. `links_checked_sound` says what a checked chain then is. A
//! folded presentation rests instead on the soundness of its proof system and on
//! `capFold_registry_sound`.
//!
//! **Where a principal id comes from.** A [`PrincipalId`] is 64 bits, and an operation done by a
//! caller whose id equals a grant's root is done for that root (`actsForOn` answers the caller,
//! which is then the root). So an id must never be one a presenter can choose: it is the index
//! of an enrolled verifying key ([`PrincipalGenesis::of_key`], [`Mldsa44Keyring::enroll_key`],
//! which refuses an index another key holds), whose tag the verifier checks, or for a bearer
//! presentation a fixed id derived from a label. An id hashed from data the presenter picks (a
//! nullifier, a nonce) can be ground to equal any root in about 2^64 evaluations.
//!
//! **Without `std`.** The crate is `no_std`. Feature `alloc` (on with the default `std`) holds
//! the grants, the verifier, the keyrings and grant records, with an allocator. With
//! `default-features = false` only [`word`] (the linked decisions on words, [`GrantScope`] and
//! the budget [`Meter`]) remains and no allocator is needed, for an on-chain program. Its
//! `build.rs` then compiles the same Lean file for the target (`sbf-solana-solana` with the platform-tools clang).

#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

/// What the allocating modules take from `alloc`.
#[cfg(feature = "alloc")]
mod prelude {
    #[allow(unused_imports)]
    pub use alloc::{borrow::ToOwned, boxed::Box, string::ToString, vec, vec::Vec};
}

pub mod word;
pub use word::{BushelId, GrantScope, Meter, OBJECT_NAME_LEN, ObjectName, PrincipalId, SCOPE_BYTES, SlotRefusal, Target};

#[cfg(feature = "alloc")]
mod ctx;
#[cfg(feature = "alloc")]
mod decide;
#[cfg(feature = "alloc")]
mod grant;
#[cfg(feature = "alloc")]
mod keyring;
#[cfg(feature = "alloc")]
mod record;
#[cfg(feature = "alloc")]
mod verify;

#[cfg(feature = "alloc")]
pub use ctx::{AuthCtx, AuthFailure};
#[cfg(feature = "alloc")]
pub use grant::{
    AmplifyRule, Amplification, AuthGrant, CallEvidence, DEFAULT_LOCAL_HOST_ID, DelegationLink, Digest50, DischargeToken, HostId, IdCommit,
    NoTranscript, PrincipalGenesis, SignedDischarge, ThirdPartyCaveat, UNBOUND_HOST_ID, compact_index, digest50, discharge_message,
    host_bound_message, link_message, rule_message, words_bytes,
};
#[cfg(feature = "alloc")]
pub use keyring::{MLDSA44_AUTH_CONTEXT, Mldsa44Keyring};
#[cfg(any(test, feature = "test-keyring"))]
pub use keyring::MacKeyring;
#[cfg(feature = "alloc")]
pub use record::{signed_action, GrantRecord, MAX_CAVEATS, MAX_LINKS, PrincipalPin, RECORD_MAGIC, RecordError};
#[cfg(feature = "alloc")]
pub use verify::{CallAuthenticator, CallAuthority, ConsumedDischarges, PolicyGate, Presentation, Standing, Verifier};

#[cfg(test)]
mod tests;
