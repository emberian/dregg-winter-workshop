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
//! **What is assumed.** That a tag which verifies was made by its principal, and that two
//! different links never share a message: `TagsBind` in `DecisionSound`, which for
//! [`Mldsa44Keyring`] is the unforgeability of ML-DSA-44 and collision resistance of the
//! 50-byte TurboSHAKE256 digest. `links_checked_sound` says what a checked chain then is. A
//! folded presentation rests instead on the soundness of its proof system and on
//! `capFold_registry_sound`.

mod ctx;
mod decide;
mod grant;
mod keyring;
mod verify;

pub use ctx::{AuthCtx, AuthFailure};
pub use grant::{
    AmplifyRule, Amplification, AuthGrant, BushelId, CallEvidence, DEFAULT_LOCAL_HOST_ID, DelegationLink, Digest50, DischargeToken, GrantScope,
    HostId, IdCommit, InstanceId, NoTranscript, PrincipalGenesis, PrincipalId, SignedDischarge, Target, ThirdPartyCaveat, UNBOUND_HOST_ID,
    compact_index, digest50, discharge_message, host_bound_message, link_message, rule_message, words_bytes,
};
pub use keyring::{MLDSA44_AUTH_CONTEXT, MacKeyring, Mldsa44Keyring};
pub use verify::{CallAuthenticator, CallAuthority, ConsumedDischarges, Meter, PolicyGate, Presentation, Standing, Verifier};

#[cfg(test)]
mod tests;
