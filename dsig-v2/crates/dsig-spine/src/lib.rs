//! `dsig-spine`: one committed bit table shared by any number of provers.
//!
//! A proof commits a single table `m : {0,1}^n -> F_2` with [`dsig_binfield::pcs`] (one committed
//! bit per bit). The table is cut into [`layout::Segment`]s, aligned sub-cubes. A *coprocessor* is
//! a proof system for one relation on some segments: it runs on the shared Fiat-Shamir transcript
//! after the table's root has been absorbed, writes its own messages, and returns multilinear
//! [`Claim`]s `m~(z) = v` over `GF(2^320)`. All claims of all coprocessors are proved by one
//! [`dsig_binfield::pcs::open`], which batches them by powers of a challenge.
//!
//! * [`layout`]: segments, and lifting a claim on a segment to a claim on the table.
//! * [`spine`]: [`SpineProver`] / [`SpineVerifier`], the traits [`CoProver`] / [`CoVerifier`].
//! * [`wiring`]: public copy and constant constraints between table positions.
//! * [`piop`]: a `dsig-piop` descriptor whose committed columns are bit columns of a segment,
//!   its `Ext5` evaluation claims bridged by [`dsig_ring_switch::bitz_bridge`].
//! * [`circuit`]: a boolean gate circuit, as the Lean-emitted table of `GF(2)` rows.
//! * [`twist`]: the read/write memory argument of `dsig-twist` on columns of the table.
//! * [`self_shout`]: read-only lookups into a committed write-once arena segment, no Twist.
//! * [`keccak`], [`ext5`]: the Keccak-GKR and a bare `Ext5` evaluation claim as coprocessors;
//!   together they are `dsig_ring_switch::seam::prove_keccak_bitz`.
//!
//! **Contract of a coprocessor.** If every claim its verifier returns is true of the committed
//! table, then its relation holds on its segments except with the coprocessor's own soundness
//! error. The spine adds the batching error of the opening. Lean `Dsig.Spine.Batch` proves that
//! bound for an abstract table and abstract contracts; it does not model `BinPcs`, the
//! transcript or any coprocessor's own error.
//!
//! **Zero knowledge.** None. `BinPcs` openings are deterministic functions of the table.

#![deny(warnings)]

pub mod ext5;
pub mod circuit;
pub mod intmul;
pub mod keccak;
pub mod layout;
pub mod piop;
pub mod self_shout;
pub mod shout;
pub mod spine;
pub mod twist;
pub mod wiring;
pub mod word_ops;
pub mod zk;

pub use keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeError, SpongeProof};
pub use layout::{Layout, LayoutError, SegId, Segment};
pub use self_shout::{SelfShoutCo, SelfShoutError, SelfShoutProof};
pub use wiring::{Wiring, WiringError, WiringProof};
pub use spine::{Claim, CoProver, CoVerifier, SpineError, SpineOpening, SpineProver, SpineVerifier, Bits};
pub use zk::{
    Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkOpening, ZkProved, ZkSpineError, ZkSpineProver,
    ZkSpineVerifier,
};
/// Salted, hiding binary-table spine prover over [`dsig_binfield::zk_bitpcs`] and [`dsig_binfield::zk_pcs`].
pub type HidingSpineProver = ZkSpineProver;
/// Verifier corresponding to [`HidingSpineProver`].
pub type HidingSpineVerifier = ZkSpineVerifier;
