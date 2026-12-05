//! Dragon's Breath core: tensor droplet computing over the Mersenne field `M31 = 2^31 - 1`.
//!
//! `#![no_std]` + `alloc`; compiles for native and `wasm32-unknown-unknown`.
#![no_std]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

pub mod field;
pub mod raa;
pub mod security;
pub mod spray;
pub mod column_fountain;
pub mod grid;
pub mod engine;
pub mod twisted_pauli;
pub mod cohomology;
pub mod positive_cryptanalysis;
