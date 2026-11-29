// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Actively secure share encryption and partial decryption for the 3-custodian `Q5` Matrix-LWE
//! ([`crate::bonsai_ternary_pouw`]): pair-derived key shares, co-held components and fingerprint checks
//! decided before anything is decrypted ([`fp`]), and the type gate that admits only checked shares ([`gate`]).

pub mod fp;
pub mod gate;
pub mod zq;
