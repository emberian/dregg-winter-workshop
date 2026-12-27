// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sequencing shares one privacy boundary. Only a verified committee lock can
//! construct a flow release context. Keep that constructor and seat secrets private.
#![deny(warnings)]

#[cfg(feature = "full")]
pub mod solana_squared;
