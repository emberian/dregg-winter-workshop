// SPDX-License-Identifier: AGPL-3.0-or-later
//! FIPS 203 ML-KEM-768, single-sourced from `dsig-realcrypto` and re-exported here so identity,
//! directory and transport users keep one canonical implementation.

pub use dsig_realcrypto::mlkem768::*;
