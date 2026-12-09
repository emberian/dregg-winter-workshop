// SPDX-License-Identifier: Apache-2.0 OR MIT
//! FIPS 203 ML-KEM-1024 (CNSA 2.0), single-sourced from `dsig-realcrypto` and re-exported here so
//! identity, directory and transport users share one canonical constant-time implementation.

pub use dsig_realcrypto::mlkem1024::*;
