// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Strict Deterministic CBOR (`RFC 8949 §4.2`) encoder and canonical decoder for
//! `WinningTileProof`, re-exported from the single authoritative `hfhss-wire::pouw::cbor`.

pub use hfhss_wire::pouw::cbor::{
    decode_deterministic, encode_deterministic, CborError, CborVal, PROOF_CBOR_VERSION,
};
