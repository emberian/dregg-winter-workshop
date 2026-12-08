// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The node's half of the parity gate for `dark-pouw/stream_reinspire_constants.h`.
//!
//! [`dark_pouw::stream_reinspire::cpp_header`] holds the reader and the pins of the constants
//! `dark-pouw` owns. This module pins what lives here or in crates this one can name: the `DPW1`
//! wire opcodes and flags, the per-column scale modes, the Tab constants and the receipt
//! attestation sizes. It also runs the completeness check over both lists, so a definition that
//! no crate pins does not compile.

use dark_pouw::pin_dpw_header;
use dark_pouw::stream_reinspire::cpp_header::{
    bytes, check_definition_set, int_u32, int_u8, int_usize, Fault, SOURCE,
};
use dreggference_wire::tab_voucher as tab;

use super::{
    DpwTabOpenAttestation, DpwTabVerifierRegistration, DPW_HELLO_FLAG_COMPACT_RECEIPTS,
    DPW_MSG_PAY_TAB_TICK, DPW_MSG_QUERY_PACKED_MULTI, DPW_MSG_REGISTER_PACKED_GROUP,
    DPW_MSG_REGISTER_TAB_VERIFIER, DPW_MSG_STAGE_PACKED_KSK, DPW_MSG_STREAM_PACKED_QUERY,
    DPW_MSG_STREAM_QUERY_AUTH, DPW_MULTI_HEADER_BYTES, DPW_MULTI_MAX_QUERIES, DPW_MULTI_MAX_TICKS,
    DPW_MULTI_REPLY_HEADER_BYTES, DPW_PACKED_QFLAG_INLINE_QAUTH, DPW_PACKED_QFLAG_ROW_SLICE,
    DPW_STREAM_RECEIPT_COMPACT, DPW_STREAM_RECEIPT_FULL, DPW_STREAM_RECEIPT_NONE,
    PTQ1_SCALE_COL_MAX_NORM7, PTQ1_SCALE_COL_MAX_NORM8, PTQ1_SCALE_COL_SHARED_EXP,
    STREAM_OPERAND_LEAF_ENTRIES, STREAM_TAG_OPERAND, STREAM_TAG_OPERAND_LEAF,
    TAB_OPEN_ATTEST_DOMAIN,
};
use crate::gguf_import::{
    PTQ1_SHARED_EXP_MAX_BITS, PTQ1_SHARED_EXP_MIN_BITS, Q4_0_BLOCK_BYTES, Q4_0_BLOCK_ELEMS,
};

/// Domain byte of the legacy Keccak-256 padding (`0x01 .. 0x80`), the hash Solana's
/// `sol_keccak256` computes. `tab::keccak256_single_block` applies it and is checked against
/// fixed digests by its own tests.
const LEGACY_KECCAK256_PAD: u8 = 0x01;

pin_dpw_header! {
    "STREAM_OPERAND_LEAF_ENTRIES_CONST" => int_usize(STREAM_OPERAND_LEAF_ENTRIES),
    "STREAM_TAG_OPERAND_LEAF" => bytes(STREAM_TAG_OPERAND_LEAF),
    "STREAM_TAG_OPERAND" => bytes(STREAM_TAG_OPERAND),
    "PTQ1_SCALE_COL_MAX_NORM7" => int_u8(PTQ1_SCALE_COL_MAX_NORM7),
    "PTQ1_SCALE_COL_MAX_NORM8" => int_u8(PTQ1_SCALE_COL_MAX_NORM8),
    "PTQ1_SCALE_COL_SHARED_EXP" => int_u8(PTQ1_SCALE_COL_SHARED_EXP),
    "PTQ1_SHARED_EXP_MIN_BITS" => int_u8(PTQ1_SHARED_EXP_MIN_BITS),
    "PTQ1_SHARED_EXP_MAX_BITS" => int_u8(PTQ1_SHARED_EXP_MAX_BITS),
    "TAB_PAYWORD_TAG_CONST" => bytes(&tab::TAB_PAYWORD_TAG),
    "TAB_TICK_WIRE_MAGIC_CONST" => bytes(&tab::TAB_TICK_WIRE_MAGIC),
    "TAB_VOUCHER_WIRE_MAGIC_CONST" => bytes(&tab::TAB_VOUCHER_WIRE_MAGIC),
    "TAB_TICK_WIRE_BYTES_CONST" => int_usize(tab::TAB_TICK_WIRE_BYTES),
    "TAB_DEFAULT_MAX_STEP_TICKS_CONST" => int_u32(tab::DEFAULT_MAX_STEP_TICKS),
    "TAB_MAX_ALLOWANCE_TICKS_CONST" => int_u32(tab::MAX_ALLOWANCE_TICKS),
    "TAB_KECCAK256_PAD_CONST" => int_u8(LEGACY_KECCAK256_PAD),
    "TAB_OPEN_ATTEST_DOMAIN_CONST" => bytes(TAB_OPEN_ATTEST_DOMAIN),
    "TAB_VERIFIER_REG_BYTES_CONST" => int_usize(DpwTabVerifierRegistration::WIRE_BYTES),
    "TAB_OPEN_ATTEST_BYTES_CONST" => int_usize(DpwTabOpenAttestation::WIRE_BYTES),
    "TAB_OPEN_ATTEST_SIGNING_BYTES_CONST" => int_usize(DpwTabOpenAttestation::SIGNING_BYTES),
    "DPW_MSG_STREAM_QUERY_AUTH_CONST" => int_u32(DPW_MSG_STREAM_QUERY_AUTH),
    "DPW_MSG_STAGE_PACKED_KSK_CONST" => int_u32(DPW_MSG_STAGE_PACKED_KSK),
    "DPW_MSG_STREAM_PACKED_QUERY_CONST" => int_u32(DPW_MSG_STREAM_PACKED_QUERY),
    "DPW_MSG_PAY_TAB_TICK_CONST" => int_u32(DPW_MSG_PAY_TAB_TICK),
    "DPW_MSG_REGISTER_TAB_VERIFIER_CONST" => int_u32(DPW_MSG_REGISTER_TAB_VERIFIER),
    "DPW_MSG_REGISTER_PACKED_GROUP_CONST" => int_u32(DPW_MSG_REGISTER_PACKED_GROUP),
    "DPW_MSG_QUERY_PACKED_MULTI_CONST" => int_u32(DPW_MSG_QUERY_PACKED_MULTI),
    "DPW_MULTI_MAX_QUERIES_CONST" => int_usize(DPW_MULTI_MAX_QUERIES),
    "DPW_MULTI_MAX_TICKS_CONST" => int_usize(DPW_MULTI_MAX_TICKS),
    "DPW_MULTI_HEADER_BYTES_CONST" => int_usize(DPW_MULTI_HEADER_BYTES),
    "DPW_MULTI_REPLY_HEADER_BYTES_CONST" => int_usize(DPW_MULTI_REPLY_HEADER_BYTES),
    "DPW_PACKED_QFLAG_INLINE_QAUTH_CONST" => int_u8(DPW_PACKED_QFLAG_INLINE_QAUTH),
    "DPW_PACKED_QFLAG_ROW_SLICE_CONST" => int_u8(DPW_PACKED_QFLAG_ROW_SLICE),
    "DPW_HELLO_FLAG_COMPACT_RECEIPTS_CONST" => int_u32(DPW_HELLO_FLAG_COMPACT_RECEIPTS),
    "DPW_STREAM_RECEIPT_NONE_CONST" => int_u8(DPW_STREAM_RECEIPT_NONE),
    "DPW_STREAM_RECEIPT_FULL_CONST" => int_u8(DPW_STREAM_RECEIPT_FULL),
    "DPW_STREAM_RECEIPT_COMPACT_CONST" => int_u8(DPW_STREAM_RECEIPT_COMPACT),
    "Q4_0_BLOCK_ELEMS_CONST" => int_usize(Q4_0_BLOCK_ELEMS),
    "Q4_0_BLOCK_BYTES_CONST" => int_usize(Q4_0_BLOCK_BYTES),
}

/// Every definition of the header is pinned, by `dark-pouw` or here, exactly once. A constant
/// cannot format its message, so this names the fault only. It is left out of test builds, where
/// nothing stops the test below from compiling, and that test names the definition.
#[cfg(not(test))]
const _: () = {
    let lists = [
        dark_pouw::stream_reinspire::cpp_header::PINNED_HERE,
        PINNED_HERE,
    ];
    match check_definition_set(SOURCE, &lists) {
        Ok(()) => {}
        Err(Fault::Unpinned(_)) => panic!(
            "stream_reinspire_constants.h defines a constant that no crate pins; \
             `cargo test -p dreggference-node --lib cpp_header` names it"
        ),
        Err(Fault::Twice) => panic!(
            "a constant of stream_reinspire_constants.h is pinned both in dark-pouw and here"
        ),
        Err(Fault::Duplicate) => panic!("stream_reinspire_constants.h defines a constant twice"),
        Err(_) => panic!(
            "a constant is pinned that stream_reinspire_constants.h does not define; \
             the other error here names it"
        ),
    }
};

/// The opcode is declared twice in this crate, by the client and by the in-process worker.
const _: () = assert!(
    crate::bonsai_engine::DPW_MSG_STREAM_QUERY_AUTH == DPW_MSG_STREAM_QUERY_AUTH,
    "`bonsai_engine` and `dpw_packed_gpu` disagree on `DPW_MSG_STREAM_QUERY_AUTH`"
);

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::stream_reinspire::cpp_header::definition_name;

    #[test]
    fn cpp_header_pins_hold() {
        assert_rust_parity();
    }

    #[test]
    fn cpp_header_every_definition_is_pinned_once() {
        let lists = [
            dark_pouw::stream_reinspire::cpp_header::PINNED_HERE,
            PINNED_HERE,
        ];
        match check_definition_set(SOURCE, &lists) {
            Ok(()) => {}
            Err(Fault::Unpinned(i)) => panic!(
                "stream_reinspire_constants.h defines {}, which no crate pins",
                definition_name(SOURCE, i)
            ),
            Err(fault) => panic!("{}", fault.explain()),
        }
    }
}
