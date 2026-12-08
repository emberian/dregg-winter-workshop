// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compile-time parity gate for `dark-pouw/stream_reinspire_constants.h`.
//!
//! The C++ worker and the Rust code must agree on every constant that header defines: moduli, ring
//! and gadget dimensions, domain-separation tags, receipt sizes and wire opcodes. A hand-kept
//! mirror of it drifts, so nothing is mirrored by hand: each definition is pinned, by name, to the
//! Rust constant it must equal, and the pins are evaluated while the crate is compiled. A broken
//! pin is a `cargo check` error in the crate that owns it, not a test that has to be remembered.
//!
//! Pins live where the Rust constants live:
//!
//! * this module pins what `dark-pouw` owns ([`PINNED_HERE`]);
//! * `dreggference-node`'s `dpw_packed_gpu::cpp_header` pins the wire, scale and Tab constants and
//!   checks both lists against the header with [`check_definition_set`], so every definition of
//!   the header is pinned by exactly one crate.
//!
//! To add a definition to the header, add its pin to the crate that owns the Rust constant with
//! [`pin_dpw_header!`]. A pin whose definition disappears, or a definition that nobody pins,
//! fails to compile. Integer initializers are evaluated in 128-bit arithmetic with C precedence,
//! resolving identifiers against the definitions above them.

use super::{
    H_COL_CHUNK_BYTES, H_COL_CHUNK_ELEMS, H_COL_LEAF_DOMAIN, H_COL_NODE_DOMAIN, H_MAT_LEAF_DOMAIN,
    H_MAT_NODE_DOMAIN, LIMB_BITS, P_AUX, Q_STREAM, STREAM_CBD_ETA, STREAM_CBD_ETA_STD128,
    STREAM_DEFAULT_ELL, STREAM_DEFAULT_Z_BITS, STREAM_EVERYDAY80_N, STREAM_FAIL_LOG2_MAX,
    STREAM_PROTH_MAX_DELTA_BITS, STREAM_Q_BITS, STREAM_Q_FOLD, STREAM_RING_N_MAX,
    STREAM_SECRET_CBD_ETA, STREAM_SKETCH_TAU, STREAM_STANDARD128_N, STREAM_TAG_A_BLOCK,
    STREAM_TAG_CLIENT, STREAM_TAG_CLIENT_KSK_NOISE, STREAM_TAG_CLIENT_QUERY_NOISE,
    STREAM_TAG_CLIENT_SECRET, STREAM_TAG_KSK_A, STREAM_TAG_LAYER, STREAM_TAG_MASK,
    STREAM_TAG_PACKED_A_BLOCK, STREAM_TAG_PACKED_LAYER, STREAM_TAG_PACKED_MASK,
    STREAM_TAG_PACKED_PROBE, STREAM_TAG_PACKED_QUERY, STREAM_TAG_PROBE, STREAM_TAG_QUERY,
    STREAM_TAG_Y_LEAF, WORKER_MANIFEST_DOMAIN, WORKER_RECEIPT_DOMAIN, WORKER_RECEIPT_SIGNING_BYTES,
    WORKER_RECEIPT_WIRE_BYTES, WORKER_YCOL_LEAF_DOMAIN, WORKER_YCOL_NODE_DOMAIN, Y_CHUNK,
};
use crate::xof::ds;

/// The header exactly as the C++ worker compiles it.
pub const SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../dark-pouw/stream_reinspire_constants.h"
));

/// A Rust constant in the form the header states it.
#[derive(Clone, Copy)]
pub enum Pin {
    /// An integer definition, compared by value.
    Int(u128),
    /// A `char` array or string definition, compared byte for byte without the NUL terminator.
    Bytes(&'static [u8]),
    /// A floating-point definition, compared by bit pattern.
    Float(f64),
}

pub const fn int_u8(v: u8) -> Pin {
    Pin::Int(v as u128)
}

pub const fn int_u32(v: u32) -> Pin {
    Pin::Int(v as u128)
}

pub const fn int_u64(v: u64) -> Pin {
    Pin::Int(v as u128)
}

pub const fn int_usize(v: usize) -> Pin {
    Pin::Int(v as u128)
}

pub const fn bytes(v: &'static [u8]) -> Pin {
    Pin::Bytes(v)
}

pub const fn float(v: f64) -> Pin {
    Pin::Float(v)
}

/// Why a header definition and its pins disagree. The name of the definition is known to the
/// caller, which puts it in the message; [`Self::explain`] says what is wrong with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The header does not define the pinned name.
    Undefined,
    /// The definition and its Rust constant have different values.
    Value,
    /// The definition is not of the kind its pin expects.
    Kind,
    /// A byte array definition and its Rust constant have different lengths.
    Length,
    /// The initializer is written in a form the reader does not accept.
    Unparsable,
    /// The definition at this index, in header order, is pinned by no crate.
    Unpinned(usize),
    /// A definition is pinned by more than one crate.
    Twice,
    /// The header defines a constant more than once.
    Duplicate,
    /// A pinned name is not a definition of the header. The pin's own error names it.
    NotADefinition,
}

impl Fault {
    pub const fn explain(self) -> &'static str {
        match self {
            Fault::Undefined => "is pinned but not defined by stream_reinspire_constants.h",
            Fault::Value => "differs from its Rust constant",
            Fault::Kind => "is not of the kind its pin expects",
            Fault::Length => "and its Rust constant differ in length",
            Fault::Unparsable => "has an initializer the parity reader does not parse",
            Fault::Unpinned(_) => "is pinned by no crate",
            Fault::Twice => "is pinned by more than one crate",
            Fault::Duplicate => "stream_reinspire_constants.h defines a constant twice",
            Fault::NotADefinition => "is pinned but not defined by stream_reinspire_constants.h",
        }
    }
}

/// Pins one group of header definitions to the Rust constants they mirror.
///
/// Expands to `PINNED_HERE` (the pinned names), one anonymous `const` item per pin, so a broken
/// pin fails to compile with the definition's name in the error, and `assert_rust_parity`, the
/// same check as a function, for tests.
///
/// ```ignore
/// pin_dpw_header! {
///     "STREAM_Q_CONST" => int_u64(Q_STREAM),
///     "STREAM_TAG_A_BLOCK" => bytes(STREAM_TAG_A_BLOCK),
/// }
/// ```
#[macro_export]
macro_rules! pin_dpw_header {
    ($($name:literal => $pin:expr),* $(,)?) => {
        /// Header definitions pinned here.
        pub const PINNED_HERE: &[&str] = &[$($name),*];

        $(
            // Formatted messages are not allowed in a constant, hence one literal per fault.
            const _: () = {
                use $crate::stream_reinspire::cpp_header::{check_pinned, Fault, SOURCE};
                match check_pinned(SOURCE, $name, $pin) {
                    Ok(()) => {}
                    Err(Fault::Value) => panic!(concat!($name, " differs from its Rust constant")),
                    Err(Fault::Kind) => panic!(concat!($name, " is not of the kind its pin expects")),
                    Err(Fault::Length) => panic!(concat!($name, " and its Rust constant differ in length")),
                    Err(Fault::Unparsable) => {
                        panic!(concat!($name, " has an initializer the parity reader does not parse"))
                    }
                    Err(_) => panic!(concat!($name, " is pinned but not defined by stream_reinspire_constants.h")),
                }
            };
        )*

        /// Panics unless every pinned header definition equals its Rust constant.
        pub fn assert_rust_parity() {
            use $crate::stream_reinspire::cpp_header::{check_pinned, SOURCE};
            $(
                if let Err(fault) = check_pinned(SOURCE, $name, $pin) {
                    panic!("{} {}", $name, fault.explain());
                }
            )*
        }
    };
}

// The pins of this crate's half of the header: the values every other constant derives from.
pin_dpw_header! {
    "STREAM_Q_CONST" => int_u64(Q_STREAM),
    "STREAM_Q_BITS_CONST" => int_u32(STREAM_Q_BITS),
    "STREAM_Q_FOLD_CONST" => int_u64(STREAM_Q_FOLD),
    "STREAM_P_AUX_CONST" => int_u64(P_AUX),
    "STREAM_RING_N_MAX_CONST" => int_usize(STREAM_RING_N_MAX),
    "STREAM_LIMB_BITS_CONST" => int_u32(LIMB_BITS),
    "STREAM_PROTH_MAX_DELTA_BITS_CONST" => int_u32(STREAM_PROTH_MAX_DELTA_BITS),
    "STREAM_CBD_ETA_CONST" => int_u32(STREAM_CBD_ETA),
    "STREAM_CBD_ETA_STD128_CONST" => int_u32(STREAM_CBD_ETA_STD128),
    "STREAM_SECRET_CBD_ETA_CONST" => int_u32(STREAM_SECRET_CBD_ETA),
    "STREAM_FAIL_LOG2_MAX_CONST" => float(STREAM_FAIL_LOG2_MAX),
    "STREAM_SKETCH_TAU_CONST" => int_usize(STREAM_SKETCH_TAU),
    "STREAM_Y_CHUNK_CONST" => int_usize(Y_CHUNK),
    "STREAM_EVERYDAY80_N" => int_usize(STREAM_EVERYDAY80_N),
    "STREAM_STANDARD128_N" => int_usize(STREAM_STANDARD128_N),
    "STREAM_DEFAULT_Z_BITS" => int_u32(STREAM_DEFAULT_Z_BITS),
    "STREAM_DEFAULT_ELL" => int_usize(STREAM_DEFAULT_ELL),
    "STREAM_TS_LEAF" => int_u8(ds::LEAF),
    "STREAM_TS_NODE" => int_u8(ds::NODE),
    "STREAM_TS_NOISE" => int_u8(ds::NOISE),
    "STREAM_TS_FREIVALDS" => int_u8(ds::FREIVALDS),
    "STREAM_TS_KEYGEN" => int_u8(ds::KEYGEN),
    "STREAM_TS_SEED" => int_u8(ds::SEED),
    "STREAM_TAG_A_BLOCK" => bytes(STREAM_TAG_A_BLOCK),
    "STREAM_TAG_PACKED_A_BLOCK" => bytes(STREAM_TAG_PACKED_A_BLOCK),
    "STREAM_TAG_KSK_A" => bytes(STREAM_TAG_KSK_A),
    "STREAM_TAG_CLIENT" => bytes(STREAM_TAG_CLIENT),
    "STREAM_TAG_CLIENT_SECRET" => bytes(STREAM_TAG_CLIENT_SECRET),
    "STREAM_TAG_CLIENT_KSK_NOISE" => bytes(STREAM_TAG_CLIENT_KSK_NOISE),
    "STREAM_TAG_CLIENT_QUERY_NOISE" => bytes(STREAM_TAG_CLIENT_QUERY_NOISE),
    "STREAM_TAG_LAYER" => bytes(STREAM_TAG_LAYER),
    "STREAM_TAG_PACKED_LAYER" => bytes(STREAM_TAG_PACKED_LAYER),
    "STREAM_TAG_QUERY" => bytes(STREAM_TAG_QUERY),
    "STREAM_TAG_PACKED_QUERY" => bytes(STREAM_TAG_PACKED_QUERY),
    "STREAM_TAG_MASK" => bytes(STREAM_TAG_MASK),
    "STREAM_TAG_PACKED_MASK" => bytes(STREAM_TAG_PACKED_MASK),
    "STREAM_TAG_Y_LEAF" => bytes(STREAM_TAG_Y_LEAF),
    "STREAM_TAG_PROBE" => bytes(STREAM_TAG_PROBE),
    "STREAM_TAG_PACKED_PROBE" => bytes(STREAM_TAG_PACKED_PROBE),
    "WORKER_RECEIPT_DOMAIN" => bytes(WORKER_RECEIPT_DOMAIN),
    "WORKER_YCOL_LEAF_DOMAIN" => bytes(WORKER_YCOL_LEAF_DOMAIN),
    "WORKER_YCOL_NODE_DOMAIN" => bytes(WORKER_YCOL_NODE_DOMAIN),
    "WORKER_MANIFEST_DOMAIN" => bytes(WORKER_MANIFEST_DOMAIN),
    "STREAM_HCOL_LEAF_DOMAIN" => bytes(H_COL_LEAF_DOMAIN),
    "STREAM_HCOL_NODE_DOMAIN" => bytes(H_COL_NODE_DOMAIN),
    "STREAM_HMAT_LEAF_DOMAIN" => bytes(H_MAT_LEAF_DOMAIN),
    "STREAM_HMAT_NODE_DOMAIN" => bytes(H_MAT_NODE_DOMAIN),
    "STREAM_HCOL_CHUNK_ELEMS_CONST" => int_usize(H_COL_CHUNK_ELEMS),
    "STREAM_HCOL_CHUNK_BYTES_CONST" => int_usize(H_COL_CHUNK_BYTES),
    "WORKER_RECEIPT_SIGNING_BYTES" => int_usize(WORKER_RECEIPT_SIGNING_BYTES),
    "WORKER_RECEIPT_WIRE_BYTES" => int_usize(WORKER_RECEIPT_WIRE_BYTES),
}

#[cfg(test)]
mod tests {
    /// The pins already run while the crate compiles; this surfaces them under `cargo test`.
    #[test]
    fn cpp_header_pins_hold() {
        super::assert_rust_parity();
    }
}

// ---------------------------------------------------------------------------------------------------------
// Pins
// ---------------------------------------------------------------------------------------------------------

/// Whether the definitions of `src` are exactly the names in `groups`: every definition is
/// listed, and no definition is listed twice.
///
/// The count then settles the rest. Every definition being listed once, more definitions than
/// listed names means the header defines a constant twice, and fewer means a listed name is no
/// definition, which the pin of that name reports by itself.
///
/// `dreggference-node`'s pin module is where both crates' lists are known. A constant cannot
/// format a message, so its `const` item reports the [`Fault`] only; a test beside it calls
/// [`definition_name`] and names the definition.
pub const fn check_definition_set(src: &str, groups: &[&[&str]]) -> Result<(), Fault> {
    let b = src.as_bytes();
    let mut pos = 0;
    let mut defs = 0;
    let mut named = 0;
    let mut g = 0;
    while g < groups.len() {
        named += groups[g].len();
        g += 1;
    }
    while let Some(d) = next_definition(b, pos) {
        match listing_count(sub(b, d.1, d.2), groups) {
            0 => return Err(Fault::Unpinned(defs)),
            1 => {}
            _ => return Err(Fault::Twice),
        }
        pos = d.0;
        defs += 1;
    }
    if defs > named {
        return Err(Fault::Duplicate);
    }
    if defs < named {
        return Err(Fault::NotADefinition);
    }
    Ok(())
}

const fn listing_count(name: &[u8], groups: &[&[&str]]) -> usize {
    let mut count = 0;
    let mut g = 0;
    while g < groups.len() {
        let mut k = 0;
        while k < groups[g].len() {
            if bytes_eq(name, groups[g][k].as_bytes()) {
                count += 1;
            }
            k += 1;
        }
        g += 1;
    }
    count
}

/// Name of the `index`-th definition of `src`, in header order.
pub const fn definition_name(src: &str, index: usize) -> &str {
    let b = src.as_bytes();
    let mut pos = 0;
    let mut at = 0;
    while let Some(d) = next_definition(b, pos) {
        if at == index {
            return text(sub(b, d.1, d.2));
        }
        pos = d.0;
        at += 1;
    }
    panic!("stream_reinspire_constants.h has no definition at that index")
}

/// Whether the header definition `name` equals `pin`.
pub const fn check_pinned(src: &str, name: &str, pin: Pin) -> Result<(), Fault> {
    let b = src.as_bytes();
    let d = match find_definition(b, name.as_bytes()) {
        Some(d) => d,
        None => return Err(Fault::Undefined),
    };
    let init = sub(b, d.0, d.1);
    let first = skip_blank(init, 0);
    let quoted = first < init.len() && (init[first] == b'"' || init[first] == b'{');
    match pin {
        Pin::Int(rust) => {
            if quoted {
                return Err(Fault::Kind);
            }
            match integer_definition(src, name.as_bytes(), 0) {
                Ok(value) if value == rust => Ok(()),
                Ok(_) => Err(Fault::Value),
                Err(()) => Err(Fault::Unparsable),
            }
        }
        Pin::Bytes(rust) => {
            if !quoted {
                return Err(Fault::Kind);
            }
            check_bytes(src, init, (d.2, d.3), rust)
        }
        Pin::Float(rust) => {
            if quoted {
                return Err(Fault::Kind);
            }
            match float_bits(init) {
                Ok(bits) if bits == rust.to_bits() => Ok(()),
                Ok(_) => Err(Fault::Value),
                Err(()) => Err(Fault::Unparsable),
            }
        }
    }
}

/// `init` is a string literal or a brace list of character literals; `size` bounds the array
/// size declared between the name and `=`, empty when none is.
const fn check_bytes(
    src: &str,
    init: &[u8],
    size: (usize, usize),
    rust: &[u8],
) -> Result<(), Fault> {
    let first = skip_blank(init, 0);
    let string = init[first] == b'"';
    let declared = if size.0 < size.1 {
        let (n, end) = match eval_sum(src, sub(src.as_bytes(), size.0, size.1), 0) {
            Ok(size) => size,
            Err(()) => return Err(Fault::Unparsable),
        };
        if end != size.1 - size.0 || n > rust.len() as u128 {
            return Err(Fault::Length);
        }
        Some(n as usize)
    } else {
        None
    };
    let mut at = 0;
    let mut i = first + 1;
    if string {
        while i < init.len() && init[i] != b'"' {
            if init[i] == b'\\' {
                // Escape sequences are not read: the header writes its tags as plain bytes.
                return Err(Fault::Unparsable);
            }
            if at >= rust.len() {
                return Err(Fault::Length);
            }
            if rust[at] != init[i] {
                return Err(Fault::Value);
            }
            at += 1;
            i += 1;
        }
        if i >= init.len() {
            return Err(Fault::Unparsable);
        }
        i += 1;
    } else {
        loop {
            i = skip_blank(init, i);
            if i < init.len() && init[i] == b'}' {
                i += 1;
                break;
            }
            let c = match char_literal(init, i) {
                Some(c) => c,
                None => return Err(Fault::Unparsable),
            };
            if at >= rust.len() {
                return Err(Fault::Length);
            }
            if rust[at] != c.0 {
                return Err(Fault::Value);
            }
            at += 1;
            i = skip_blank(init, c.1);
            if i < init.len() && init[i] == b',' {
                i += 1;
            }
        }
    }
    if skip_blank(init, i) != init.len() {
        return Err(Fault::Unparsable);
    }
    if let Some(n) = declared {
        if n != rust.len() {
            return Err(Fault::Length);
        }
        // Fewer initializers than the declared size: C++ zero-fills the rest.
        while at < n {
            if rust[at] != 0 {
                return Err(Fault::Value);
            }
            at += 1;
        }
    }
    if at == rust.len() {
        Ok(())
    } else {
        Err(Fault::Length)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Character and floating-point initializers
// ---------------------------------------------------------------------------------------------------------

/// `?` is not allowed in a `const fn`; this stands in for it.
macro_rules! try_ {
    ($e:expr) => {
        match $e {
            Ok(v) => v,
            Err(()) => return Err(()),
        }
    };
}

/// `value * mul + add`, or `Err` when it does not fit.
const fn mul_add(value: u128, mul: u128, add: u128) -> Result<u128, ()> {
    match value.checked_mul(mul) {
        Some(v) => match v.checked_add(add) {
            Some(v) => Ok(v),
            None => Err(()),
        },
        None => Err(()),
    }
}

/// `(byte, position after the literal)` of the character literal at `at`, or `None`.
const fn char_literal(e: &[u8], at: usize) -> Option<(u8, usize)> {
    if at >= e.len() || e[at] != b'\'' {
        return None;
    }
    let mut i = at + 1;
    let byte;
    if i < e.len() && e[i] == b'\\' {
        i += 1;
        byte = match e[i] {
            b'\\' => b'\\',
            b'\'' => b'\'',
            b'"' => b'"',
            b'0' => 0,
            b'n' => b'\n',
            b't' => b'\t',
            b'r' => b'\r',
            b'x' => {
                let mut v = 0u8;
                i += 1;
                while i < e.len() && e[i].is_ascii_hexdigit() {
                    v = v.wrapping_mul(16).wrapping_add(hex_digit(e[i]));
                    i += 1;
                }
                v
            }
            _ => return None,
        };
    } else if i < e.len() {
        byte = e[i];
    } else {
        return None;
    }
    if i + 1 >= e.len() || e[i + 1] != b'\'' {
        return None;
    }
    Some((byte, i + 2))
}

/// Bit pattern of the plain decimal (`digits[.digits][e[+-]digits]`) held by `e`.
const fn float_bits(e: &[u8]) -> Result<u64, ()> {
    let mut i = skip_blank(e, 0);
    let mut sign = 1.0f64;
    if i < e.len() && (e[i] == b'-' || e[i] == b'+') {
        if e[i] == b'-' {
            sign = -1.0;
        }
        i += 1;
    }
    let mut mantissa = 0u128;
    let mut digits = 0usize;
    let mut any = false;
    while i < e.len() && e[i].is_ascii_digit() {
        mantissa = try_!(mul_add(mantissa, 10, decimal_digit(e[i])));
        any = true;
        i += 1;
    }
    if i < e.len() && e[i] == b'.' {
        i += 1;
        while i < e.len() && e[i].is_ascii_digit() {
            mantissa = try_!(mul_add(mantissa, 10, decimal_digit(e[i])));
            digits += 1;
            any = true;
            i += 1;
        }
    }
    if digits >= 308 {
        return Err(());
    }
    let mut scale = 1.0f64;
    let mut k = 0;
    while k < digits {
        scale *= 10.0;
        k += 1;
    }
    let mut value = sign * (mantissa as f64) / scale;
    if i < e.len() && (e[i] == b'e' || e[i] == b'E') {
        i += 1;
        let mut negative = false;
        if i < e.len() && (e[i] == b'-' || e[i] == b'+') {
            negative = e[i] == b'-';
            i += 1;
        }
        let mut exponent = 0usize;
        while i < e.len() && e[i].is_ascii_digit() {
            exponent = try_!(mul_add(exponent as u128, 10, decimal_digit(e[i]))) as usize;
            if exponent > 308 {
                return Err(());
            }
            i += 1;
        }
        let mut k = 0;
        while k < exponent {
            value = if negative { value / 10.0 } else { value * 10.0 };
            k += 1;
        }
    }
    if !any || skip_blank(e, i) != e.len() {
        return Err(());
    }
    Ok(value.to_bits())
}

const fn hex_digit(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        _ => b - b'A' + 10,
    }
}

const fn decimal_digit(b: u8) -> u128 {
    (b - b'0') as u128
}

// ---------------------------------------------------------------------------------------------------------
// Integer expressions
// ---------------------------------------------------------------------------------------------------------

/// `(value, position after the expression)` of the C integer expression starting at `at`.
const fn eval_sum(src: &str, e: &[u8], at: usize) -> Result<(u128, usize), ()> {
    eval_sum_at_depth(src, e, at, 0)
}

/// Nesting of integer definitions is shallow; past this bound a definition names itself.
const MAX_REFERENCE_DEPTH: usize = 16;

const fn eval_sum_at_depth(
    src: &str,
    e: &[u8],
    at: usize,
    depth: usize,
) -> Result<(u128, usize), ()> {
    let (mut value, mut i) = try_!(eval_shift_at_depth(src, e, at, depth));
    loop {
        let op = skip_blank(e, i);
        if op < e.len() && (e[op] == b'+' || e[op] == b'-') {
            let (rhs, next) = try_!(eval_shift_at_depth(src, e, op + 1, depth));
            value = if e[op] == b'+' {
                try_!(add_sub(value, rhs, true))
            } else {
                try_!(add_sub(value, rhs, false))
            };
            i = next;
        } else {
            return Ok((value, op));
        }
    }
}

/// `a + b` or `a - b`, or `Err` when it does not fit.
const fn add_sub(a: u128, b: u128, plus: bool) -> Result<u128, ()> {
    if plus {
        match a.checked_add(b) {
            Some(v) => Ok(v),
            None => Err(()),
        }
    } else {
        match a.checked_sub(b) {
            Some(v) => Ok(v),
            None => Err(()),
        }
    }
}

const fn eval_shift_at_depth(
    src: &str,
    e: &[u8],
    at: usize,
    depth: usize,
) -> Result<(u128, usize), ()> {
    let (mut value, mut i) = try_!(eval_product_at_depth(src, e, at, depth));
    loop {
        let op = skip_blank(e, i);
        let left = op + 1 < e.len() && e[op] == b'<' && e[op + 1] == b'<';
        let right = op + 1 < e.len() && e[op] == b'>' && e[op + 1] == b'>';
        if left || right {
            let (amount, next) = try_!(eval_product_at_depth(src, e, op + 2, depth));
            if amount >= 128 {
                return Err(());
            }
            value = if left {
                value << amount
            } else {
                value >> amount
            };
            i = next;
        } else {
            return Ok((value, op));
        }
    }
}

const fn eval_product_at_depth(
    src: &str,
    e: &[u8],
    at: usize,
    depth: usize,
) -> Result<(u128, usize), ()> {
    let (mut value, mut i) = try_!(eval_unary_at_depth(src, e, at, depth));
    loop {
        let op = skip_blank(e, i);
        if op < e.len() && (e[op] == b'*' || e[op] == b'/' || e[op] == b'%') {
            let (rhs, next) = try_!(eval_unary_at_depth(src, e, op + 1, depth));
            value = match e[op] {
                b'*' => match value.checked_mul(rhs) {
                    Some(v) => v,
                    None => return Err(()),
                },
                b'/' => match value.checked_div(rhs) {
                    Some(v) => v,
                    None => return Err(()),
                },
                _ => match value.checked_rem(rhs) {
                    Some(v) => v,
                    None => return Err(()),
                },
            };
            i = next;
        } else {
            return Ok((value, op));
        }
    }
}

const fn eval_unary_at_depth(
    src: &str,
    e: &[u8],
    at: usize,
    depth: usize,
) -> Result<(u128, usize), ()> {
    let i = skip_blank(e, at);
    if i < e.len() && (e[i] == b'-' || e[i] == b'+' || e[i] == b'~') {
        let (v, next) = try_!(eval_unary_at_depth(src, e, i + 1, depth));
        return Ok(match e[i] {
            b'-' => (try_!(add_sub(0, v, false)), next),
            b'~' => (!v, next),
            _ => (v, next),
        });
    }
    eval_primary_at_depth(src, e, i, depth)
}

const fn eval_primary_at_depth(
    src: &str,
    e: &[u8],
    at: usize,
    depth: usize,
) -> Result<(u128, usize), ()> {
    let i = skip_blank(e, at);
    if i >= e.len() {
        return Err(());
    }
    if e[i] == b'(' {
        let (v, close) = try_!(eval_sum_at_depth(src, e, i + 1, depth));
        let close = skip_blank(e, close);
        return if close < e.len() && e[close] == b')' {
            Ok((v, close + 1))
        } else {
            Err(())
        };
    }
    if e[i].is_ascii_digit() {
        return integer_literal(e, i);
    }
    if !is_ident_byte(e[i]) {
        return Err(());
    }
    let end = ident_end(e, i);
    let value = try_!(integer_definition(src, sub(e, i, end), depth + 1));
    Ok((value, end))
}

/// Value of the integer definition of `src` named `name`, which may name other definitions.
const fn integer_definition(src: &str, name: &[u8], depth: usize) -> Result<u128, ()> {
    if depth > MAX_REFERENCE_DEPTH {
        return Err(());
    }
    let b = src.as_bytes();
    let d = match find_definition(b, name) {
        Some(d) => d,
        None => return Err(()),
    };
    let init = sub(b, d.0, d.1);
    let (value, after) = try_!(eval_sum_at_depth(src, init, 0, depth));
    if skip_blank(init, after) == init.len() {
        Ok(value)
    } else {
        Err(())
    }
}

/// `(value, position after the literal)` of the integer literal starting at `at`.
const fn integer_literal(e: &[u8], at: usize) -> Result<(u128, usize), ()> {
    let mut i = at;
    let mut value = 0u128;
    if i + 1 < e.len() && e[i] == b'0' && (e[i + 1] == b'x' || e[i + 1] == b'X') {
        i += 2;
        if i >= e.len() || !e[i].is_ascii_hexdigit() {
            return Err(());
        }
        while i < e.len() && e[i].is_ascii_hexdigit() {
            value = try_!(mul_add(value, 16, hex_digit(e[i]) as u128));
            i += 1;
        }
    } else {
        while i < e.len() && e[i].is_ascii_digit() {
            value = try_!(mul_add(value, 10, decimal_digit(e[i])));
            i += 1;
        }
    }
    // `u`, `l`, `ull`, ...: integer suffixes, all ignored.
    while i < e.len() && matches!(e[i], b'u' | b'U' | b'l' | b'L') {
        i += 1;
    }
    Ok((value, i))
}

// ---------------------------------------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------------------------------------

const KEYWORD: &[u8] = b"constexpr";

const fn is_ident_byte(b: u8) -> bool {
    b == b'_' || b.is_ascii_alphanumeric()
}

const fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

/// `e[start..end]`, without range indexing: the `Index` trait is not callable in a `const fn`.
const fn sub(e: &[u8], start: usize, end: usize) -> &[u8] {
    let (head, _) = e.split_at(end);
    let (_, mid) = head.split_at(start);
    mid
}

/// `e` as UTF-8 text.
const fn text(e: &[u8]) -> &str {
    match std::str::from_utf8(e) {
        Ok(s) => s,
        Err(_) => panic!("stream_reinspire_constants.h is not UTF-8"),
    }
}

const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && {
        let mut i = 0;
        let mut equal = true;
        while i < a.len() {
            if a[i] != b[i] {
                equal = false;
            }
            i += 1;
        }
        equal
    }
}

/// First byte at or after `start` that is neither whitespace nor inside a comment.
const fn skip_blank(e: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < e.len() {
        if is_space(e[i]) {
            i += 1;
        } else if e[i] == b'/' && i + 1 < e.len() && e[i + 1] == b'/' {
            while i < e.len() && e[i] != b'\n' {
                i += 1;
            }
        } else if e[i] == b'/' && i + 1 < e.len() && e[i + 1] == b'*' {
            i += 2;
            while i + 1 < e.len() && !(e[i] == b'*' && e[i + 1] == b'/') {
                i += 1;
            }
            i = if i + 1 < e.len() { i + 2 } else { e.len() };
        } else {
            return i;
        }
    }
    i
}

/// First byte after the string or character literal whose opening quote is at `start`.
const fn skip_literal(e: &[u8], quote: u8, start: usize) -> usize {
    let mut i = start;
    while i < e.len() {
        if e[i] == b'\\' {
            i += 2;
        } else if e[i] == quote {
            return i + 1;
        } else {
            i += 1;
        }
    }
    i
}

const fn ident_end(e: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < e.len() && is_ident_byte(e[i]) {
        i += 1;
    }
    i
}

/// The next definition at or after `from`:
/// `(position after it, name start, name end, initializer start, initializer end, declared size
/// start, declared size end)`. No declared size gives `start == end`. A header whose `constexpr`
/// lines cannot be read is a panic, which names the file and nothing else.
const fn next_definition(
    e: &[u8],
    from: usize,
) -> Option<(usize, usize, usize, usize, usize, usize, usize)> {
    let mut i = from;
    while i < e.len() {
        i = skip_blank(e, i);
        if i + KEYWORD.len() > e.len() {
            return None;
        }
        if e[i] == b'c'
            && (i == 0 || !is_ident_byte(e[i - 1]))
            && bytes_eq(sub(e, i, i + KEYWORD.len()), KEYWORD)
            && (i + KEYWORD.len() == e.len() || is_space(e[i + KEYWORD.len()]))
        {
            return Some(definition_at(e, i));
        }
        i += 1;
    }
    None
}

const fn definition_at(
    e: &[u8],
    keyword: usize,
) -> (usize, usize, usize, usize, usize, usize, usize) {
    let type_start = skip_blank(e, keyword + KEYWORD.len());
    let type_end = ident_end(e, type_start);
    let name_start = skip_blank(e, type_end);
    let name_end = ident_end(e, name_start);
    if type_end == type_start || name_end == name_start {
        panic!("a constexpr definition of stream_reinspire_constants.h cannot be read");
    }
    let mut at = skip_blank(e, name_end);
    let mut size = (at, at);
    if at < e.len() && e[at] == b'[' {
        let mut close = at + 1;
        while close < e.len() && e[close] != b']' {
            close += 1;
        }
        if close >= e.len() {
            panic!("an array declaration of stream_reinspire_constants.h cannot be read");
        }
        size = (at + 1, close);
        at = close + 1;
    }
    at = skip_blank(e, at);
    if at >= e.len() || e[at] != b'=' {
        panic!("a constexpr definition of stream_reinspire_constants.h cannot be read");
    }
    let start = at + 1;
    let mut end = start;
    while end < e.len() {
        if e[end] == b';' {
            return (end + 1, name_start, name_end, start, end, size.0, size.1);
        }
        if e[end] == b'/' && end + 1 < e.len() && (e[end + 1] == b'/' || e[end + 1] == b'*') {
            // A comment inside the initializer; a lone `/` divides and is an ordinary byte.
            end = skip_blank(e, end);
        } else if e[end] == b'"' || e[end] == b'\'' {
            end = skip_literal(e, e[end], end + 1);
        } else {
            end += 1;
        }
    }
    panic!("a constexpr definition of stream_reinspire_constants.h is not terminated")
}

/// `(initializer start, initializer end, declared size start, declared size end)` of the
/// definition named `name`, or `None` when the header does not define it.
const fn find_definition(e: &[u8], name: &[u8]) -> Option<(usize, usize, usize, usize)> {
    let mut pos = 0;
    while let Some(d) = next_definition(e, pos) {
        if bytes_eq(sub(e, d.1, d.2), name) {
            return Some((d.3, d.4, d.5, d.6));
        }
        pos = d.0;
    }
    None
}
