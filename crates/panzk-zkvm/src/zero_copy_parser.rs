//! 3-primitive Lean-verified zero-copy parser kit for `panzk-zkvm`
//! (`PanZk.Zkvm.ZeroCopyParser`):
//!
//! 1. **[`SliceView`] & [`SliceViewGlue`]**: `O(1)` unaligned subword read of `1..=8` bytes at
//!    any byte offset `off` from `2` aligned 64-bit word loads + shift-combine
//!    (`sliceView_sound`), replacing `O(N)` barrel-shifter muxes. [`SliceViewGlue`] lowers the
//!    exact 2-word `SliceView` formula into [`crate::app_glue::GlueBuilder`] for live
//!    `panzk_voleith` zero-knowledge proofs.
//! 2. **[`BijectiveTlv`]**: Cinderella/Longfellow angelic token-offset skeleton verification for
//!    `ASN.1 DER` (`X.509`), `RFC 8949 §4.2 dCBOR`, and `RFC 8446 §5.2 TLS 1.3` records in `O(T)`
//!    `SliceView` reads with canonical minimal-length enforcement, container depth-stack
//!    invariants, bijective cursor coverage, and explicit parsed-field extraction
//!    (`extractTlvFields`, `bijectiveTlv_sound`).
//! 3. **[`ShoutDfa`]**: table-driven byte automaton (`s_{i+1} = T_DFA[s_i || byte_i]`) with exact
//!    characteristic-2 1-hotness guard (`e1 = 1 && e2 == 0`, `char2OneHot4_iff_weight_one`,
//!    rejecting weight-3 forgery `(1, 1, 1, 0)`), explicit state trace verification, and
//!    `shoutDfa_sound` / `shoutDfa_complete`.

use crate::app_glue::{
    AppGlueError, CompiledGlue, GlueBuilder, GlueExp, GluePublicInputs, GlueWitness, SliceId, VarId,
};

// ===========================================================================
// 1. SliceView: O(1) unaligned subword read from 2 aligned u64 words
// ===========================================================================

/// Pack a byte slice into little-endian 64-bit words (trailing zero padding).
pub fn bytes_to_words64(bytes: &[u8]) -> Vec<u64> {
    let n_words = bytes.len().div_ceil(8);
    (0..n_words)
        .map(|w| {
            let mut acc = 0u64;
            for j in 0..8 {
                if let Some(&b) = bytes.get(8 * w + j) {
                    acc |= (b as u64) << (8 * j);
                }
            }
            acc
        })
        .collect()
}

/// Bitmask keeping the low `8 * len` bits of a 64-bit word (`len in 0..=8`).
pub const fn byte_len_mask(len: usize) -> u64 {
    if len == 0 {
        0
    } else if len >= 8 {
        u64::MAX
    } else {
        (1u64 << (8 * len)) - 1
    }
}

/// `O(1)` unaligned subword read of `len` bytes (`<= 8`) starting at byte offset `off`,
/// using only 2 aligned 64-bit word reads (`words[off/8]` and `words[off/8 + 1]`).
/// Matches `PanZk.Zkvm.ZeroCopyParser.sliceViewRead`.
pub fn slice_view_read(words: &[u64], off: usize, len: usize) -> u64 {
    debug_assert!(len <= 8, "SliceView supports 0..=8 bytes per O(1) read");
    let w_idx = off / 8;
    let byte_off = off % 8;
    let lo = words.get(w_idx).copied().unwrap_or(0);
    let hi = words.get(w_idx + 1).copied().unwrap_or(0);
    let combined = if byte_off == 0 {
        lo
    } else {
        (lo >> (8 * byte_off)) | (hi << (64 - 8 * byte_off))
    };
    combined & byte_len_mask(len)
}

/// Reference little-endian read of `len` bytes (`<= 8`) from `bytes[off..off+len]`.
pub fn slice_bytes_le(bytes: &[u8], off: usize, len: usize) -> u64 {
    let mut acc = 0u64;
    for j in 0..len.min(8) {
        acc |= (bytes.get(off + j).copied().unwrap_or(0) as u64) << (8 * j);
    }
    acc
}

/// Read `1..=4` big-endian bytes via `SliceView`.
pub fn slice_view_be(words: &[u64], off: usize, len: usize) -> u64 {
    let mut acc = 0u64;
    for i in 0..len {
        acc = (acc << 8) | slice_view_read(words, off + i, 1);
    }
    acc
}

/// Emit an `O(1)` unaligned `SliceView` expression inside a [`GlueBuilder`] over a secret or
/// public zero-copy word slice `slice`, loading at most 2 aligned `Word64` cells.
pub fn emit_slice_view(
    b: &mut GlueBuilder,
    slice: SliceId,
    slice_words: usize,
    off: usize,
    len: usize,
    tag: &str,
) -> GlueExp {
    assert!(len <= 8, "SliceView supports 0..=8 bytes");
    let w_idx = off / 8;
    let byte_off = off % 8;
    let lo_exp = if w_idx < slice_words {
        GlueExp::var(b.load_word(slice, w_idx, format!("{tag}_lo")))
    } else {
        GlueExp::konst(0)
    };
    let combined = if byte_off == 0 {
        lo_exp
    } else {
        let hi_exp = if w_idx + 1 < slice_words {
            GlueExp::var(b.load_word(slice, w_idx + 1, format!("{tag}_hi")))
        } else {
            GlueExp::konst(0)
        };
        GlueExp::or(
            GlueExp::shr(lo_exp, 8 * byte_off),
            GlueExp::shl(hi_exp, 64 - 8 * byte_off),
        )
    };
    if len >= 8 {
        combined
    } else {
        GlueExp::and(combined, GlueExp::konst(byte_len_mask(len)))
    }
}

/// Compiled `panzk-zkvm` app-glue circuit proving in zero knowledge (`panzk_voleith`) that a
/// secret byte buffer holds a given unaligned `len`-byte (`1..=8`) subword at byte offset `off`,
/// using only 2 aligned 64-bit word loads (`O(1)` constraint count, zero barrel shifter).
pub struct SliceViewGlue {
    pub buf_words: usize,
    pub off: usize,
    pub len: usize,
    pub compiled: CompiledGlue,
    pub buf_slice: SliceId,
    pub expected_var: VarId,
}

impl SliceViewGlue {
    pub fn compile(buf_words: usize, off: usize, len: usize) -> Result<Self, AppGlueError> {
        if len == 0 || len > 8 {
            return Err(AppGlueError::Witness("SliceViewGlue requires 1 <= len <= 8".into()));
        }
        let mut b = GlueBuilder::new();
        let buf_slice = b.sec_slice("buf", buf_words);
        let expected_var = b.pub_var("expected_subword");
        let extracted = emit_slice_view(&mut b, buf_slice, buf_words, off, len, "sv");
        b.assert_eq(extracted, GlueExp::var(expected_var));
        let compiled = b.build().compile()?;
        Ok(Self { buf_words, off, len, compiled, buf_slice, expected_var })
    }

    pub fn inputs_and_witness(
        &self,
        bytes: &[u8],
        expected_subword: u64,
    ) -> Result<(GluePublicInputs, GlueWitness), AppGlueError> {
        let mut words = bytes_to_words64(bytes);
        if words.len() > self.buf_words {
            return Err(AppGlueError::Witness("buffer exceeds SliceViewGlue slice length".into()));
        }
        words.resize(self.buf_words, 0);
        let mut pub_inputs = GluePublicInputs::default();
        pub_inputs.vars.insert(self.expected_var, expected_subword);
        let mut witness = GlueWitness::default();
        witness.slices.insert(self.buf_slice, words);
        Ok((pub_inputs, witness))
    }
}

// ===========================================================================
// 2. BijectiveTlv: DER (X.509), RFC 8949 §4.2 dCBOR, RFC 8446 §5.2 TLS 1.3
// ===========================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlvFormat {
    Der,
    Dcbor,
    Tls13,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlvToken {
    pub offset: usize,
    pub header_len: usize,
    pub value_len: usize,
    pub tag: u8,
    pub is_container: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedTlvField {
    pub tag: u8,
    pub value_offset: usize,
    pub value_len: usize,
    pub payload: Vec<u8>,
}

fn check_der_header(words: &[u64], tok: TlvToken) -> bool {
    let b0 = slice_view_read(words, tok.offset, 1) as u8;
    let b1 = slice_view_read(words, tok.offset + 1, 1) as u8;
    let tag_ok = b0 == tok.tag && (b0 & 0x1f) != 0x1f;
    let container_ok = ((b0 & 0x20) != 0) == tok.is_container;
    let len_ok = if b1 < 128 {
        tok.header_len == 2 && tok.value_len == b1 as usize
    } else if b1 == 0x81 {
        let v = slice_view_read(words, tok.offset + 2, 1) as usize;
        tok.header_len == 3 && tok.value_len == v && v >= 128
    } else if b1 == 0x82 {
        let v = slice_view_be(words, tok.offset + 2, 2) as usize;
        tok.header_len == 4 && tok.value_len == v && v >= 256
    } else if b1 == 0x83 {
        let v = slice_view_be(words, tok.offset + 2, 3) as usize;
        tok.header_len == 5 && tok.value_len == v && v >= 65536
    } else {
        false
    };
    tag_ok && container_ok && len_ok
}

fn check_dcbor_header(words: &[u64], tok: TlvToken) -> bool {
    let b0 = slice_view_read(words, tok.offset, 1) as u8;
    let major = b0 >> 5;
    let ai = b0 & 0x1f;
    let tag_ok = b0 == tok.tag;
    let is_bytes_or_text = major == 2 || major == 3;
    let is_container = major == 4 || major == 5;
    let container_ok = tok.is_container == is_container;
    let arg_and_hdr = if ai < 24 {
        Some((1usize, ai as usize))
    } else if ai == 24 {
        let v = slice_view_read(words, tok.offset + 1, 1) as usize;
        (v >= 24).then_some((2, v))
    } else if ai == 25 {
        let v = slice_view_be(words, tok.offset + 1, 2) as usize;
        (v >= 256).then_some((3, v))
    } else if ai == 26 {
        let v = slice_view_be(words, tok.offset + 1, 4) as usize;
        (v >= 65536).then_some((5, v))
    } else {
        None
    };
    let Some((hlen, arg)) = arg_and_hdr else {
        return false;
    };
    tag_ok
        && container_ok
        && tok.header_len == hlen
        && if is_bytes_or_text {
            tok.value_len == arg
        } else if is_container {
            true
        } else {
            tok.value_len == 0
        }
}

fn check_tls13_header(words: &[u64], tok: TlvToken) -> bool {
    let ctype = slice_view_read(words, tok.offset, 1) as u8;
    let ver = slice_view_be(words, tok.offset + 1, 2);
    let rlen = slice_view_be(words, tok.offset + 3, 2) as usize;
    tok.tag == ctype
        && !tok.is_container
        && ver == 0x0303
        && tok.header_len == 5
        && tok.value_len == rlen
        && rlen <= 16_640
}

pub fn check_tlv_header(fmt: TlvFormat, words: &[u64], tok: TlvToken) -> bool {
    match fmt {
        TlvFormat::Der => check_der_header(words, tok),
        TlvFormat::Dcbor => check_dcbor_header(words, tok),
        TlvFormat::Tls13 => check_tls13_header(words, tok),
    }
}

/// Verify an angelic TLV skeleton in `O(T)` `SliceView` reads, matching
/// `PanZk.Zkvm.ZeroCopyParser.verifyBijectiveTlv`.
pub fn verify_bijective_tlv(
    fmt: TlvFormat,
    words: &[u64],
    total_len: usize,
    tokens: &[TlvToken],
) -> bool {
    let mut cursor = 0usize;
    let mut stack: Vec<usize> = Vec::new();
    for &tok in tokens {
        while stack.last().copied() == Some(cursor) {
            stack.pop();
        }
        let Some(end_pos) = tok
            .offset
            .checked_add(tok.header_len)
            .and_then(|x| x.checked_add(tok.value_len))
        else {
            return false;
        };
        let parent_ok = match stack.last() {
            None => end_pos <= total_len,
            Some(&top) => end_pos <= top,
        };
        if tok.offset != cursor || !parent_ok || !check_tlv_header(fmt, words, tok) {
            return false;
        }
        if tok.is_container {
            cursor = tok.offset + tok.header_len;
            stack.push(end_pos);
        } else {
            cursor = end_pos;
        }
    }
    while stack.last().copied() == Some(cursor) {
        stack.pop();
    }
    cursor == total_len && stack.is_empty()
}

/// Explicit parsed-field extractor (`PanZk.Zkvm.ZeroCopyParser.extractTlvFields`).
pub fn extract_tlv_fields(
    fmt: TlvFormat,
    bytes: &[u8],
    tokens: &[TlvToken],
) -> Option<Vec<ExtractedTlvField>> {
    let words = bytes_to_words64(bytes);
    if !verify_bijective_tlv(fmt, &words, bytes.len(), tokens) {
        return None;
    }
    Some(
        tokens
            .iter()
            .map(|tok| {
                let value_offset = tok.offset + tok.header_len;
                let payload = bytes[value_offset..value_offset + tok.value_len].to_vec();
                ExtractedTlvField { tag: tok.tag, value_offset, value_len: tok.value_len, payload }
            })
            .collect(),
    )
}

/// Untrusted prover helper deriving the canonical DER angelic token skeleton.
pub fn derive_der_skeleton(bytes: &[u8]) -> Option<Vec<TlvToken>> {
    fn parse_range(bytes: &[u8], start: usize, end: usize, out: &mut Vec<TlvToken>) -> Option<()> {
        let mut pos = start;
        while pos < end {
            if pos + 2 > end {
                return None;
            }
            let b0 = bytes[pos];
            if (b0 & 0x1f) == 0x1f {
                return None;
            }
            let b1 = bytes[pos + 1];
            let (hlen, vlen) = if b1 < 128 {
                (2usize, b1 as usize)
            } else if b1 == 0x81 {
                if pos + 3 > end {
                    return None;
                }
                let v = bytes[pos + 2] as usize;
                if v < 128 {
                    return None;
                }
                (3, v)
            } else if b1 == 0x82 {
                if pos + 4 > end {
                    return None;
                }
                let v = u16::from_be_bytes([bytes[pos + 2], bytes[pos + 3]]) as usize;
                if v < 256 {
                    return None;
                }
                (4, v)
            } else if b1 == 0x83 {
                if pos + 5 > end {
                    return None;
                }
                let v = ((bytes[pos + 2] as usize) << 16)
                    | ((bytes[pos + 3] as usize) << 8)
                    | (bytes[pos + 4] as usize);
                if v < 65536 {
                    return None;
                }
                (5, v)
            } else {
                return None;
            };
            let next = pos.checked_add(hlen)?.checked_add(vlen)?;
            if next > end {
                return None;
            }
            let is_container = (b0 & 0x20) != 0;
            out.push(TlvToken { offset: pos, header_len: hlen, value_len: vlen, tag: b0, is_container });
            if is_container {
                parse_range(bytes, pos + hlen, next, out)?;
            }
            pos = next;
        }
        Some(())
    }
    let mut out = Vec::new();
    parse_range(bytes, 0, bytes.len(), &mut out)?;
    Some(out)
}

// ===========================================================================
// 3. ShoutDfa: Table-driven byte automaton + exact char-2 1-hotness guard
// ===========================================================================

/// Exact characteristic-2 1-hotness predicate for 4 indicator bits:
/// `e1 == true && e2 == false` (`PanZk.Zkvm.ZeroCopyParser.char2OneHot4`).
pub const fn char2_one_hot4(b0: bool, b1: bool, b2: bool, b3: bool) -> bool {
    let e1 = b0 ^ b1 ^ b2 ^ b3;
    let e2 = (b0 && b1) ^ (b0 && b2) ^ (b0 && b3) ^ (b1 && b2) ^ (b1 && b3) ^ (b2 && b3);
    e1 && !e2
}

/// Table-driven byte DFA evaluated via one `Shout` lookup per byte: `s_{i+1} = T_DFA[s_i || byte_i]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutDfa {
    pub num_states: usize,
    pub start_state: usize,
    pub accept_states: Vec<usize>,
    pub table: Vec<u64>,
}

impl ShoutDfa {
    pub fn from_transition(
        num_states: usize,
        start_state: usize,
        accept_states: Vec<usize>,
        mut delta: impl FnMut(usize, u8) -> usize,
    ) -> Self {
        let mut table = Vec::with_capacity(num_states * 256);
        for s in 0..num_states {
            for b in 0..=255u8 {
                let next = delta(s, b);
                assert!(next < num_states, "transition target out of bounds");
                table.push(next as u64);
            }
        }
        Self { num_states, start_state, accept_states, table }
    }

    pub fn honest_trace(&self, bytes: &[u8]) -> Vec<usize> {
        let mut states = Vec::with_capacity(bytes.len() + 1);
        let mut cur = self.start_state;
        states.push(cur);
        for &b in bytes {
            cur = self.table[cur * 256 + b as usize] as usize;
            states.push(cur);
        }
        states
    }

    pub fn verify_trace(&self, bytes: &[u8], states: &[usize]) -> bool {
        if states.len() != bytes.len() + 1 || states[0] != self.start_state {
            return false;
        }
        let mut cur = self.start_state;
        for (&b, &next) in bytes.iter().zip(&states[1..]) {
            if cur >= self.num_states {
                return false;
            }
            let flat_idx = cur * 256 + b as usize;
            if self.table.get(flat_idx).copied() != Some(next as u64) {
                return false;
            }
            cur = next;
        }
        self.accept_states.contains(&cur)
    }

    /// Reference 5-state HTTP/1.1 header-terminator (`\r\n\r\n`) scanner.
    pub fn http_header_end() -> Self {
        Self::from_transition(5, 0, vec![4], |s, b| match s {
            0 => if b == b'\r' { 1 } else { 0 },
            1 => if b == b'\n' { 2 } else if b == b'\r' { 1 } else { 0 },
            2 => if b == b'\r' { 3 } else { 0 },
            3 => if b == b'\n' { 4 } else if b == b'\r' { 1 } else { 0 },
            _ => 4,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_voleith::Params;

    #[test]
    fn slice_view_matches_byte_slice_and_proves_in_zk_via_voleith() {
        let bytes: Vec<u8> = (0u8..48).map(|i| i.wrapping_mul(37).wrapping_add(11)).collect();
        let words = bytes_to_words64(&bytes);
        for off in 0..40 {
            for len in 1..=8 {
                assert_eq!(
                    slice_view_read(&words, off, len),
                    slice_bytes_le(&bytes, off, len),
                    "mismatch at off={off}, len={len}"
                );
            }
        }

        // Real end-to-end ZK proof over an unaligned 6-byte field crossing word boundary [5..11).
        let glue = SliceViewGlue::compile(6, 5, 6).expect("compile SliceViewGlue");
        let want = slice_bytes_le(&bytes, 5, 6);
        let (pub_in, witness) = glue.inputs_and_witness(&bytes, want).unwrap();
        let params = Params::qrom_s();
        let proof = glue.compiled.prove(&params, &pub_in, &witness, [0x43; 32]).expect("prove");
        glue.compiled.verify(&params, &pub_in, &proof).expect("verify honest unaligned SliceView");

        // Negative: tampered public subword is rejected by the verifier.
        let mut bad_pub = pub_in.clone();
        bad_pub.vars.insert(glue.expected_var, want ^ 1);
        assert!(
            glue.compiled.verify(&params, &bad_pub, &proof).is_err(),
            "verifier must reject tampered extracted subword"
        );
    }

    #[test]
    fn bijective_tlv_verifies_der_dcbor_tls13_and_rejects_malformed_inputs() {
        // DER SEQUENCE { INTEGER 7, NULL }
        let der = [0x30u8, 0x05, 0x02, 0x01, 0x07, 0x05, 0x00];
        let toks = derive_der_skeleton(&der).expect("derive DER skeleton");
        let fields = extract_tlv_fields(TlvFormat::Der, &der, &toks).expect("verify DER");
        assert_eq!(fields.len(), 3);
        assert_eq!(fields[1].payload, vec![7]);

        // Non-minimal DER length 0x81 0x01 rejected.
        let bad_der = [0x02u8, 0x81, 0x01, 0x07];
        let bad_toks = [TlvToken { offset: 0, header_len: 3, value_len: 1, tag: 0x02, is_container: false }];
        assert!(extract_tlv_fields(TlvFormat::Der, &bad_der, &bad_toks).is_none());

        // dCBOR array [5, h'aabb']
        let dcbor = [0x82u8, 0x05, 0x42, 0xaa, 0xbb];
        let dcbor_toks = [
            TlvToken { offset: 0, header_len: 1, value_len: 4, tag: 0x82, is_container: true },
            TlvToken { offset: 1, header_len: 1, value_len: 0, tag: 0x05, is_container: false },
            TlvToken { offset: 2, header_len: 1, value_len: 2, tag: 0x42, is_container: false },
        ];
        let c_fields = extract_tlv_fields(TlvFormat::Dcbor, &dcbor, &dcbor_toks).expect("verify dCBOR");
        assert_eq!(c_fields[2].payload, vec![0xaa, 0xbb]);

        // Non-minimal dCBOR uint 0x18 0x05 rejected.
        let bad_dcbor = [0x18u8, 0x05];
        let bad_ctoks = [TlvToken { offset: 0, header_len: 2, value_len: 0, tag: 0x18, is_container: false }];
        assert!(extract_tlv_fields(TlvFormat::Dcbor, &bad_dcbor, &bad_ctoks).is_none());

        // TLS 1.3 ApplicationData record
        let tls = [0x17u8, 0x03, 0x03, 0x00, 0x03, b'o', b'k', b'!'];
        let tls_toks = [TlvToken { offset: 0, header_len: 5, value_len: 3, tag: 0x17, is_container: false }];
        let t_fields = extract_tlv_fields(TlvFormat::Tls13, &tls, &tls_toks).expect("verify TLS 1.3");
        assert_eq!(t_fields[0].payload, b"ok!");
    }

    #[test]
    fn shout_dfa_and_char2_one_hot_reject_weight3_forgery() {
        for bits in 0u8..16 {
            let b0 = (bits & 1) != 0;
            let b1 = (bits & 2) != 0;
            let b2 = (bits & 4) != 0;
            let b3 = (bits & 8) != 0;
            assert_eq!(char2_one_hot4(b0, b1, b2, b3), bits.count_ones() == 1);
        }
        // Weight-3 forgery (1,1,1,0): e1 is true, but char2_one_hot4 rejects via e2.
        assert!(true ^ true ^ true ^ false);
        assert!(!char2_one_hot4(true, true, true, false));

        let dfa = ShoutDfa::http_header_end();
        let req = b"GET / HTTP/1.1\r\nHost: a\r\n\r\n";
        let trace = dfa.honest_trace(req);
        assert!(dfa.verify_trace(req, &trace));

        let no_end = b"GET / HTTP/1.1\r\nHost: a\r\n";
        let bad_trace = dfa.honest_trace(no_end);
        assert!(!dfa.verify_trace(no_end, &bad_trace));
    }
}
