//! 3-Primitive Zero-Copy Parser Kit (`SliceView`, `BijectiveTlv`, `ShoutDfa`).
//!
//! Mirrors `lean/Dsig/Compiler/ZeroCopyParser.lean` (`sliceView_sound`, `bijectiveTlv_sound`,
//! `char2OneHot4_iff_weight_one`, `shoutDfa_sound`, `shoutDfa_complete`):
//!
//! 1. **[`SliceView`] (`O(1)` unaligned subword read):** reads `1..=8` bytes at an arbitrary byte
//!    offset `off` from little-endian 64-bit packed memory via exactly `2` aligned `Word64`
//!    `Binary Shout`/`Twist` reads + shift-combine (eliminating `O(N)` barrel-shifter muxes).
//! 2. **[`BijectiveTlv`] (Cinderella/Longfellow angelic skeleton):** parses `ASN.1 DER` (`X.509`),
//!    `RFC 8949 §4.2 dCBOR`, or `RFC 8446 §5.2 TLS 1.3` records outside the circuit into a flat
//!    token skeleton, checked in `O(T)` `SliceView` reads with strict minimal-length canonicality,
//!    container depth-stack invariants, and bijective cursor coverage.
//! 3. **[`ShoutDfa`] (table-driven byte automaton):** evaluates `s_{i+1} = T_DFA[s_i || byte_i]`
//!    in `1` `Binary Shout` lookup per byte, enforcing exact characteristic-2 1-hotness
//!    (`e1 = 1 ∧ e2 = 0` on `B = 4` chunks so Hamming-weight-3 forgeries are rejected).

/// Pack a byte buffer into little-endian 64-bit aligned words (matching `packWordsLE`).
/// Includes one trailing zero word so `word_idx + 1` is always in bounds for `off < buf.len()`.
pub fn pack_words_le(buf: &[u8]) -> Vec<u64> {
    let n_words = buf.len().div_ceil(8);
    let mut out = vec![0u64; n_words + 1];
    for (i, &b) in buf.iter().enumerate() {
        out[i / 8] |= u64::from(b) << (8 * (i % 8));
    }
    out
}

/// Low-`len`-byte mask in `u64` (matching `sliceViewMask`).
#[inline]
pub const fn slice_view_mask(len: usize) -> u64 {
    if len >= 8 {
        u64::MAX
    } else if len == 0 {
        0
    } else {
        (1u64 << (8 * len)) - 1
    }
}

/// Combine two consecutive aligned 64-bit words `w0`, `w1` at byte shift `byte_shift < 8`
/// and mask to `len <= 8` bytes (matching `sliceViewCombine`).
#[inline]
pub const fn slice_view_combine(w0: u64, w1: u64, byte_shift: usize, len: usize) -> u64 {
    let bit_shift = 8 * byte_shift;
    let combined = if byte_shift == 0 {
        w0
    } else {
        (w0 >> bit_shift) | (w1 << (64 - bit_shift))
    };
    combined & slice_view_mask(len)
}

/// `O(1)` unaligned subword read of `len <= 8` bytes at `off` from packed `u64` words via
/// exactly `2` aligned word lookups (`off / 8` and `off / 8 + 1`, matching `sliceViewRead`).
#[inline]
pub fn slice_view_read(words: &[u64], off: usize, len: usize) -> u64 {
    let word_idx = off / 8;
    let byte_shift = off % 8;
    let w0 = words.get(word_idx).copied().unwrap_or(0);
    let w1 = words.get(word_idx + 1).copied().unwrap_or(0);
    slice_view_combine(w0, w1, byte_shift, len)
}

/// Reference byte-level little-endian read of `len <= 8` bytes at `off` (matching `readBytesLE`).
pub fn read_bytes_le(buf: &[u8], off: usize, len: usize) -> u64 {
    let mut acc = 0u64;
    for j in 0..len.min(8) {
        let b = buf.get(off + j).copied().unwrap_or(0);
        acc |= u64::from(b) << (8 * j);
    }
    acc
}

/// Zero-copy `SliceView` handle over a committed little-endian 64-bit word segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceView<'a> {
    words: &'a [u64],
    byte_len: usize,
}

impl<'a> SliceView<'a> {
    pub fn new(words: &'a [u64], byte_len: usize) -> Self {
        Self { words, byte_len }
    }

    pub fn byte_len(&self) -> usize {
        self.byte_len
    }

    /// `O(1)` unaligned subword read (`<= 8` bytes) at `off`.
    pub fn read_le(&self, off: usize, len: usize) -> Option<u64> {
        if len > 8 || off.checked_add(len)? > self.byte_len {
            return None;
        }
        Some(slice_view_read(self.words, off, len))
    }

    /// `O(1)` unaligned header read (zero-padded past `byte_len` for short trailing tokens).
    pub fn read_header_5(&self, off: usize) -> u64 {
        slice_view_read(self.words, off, 5)
    }
}

// ============================================================================
// Primitive 2: `BijectiveTlv` (`ASN.1 DER`, `RFC 8949 §4.2 dCBOR`, `TLS 1.3`)
// ============================================================================

/// Supported canonical wire framing formats (matching `TlvFormat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlvFormat {
    /// ASN.1 DER (`X.509` certificates, SPKI, signatures): strict minimal lengths.
    Der,
    /// RFC 8949 §4.2 canonical dCBOR: strict minimal integer/length heads.
    Dcbor,
    /// RFC 8446 §5.2 TLS 1.3 record framing: `[content_type, 0x03, 0x03, len_hi, len_lo]`.
    Tls13,
}

/// One angelic token in a prover-supplied TLV skeleton (matching `TlvToken`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlvToken {
    pub off: usize,
    pub tag: u8,
    pub hdr_len: usize,
    pub val_len: usize,
    pub depth: usize,
    pub is_constructed: bool,
}

/// Explicitly extracted parsed TLV field (matching `ParsedTlvField`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedTlvField {
    pub off: usize,
    pub tag: u8,
    pub hdr_len: usize,
    pub val_len: usize,
    pub depth: usize,
    pub is_constructed: bool,
    pub val_offset: usize,
    pub val_prefix: u64,
}

#[inline]
fn byte_of_word(w: u64, k: usize) -> u8 {
    ((w >> (8 * k)) & 0xFF) as u8
}

/// Check canonical header bytes `(b0..b4)` against `tok` (matching `checkCanonicalHeaderBytes`).
pub fn check_canonical_header_bytes(
    fmt: TlvFormat,
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    b4: u8,
    tok: &TlvToken,
) -> bool {
    match fmt {
        TlvFormat::Der => {
            if tok.tag != b0 {
                return false;
            }
            if b1 < 0x80 {
                tok.hdr_len == 2 && tok.val_len == usize::from(b1)
            } else if b1 == 0x81 {
                tok.hdr_len == 3 && b2 >= 0x80 && tok.val_len == usize::from(b2)
            } else if b1 == 0x82 {
                let l = (usize::from(b2) << 8) | usize::from(b3);
                tok.hdr_len == 4 && l >= 0x100 && tok.val_len == l
            } else {
                false
            }
        }
        TlvFormat::Dcbor => {
            let maj = b0 >> 5;
            let ai = b0 & 31;
            let check_len = |arg: usize| -> bool {
                if maj == 2 || maj == 3 {
                    !tok.is_constructed && tok.val_len == arg
                } else if maj == 0 || maj == 1 {
                    !tok.is_constructed && tok.val_len == 0
                } else if maj == 4 || maj == 5 {
                    tok.is_constructed
                } else {
                    false
                }
            };
            if tok.tag != b0 {
                return false;
            }
            if ai < 24 {
                tok.hdr_len == 1 && check_len(usize::from(ai))
            } else if ai == 24 {
                tok.hdr_len == 2 && b1 >= 24 && check_len(usize::from(b1))
            } else if ai == 25 {
                let l = (usize::from(b1) << 8) | usize::from(b2);
                tok.hdr_len == 3 && l >= 256 && check_len(l)
            } else if ai == 26 {
                let l = (usize::from(b1) << 24)
                    | (usize::from(b2) << 16)
                    | (usize::from(b3) << 8)
                    | usize::from(b4);
                tok.hdr_len == 5 && l >= 65536 && check_len(l)
            } else {
                false
            }
        }
        TlvFormat::Tls13 => {
            let l = (usize::from(b3) << 8) | usize::from(b4);
            tok.tag == b0 && b1 == 0x03 && b2 == 0x03 && tok.hdr_len == 5 && tok.val_len == l
        }
    }
}

/// Verify an angelic `BijectiveTlv` token skeleton in `O(T)` `SliceView` reads (matching
/// `Dsig.Compiler.ZeroCopyParser.checkBijectiveTlv`).
pub fn check_bijective_tlv(fmt: TlvFormat, view: &SliceView<'_>, tokens: &[TlvToken]) -> bool {
    let buf_len = view.byte_len();
    let mut cur_off = 0usize;
    let mut stack: Vec<usize> = Vec::new();
    for tok in tokens {
        while stack.last() == Some(&cur_off) {
            stack.pop();
        }
        let Some(val_off) = tok.off.checked_add(tok.hdr_len) else {
            return false;
        };
        let Some(tok_end) = val_off.checked_add(tok.val_len) else {
            return false;
        };
        let within_parent = stack.last().is_none_or(|&p_end| tok_end <= p_end);
        let hw = view.read_header_5(tok.off);
        let hdr_ok = check_canonical_header_bytes(
            fmt,
            byte_of_word(hw, 0),
            byte_of_word(hw, 1),
            byte_of_word(hw, 2),
            byte_of_word(hw, 3),
            byte_of_word(hw, 4),
            tok,
        );
        if tok.off != cur_off
            || tok.depth != stack.len()
            || tok.hdr_len == 0
            || tok_end > buf_len
            || !within_parent
            || !hdr_ok
        {
            return false;
        }
        if tok.is_constructed {
            stack.push(tok_end);
            cur_off = val_off;
        } else {
            cur_off = tok_end;
        }
    }
    while stack.last() == Some(&cur_off) {
        stack.pop();
    }
    cur_off == buf_len && stack.is_empty()
}

/// Explicit parsed-field extractor over packed `Word64` memory (matching `extractTlvFields`).
pub fn extract_tlv_fields(view: &SliceView<'_>, tokens: &[TlvToken]) -> Vec<ParsedTlvField> {
    tokens
        .iter()
        .map(|tok| {
            let val_offset = tok.off + tok.hdr_len;
            let val_prefix = slice_view_read(view.words, val_offset, tok.val_len.min(8));
            ParsedTlvField {
                off: tok.off,
                tag: tok.tag,
                hdr_len: tok.hdr_len,
                val_len: tok.val_len,
                depth: tok.depth,
                is_constructed: tok.is_constructed,
                val_offset,
                val_prefix,
            }
        })
        .collect()
}

/// Angelic out-of-circuit DER skeleton extractor for ASN.1 DER / X.509 buffers.
pub fn parse_der_skeleton(buf: &[u8]) -> Option<Vec<TlvToken>> {
    fn go(buf: &[u8], start: usize, end: usize, depth: usize, out: &mut Vec<TlvToken>) -> Option<()> {
        let mut pos = start;
        while pos < end {
            let tag = *buf.get(pos)?;
            let b1 = *buf.get(pos + 1)?;
            let (hdr_len, val_len) = if b1 < 0x80 {
                (2usize, usize::from(b1))
            } else if b1 == 0x81 {
                let l = usize::from(*buf.get(pos + 2)?);
                if l < 0x80 {
                    return None;
                }
                (3, l)
            } else if b1 == 0x82 {
                let l = (usize::from(*buf.get(pos + 2)?) << 8) | usize::from(*buf.get(pos + 3)?);
                if l < 0x100 {
                    return None;
                }
                (4, l)
            } else {
                return None;
            };
            let val_start = pos.checked_add(hdr_len)?;
            let tok_end = val_start.checked_add(val_len)?;
            if tok_end > end {
                return None;
            }
            // Bit 5 of DER tag indicates constructed (SEQUENCE 0x30, SET 0x31, context [n] 0xA0..).
            let is_constructed = (tag & 0x20) != 0;
            out.push(TlvToken {
                off: pos,
                tag,
                hdr_len,
                val_len,
                depth,
                is_constructed,
            });
            if is_constructed {
                go(buf, val_start, tok_end, depth + 1, out)?;
            }
            pos = tok_end;
        }
        Some(())
    }
    let mut out = Vec::new();
    go(buf, 0, buf.len(), 0, &mut out)?;
    Some(out)
}

// ============================================================================
// Primitive 3: `ShoutDfa` (Table-Driven Byte Automaton + Exact Char-2 1-Hotness)
// ============================================================================

/// Characteristic-2 first elementary symmetric polynomial `e1 = b0 ^ b1 ^ b2 ^ b3`.
#[inline]
pub const fn char2_e1(bits: [bool; 4]) -> bool {
    bits[0] ^ bits[1] ^ bits[2] ^ bits[3]
}

/// Characteristic-2 second elementary symmetric polynomial `e2 = XOR_{i < j} (b_i & b_j)`.
#[inline]
pub const fn char2_e2(bits: [bool; 4]) -> bool {
    (bits[0] & bits[1])
        ^ (bits[0] & bits[2])
        ^ (bits[0] & bits[3])
        ^ (bits[1] & bits[2])
        ^ (bits[1] & bits[3])
        ^ (bits[2] & bits[3])
}

/// Exact characteristic-2 1-hotness check on a `B = 4` indicator chunk:
/// `e1 = 1 ∧ e2 = 0` holds iff Hamming weight is EXACTLY `1` (rejecting weight-3 forgeries!).
#[inline]
pub const fn char2_one_hot4(bits: [bool; 4]) -> bool {
    char2_e1(bits) && !char2_e2(bits)
}

/// Table-driven byte automaton backed by one flat public `Binary Shout` table `T[s * 256 + byte]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutDfa {
    pub num_states: usize,
    pub init: usize,
    pub accepting: Vec<bool>,
    /// Flat transition table of length `num_states * 256`: `table[s * 256 + b] = next_state`.
    pub table: Vec<u64>,
}

impl ShoutDfa {
    pub fn from_fn(
        num_states: usize,
        init: usize,
        accept: impl Fn(usize) -> bool,
        step: impl Fn(usize, u8) -> usize,
    ) -> Self {
        assert!(init < num_states);
        let accepting = (0..num_states).map(&accept).collect();
        let mut table = Vec::with_capacity(num_states * 256);
        for s in 0..num_states {
            for b in 0..=255u8 {
                let nxt = step(s, b);
                assert!(nxt < num_states);
                table.push(nxt as u64);
            }
        }
        Self {
            num_states,
            init,
            accepting,
            table,
        }
    }

    /// Generate the explicit honest state trace `s_0, s_1, ..., s_n` (`1` Shout lookup per byte).
    pub fn honest_trace(&self, bytes: &[u8]) -> Vec<usize> {
        let mut states = Vec::with_capacity(bytes.len() + 1);
        let mut cur = self.init;
        states.push(cur);
        for &b in bytes {
            cur = self.table[cur * 256 + usize::from(b)] as usize;
            states.push(cur);
        }
        states
    }

    /// Verify a witness trace against the flat Shout table and accepting set (matching
    /// `Dsig.Compiler.ZeroCopyParser.checkShoutDfa`).
    pub fn verify_trace(&self, bytes: &[u8], states: &[usize]) -> bool {
        if states.len() != bytes.len() + 1 || states[0] != self.init {
            return false;
        }
        for (i, &b) in bytes.iter().enumerate() {
            let s0 = states[i];
            let s1 = states[i + 1];
            if s0 >= self.num_states || self.table[s0 * 256 + usize::from(b)] != s1 as u64 {
                return false;
            }
        }
        let last = *states.last().unwrap();
        last < self.num_states && self.accepting[last]
    }
}

/// HTTP/1.1 `\r\n\r\n` header-boundary detector DFA (matching `httpHeaderEndDfa` in Lean).
pub fn http_header_end_dfa() -> ShoutDfa {
    ShoutDfa::from_fn(
        5,
        0,
        |q| q == 4,
        |q, b| match q {
            4 => 4,
            0 => usize::from(b == b'\r'),
            1 => {
                if b == b'\n' {
                    2
                } else if b == b'\r' {
                    1
                } else {
                    0
                }
            }
            2 => {
                if b == b'\r' {
                    3
                } else {
                    0
                }
            }
            3 => {
                if b == b'\n' {
                    4
                } else if b == b'\r' {
                    1
                } else {
                    0
                }
            }
            _ => 0,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_view_matches_byte_reads_at_every_alignment_and_length() {
        let buf: Vec<u8> = (0..40u8).map(|i| i.wrapping_mul(37).wrapping_add(11)).collect();
        let words = pack_words_le(&buf);
        let view = SliceView::new(&words, buf.len());
        for off in 0..buf.len() {
            for len in 1..=8.min(buf.len() - off) {
                let got = view.read_le(off, len).unwrap();
                let want = read_bytes_le(&buf, off, len);
                assert_eq!(got, want, "off={off} len={len}");
            }
        }
        assert!(view.read_le(buf.len() - 3, 4).is_none());
    }

    #[test]
    fn bijective_tlv_accepts_canonical_der_dcbor_tls13_and_rejects_mutations() {
        // 1. Canonical X.509-shaped DER SEQUENCE { INTEGER 0x02, OCTET STRING "hi" }
        let der = [0x30u8, 0x07, 0x02, 0x01, 0x02, 0x04, 0x02, 0x68, 0x69];
        let words = pack_words_le(&der);
        let view = SliceView::new(&words, der.len());
        let toks = parse_der_skeleton(&der).expect("valid DER");
        assert_eq!(toks.len(), 3);
        assert!(check_bijective_tlv(TlvFormat::Der, &view, &toks));
        let fields = extract_tlv_fields(&view, &toks);
        assert_eq!(fields[1].val_prefix, 0x02);
        assert_eq!(fields[2].val_prefix, u64::from_le_bytes([0x68, 0x69, 0, 0, 0, 0, 0, 0]));

        // Non-minimal BER length `0x81 0x01` rejected:
        let non_min_der = [0x02u8, 0x81, 0x01, 0x02];
        let nm_words = pack_words_le(&non_min_der);
        let nm_view = SliceView::new(&nm_words, non_min_der.len());
        assert!(parse_der_skeleton(&non_min_der).is_none());
        assert!(!check_bijective_tlv(
            TlvFormat::Der,
            &nm_view,
            &[TlvToken { off: 0, tag: 0x02, hdr_len: 3, val_len: 1, depth: 0, is_constructed: false }],
        ));

        // Gap in token skeleton rejected:
        assert!(!check_bijective_tlv(TlvFormat::Der, &view, &[toks[0], toks[2]]));

        // 2. Canonical dCBOR `[h'aabb']` accepted, non-canonical `0x18 0x05` rejected:
        let dcbor = [0x81u8, 0x42, 0xAA, 0xBB];
        let dw = pack_words_le(&dcbor);
        let dv = SliceView::new(&dw, dcbor.len());
        let dtoks = [
            TlvToken { off: 0, tag: 0x81, hdr_len: 1, val_len: 3, depth: 0, is_constructed: true },
            TlvToken { off: 1, tag: 0x42, hdr_len: 1, val_len: 2, depth: 1, is_constructed: false },
        ];
        assert!(check_bijective_tlv(TlvFormat::Dcbor, &dv, &dtoks));
        let bad_dcbor = [0x18u8, 0x05];
        let bdw = pack_words_le(&bad_dcbor);
        let bdv = SliceView::new(&bdw, bad_dcbor.len());
        assert!(!check_bijective_tlv(
            TlvFormat::Dcbor,
            &bdv,
            &[TlvToken { off: 0, tag: 0x18, hdr_len: 2, val_len: 0, depth: 0, is_constructed: false }],
        ));

        // 3. TLS 1.3 record accepted, trailing byte rejected:
        let tls = [0x17u8, 0x03, 0x03, 0x00, 0x04, b'P', b'I', b'N', b'G'];
        let tw = pack_words_le(&tls);
        let tv = SliceView::new(&tw, tls.len());
        let ttoks = [TlvToken { off: 0, tag: 0x17, hdr_len: 5, val_len: 4, depth: 0, is_constructed: false }];
        assert!(check_bijective_tlv(TlvFormat::Tls13, &tv, &ttoks));
        let tls_junk = [0x17u8, 0x03, 0x03, 0x00, 0x04, b'P', b'I', b'N', b'G', 0x00];
        let tjw = pack_words_le(&tls_junk);
        let tjv = SliceView::new(&tjw, tls_junk.len());
        assert!(!check_bijective_tlv(TlvFormat::Tls13, &tjv, &ttoks));
    }

    #[test]
    fn shout_dfa_and_char2_one_hot4_reject_weight3_forgery() {
        for mask in 0..16u8 {
            let bits = [
                (mask & 1) != 0,
                (mask & 2) != 0,
                (mask & 4) != 0,
                (mask & 8) != 0,
            ];
            let weight = mask.count_ones();
            assert_eq!(char2_one_hot4(bits), weight == 1, "mask={mask:#06b}");
        }
        // Weight-3 forgery passes e1 alone, rejected by e2:
        let w3 = [true, true, true, false];
        assert!(char2_e1(w3));
        assert!(char2_e2(w3));
        assert!(!char2_one_hot4(w3));

        // HTTP/1.1 header boundary DFA:
        let dfa = http_header_end_dfa();
        let ok = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}";
        let tr = dfa.honest_trace(ok);
        assert!(dfa.verify_trace(ok, &tr));
        // Mutating one state inside the trace is rejected:
        let mut forged = tr.clone();
        forged[20] = 4;
        assert!(!dfa.verify_trace(ok, &forged));
        // Missing CRLFCRLF is rejected:
        let bad = b"HTTP/1.1 200 OK\r\nHost: x\r\n";
        assert!(!dfa.verify_trace(bad, &dfa.honest_trace(bad)));
    }
}
