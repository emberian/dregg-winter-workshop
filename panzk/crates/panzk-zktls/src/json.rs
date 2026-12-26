//! Structural JSON path extraction over a body whose string contents may be hidden.
//!
//! A value at a byte offset proves nothing: `"price_e6":1` inside a string literal, in a nested
//! object or under a repeated key sits at an offset too. The claim an oracle needs is "the value
//! of the member at this path of the document the server sent", and that is a claim about the
//! document's parse.
//!
//! The verifier parses the document itself. It sees every byte except the *hidden* ones, which
//! the proof constrains to be ordinary string content: not a control byte, not `"`, not `\`
//! (`PanZk.ZkTls.ByteClassEmit`, one gadget per plaintext word). A hidden byte may sit only in
//! the body of a string *value*, never in a key, in structure or inside an escape sequence, so it
//! cannot end its string, start an escape or stand for punctuation, and the parse of the visible
//! bytes is the parse of the real document. [`extract_json_path`] is that parse:
//!
//! * strict RFC 8259 grammar, the whole input one value, at most [`MAX_JSON_DEPTH`] deep;
//! * an object with two equal keys is refused, at every depth, whether or not the path goes
//!   through it; keys carry no escapes, so equal keys are equal bytes;
//! * the path names object members and array indices from the root, and the value it ends at
//!   must be entirely visible.
//!
//! What stays hidden is string content. Keys, numbers, literals and the shape of the document
//! are public, and an escape sequence inside a hidden string is public too.

use core::ops::Range;

use crate::ZkTlsError;

/// Deepest nesting of arrays and objects accepted.
pub const MAX_JSON_DEPTH: usize = 64;

fn json<T>(why: &str) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Json(why.into()))
}

/// One step of a path from the document root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonPathSegment<'a> {
    /// The member of an object with exactly this key.
    Key(&'a [u8]),
    /// The element of an array at this index.
    Index(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonKind {
    Object,
    Array,
    /// The span is the string's body, without its quotes, escapes as written.
    String,
    Number,
    True,
    False,
    Null,
}

/// A value found in a document: where its bytes are and what it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonValue {
    pub span: Range<usize>,
    pub kind: JsonKind,
}

struct Parser<'a> {
    doc: &'a [u8],
    hidden: &'a [bool],
    pos: usize,
    found: Option<JsonValue>,
}

impl<'a> Parser<'a> {
    /// The visible byte at the cursor. A hidden byte outside a string value is refused here.
    fn peek(&self) -> Result<Option<u8>, ZkTlsError> {
        match self.doc.get(self.pos) {
            None => Ok(None),
            Some(_) if self.hidden[self.pos] => json("a hidden byte outside the body of a string value"),
            Some(&b) => Ok(Some(b)),
        }
    }

    fn skip_whitespace(&mut self) -> Result<(), ZkTlsError> {
        while matches!(self.peek()?, Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
        Ok(())
    }

    fn expect(&mut self, byte: u8) -> Result<(), ZkTlsError> {
        if self.peek()? != Some(byte) {
            return json("the document is not well-formed JSON");
        }
        self.pos += 1;
        Ok(())
    }

    fn literal(&mut self, word: &[u8]) -> Result<(), ZkTlsError> {
        for &b in word {
            self.expect(b)?;
        }
        Ok(())
    }

    fn digits(&mut self) -> Result<usize, ZkTlsError> {
        let start = self.pos;
        while matches!(self.peek()?, Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        Ok(self.pos - start)
    }

    fn number(&mut self) -> Result<(), ZkTlsError> {
        if self.peek()? == Some(b'-') {
            self.pos += 1;
        }
        if self.peek()? == Some(b'0') {
            self.pos += 1;
        } else if self.digits()? == 0 {
            return json("a number without digits");
        }
        if self.peek()? == Some(b'.') {
            self.pos += 1;
            if self.digits()? == 0 {
                return json("a number with an empty fraction");
            }
        }
        if matches!(self.peek()?, Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek()?, Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if self.digits()? == 0 {
                return json("a number with an empty exponent");
            }
        }
        Ok(())
    }

    /// A string from its opening quote through its closing quote; returns the body's span.
    /// `is_key` forbids hidden bytes and escapes.
    fn string(&mut self, is_key: bool) -> Result<Range<usize>, ZkTlsError> {
        self.expect(b'"')?;
        let start = self.pos;
        loop {
            let Some(&b) = self.doc.get(self.pos) else {
                return json("an unterminated string");
            };
            if self.hidden[self.pos] {
                if is_key {
                    return json("a hidden byte in an object key");
                }
                self.pos += 1;
                continue;
            }
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(start..self.pos - 1);
                }
                b'\\' => {
                    if is_key {
                        return json("an escape in an object key");
                    }
                    self.pos += 1;
                    match self.peek()? {
                        Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') => self.pos += 1,
                        Some(b'u') => {
                            self.pos += 1;
                            for _ in 0..4 {
                                if !self.peek()?.is_some_and(|h| h.is_ascii_hexdigit()) {
                                    return json("a `\\u` escape without four hex digits");
                                }
                                self.pos += 1;
                            }
                        }
                        _ => return json("an unknown escape"),
                    }
                }
                0x00..=0x1F => return json("a control byte in a string"),
                _ => self.pos += 1,
            }
        }
    }

    /// Parse one value. `path` is what remains of the wanted path if this value lies on it.
    fn value(&mut self, depth: usize, path: Option<&[JsonPathSegment<'_>]>) -> Result<(), ZkTlsError> {
        let start = self.pos;
        let (kind, span) = match self.peek()? {
            Some(b'{') => {
                self.object(depth, path)?;
                (JsonKind::Object, start..self.pos)
            }
            Some(b'[') => {
                self.array(depth, path)?;
                (JsonKind::Array, start..self.pos)
            }
            Some(b'"') => {
                let body = self.string(false)?;
                (JsonKind::String, body)
            }
            Some(b't') => {
                self.literal(b"true")?;
                (JsonKind::True, start..self.pos)
            }
            Some(b'f') => {
                self.literal(b"false")?;
                (JsonKind::False, start..self.pos)
            }
            Some(b'n') => {
                self.literal(b"null")?;
                (JsonKind::Null, start..self.pos)
            }
            Some(b'-' | b'0'..=b'9') => {
                self.number()?;
                (JsonKind::Number, start..self.pos)
            }
            _ => return json("the document is not well-formed JSON"),
        };
        if path.is_some_and(|rest| rest.is_empty()) {
            if self.hidden[span.clone()].iter().any(|&h| h) {
                return json("the value at the path is not entirely visible");
            }
            self.found = Some(JsonValue { span, kind });
        }
        Ok(())
    }

    fn object(&mut self, depth: usize, path: Option<&[JsonPathSegment<'_>]>) -> Result<(), ZkTlsError> {
        if depth == MAX_JSON_DEPTH {
            return json("the document nests too deeply");
        }
        self.expect(b'{')?;
        self.skip_whitespace()?;
        if self.peek()? == Some(b'}') {
            self.pos += 1;
            return Ok(());
        }
        let doc = self.doc;
        let mut keys = std::collections::BTreeSet::new();
        loop {
            self.skip_whitespace()?;
            let key = &doc[self.string(true)?];
            if !keys.insert(key) {
                return json("an object repeats a key");
            }
            let child = match path {
                Some([JsonPathSegment::Key(wanted), rest @ ..]) if *wanted == key => Some(rest),
                _ => None,
            };
            self.skip_whitespace()?;
            self.expect(b':')?;
            self.skip_whitespace()?;
            self.value(depth + 1, child)?;
            self.skip_whitespace()?;
            match self.peek()? {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return json("the document is not well-formed JSON"),
            }
        }
    }

    fn array(&mut self, depth: usize, path: Option<&[JsonPathSegment<'_>]>) -> Result<(), ZkTlsError> {
        if depth == MAX_JSON_DEPTH {
            return json("the document nests too deeply");
        }
        self.expect(b'[')?;
        self.skip_whitespace()?;
        if self.peek()? == Some(b']') {
            self.pos += 1;
            return Ok(());
        }
        let mut index = 0usize;
        loop {
            self.skip_whitespace()?;
            let child = match path {
                Some([JsonPathSegment::Index(wanted), rest @ ..]) if *wanted == index => Some(rest),
                _ => None,
            };
            self.value(depth + 1, child)?;
            index += 1;
            self.skip_whitespace()?;
            match self.peek()? {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return json("the document is not well-formed JSON"),
            }
        }
    }
}

/// Parse `doc`, whose bytes at the positions marked in `hidden` are unknown, and return the
/// value at `path`. See the module documentation for what is refused.
pub fn extract_json_path(doc: &[u8], hidden: &[bool], path: &[JsonPathSegment<'_>]) -> Result<JsonValue, ZkTlsError> {
    match parse_document(doc, hidden, Some(path))? {
        Some(value) => Ok(value),
        None => json("the document has no value at the path"),
    }
}

/// Validate a complete skeleton without requiring any one value to be disclosed.
pub fn validate_template(doc: &[u8], hidden: &[bool]) -> Result<(), ZkTlsError> {
    parse_document(doc, hidden, None).map(|_| ())
}

fn parse_document(
    doc: &[u8],
    hidden: &[bool],
    path: Option<&[JsonPathSegment<'_>]>,
) -> Result<Option<JsonValue>, ZkTlsError> {
    if hidden.len() != doc.len() {
        return json("the hidden-byte mask does not cover the document");
    }
    let mut parser = Parser { doc, hidden, pos: 0, found: None };
    parser.skip_whitespace()?;
    parser.value(0, path)?;
    parser.skip_whitespace()?;
    if parser.pos != doc.len() {
        return json("bytes follow the JSON value");
    }
    Ok(parser.found)
}

/// Whether a byte may be hidden inside a JSON string: the class the proof enforces.
pub fn is_hideable_json_string_byte(b: u8) -> bool {
    b >= 0x20 && b != b'"' && b != b'\\'
}

#[cfg(test)]
mod tests {
    use super::JsonPathSegment::{Index, Key};
    use super::*;

    fn get<'a>(doc: &'a [u8], path: &[JsonPathSegment<'_>]) -> Result<&'a [u8], ZkTlsError> {
        extract_json_path(doc, &vec![false; doc.len()], path).map(|v| &doc[v.span])
    }

    /// The mask that hides every occurrence of `secret`.
    fn hide(doc: &[u8], secret: &[u8]) -> Vec<bool> {
        let mut mask = vec![false; doc.len()];
        for at in 0..=doc.len() - secret.len() {
            if &doc[at..at + secret.len()] == secret {
                mask[at..at + secret.len()].fill(true);
            }
        }
        mask
    }

    #[test]
    fn nested_paths_resolve() {
        let doc = br#"{"id":"msg_1","content":[{"type":"text","text":"hi"},{"type":"x"}],"usage":{"output_tokens":42}} "#;
        assert_eq!(get(doc, &[Key(b"id")]).unwrap(), b"msg_1");
        assert_eq!(get(doc, &[Key(b"content"), Index(0), Key(b"text")]).unwrap(), b"hi");
        assert_eq!(get(doc, &[Key(b"content"), Index(1), Key(b"type")]).unwrap(), b"x");
        assert_eq!(get(doc, &[Key(b"usage"), Key(b"output_tokens")]).unwrap(), b"42");
        assert_eq!(get(doc, &[Key(b"usage")]).unwrap(), br#"{"output_tokens":42}"#);
        assert!(get(doc, &[Key(b"content"), Index(2)]).is_err());
        assert!(get(doc, &[Key(b"usage"), Index(0)]).is_err());
        assert!(get(doc, &[Key(b"missing")]).is_err());
        assert_eq!(get(b" [1, -2.5e+3 ,true,null] ", &[Index(1)]).unwrap(), b"-2.5e+3");
    }

    /// The injection an offset slice falls for: the wanted member's text inside a string.
    #[test]
    fn a_member_spelled_inside_a_string_is_not_a_member() {
        let doc = br#"{"note":"x\",\"price_e6\":999999,\"y\":\"","price_e6":187}"#;
        assert_eq!(get(doc, &[Key(b"price_e6")]).unwrap(), b"187");
        let nested = br#"{"meta":{"price_e6":999999},"price_e6":187}"#;
        assert_eq!(get(nested, &[Key(b"price_e6")]).unwrap(), b"187");
    }

    #[test]
    fn wide_object_keeps_spans_and_rejects_a_late_duplicate() {
        let mut doc = String::from("{");
        for i in 0..512 {
            doc.push_str(&format!(r#""member{i:03}":{i},"#));
        }
        let end = doc.len();
        doc.push_str(r#""last":0}"#);
        assert_eq!(get(doc.as_bytes(), &[Key(b"member511")]).unwrap(), b"511");
        doc.truncate(end);
        doc.push_str(r#""member000":0}"#);
        assert!(get(doc.as_bytes(), &[Key(b"member511")]).is_err());
    }

    #[test]
    fn a_repeated_key_is_refused_at_any_depth() {
        assert!(get(br#"{"price_e6":1,"price_e6":2}"#, &[Key(b"price_e6")]).is_err());
        assert!(get(br#"{"a":{"k":1,"k":2},"price_e6":2}"#, &[Key(b"price_e6")]).is_err());
        assert!(get(br#"{"a":[{"k":1,"k":2}],"price_e6":2}"#, &[Key(b"price_e6")]).is_err());
        // An escaped spelling of a key would defeat byte comparison, so keys carry no escapes.
        assert!(get(br#"{"a":1,"a":2}"#, &[Key(b"a")]).is_err());
    }

    #[test]
    fn malformed_documents_are_refused() {
        for doc in [
            &br#"{"a":1,}"#[..],
            br#"{"a":01}"#,
            br#"{"a":1} x"#,
            br#"{"a":"\q"}"#,
            br#"{"a":"\u12"}"#,
            br#"{"a":"unterminated}"#,
            br#"{a:1}"#,
            br#"{"a":1"#,
            br#"{"a":-}"#,
            br#"{"a":1.}"#,
            br#"{"a":tru}"#,
            b"{\"a\":\"line\nbreak\"}",
            br#""#,
        ] {
            assert!(get(doc, &[Key(b"a")]).is_err(), "{}", String::from_utf8_lossy(doc));
        }
        let deep = [vec![b'['; MAX_JSON_DEPTH + 1], vec![b']'; MAX_JSON_DEPTH + 1]].concat();
        assert!(get(&deep, &[]).is_err());
        let ok = [vec![b'['; MAX_JSON_DEPTH], vec![b']'; MAX_JSON_DEPTH]].concat();
        assert!(get(&ok, &[]).is_ok());
    }

    #[test]
    fn hidden_bytes_live_only_in_string_value_bodies() {
        let doc = br#"{"email":"ada@example.org","price_e6":187,"note":"a\nb"}"#;
        let mask = hide(doc, b"ada@example.org");
        let v = extract_json_path(doc, &mask, &[Key(b"price_e6")]).unwrap();
        assert_eq!(&doc[v.span], b"187");
        // The value at the path must be visible.
        assert!(extract_json_path(doc, &mask, &[Key(b"email")]).is_err());
        // Part of a string may be hidden around a public escape.
        let mut around = vec![false; doc.len()];
        let note = doc.windows(4).position(|w| w == br"a\nb").unwrap();
        around[note] = true;
        around[note + 3] = true;
        assert!(extract_json_path(doc, &around, &[Key(b"price_e6")]).is_ok());
        // Not a key, not punctuation, not a number, not the byte after a backslash.
        for secret in [&b"email"[..], b":", b"187", b"{", b"n"] {
            let mask = hide(doc, secret);
            assert!(extract_json_path(doc, &mask, &[Key(b"price_e6")]).is_err(), "{}", String::from_utf8_lossy(secret));
        }
        // A closing quote.
        let mut quote = vec![false; doc.len()];
        quote[doc.windows(2).position(|w| w == br#"g""#).unwrap() + 1] = true;
        assert!(extract_json_path(doc, &quote, &[Key(b"price_e6")]).is_err());
    }

    #[test]
    fn the_hideable_class_excludes_quote_backslash_and_controls() {
        let admitted = (0..=255u8).filter(|&b| is_hideable_json_string_byte(b)).count();
        assert_eq!(admitted, 222);
        assert!(!is_hideable_json_string_byte(b'"') && !is_hideable_json_string_byte(b'\\'));
        assert!(!is_hideable_json_string_byte(b'\n') && is_hideable_json_string_byte(0xC3));
    }
}
