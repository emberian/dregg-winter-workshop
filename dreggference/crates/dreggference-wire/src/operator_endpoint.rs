// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc layout of an operator's on-chain endpoint record (`DRGOPEP1`) and its
//! `PUBLISH_OPERATOR_ENDPOINT` instruction.
//!
//! The registry says who an operator is (`OperatorNodeIdentity`), what it stakes
//! (`OperatorBond`) and which models exist (`ModelRecord`). This record says where the operator
//! can be reached: the URL that serves its signed service offer
//! ([`crate::service_offer`]) and the session endpoints a buyer connects to. A buyer reads the
//! record from the chain, fetches the offer from [`kind::OFFER`], and accepts the offer only if
//! every endpoint it names is one the record lists.
//!
//! The record lives at `[SEED_OPERATOR_ENDPOINT, operator]`. Only the key that owns the
//! operator's active bond writes it; an empty body closes it and returns its rent.
//!
//! Entries are `kind u8 | len u8 | bytes[len]`, back to back, [`MAX_ENTRIES_LEN`] bytes in all.
//! The program checks the framing, that every kind is non-zero, and that URL kinds hold
//! only the bytes [`url_byte`] allows; it does not interpret the bytes further.

/// `[SEED_OPERATOR_ENDPOINT, operator]`.
pub const SEED_OPERATOR_ENDPOINT: &[u8] = b"endpoint";
/// Account discriminator.
pub const DISC: [u8; 8] = *b"DRGOPEP1";
/// Longest entry list one record carries.
pub const MAX_ENTRIES_LEN: usize = 256;
/// Opcode of `PUBLISH_OPERATOR_ENDPOINT`.
pub const PUBLISH_OPERATOR_ENDPOINT: u8 = 11;

/// What an entry's bytes are. Kinds `2..=5` are the reach lane's routes (`dreggference-reach`
/// reads and writes them through [`Entries`] and [`push_entry`]).
pub mod kind {
    /// `https://` URL serving the operator's signed service offer (`DRGOFFR1`).
    pub const OFFER: u8 = 1;
    /// iroh endpoint id: the 32-byte Ed25519 key its TLS handshake proves. One per route.
    pub const IROH_ID: u8 = 2;
    /// Reserved for an onion service descriptor.
    pub const ONION: u8 = 3;
    /// iroh relay URL, `https://host[:port]`, no path, query or userinfo.
    pub const IROH_RELAY: u8 = 4;
    /// Direct UDP socket hint: `0x04 | ipv4 (4) | port (u16 BE)` or `0x06 | ipv6 (16) | port`.
    pub const UDP: u8 = 5;
    /// `wss://` URL of an inference session endpoint.
    pub const SESSION: u8 = 6;
    /// Kinds whose bytes are a URL.
    pub const fn is_url(kind: u8) -> bool {
        matches!(kind, OFFER | IROH_RELAY | SESSION)
    }
    /// Whether `bytes` have the length `kind` requires (any length for other kinds).
    pub const fn fits(kind: u8, len: usize) -> bool {
        match kind {
            IROH_ID => len == 32,
            UDP => len == 7 || len == 19,
            _ => true,
        }
    }
    /// Kinds a buyer can reach a worker by: a session URL or an iroh endpoint.
    pub const fn reaches(kind: u8) -> bool {
        matches!(kind, SESSION | IROH_ID)
    }
}

/// Account order of `PUBLISH_OPERATOR_ENDPOINT`.
pub mod accounts {
    /// The bond's operator key: signer, writable (pays rent, receives it back on close).
    pub const OPERATOR: usize = 0;
    /// The operator's `OperatorBond` (`[b"operator", operator]`).
    pub const BOND: usize = 1;
    /// The endpoint record (`[b"endpoint", operator]`), writable.
    pub const ENDPOINT: usize = 2;
    pub const SYSTEM: usize = 3;
    pub const LEN: usize = 4;
}

/// Why an entry list is not well formed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntriesError {
    /// No entries, or more than [`MAX_ENTRIES_LEN`] bytes.
    Length,
    /// An entry runs past the end, has an empty body, or a length its kind does not allow.
    Framing,
    /// Kind `0`.
    ZeroKind,
    /// A URL kind holding a byte [`url_byte`] refuses.
    NotUrl,
}

/// Check the framing of an entry list (`kind u8 | len u8 | bytes`, at least one entry).
pub fn check_entries(entries: &[u8]) -> Result<(), EntriesError> {
    if entries.is_empty() || entries.len() > MAX_ENTRIES_LEN {
        return Err(EntriesError::Length);
    }
    let mut it = Entries { rest: entries };
    while !it.rest.is_empty() {
        let (k, body) = it.next_entry().ok_or(EntriesError::Framing)?;
        if k == 0 {
            return Err(EntriesError::ZeroKind);
        }
        if kind::is_url(k) && !body.iter().all(|b| url_byte(*b)) {
            return Err(EntriesError::NotUrl);
        }
        if !kind::fits(k, body.len()) {
            return Err(EntriesError::Framing);
        }
    }
    Ok(())
}

/// A byte RFC 3986 allows unescaped in a URL: printable ASCII except space, `"`, `<`, `>`, `\`,
/// `^`, `` ` ``, `{`, `|`, `}`. A URL entry therefore embeds in JSON or HTML unchanged.
pub const fn url_byte(b: u8) -> bool {
    matches!(b, 0x21..=0x7e) && !matches!(b, b'"' | b'<' | b'>' | b'\\' | b'^' | b'`' | b'{' | b'|' | b'}')
}

/// Iterator over `(kind, bytes)` of a well-formed entry list.
#[derive(Clone, Copy, Debug)]
pub struct Entries<'a> {
    rest: &'a [u8],
}

impl<'a> Entries<'a> {
    pub const fn new(entries: &'a [u8]) -> Self {
        Self { rest: entries }
    }

    fn next_entry(&mut self) -> Option<(u8, &'a [u8])> {
        let (&k, rest) = self.rest.split_first()?;
        let (&n, rest) = rest.split_first()?;
        let n = n as usize;
        if n == 0 || rest.len() < n {
            return None;
        }
        let (body, rest) = rest.split_at(n);
        self.rest = rest;
        Some((k, body))
    }
}

impl<'a> Iterator for Entries<'a> {
    type Item = (u8, &'a [u8]);
    fn next(&mut self) -> Option<Self::Item> {
        let item = self.next_entry();
        if item.is_none() {
            self.rest = &[];
        }
        item
    }
}

/// On-chain endpoint record of one operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperatorEndpoint {
    pub operator: [u8; 32],
    /// Slot of the last publication.
    pub published_slot: u64,
    pub bump: u8,
    pub len: u16,
    pub entries: [u8; MAX_ENTRIES_LEN],
}

impl OperatorEndpoint {
    pub const LEN: usize = 8 + 32 + 8 + 1 + 2 + MAX_ENTRIES_LEN;

    /// The published entry list.
    pub fn entries(&self) -> &[u8] {
        &self.entries[..self.len as usize]
    }

    /// `(kind, bytes)` of each published entry.
    pub fn iter(&self) -> Entries<'_> {
        Entries::new(self.entries())
    }

    /// The first entry of `k`.
    pub fn first(&self, k: u8) -> Option<&[u8]> {
        self.iter().find(|(kk, _)| *kk == k).map(|(_, b)| b)
    }

    /// Whether the record lists exactly this entry.
    pub fn lists(&self, k: u8, bytes: &[u8]) -> bool {
        self.iter().any(|(kk, b)| kk == k && b == bytes)
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN || self.len as usize > MAX_ENTRIES_LEN {
            return None;
        }
        dst[..8].copy_from_slice(&DISC);
        dst[8..40].copy_from_slice(&self.operator);
        dst[40..48].copy_from_slice(&self.published_slot.to_le_bytes());
        dst[48] = self.bump;
        dst[49..51].copy_from_slice(&self.len.to_le_bytes());
        dst[51..Self::LEN].copy_from_slice(&self.entries);
        Some(())
    }

    /// Decode a record; `None` unless its entry list is well formed.
    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != DISC {
            return None;
        }
        let len = u16::from_le_bytes([src[49], src[50]]);
        let mut entries = [0u8; MAX_ENTRIES_LEN];
        entries.copy_from_slice(&src[51..Self::LEN]);
        let rec = Self {
            operator: src[8..40].try_into().ok()?,
            published_slot: u64::from_le_bytes(src[40..48].try_into().ok()?),
            bump: src[48],
            len,
            entries,
        };
        if len as usize > MAX_ENTRIES_LEN || check_entries(rec.entries()).is_err() {
            return None;
        }
        Some(rec)
    }
}

/// `PUBLISH_OPERATOR_ENDPOINT` body: `len u16 | entries`. `len == 0` closes the record.
pub fn decode_publish(body: &[u8]) -> Option<&[u8]> {
    let (head, entries) = body.split_at_checked(2)?;
    let n = u16::from_le_bytes([head[0], head[1]]) as usize;
    if entries.len() != n {
        return None;
    }
    if n != 0 && check_entries(entries).is_err() {
        return None;
    }
    Some(entries)
}

/// Instruction data of `PUBLISH_OPERATOR_ENDPOINT` (`entries` empty closes the record).
#[cfg(feature = "alloc")]
pub fn encode_publish(entries: &[u8]) -> alloc::vec::Vec<u8> {
    let mut out = alloc::vec::Vec::with_capacity(3 + entries.len());
    out.push(PUBLISH_OPERATOR_ENDPOINT);
    out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
    out.extend_from_slice(entries);
    out
}

/// Append one `kind | len | bytes` entry; `None` if `bytes` is empty or over 255 bytes.
#[cfg(feature = "alloc")]
pub fn push_entry(out: &mut alloc::vec::Vec<u8>, kind: u8, bytes: &[u8]) -> Option<()> {
    let n = u8::try_from(bytes.len()).ok().filter(|n| *n != 0)?;
    out.push(kind);
    out.push(n);
    out.extend_from_slice(bytes);
    Some(())
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    fn sample() -> Vec<u8> {
        let mut e = Vec::new();
        push_entry(&mut e, kind::OFFER, b"https://op.example/v1/inference/offer").unwrap();
        push_entry(&mut e, kind::SESSION, b"wss://op.example/bonsai").unwrap();
        e
    }

    #[test]
    fn record_round_trips_and_lists_its_entries() {
        let e = sample();
        let mut rec = OperatorEndpoint {
            operator: [7; 32],
            published_slot: 9,
            bump: 254,
            len: e.len() as u16,
            entries: [0; MAX_ENTRIES_LEN],
        };
        rec.entries[..e.len()].copy_from_slice(&e);
        let mut buf = [0u8; OperatorEndpoint::LEN];
        rec.pack(&mut buf).unwrap();
        let back = OperatorEndpoint::unpack(&buf).unwrap();
        assert_eq!(back, rec);
        assert_eq!(back.first(kind::OFFER), Some(&b"https://op.example/v1/inference/offer"[..]));
        assert!(back.lists(kind::SESSION, b"wss://op.example/bonsai"));
        assert!(!back.lists(kind::SESSION, b"wss://op.example/other"));
        assert_eq!(back.iter().count(), 2);
    }

    #[test]
    fn entry_lists_are_framed_exactly() {
        assert_eq!(check_entries(&sample()), Ok(()));
        assert_eq!(check_entries(&[]), Err(EntriesError::Length));
        assert_eq!(check_entries(&[1, 3, b'a', b'b']), Err(EntriesError::Framing));
        assert_eq!(check_entries(&[1, 0]), Err(EntriesError::Framing));
        assert_eq!(check_entries(&[0, 1, b'a']), Err(EntriesError::ZeroKind));
        assert_eq!(check_entries(&[kind::SESSION, 2, b'a', b' ']), Err(EntriesError::NotUrl));
        assert_eq!(check_entries(&[kind::OFFER, 2, b'a', b'"']), Err(EntriesError::NotUrl));
        // Opaque kinds may carry any byte.
        assert_eq!(check_entries(&[9, 2, 0, 0xff]), Ok(()));
        let mut short = alloc::vec![kind::IROH_ID, 31];
        short.extend([0u8; 31]);
        assert_eq!(check_entries(&short), Err(EntriesError::Framing), "an iroh id is 32 bytes");
        let mut iroh = Vec::new();
        push_entry(&mut iroh, kind::IROH_ID, &[7; 32]).unwrap();
        push_entry(&mut iroh, kind::UDP, &[4, 10, 0, 0, 1, 0x1f, 0x90]).unwrap();
        assert_eq!(check_entries(&iroh), Ok(()));
        assert_eq!(check_entries(&[kind::UDP, 6, 4, 10, 0, 0, 1, 0x1f]), Err(EntriesError::Framing));
        assert_eq!(check_entries(&[9; MAX_ENTRIES_LEN + 1]), Err(EntriesError::Length));

        let body = encode_publish(&sample());
        assert_eq!(body[0], PUBLISH_OPERATOR_ENDPOINT);
        assert_eq!(decode_publish(&body[1..]), Some(&sample()[..]));
        assert_eq!(decode_publish(&[0, 0]), Some(&[][..]));
        assert_eq!(decode_publish(&body[1..body.len() - 1]), None);
    }
}
