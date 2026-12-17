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

/// What an entry's bytes are. Kinds `2`, `4` and `5` together are an iroh [`Route`].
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
    /// Path of a Unix socket on the buyer's own host: an operator on the same machine. It
    /// reaches nobody elsewhere, so a published endpoint record has no use for it.
    pub const LOCAL: u8 = 7;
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
    /// Kinds a buyer can reach a worker by: a session URL, an iroh endpoint or a local socket.
    pub const fn reaches(kind: u8) -> bool {
        matches!(kind, SESSION | IROH_ID | LOCAL)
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

/// Where an iroh endpoint is reached: kinds [`kind::IROH_ID`], [`kind::IROH_RELAY`] and
/// [`kind::UDP`] of an entry list, and the text a provider directory, `reach-bridge` and
/// `market-node` read and write:
///
/// `iroh://ID[@IP:PORT[,IP:PORT]...][?relay=URL[&relay=URL]...]`
///
/// with `ID` 64 lowercase hex digits and each relay `https://host[:port]/`, host in lowercase
/// and no explicit port 443 (the form a URL parser writes back). An entry carries a relay
/// without its trailing slash. The ID is what the dialer's handshake must prove; the sockets
/// and relays only say where to send packets. Checking that the ID is a valid Ed25519 point
/// is left to the transport (`dreggference_node::paid_service::peer`).
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Route {
    pub id: [u8; 32],
    pub direct: alloc::vec::Vec<core::net::SocketAddr>,
    /// Canonical relay URLs, each ending in `/`.
    pub relays: alloc::vec::Vec<alloc::string::String>,
}

/// Why a route is not well formed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteError {
    /// Not `iroh://ID...`, or an ID that is not 64 lowercase hex digits.
    Form,
    /// A direct socket that is not a numeric unicast address with a nonzero port.
    Socket,
    /// A relay that is not `https://host[:port]/` in canonical form.
    Relay,
    /// More than [`Route::MAX`] sockets or relays, or one listed twice.
    Count,
    /// An entry list without exactly one endpoint ID, or not framed.
    Entries,
}

#[cfg(feature = "alloc")]
impl Route {
    /// At most this many sockets, and this many relays.
    pub const MAX: usize = 4;
    /// Longest relay URL.
    pub const MAX_RELAY: usize = 200;

    pub fn parse(text: &str) -> Result<Self, RouteError> {
        let rest = text.strip_prefix("iroh://").ok_or(RouteError::Form)?;
        let (authority, query) = match rest.split_once('?') {
            Some((a, q)) => (a, Some(q)),
            None => (rest, None),
        };
        let (id, sockets) = match authority.split_once('@') {
            Some((id, s)) => (id, Some(s)),
            None => (authority, None),
        };
        let mut route = Self { id: hex32(id)?, direct: alloc::vec::Vec::new(), relays: alloc::vec::Vec::new() };
        if let Some(sockets) = sockets {
            for s in sockets.split(',') {
                route.add_socket(s.parse().map_err(|_| RouteError::Socket)?)?;
            }
        }
        if let Some(query) = query {
            for pair in query.split('&') {
                route.add_relay(pair.strip_prefix("relay=").ok_or(RouteError::Form)?)?;
            }
        }
        Ok(route)
    }

    fn add_socket(&mut self, addr: core::net::SocketAddr) -> Result<(), RouteError> {
        let ip = addr.ip();
        let mapped = matches!(ip, core::net::IpAddr::V6(v6) if v6.to_ipv4_mapped().is_some());
        if ip.is_unspecified() || ip.is_multicast() || mapped || addr.port() == 0 {
            return Err(RouteError::Socket);
        }
        if self.direct.len() == Self::MAX || self.direct.contains(&addr) {
            return Err(RouteError::Count);
        }
        self.direct.push(addr);
        Ok(())
    }

    fn add_relay(&mut self, url: &str) -> Result<(), RouteError> {
        let url = relay(url)?;
        if self.relays.len() == Self::MAX || self.relays.contains(&url) {
            return Err(RouteError::Count);
        }
        self.relays.push(url);
        Ok(())
    }

    pub fn to_text(&self) -> alloc::string::String {
        use core::fmt::Write;
        let mut out = alloc::string::String::from("iroh://");
        for b in self.id {
            let _ = write!(out, "{b:02x}");
        }
        for (i, a) in self.direct.iter().enumerate() {
            let _ = write!(out, "{}{a}", if i == 0 { '@' } else { ',' });
        }
        for (i, r) in self.relays.iter().enumerate() {
            let _ = write!(out, "{}{r}", if i == 0 { "?relay=" } else { "&relay=" });
        }
        out
    }

    /// The ID, then each relay, then each socket, as entries.
    pub fn to_entries(&self) -> alloc::vec::Vec<u8> {
        let mut out = alloc::vec::Vec::new();
        let _ = push_entry(&mut out, kind::IROH_ID, &self.id);
        for r in &self.relays {
            let _ = push_entry(&mut out, kind::IROH_RELAY, r.trim_end_matches('/').as_bytes());
        }
        for a in &self.direct {
            let mut bytes = match a.ip() {
                core::net::IpAddr::V4(ip) => [&[4u8][..], &ip.octets()].concat(),
                core::net::IpAddr::V6(ip) => [&[6u8][..], &ip.octets()].concat(),
            };
            bytes.extend_from_slice(&a.port().to_be_bytes());
            let _ = push_entry(&mut out, kind::UDP, &bytes);
        }
        out
    }

    /// The route an entry list names. Other kinds (the offer URL, a session URL) are not part
    /// of it; exactly one endpoint ID is.
    pub fn from_entries(entries: &[u8]) -> Result<Self, RouteError> {
        check_entries(entries).map_err(|_| RouteError::Entries)?;
        let mut id = None;
        let mut route = Self { id: [0; 32], direct: alloc::vec::Vec::new(), relays: alloc::vec::Vec::new() };
        for (k, bytes) in Entries::new(entries) {
            match k {
                kind::IROH_ID if id.is_none() => id = Some(<[u8; 32]>::try_from(bytes).map_err(|_| RouteError::Entries)?),
                kind::IROH_ID => return Err(RouteError::Entries),
                kind::IROH_RELAY => {
                    let text = core::str::from_utf8(bytes).map_err(|_| RouteError::Relay)?;
                    route.add_relay(&alloc::format!("{text}/"))?;
                }
                kind::UDP => {
                    let port = u16::from_be_bytes([bytes[bytes.len() - 2], bytes[bytes.len() - 1]]);
                    let ip: core::net::IpAddr = match (bytes[0], bytes.len()) {
                        (4, 7) => <[u8; 4]>::try_from(&bytes[1..5]).unwrap().into(),
                        (6, 19) => <[u8; 16]>::try_from(&bytes[1..17]).unwrap().into(),
                        _ => return Err(RouteError::Socket),
                    };
                    route.add_socket(core::net::SocketAddr::new(ip, port))?;
                }
                _ => {}
            }
        }
        route.id = id.ok_or(RouteError::Entries)?;
        Ok(route)
    }
}

#[cfg(feature = "alloc")]
fn hex32(text: &str) -> Result<[u8; 32], RouteError> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return Err(RouteError::Form);
    }
    let mut out = [0u8; 32];
    for (i, pair) in bytes.chunks(2).enumerate() {
        out[i] = digit(pair[0]).zip(digit(pair[1])).map(|(h, l)| h << 4 | l).ok_or(RouteError::Form)?;
    }
    Ok(out)
}

/// `https://host[:port]` with an optional trailing `/`, returned with it.
#[cfg(feature = "alloc")]
fn relay(url: &str) -> Result<alloc::string::String, RouteError> {
    let rest = url.strip_prefix("https://").ok_or(RouteError::Relay)?;
    let authority = rest.strip_suffix('/').unwrap_or(rest);
    let (host, port) = if authority.starts_with('[') {
        let end = authority.find(']').ok_or(RouteError::Relay)? + 1;
        (&authority[..end], authority[end..].strip_prefix(':'))
    } else {
        match authority.split_once(':') {
            Some((h, p)) => (h, Some(p)),
            None => (authority, None),
        }
    };
    if host.len() + port.map_or(0, |p| p.len() + 1) != authority.len() {
        return Err(RouteError::Relay);
    }
    let port = match port {
        None => None,
        Some(p) => match p.parse::<u16>() {
            // A URL parser drops the default port and leading zeros.
            Ok(n) if n != 0 && n != 443 && !p.starts_with('0') && p.bytes().all(|c| c.is_ascii_digit()) => Some(n),
            _ => return Err(RouteError::Relay),
        },
    };
    let valid_host = if let Some(v6) = host.strip_prefix('[').and_then(|h| h.strip_suffix(']')) {
        v6.parse::<core::net::Ipv6Addr>().is_ok_and(|ip| alloc::format!("{ip}") == v6)
    } else {
        !host.is_empty()
            && host.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'.' || c == b'-')
            && !host.starts_with('.')
            && !host.contains("..")
    };
    if !valid_host || url.len() > Route::MAX_RELAY {
        return Err(RouteError::Relay);
    }
    Ok(match port {
        Some(p) => alloc::format!("https://{host}:{p}/"),
        None => alloc::format!("https://{host}/"),
    })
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
    fn a_route_is_the_same_as_text_and_as_entries() {
        let id = "a57cad8c5693469526862eedb9276102e5ebb2d49dccffa2bd984c78f70659b6";
        for text in [
            alloc::format!("iroh://{id}"),
            alloc::format!("iroh://{id}?relay=https://use1-1.relay.n0.iroh.link./"),
            alloc::format!("iroh://{id}@203.0.113.5:4433,[2001:db8::7]:4433?relay=https://127.0.0.1:3340/&relay=https://[::1]:9/"),
        ] {
            let route = Route::parse(&text).unwrap();
            assert_eq!(route.to_text(), text);
            assert_eq!(Route::from_entries(&route.to_entries()).unwrap(), route);
        }
        // A relay without its trailing slash is the same relay.
        assert_eq!(
            Route::parse(&alloc::format!("iroh://{id}?relay=https://relay.example.org")).unwrap().relays,
            ["https://relay.example.org/"]
        );
        // An entry carries the relay without the slash, and other kinds are not the route.
        let route = Route::parse(&alloc::format!("iroh://{id}?relay=https://relay.example.org/")).unwrap();
        let mut entries = sample();
        entries.extend(route.to_entries());
        assert!(entries.windows(25).any(|w| w == b"https://relay.example.org"));
        assert_eq!(Route::from_entries(&entries).unwrap(), route);
        assert_eq!(Route::from_entries(&sample()), Err(RouteError::Entries));
        let mut twice = route.to_entries();
        push_entry(&mut twice, kind::IROH_ID, &[1; 32]).unwrap();
        assert_eq!(Route::from_entries(&twice), Err(RouteError::Entries));
        let mut wildcard = route.to_entries();
        push_entry(&mut wildcard, kind::UDP, &[4, 0, 0, 0, 0, 0, 80]).unwrap();
        assert_eq!(Route::from_entries(&wildcard), Err(RouteError::Socket));
        for bad in [
            "@0.0.0.0:6000",
            "@[::]:6000",
            "@example.invalid:7001",
            "@127.0.0.1:0",
            "@224.0.0.1:5",
            "@[::ffff:198.51.100.1]:5678",
            "@127.0.0.1:1,127.0.0.1:1",
            "@1.1.1.1:1,1.1.1.2:1,1.1.1.3:1,1.1.1.4:1,1.1.1.5:1",
            "?relay=http://relay.example.org/",
            "?relay=https://relay.example.org/path",
            "?relay=https://Relay.example.org/",
            "?relay=https://relay.example.org:443/",
            "?relay=https://relay.example.org:080/",
            "?relay=https://user@relay.example.org/",
            "?relay=https://relay.example.org/?x=1",
            "?relay=https://[::0001]/",
            "?peer=https://relay.example.org/",
            "?relay=https://a.example/&relay=https://a.example",
        ] {
            assert!(Route::parse(&alloc::format!("iroh://{id}{bad}")).is_err(), "{bad}");
        }
        assert_eq!(Route::parse("iroh://x@127.0.0.1:4040"), Err(RouteError::Form));
        assert_eq!(Route::parse(&alloc::format!("iroh://{}", id.to_uppercase())), Err(RouteError::Form));
        assert_eq!(Route::parse(&alloc::format!("tcp://{id}")), Err(RouteError::Form));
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
