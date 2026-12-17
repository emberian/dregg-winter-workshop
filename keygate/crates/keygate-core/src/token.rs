//! keygate tokens: Authmesh grants presented as delegation chains whose tags are chained keyed
//! BLAKE3 MACs.
//!
//! A token is a chain from the broker's own grant, `AuthGrant::own(root)`, to the grant its
//! bearer holds. Every hop is a [`DelegationLink`]: a narrower grant, tagged by the holder of the
//! grant before it. The holder of hop `i` is the principal of a 32-byte hop key:
//!
//! ```text
//! k_0   = the broker's root key                      root     = principal(k_0)
//! k_i   = BLAKE3-keyed(k_{i-1}, "hop" || step_i)     holder_i = principal(k_i)
//! tag_i = BLAKE3-keyed(k_{i-1}, "tag" || host_bound(link_message(g_{i-1}, g_i)))
//! token = "kga_" || base64url(version || host || root || seat || hops || k_n)
//! ```
//!
//! `step_i` is the grant `g_i` without its holder, the caveat bodies hop `i` adds, and at the
//! first hop the seat binding. Whoever holds `k_n` can add a hop (derive `k_{n+1}` and tag the
//! link) and cannot take one away: that needs `k_{n-1}`, which a one-way MAC hides. The same key
//! tags each call, so a bearer token is a key together with the chain that names its holder.
//! Equal narrowings of one token give byte-identical tokens.
//!
//! The broker re-derives every hop key from its root key ([`Issuer::open`]) and gives the chain
//! and those keys to [`Verifier::authorize`]: the chain walk, attenuation, expiry, discharges and
//! whom an operation is done for are the linked decisions of `PanZk.Authmesh.Decision`. A bearer
//! key that is not the derived `k_n` makes a call tag that does not verify (`BadCallTag`).
//!
//! What a narrowing ([`Caveat`]) becomes:
//! - `Namespace` the scope's bushel; `Rows` naming one row of a known namespace the scope's
//!   object; `Methods` the operation mask; `MaxSpendMicroUsd` the budget slice;
//!   `ExpiresAtUnixS` the expiry era. Eras are Unix seconds and a grant is good through its era,
//!   so a token that expires at `at` has era `at - 1`.
//! - `Seat` is checked when the hop is made: a token is for the one seat its first hop binds.
//! - Every other caveat (paths, models, request size, several rows, Git refs, worker routes,
//!   guardrail receipts) is a [`ThirdPartyCaveat`] whose verifier is the broker and whose id is
//!   the first 64 bits of the digest of its body. The body travels in the hop that adds it and
//!   is bound into that hop's key at full width. For each call the broker evaluates each body
//!   over the request and issues a discharge bound to that call for each body that holds
//!   ([`Opened::release`]); a caveat left unanswered leaves the call acting for its caller, not
//!   for the broker's root, and the policy gate refuses it.

use crate::git_land::GitLand;
use crate::journal::CallKind;
use crate::path::PlainPath;
use crate::Namespace;
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use dregg_authmesh::{
    compact_index, digest50, discharge_message, host_bound_message, link_message, AuthCtx,
    AuthGrant, BushelId, CallAuthenticator, CallAuthority, CallEvidence,
    ConsumedDischarges, DelegationLink, Digest50, DischargeToken, GrantScope, HostId, InstanceId,
    PolicyGate, Presentation, PrincipalGenesis, PrincipalId, SignedDischarge, Target,
    ThirdPartyCaveat, Verifier,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use zeroize::{Zeroize, Zeroizing};

pub use dregg_authmesh::AuthFailure;

pub const TOKEN_PREFIX: &str = "kga_";
const VERSION: u8 = 1;
/// Context for deriving the broker's root hop key from the master key.
pub const ROOT_KEY_CONTEXT: &str = "keygate-authmesh/v1 root key";
const HOP_DOMAIN: &[u8] = b"keygate-authmesh/v1\0hop";
const TAG_DOMAIN: &[u8] = b"keygate-authmesh/v1\0tag";
const PRINCIPAL_CONTEXT: &str = "keygate-authmesh/v1 hop verifying key";
const CAVEAT_ID_CONTEXT: &str = "keygate-authmesh/v1 caveat id";
const SCOPE_CONTEXT: &str = "keygate-authmesh/v1 spend scope id";
const OWNER_CONTEXT: &str = "keygate-authmesh/v1 ticket owner id";

pub const MAX_TOKEN_LEN: usize = 16 * 1024;
pub const MAX_HOPS: usize = 64;
/// Caveat bodies across the whole chain.
pub const MAX_CAVEATS: usize = 64;
const MAX_LIST: usize = 256;
const MAX_STR: usize = 2048;

/// The HTTP methods, in operation-bit order: bit `i` of a grant's mask permits `METHODS[i]`.
pub const METHODS: [&str; 6] = ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE"];
/// The mask of a seat's first hop: every method.
pub const ALL_METHODS: u64 = (1 << METHODS.len()) - 1;

/// The operation bit of an (uppercase) HTTP method.
pub fn method_bit(method: &str) -> Option<u32> {
    METHODS.iter().position(|m| *m == method).map(|i| i as u32)
}

/// The bushel of a credential table.
pub const fn bushel(ns: Namespace) -> BushelId {
    match ns {
        Namespace::Provider => 1,
        Namespace::Service => 2,
    }
}

/// The instance id of a row: the index of the digest of its name. The configuration refuses two
/// rows of one table with the same id, so an object scope names exactly one row.
pub fn row_instance(row: &str) -> InstanceId {
    compact_index(&digest50(b"keygate.row.v1", &[row.as_bytes()]))
}

/// The object a call on `ns/row` is on.
pub fn target(ns: Namespace, row: &str) -> Target {
    (bushel(ns), row_instance(row))
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TokenError {
    #[error("token does not start with \"kga_\"")]
    Prefix,
    #[error("token is malformed: {0}")]
    Malformed(&'static str),
    #[error("too many hops (limit {MAX_HOPS})")]
    TooManyHops,
    #[error("too many caveats (limit {MAX_CAVEATS})")]
    TooManyCaveats,
    #[error("the token is for seat {token:?}, not {bound:?}")]
    SeatMismatch { bound: String, token: String },
    #[error("the narrowing leaves the token no {0}")]
    Empty(&'static str),
}

/// A narrowing a holder asks for. What each becomes in the grant is in the module doc.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Caveat {
    WorkerRoutes(WorkerRoutes),
    GitRef {
        repo: String,
        reference: String,
    },
    /// Require the request to carry a guardrail receipt that verifies against this policy
    /// identifier, compiled descriptor pin, and verifier key.
    GuardrailPolicy(GuardrailPolicy),
    /// The token's seat is exactly this one.
    Seat(String),
    Namespace(Namespace),
    /// The row is one of these.
    Rows(Vec<String>),
    /// The HTTP method (uppercase) is one of these.
    Methods(Vec<String>),
    /// The path lies under one of these plain-path prefixes (segment-wise).
    PathPrefixes(Vec<String>),
    /// The request names a model and it is one of these.
    Models(Vec<String>),
    MaxRequestBytes(usize),
    /// Cumulative spend through this hop, across the token and every token narrowed from it,
    /// stays within this many micro-USD.
    MaxSpendMicroUsd(u64),
    ExpiresAtUnixS(u64),
}

/// Guardrail admission requirement carried by a token.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuardrailPolicy {
    #[serde(with = "crate::hexser")]
    pub policy_id: [u8; 32],
    #[serde(with = "crate::hexser")]
    pub descriptor_pin: [u8; 32],
    #[serde(with = "crate::hexser")]
    pub verifier_pk: [u8; 32],
}

/// Exact service rows for the four buffered worker operations. A missing row denies that
/// operation, even when land and reconcile name the same CAS.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkerRoutes {
    pub claim: Option<String>,
    pub done: Option<String>,
    pub land: Option<String>,
    pub reconcile: Option<String>,
}

/// The broker selects this from its entry point before checking the token.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Invocation {
    Forward(CallKind),
    Reconcile,
}

impl WorkerRoutes {
    fn admits(&self, facts: &Facts<'_>) -> bool {
        if facts.namespace != Namespace::Service || facts.method != "POST" {
            return false;
        }
        let row = match (facts.invocation, facts.path.as_str()) {
            (Invocation::Forward(CallKind::Buffered), "/pod/claim") => &self.claim,
            (Invocation::Forward(CallKind::Buffered), "/pod/done") => &self.done,
            (Invocation::Forward(CallKind::Buffered), "/git/land") => &self.land,
            (Invocation::Reconcile, "/git/land") => &self.reconcile,
            _ => return false,
        };
        row.as_deref() == Some(facts.row)
    }
}

/// What the operator binds at mint time, in the first hop's key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatBinding {
    pub seat: String,
    /// When set, only a Unix-socket peer with this uid may use the token.
    pub allowed_uid: Option<u32>,
    /// The seat's epoch at mint; bumping the seat epoch kills older tokens.
    pub root_epoch: u64,
    pub nonce: [u8; 16],
}

/// What a request presents to the caveat bodies, and what a discharge is bound to.
#[derive(Debug)]
pub struct Facts<'a> {
    pub namespace: Namespace,
    pub row: &'a str,
    pub method: &'a str,
    pub path: &'a PlainPath,
    pub model: Option<&'a str>,
    pub body: &'a [u8],
    pub git_land: Option<&'a GitLand>,
    pub guardrail_receipt: Option<&'a [u8]>,
    pub invocation: Invocation,
}

impl Facts<'_> {
    pub fn target(&self) -> Target {
        target(self.namespace, self.row)
    }

    /// The action digest every discharge of this call is bound to: everything the caveat bodies
    /// read.
    pub fn action(&self) -> Digest50 {
        let opt = |v: Option<&[u8]>| match v {
            None => vec![0u8],
            Some(b) => [&[1u8][..], b].concat(),
        };
        let invocation = [match self.invocation {
            Invocation::Forward(CallKind::Buffered) => 0u8,
            Invocation::Forward(CallKind::Stream) => 1,
            Invocation::Reconcile => 2,
        }];
        digest50(
            b"keygate.call.v1",
            &[
                self.namespace.as_str().as_bytes(),
                self.row.as_bytes(),
                self.method.as_bytes(),
                self.path.as_str().as_bytes(),
                &opt(self.model.map(str::as_bytes)),
                self.body,
                &opt(self.guardrail_receipt),
                &invocation,
            ],
        )
    }
}

/// A cumulative spend ceiling: the budget slice of a hop that narrowed it. The id is derived from
/// that hop's key, so every token narrowed from the hop shares it, and it does not reveal the key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpendScope {
    pub id: [u8; 32],
    pub cap_micro_usd: u64,
}

/// Why a release was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The verifier built no context: tags, chain, expiry.
    Token(AuthFailure),
    /// The context does not act for the broker's root on this call's object and method.
    Denied(String),
}

fn mac(key: &[u8; 32], domain: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new_keyed(key);
    hasher.update(domain);
    for part in parts {
        hasher.update(&(part.len() as u64).to_le_bytes());
        hasher.update(part);
    }
    *hasher.finalize().as_bytes()
}

/// The principal of a hop key: its verifying key is the key itself, named by a commitment.
fn principal(key: &[u8; 32]) -> PrincipalId {
    let mut commitment = blake3::derive_key(PRINCIPAL_CONTEXT, key);
    let id = PrincipalGenesis::of_key(&commitment).id();
    commitment.zeroize();
    id
}

/// The tag `key`'s principal puts on `message` for the deployment `host`.
fn tag(key: &[u8; 32], host: &HostId, message: &Digest50) -> [u8; 32] {
    mac(key, TAG_DOMAIN, &[&host_bound_message(host, message)])
}

fn caveat_id(body: &[u8]) -> u64 {
    let digest = blake3::derive_key(CAVEAT_ID_CONTEXT, body);
    u64::from_le_bytes(digest[..8].try_into().expect("eight bytes"))
}

/// The key of a hop: its parent's key over the hop's grant without its holder, the bodies it
/// adds, and at the first hop the seat binding.
fn hop_key(
    parent: &[u8; 32],
    seat: Option<&SeatBinding>,
    child: &AuthGrant,
    bodies: &[Caveat],
) -> Zeroizing<[u8; 32]> {
    let binding = match seat {
        Some(seat) => [&[1u8][..], &encode_seat(seat)].concat(),
        None => vec![0u8],
    };
    let grant = AuthGrant {
        holder: 0,
        ..child.clone()
    }
    .bytes();
    let encoded: Vec<Vec<u8>> = bodies
        .iter()
        .map(|b| encode_body(b).expect("bodies are validated when added or decoded"))
        .collect();
    let mut parts: Vec<&[u8]> = vec![&binding, &grant];
    parts.extend(encoded.iter().map(Vec::as_slice));
    Zeroizing::new(mac(parent, HOP_DOMAIN, &parts))
}

/// One hop as the token carries it: the grant's words (its root and holder are derived), the
/// caveat bodies it adds, and its link tag.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Hop {
    scope: GrantScope,
    ops_mask: u64,
    offset: u64,
    cap: u64,
    expiry_era: u64,
    bodies: Vec<Caveat>,
    tag: [u8; 32],
}

impl Hop {
    /// The grant of this hop under `parent`, with no holder yet.
    fn grant(&self, parent: &AuthGrant) -> Result<AuthGrant, TokenError> {
        let mut caveats = parent.caveats.clone();
        for body in &self.bodies {
            let c = ThirdPartyCaveat {
                verifier: parent.root,
                caveat_id: caveat_id(&encode_body(body)?),
            };
            if caveats.contains(&c) {
                return Err(TokenError::Malformed("two caveats share an id"));
            }
            caveats.push(c);
        }
        Ok(AuthGrant {
            root: parent.root,
            holder: 0,
            scope: self.scope,
            ops_mask: self.ops_mask,
            offset: self.offset,
            cap: self.cap,
            expiry_era: self.expiry_era,
            caveats,
        })
    }
}

/// A keygate token: the deployment and root it was minted for, its seat binding, its hops, and
/// the key of its last hop.
#[derive(Clone, PartialEq, Eq)]
pub struct Token {
    host: HostId,
    root: PrincipalId,
    seat: SeatBinding,
    hops: Vec<Hop>,
    key: Zeroizing<[u8; 32]>,
}

impl std::fmt::Debug for Token {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Token")
            .field("root", &self.root)
            .field("seat", &self.seat)
            .field("hops", &self.hops)
            .field("key", &"<redacted>")
            .finish()
    }
}

/// Apply `caveats` to `parent`: the narrower grant (holder `0`) and the bodies it adds. `known`
/// are the bodies the chain already carries.
fn narrow(
    parent: &AuthGrant,
    seat: &SeatBinding,
    known: &[&Caveat],
    caveats: Vec<Caveat>,
) -> Result<(AuthGrant, Vec<Caveat>), TokenError> {
    let mut g = AuthGrant {
        holder: 0,
        ..parent.clone()
    };
    let mut bodies: Vec<Caveat> = Vec::new();
    // A namespace first, so that a row in the same step narrows the scope to one object.
    let (namespaces, rest): (Vec<_>, Vec<_>) = caveats
        .into_iter()
        .partition(|c| matches!(c, Caveat::Namespace(_)));
    for caveat in namespaces.into_iter().chain(rest) {
        match caveat {
            Caveat::Seat(s) => {
                if !crate::valid_name(&s) {
                    return Err(TokenError::Malformed("invalid seat"));
                }
                if s != seat.seat {
                    return Err(TokenError::SeatMismatch {
                        bound: s,
                        token: seat.seat.clone(),
                    });
                }
            }
            Caveat::Namespace(ns) => {
                let wanted = GrantScope::Bushel(bushel(ns));
                if wanted.narrows(&g.scope) {
                    g.scope = wanted;
                } else if !g.scope.narrows(&wanted) {
                    return Err(TokenError::Empty("namespace"));
                }
            }
            Caveat::Rows(rows) => {
                if rows.is_empty()
                    || rows.len() > MAX_LIST
                    || rows.iter().any(|r| !crate::valid_name(r))
                {
                    return Err(TokenError::Malformed("invalid row list"));
                }
                match g.scope {
                    GrantScope::Object(_, i) if rows.iter().any(|r| row_instance(r) == i) => {}
                    GrantScope::Object(..) => return Err(TokenError::Empty("row")),
                    GrantScope::Bushel(b) if rows.len() == 1 => {
                        g.scope = GrantScope::Object(b, row_instance(&rows[0]));
                    }
                    _ => add_body(&mut g, known, &mut bodies, Caveat::Rows(rows))?,
                }
            }
            Caveat::Methods(methods) => {
                if methods.is_empty() || methods.len() > MAX_LIST {
                    return Err(TokenError::Malformed("invalid method list"));
                }
                let mut mask = 0u64;
                for m in &methods {
                    let bit = method_bit(m).ok_or(TokenError::Malformed("unsupported method"))?;
                    mask |= 1 << bit;
                }
                g.ops_mask &= mask;
                if g.ops_mask == 0 {
                    return Err(TokenError::Empty("method"));
                }
            }
            Caveat::MaxSpendMicroUsd(cap) => g.cap = g.cap.min(cap),
            Caveat::ExpiresAtUnixS(at) => g.expiry_era = g.expiry_era.min(at.saturating_sub(1)),
            body => add_body(&mut g, known, &mut bodies, body)?,
        }
    }
    Ok((g, bodies))
}

fn add_body(
    g: &mut AuthGrant,
    known: &[&Caveat],
    bodies: &mut Vec<Caveat>,
    body: Caveat,
) -> Result<(), TokenError> {
    let c = ThirdPartyCaveat {
        verifier: g.root,
        caveat_id: caveat_id(&encode_body(&body)?),
    };
    if g.caveats.contains(&c) {
        // The same body again narrows nothing; another body with the same id is refused.
        return if known.contains(&&body) || bodies.contains(&body) {
            Ok(())
        } else {
            Err(TokenError::Malformed("two caveats share an id"))
        };
    }
    if known.len() + bodies.len() >= MAX_CAVEATS {
        return Err(TokenError::TooManyCaveats);
    }
    g.caveats.push(c);
    bodies.push(body);
    Ok(())
}

impl Token {
    pub fn seat(&self) -> &SeatBinding {
        &self.seat
    }

    fn known_bodies(&self) -> Vec<&Caveat> {
        self.hops.iter().flat_map(|h| h.bodies.iter()).collect()
    }

    /// The grant this token's bearer holds.
    pub fn grant(&self) -> AuthGrant {
        let mut g = AuthGrant::own(self.root);
        for hop in &self.hops {
            g = hop.grant(&g).expect("decoded and narrowed chains have distinct caveat ids");
        }
        g.holder = principal(&self.key);
        g
    }

    /// Add a hop narrowed by `caveats`. Needs no broker: this is the offline narrowing step. No
    /// caveats, no new hop.
    pub fn attenuate(mut self, caveats: Vec<Caveat>) -> Result<Self, TokenError> {
        if caveats.is_empty() {
            return Ok(self);
        }
        if self.hops.len() >= MAX_HOPS {
            return Err(TokenError::TooManyHops);
        }
        let parent = self.grant();
        let (mut child, bodies) = narrow(&parent, &self.seat, &self.known_bodies(), caveats)?;
        let key = hop_key(&self.key, None, &child, &bodies);
        child.holder = principal(&key);
        let hop = Hop {
            scope: child.scope,
            ops_mask: child.ops_mask,
            offset: child.offset,
            cap: child.cap,
            expiry_era: child.expiry_era,
            bodies,
            tag: tag(&self.key, &self.host, &link_message(&parent, &child)),
        };
        self.hops.push(hop);
        self.key = key;
        Ok(self)
    }

    pub fn encode(&self) -> String {
        let mut w = Zeroizing::new(Vec::with_capacity(256));
        w.push(VERSION);
        w.extend_from_slice(&self.host);
        put_u64(&mut w, self.root);
        w.extend_from_slice(&encode_seat(&self.seat));
        put_u32(&mut w, self.hops.len() as u32);
        for hop in &self.hops {
            w.extend_from_slice(&hop.scope.bytes());
            for word in [hop.ops_mask, hop.offset, hop.cap, hop.expiry_era] {
                put_u64(&mut w, word);
            }
            put_u32(&mut w, hop.bodies.len() as u32);
            for body in &hop.bodies {
                let enc = encode_body(body).expect("bodies are validated when added or decoded");
                put_bytes(&mut w, &enc);
            }
            w.extend_from_slice(&hop.tag);
        }
        w.extend_from_slice(&*self.key);
        format!("{TOKEN_PREFIX}{}", URL_SAFE_NO_PAD.encode(&*w))
    }

    pub fn decode(token: &str) -> Result<Self, TokenError> {
        let body = token.strip_prefix(TOKEN_PREFIX).ok_or(TokenError::Prefix)?;
        if body.len() > MAX_TOKEN_LEN {
            return Err(TokenError::Malformed("too long"));
        }
        let raw = Zeroizing::new(
            URL_SAFE_NO_PAD
                .decode(body)
                .map_err(|_| TokenError::Malformed("not base64url"))?,
        );
        let mut r = Reader(&raw);
        if r.u8()? != VERSION {
            return Err(TokenError::Malformed("unknown version"));
        }
        let host: HostId = r.take(32)?.try_into().expect("took 32");
        let root = r.u64()?;
        let seat = decode_seat(&mut r)?;
        let count = r.u32()? as usize;
        if count == 0 {
            return Err(TokenError::Malformed("no hops"));
        }
        if count > MAX_HOPS {
            return Err(TokenError::TooManyHops);
        }
        let mut hops = Vec::with_capacity(count);
        let mut grant = AuthGrant::own(root);
        for _ in 0..count {
            let scope = decode_scope(r.take(17)?)?;
            let (ops_mask, offset, cap, expiry_era) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?);
            let n = r.u32()? as usize;
            if n > MAX_CAVEATS {
                return Err(TokenError::TooManyCaveats);
            }
            let mut bodies = Vec::with_capacity(n);
            for _ in 0..n {
                let enc = r.bytes()?;
                let body = decode_body(enc)?;
                // Canonical form only: the hop key covers the re-encoding.
                if encode_body(&body)? != enc {
                    return Err(TokenError::Malformed("non-canonical caveat"));
                }
                bodies.push(body);
            }
            let tag = r.take(32)?.try_into().expect("took 32");
            let hop = Hop {
                scope,
                ops_mask,
                offset,
                cap,
                expiry_era,
                bodies,
                tag,
            };
            grant = hop.grant(&grant)?;
            if grant.caveats.len() > MAX_CAVEATS {
                return Err(TokenError::TooManyCaveats);
            }
            hops.push(hop);
        }
        let key = Zeroizing::new(r.take(32)?.try_into().expect("took 32"));
        if !r.0.is_empty() {
            return Err(TokenError::Malformed("trailing bytes"));
        }
        Ok(Token {
            host,
            root,
            seat,
            hops,
            key,
        })
    }

    /// What the token holds, without its key.
    pub fn describe(&self) -> serde_json::Value {
        use serde_json::json;
        let hops: Vec<_> = self
            .hops
            .iter()
            .map(|hop| {
                let mut v = serde_json::Map::new();
                let ns = |b: u64| match b {
                    1 => json!("provider"),
                    2 => json!("service"),
                    other => json!(other),
                };
                match hop.scope {
                    GrantScope::Any => {}
                    GrantScope::Bushel(b) => {
                        v.insert("namespace".into(), ns(b));
                    }
                    GrantScope::Object(b, i) => {
                        v.insert("namespace".into(), ns(b));
                        v.insert("row_id".into(), json!(format!("{i:016x}")));
                    }
                }
                let methods: Vec<&str> = METHODS
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| hop.ops_mask >> i & 1 == 1)
                    .map(|(_, m)| *m)
                    .collect();
                v.insert("methods".into(), json!(methods));
                if hop.cap != u64::MAX {
                    v.insert("max_spend_micro_usd".into(), json!(hop.cap));
                }
                if hop.expiry_era != u64::MAX {
                    v.insert("expires_at_unix_s".into(), json!(hop.expiry_era + 1));
                }
                v.insert("caveats".into(), json!(hop.bodies));
                serde_json::Value::Object(v)
            })
            .collect();
        json!({
            "seat": self.seat.seat,
            "allowed_uid": self.seat.allowed_uid,
            "root_epoch": self.seat.root_epoch,
            "root": format!("{:016x}", self.root),
            "holder": format!("{:016x}", principal(&self.key)),
            "hops": hops,
        })
    }
}

impl Zeroize for Token {
    fn zeroize(&mut self) {
        self.key.zeroize();
    }
}

/// The hop keys of one presented chain, as an Authmesh authenticator: each principal's tag is the
/// keyed BLAKE3 of the message under its hop key.
struct HopKeyring {
    keys: BTreeMap<PrincipalId, Zeroizing<[u8; 32]>>,
}

impl HopKeyring {
    /// Enroll `key` as its principal. Two keys with one principal id are refused.
    fn enroll(&mut self, key: &[u8; 32]) -> Result<PrincipalId, TokenError> {
        let p = principal(key);
        if self.keys.get(&p).is_some_and(|held| **held != *key) {
            return Err(TokenError::Malformed("two hops share a principal"));
        }
        self.keys.insert(p, Zeroizing::new(*key));
        Ok(p)
    }
}

impl CallAuthenticator for HopKeyring {
    type Folded = core::convert::Infallible;

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        let (Some(key), Ok(tag)) = (self.keys.get(&principal), <[u8; 32]>::try_from(tag)) else {
            return false;
        };
        // `blake3::Hash` compares in constant time.
        blake3::Hash::from(mac(key, TAG_DOMAIN, &[message])) == blake3::Hash::from(tag)
    }

    fn verify_folded(
        &self,
        _: PrincipalId,
        _: PrincipalId,
        _: &Digest50,
        proof: &Self::Folded,
    ) -> Option<AuthGrant> {
        match *proof {}
    }
}

/// The broker's side of tokens: its root key and the deployment its tags are bound to.
pub struct Issuer {
    key: Zeroizing<[u8; 32]>,
    host: HostId,
    root: PrincipalId,
}

impl Issuer {
    pub fn new(root_key: &[u8; 32], host: HostId) -> Self {
        Issuer {
            key: Zeroizing::new(*root_key),
            host,
            root: principal(root_key),
        }
    }

    /// The broker's root principal: every token's grant is rooted here.
    pub fn root(&self) -> PrincipalId {
        self.root
    }

    /// A token for `seat` whose first hop is narrowed by `caveats`.
    pub fn mint(&self, seat: SeatBinding, caveats: Vec<Caveat>) -> Result<Token, TokenError> {
        if !crate::valid_name(&seat.seat) {
            return Err(TokenError::Malformed("invalid seat"));
        }
        let own = AuthGrant::own(self.root);
        let base = AuthGrant {
            scope: GrantScope::Any,
            ops_mask: ALL_METHODS,
            ..own.clone()
        };
        let (mut child, bodies) = narrow(&base, &seat, &[], caveats)?;
        let key = hop_key(&self.key, Some(&seat), &child, &bodies);
        child.holder = principal(&key);
        let hop = Hop {
            scope: child.scope,
            ops_mask: child.ops_mask,
            offset: child.offset,
            cap: child.cap,
            expiry_era: child.expiry_era,
            bodies,
            tag: tag(&self.key, &self.host, &link_message(&own, &child)),
        };
        Ok(Token {
            host: self.host,
            root: self.root,
            seat,
            hops: vec![hop],
            key,
        })
    }

    /// Re-derive the hop keys of `token` from the root key: the chain the verifier walks, the
    /// keys it checks tags with, and what the broker keys tickets and budgets by. Nothing about
    /// the token is decided here; [`Opened::verify`] and [`Opened::release`] decide.
    pub fn open(&self, token: &Token) -> Result<Opened<'_>, TokenError> {
        let mut keyring = HopKeyring {
            keys: BTreeMap::new(),
        };
        keyring.enroll(&self.key)?;
        let mut parent = AuthGrant::own(self.root);
        let mut parent_key = self.key.clone();
        let mut links = Vec::with_capacity(token.hops.len());
        let mut spend_scopes = Vec::new();
        let mut bodies = Vec::new();
        let mut reconcile = None;
        for (i, hop) in token.hops.iter().enumerate() {
            let seat = (i == 0).then_some(&token.seat);
            let mut child = hop.grant(&parent)?;
            let key = hop_key(&parent_key, seat, &child, &hop.bodies);
            child.holder = keyring.enroll(&key)?;
            let narrows_slice = child.cap < parent.cap;
            if narrows_slice {
                spend_scopes.push(SpendScope {
                    id: blake3::derive_key(SCOPE_CONTEXT, &*key),
                    cap_micro_usd: child.cap,
                });
            }
            if i + 1 == token.hops.len() {
                if let Some(sibling) = land_sibling(&parent_key, seat, &parent, hop)? {
                    let mut scopes = spend_scopes.clone();
                    if narrows_slice {
                        let last = scopes.last_mut().expect("pushed above");
                        last.id = blake3::derive_key(SCOPE_CONTEXT, &*sibling);
                    }
                    reconcile = Some((blake3::derive_key(OWNER_CONTEXT, &*sibling), scopes));
                }
            }
            for body in &hop.bodies {
                bodies.push((caveat_id(&encode_body(body)?), body.clone()));
            }
            links.push(DelegationLink {
                grant: child.clone(),
                tag: hop.tag.to_vec(),
            });
            parent = child;
            parent_key = key;
        }
        Ok(Opened {
            issuer: self,
            seat: token.seat.clone(),
            holder: parent.holder,
            owner: blake3::derive_key(OWNER_CONTEXT, &*parent_key),
            grant: parent,
            links,
            keyring,
            bodies,
            spend_scopes,
            reconcile,
            key: token.key.clone(),
        })
    }

    fn discharge(&self, token: DischargeToken) -> SignedDischarge {
        SignedDischarge {
            tag: tag(&self.key, &self.host, &discharge_message(&token)).to_vec(),
            token,
            transcript: None,
        }
    }
}

/// For a last hop whose last body is worker routes with reconcile enabled and land absent: the
/// key of the same hop with that row moved to land.
fn land_sibling(
    parent_key: &[u8; 32],
    seat: Option<&SeatBinding>,
    parent: &AuthGrant,
    hop: &Hop,
) -> Result<Option<Zeroizing<[u8; 32]>>, TokenError> {
    let Some(Caveat::WorkerRoutes(routes)) = hop.bodies.last() else {
        return Ok(None);
    };
    if routes.land.is_some() || routes.reconcile.is_none() {
        return Ok(None);
    }
    let mut sibling = hop.clone();
    let mut moved = routes.clone();
    moved.land = moved.reconcile.take();
    *sibling.bodies.last_mut().expect("checked above") = Caveat::WorkerRoutes(moved);
    let grant = sibling.grant(parent)?;
    Ok(Some(hop_key(parent_key, seat, &grant, &sibling.bodies)))
}

/// A token whose hop keys the broker has re-derived.
pub struct Opened<'a> {
    issuer: &'a Issuer,
    seat: SeatBinding,
    holder: PrincipalId,
    grant: AuthGrant,
    links: Vec<DelegationLink>,
    keyring: HopKeyring,
    bodies: Vec<(u64, Caveat)>,
    spend_scopes: Vec<SpendScope>,
    owner: [u8; 32],
    /// The ticket owner and spend scopes of the land sibling, for reconciliation.
    reconcile: Option<([u8; 32], Vec<SpendScope>)>,
    /// The key the bearer presented, which tags its calls.
    key: Zeroizing<[u8; 32]>,
}

impl Opened<'_> {
    pub fn seat(&self) -> &SeatBinding {
        &self.seat
    }

    /// The grant the chain ends in, as the token states it. Whether it is the bearer's is
    /// [`Opened::verify`]'s question.
    pub fn grant(&self) -> &AuthGrant {
        &self.grant
    }

    pub fn spend_scopes(&self) -> &[SpendScope] {
        &self.spend_scopes
    }

    /// Identifies this exact token: derived from its last hop key, which every hop's content
    /// went into. Tickets are owned by it, so another token of the same seat can neither find
    /// nor replay them.
    pub fn owner(&self) -> [u8; 32] {
        self.owner
    }

    /// What keys this token's tickets for a call of `invocation`: its owner and spend scopes.
    /// A reconciliation uses those of the land-only sibling of its last hop, when it has one, so
    /// it finds the ticket the land opened.
    pub fn ticket_identity(&self, invocation: Invocation) -> ([u8; 32], &[SpendScope]) {
        match (&self.reconcile, invocation) {
            (Some((owner, scopes)), Invocation::Reconcile) => (*owner, scopes),
            _ => (self.owner, &self.spend_scopes),
        }
    }

    /// The first second at which the token is no longer good, if it expires.
    pub fn expires_at_unix_s(&self) -> Option<u64> {
        (self.grant.expiry_era != u64::MAX).then(|| self.grant.expiry_era + 1)
    }

    fn bodies(&self) -> impl Iterator<Item = &Caveat> {
        self.bodies.iter().map(|(_, b)| b)
    }

    /// The tightest `MaxRequestBytes` on the token, if it has one.
    pub fn max_request_bytes(&self) -> Option<usize> {
        self.bodies()
            .filter_map(|c| match c {
                Caveat::MaxRequestBytes(max) => Some(*max),
                _ => None,
            })
            .min()
    }

    /// Every `GuardrailPolicy` body, in chain order.
    pub fn guardrail_policies(&self) -> Vec<&GuardrailPolicy> {
        self.bodies()
            .filter_map(|c| match c {
                Caveat::GuardrailPolicy(policy) => Some(policy),
                _ => None,
            })
            .collect()
    }

    fn authorize(
        &self,
        target: Target,
        action: Digest50,
        evidence: &CallEvidence,
        era: u64,
    ) -> Result<AuthCtx, AuthFailure> {
        let authority = CallAuthority::Chain(self.links.clone());
        let p = Presentation {
            caller: self.holder,
            root: self.issuer.root,
            target,
            action,
            authority: &authority,
            evidence,
        };
        let message = p.message();
        let call_tag = tag(&self.key, &self.issuer.host, &message);
        Verifier {
            auth: &self.keyring,
            host_id: &self.issuer.host,
        }
        .authorize(
            &ConsumedDischarges::default(),
            &p,
            &message,
            &call_tag,
            era,
        )
    }

    /// Whether the bearer holds this chain at `era`: every link tagged by the holder before it
    /// and narrowing it, the presented key the derived last hop key, the grant unexpired.
    pub fn verify(&self, era: u64) -> Result<(), AuthFailure> {
        let action = digest50(b"keygate.token.check.v1", &[]);
        self.authorize((0, 0), action, &CallEvidence::default(), era)
            .map(drop)
    }

    /// What can be known of a call on `ns/row` before its request is read: the grant's scope
    /// covers the row and every row list on the token names it. The release decides; this only
    /// lets a transport turn a caller away before reading a body.
    pub fn admits_route(&self, ns: Namespace, row: &str) -> Result<(), String> {
        if !self.grant.scope.covers(target(ns, row)) {
            return Err(format!("the token's scope does not cover {ns}/{row}"));
        }
        for body in self.bodies() {
            if let Caveat::Rows(rows) = body {
                if !rows.iter().any(|r| r == row) {
                    return Err(format!("row {row:?} not in {rows:?}"));
                }
            }
        }
        Ok(())
    }

    /// **The release decision.** Evaluate each caveat body over `facts` (`guardrail` checks a
    /// receipt against a policy), issue a discharge bound to this call for each that holds, and
    /// admit the call when the verified context acts for the broker's root on the call's object
    /// for its method (`PolicyGate`, `ConsumedDischarges::admit`).
    pub fn release(
        &self,
        facts: &Facts<'_>,
        era: u64,
        guardrail: &dyn Fn(&GuardrailPolicy) -> Result<(), String>,
    ) -> Result<AuthCtx, Refused> {
        let target = facts.target();
        let action = facts.action();
        let mut first_unmet = None;
        let mut discharges = Vec::new();
        for (nonce, (id, body)) in self.bodies.iter().enumerate() {
            let held = match body {
                Caveat::GuardrailPolicy(policy) => guardrail(policy),
                other => other.holds(facts),
            };
            match held {
                Ok(()) => discharges.push(self.issuer.discharge(DischargeToken {
                    verifier: self.issuer.root,
                    caveat_id: *id,
                    subject: self.holder,
                    target_scope: GrantScope::Object(target.0, target.1),
                    discharge_nonce: nonce as u64,
                    call_bind: Some(action),
                    expiry_era: era,
                })),
                Err(why) => {
                    first_unmet.get_or_insert(format!("caveat {nonce} refuses the request: {why}"));
                }
            }
        }
        let evidence = CallEvidence {
            amplifier: None,
            discharges,
        };
        let ctx = self
            .authorize(target, action, &evidence, era)
            .map_err(Refused::Token)?;
        let Some(bit) = method_bit(facts.method) else {
            return Err(Refused::Denied(format!("method {} is not supported", facts.method)));
        };
        let gate = PolicyGate {
            root: self.issuer.root,
            scope: GrantScope::Object(target.0, target.1),
            required_ops_mask: 1 << bit,
            max_era: era,
        };
        if ConsumedDischarges::default().admit(&gate, &ctx, target) {
            return Ok(ctx);
        }
        Err(Refused::Denied(if !self.grant.scope.covers(target) {
            format!(
                "the token's scope does not cover {}/{}",
                facts.namespace, facts.row
            )
        } else {
            first_unmet.unwrap_or_else(|| format!("method {} is not granted", facts.method))
        }))
    }
}

impl Caveat {
    /// Whether the request satisfies this body. Guardrail policies are the broker's to check.
    fn holds(&self, facts: &Facts<'_>) -> Result<(), String> {
        match self {
            Caveat::WorkerRoutes(routes) if !routes.admits(facts) => {
                Err("worker operation or row outside grant".into())
            }
            Caveat::GitRef { repo, reference }
                if !facts
                    .git_land
                    .is_some_and(|g| &g.repo == repo && &g.reference == reference) =>
            {
                Err("Git repository or ref is outside the capability".into())
            }
            Caveat::Rows(rows) if !rows.iter().any(|r| r == facts.row) => {
                Err(format!("row {:?} not in {rows:?}", facts.row))
            }
            Caveat::PathPrefixes(prefixes) => {
                let covered = prefixes
                    .iter()
                    .filter_map(|p| PlainPath::parse(p).ok())
                    .any(|p| facts.path.starts_with(&p));
                if covered {
                    Ok(())
                } else {
                    Err(format!("path {} not under {prefixes:?}", facts.path))
                }
            }
            Caveat::Models(models) => match facts.model {
                Some(model) if models.iter().any(|m| m == model) => Ok(()),
                Some(model) => Err(format!("model {model:?} not in {models:?}")),
                None => Err("request names no model".to_owned()),
            },
            Caveat::MaxRequestBytes(max) if facts.body.len() > *max => Err(format!(
                "request is {} bytes, limit {max}",
                facts.body.len()
            )),
            Caveat::GuardrailPolicy(_) => Err("guardrail policies are checked by the broker".into()),
            _ => Ok(()),
        }
    }
}

fn put_u32(w: &mut Vec<u8>, v: u32) {
    w.extend_from_slice(&v.to_le_bytes());
}

fn put_u64(w: &mut Vec<u8>, v: u64) {
    w.extend_from_slice(&v.to_le_bytes());
}

fn put_bytes(w: &mut Vec<u8>, bytes: &[u8]) {
    put_u32(w, bytes.len() as u32);
    w.extend_from_slice(bytes);
}

fn put_list(w: &mut Vec<u8>, items: &[String]) -> Result<(), TokenError> {
    if items.is_empty() || items.len() > MAX_LIST {
        return Err(TokenError::Malformed(
            "list must be nonempty and within the limit",
        ));
    }
    put_u32(w, items.len() as u32);
    for item in items {
        put_str(w, item)?;
    }
    Ok(())
}

fn put_str(w: &mut Vec<u8>, s: &str) -> Result<(), TokenError> {
    if s.len() > MAX_STR {
        return Err(TokenError::Malformed("string too long"));
    }
    put_bytes(w, s.as_bytes());
    Ok(())
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], TokenError> {
        if self.0.len() < n {
            return Err(TokenError::Malformed("truncated"));
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }

    fn u8(&mut self) -> Result<u8, TokenError> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, TokenError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("took 4")))
    }

    fn u64(&mut self) -> Result<u64, TokenError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("took 8")))
    }

    fn bytes(&mut self) -> Result<&'a [u8], TokenError> {
        let len = self.u32()? as usize;
        self.take(len)
    }

    fn string(&mut self) -> Result<String, TokenError> {
        let bytes = self.bytes()?;
        if bytes.len() > MAX_STR {
            return Err(TokenError::Malformed("string too long"));
        }
        String::from_utf8(bytes.to_vec()).map_err(|_| TokenError::Malformed("string is not utf-8"))
    }

    fn list(&mut self) -> Result<Vec<String>, TokenError> {
        let count = self.u32()? as usize;
        if count > MAX_LIST {
            return Err(TokenError::Malformed("list too long"));
        }
        (0..count).map(|_| self.string()).collect()
    }
}

fn decode_scope(bytes: &[u8]) -> Result<GrantScope, TokenError> {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"));
    let scope = match bytes[0] {
        0 => GrantScope::Any,
        1 => GrantScope::Bushel(word(1)),
        2 => GrantScope::Object(word(1), word(9)),
        _ => return Err(TokenError::Malformed("bad scope")),
    };
    if scope.bytes()[..] != *bytes {
        return Err(TokenError::Malformed("non-canonical scope"));
    }
    Ok(scope)
}

fn encode_seat(seat: &SeatBinding) -> Vec<u8> {
    let mut w = Vec::with_capacity(seat.seat.len() + 40);
    put_bytes(&mut w, seat.seat.as_bytes());
    match seat.allowed_uid {
        None => w.push(0),
        Some(uid) => {
            w.push(1);
            put_u32(&mut w, uid);
        }
    }
    put_u64(&mut w, seat.root_epoch);
    w.extend_from_slice(&seat.nonce);
    w
}

fn decode_seat(r: &mut Reader<'_>) -> Result<SeatBinding, TokenError> {
    let seat = r.string()?;
    if !crate::valid_name(&seat) {
        return Err(TokenError::Malformed("invalid seat"));
    }
    let allowed_uid = match r.u8()? {
        0 => None,
        1 => Some(r.u32()?),
        _ => return Err(TokenError::Malformed("bad uid marker")),
    };
    let root_epoch = r.u64()?;
    let nonce = r.take(16)?.try_into().expect("took 16");
    Ok(SeatBinding {
        seat,
        allowed_uid,
        root_epoch,
        nonce,
    })
}

/// The bytes of a caveat body. Only the caveats that become third-party caveats have one.
fn encode_body(caveat: &Caveat) -> Result<Vec<u8>, TokenError> {
    let mut w = Vec::with_capacity(32);
    match caveat {
        Caveat::WorkerRoutes(routes) => {
            w.push(11);
            for row in [&routes.claim, &routes.done, &routes.land, &routes.reconcile] {
                if row.as_ref().is_some_and(|row| !crate::valid_name(row)) {
                    return Err(TokenError::Malformed("invalid worker row"));
                }
                // Empty is the canonical encoding of an absent row.
                put_str(&mut w, row.as_deref().unwrap_or_default())?;
            }
        }
        Caveat::GitRef { repo, reference } => {
            w.push(10);
            put_str(&mut w, repo)?;
            put_str(&mut w, reference)?;
        }
        Caveat::GuardrailPolicy(policy) => {
            w.push(12);
            w.extend_from_slice(&policy.policy_id);
            w.extend_from_slice(&policy.descriptor_pin);
            w.extend_from_slice(&policy.verifier_pk);
        }
        Caveat::Rows(items) => {
            if items.iter().any(|r| !crate::valid_name(r)) {
                return Err(TokenError::Malformed("invalid row"));
            }
            w.push(3);
            put_list(&mut w, items)?;
        }
        Caveat::PathPrefixes(items) => {
            if items.iter().any(|p| PlainPath::parse(p).is_err()) {
                return Err(TokenError::Malformed("invalid plain path"));
            }
            w.push(5);
            put_list(&mut w, items)?;
        }
        Caveat::Models(items) => {
            w.push(6);
            put_list(&mut w, items)?;
        }
        Caveat::MaxRequestBytes(n) => {
            w.push(7);
            put_u64(&mut w, *n as u64);
        }
        Caveat::Seat(_)
        | Caveat::Namespace(_)
        | Caveat::Methods(_)
        | Caveat::MaxSpendMicroUsd(_)
        | Caveat::ExpiresAtUnixS(_) => {
            return Err(TokenError::Malformed("this caveat is a grant field, not a body"))
        }
    }
    Ok(w)
}

fn decode_body(enc: &[u8]) -> Result<Caveat, TokenError> {
    let mut r = Reader(enc);
    let caveat = match r.u8()? {
        3 => Caveat::Rows(r.list()?),
        5 => Caveat::PathPrefixes(r.list()?),
        6 => Caveat::Models(r.list()?),
        7 => Caveat::MaxRequestBytes(
            usize::try_from(r.u64()?)
                .map_err(|_| TokenError::Malformed("size exceeds platform usize"))?,
        ),
        10 => Caveat::GitRef {
            repo: r.string()?,
            reference: r.string()?,
        },
        11 => {
            let mut row = || -> Result<Option<String>, TokenError> {
                let value = r.string()?;
                Ok((!value.is_empty()).then_some(value))
            };
            Caveat::WorkerRoutes(WorkerRoutes {
                claim: row()?,
                done: row()?,
                land: row()?,
                reconcile: row()?,
            })
        }
        12 => {
            let policy_id: [u8; 32] = r.take(32)?.try_into().expect("took 32");
            let descriptor_pin: [u8; 32] = r.take(32)?.try_into().expect("took 32");
            let verifier_pk: [u8; 32] = r.take(32)?.try_into().expect("took 32");
            Caveat::GuardrailPolicy(GuardrailPolicy {
                policy_id,
                descriptor_pin,
                verifier_pk,
            })
        }
        // A body this broker cannot evaluate would be a caveat it can never discharge.
        _ => return Err(TokenError::Malformed("unknown caveat kind")),
    };
    if !r.0.is_empty() {
        return Err(TokenError::Malformed("trailing bytes in caveat"));
    }
    Ok(caveat)
}

#[cfg(test)]
mod tests {
    use super::*;

    const KEY: [u8; 32] = [42u8; 32];
    const HOST: HostId = [7u8; 32];
    const NOW: u64 = 1_000;
    const POST: u32 = 2;

    fn seat() -> SeatBinding {
        SeatBinding {
            seat: "seat-a".into(),
            allowed_uid: Some(1000),
            root_epoch: 2,
            nonce: [9u8; 16],
        }
    }

    fn issuer() -> Issuer {
        Issuer::new(&KEY, HOST)
    }

    fn facts<'a>(path: &'a PlainPath, body: &'a [u8]) -> Facts<'a> {
        Facts {
            namespace: Namespace::Provider,
            row: "anthropic",
            method: "POST",
            path,
            model: Some("claude-fable-5-2"),
            body,
            git_land: None,
            guardrail_receipt: None,
            invocation: Invocation::Forward(CallKind::Buffered),
        }
    }

    fn no_guardrail(_: &GuardrailPolicy) -> Result<(), String> {
        Err("no guardrail verifier".into())
    }

    fn release(issuer: &Issuer, token: &Token, facts: &Facts<'_>, era: u64) -> Result<AuthCtx, Refused> {
        issuer.open(token).unwrap().release(facts, era, &no_guardrail)
    }

    fn all_caveats() -> Vec<Caveat> {
        vec![
            Caveat::Seat("seat-a".into()),
            Caveat::Namespace(Namespace::Provider),
            Caveat::Rows(vec!["anthropic".into(), "openai".into()]),
            Caveat::Methods(vec!["POST".into()]),
            Caveat::PathPrefixes(vec!["/v1/messages".into()]),
            Caveat::Models(vec!["claude-fable-5-2".into()]),
            Caveat::MaxRequestBytes(4096),
            Caveat::MaxSpendMicroUsd(5_000_000),
            Caveat::ExpiresAtUnixS(2_000),
        ]
    }

    #[test]
    fn a_token_round_trips_and_releases_a_call_inside_every_caveat() {
        let i = issuer();
        let t = i.mint(seat(), all_caveats()).unwrap();
        let wire = t.encode();
        assert!(wire.starts_with("kga_"));
        let back = Token::decode(&wire).unwrap();
        assert_eq!(back, t);
        let opened = i.open(&back).unwrap();
        assert_eq!(opened.seat(), &seat());
        assert_eq!(opened.spend_scopes().len(), 1);
        assert_eq!(opened.spend_scopes()[0].cap_micro_usd, 5_000_000);
        assert_eq!(opened.grant().scope, GrantScope::Bushel(1));
        assert_eq!(opened.grant().ops_mask, 1 << POST);
        assert_eq!(opened.grant().expiry_era, 1_999);
        assert_eq!(opened.expires_at_unix_s(), Some(2_000));
        let path = PlainPath::parse("/v1/messages").unwrap();
        let ctx = release(&i, &back, &facts(&path, &[0; 100]), NOW).unwrap();
        assert_eq!(ctx.acts_for(POST), i.root());
        assert_eq!(ctx.discharges().len(), 4);
    }

    /// Offline narrowing is accepted and narrows.
    #[test]
    fn offline_narrowing_narrows_path_and_lifetime() {
        let i = issuer();
        let wire = i.mint(seat(), vec![]).unwrap().encode();
        // The holder has only the token string.
        let narrowed = Token::decode(&wire)
            .unwrap()
            .attenuate(vec![Caveat::PathPrefixes(vec!["/v1/messages".into()])])
            .unwrap()
            .attenuate(vec![Caveat::ExpiresAtUnixS(1_500)])
            .unwrap()
            .encode();
        let t = Token::decode(&narrowed).unwrap();
        let ok = PlainPath::parse("/v1/messages/batches").unwrap();
        release(&i, &t, &facts(&ok, b""), NOW).unwrap();
        let outside = PlainPath::parse("/v1/files").unwrap();
        let Err(Refused::Denied(why)) = release(&i, &t, &facts(&outside, b""), NOW) else {
            panic!("a path outside the prefix is released")
        };
        assert!(why.contains("not under"), "{why}");
        assert_eq!(
            release(&i, &t, &facts(&ok, b""), 1_499).map(drop),
            Ok(())
        );
        assert_eq!(
            release(&i, &t, &facts(&ok, b""), 1_500).map(drop),
            Err(Refused::Token(AuthFailure::GrantExpired))
        );
        // The parent is not narrowed by its child.
        release(&i, &Token::decode(&wire).unwrap(), &facts(&outside, b""), 1_500).unwrap();
    }

    fn two_hops() -> Token {
        issuer()
            .mint(seat(), vec![Caveat::Rows(vec!["anthropic".into()])])
            .unwrap()
            .attenuate(vec![
                Caveat::PathPrefixes(vec!["/v1".into()]),
                Caveat::ExpiresAtUnixS(2_000),
            ])
            .unwrap()
    }

    fn verify(t: &Token) -> Result<(), AuthFailure> {
        issuer().open(t).expect("the chain opens").verify(NOW)
    }

    /// Taking a hop or a body away, or editing one, leaves a chain the verifier refuses.
    #[test]
    fn a_hop_or_body_taken_away_or_edited_is_refused() {
        let t = two_hops();
        assert_eq!(verify(&t), Ok(()));
        let mut short = t.clone();
        short.hops.pop();
        assert_eq!(verify(&short), Err(AuthFailure::BadCallTag));
        let mut bare = t.clone();
        bare.hops[1].bodies.clear();
        assert!(verify(&bare).is_err());
        let mut first_bare = t.clone();
        first_bare.hops[0].bodies.clear();
        assert!(verify(&first_bare).is_err());
        let edits: [fn(&mut Hop); 5] = [
            |h| h.cap = 7,
            |h| h.ops_mask = 1,
            |h| h.scope = GrantScope::Bushel(1),
            |h| h.expiry_era -= 1,
            |h| h.tag[0] ^= 1,
        ];
        for (n, edit) in edits.into_iter().enumerate() {
            for hop in 0..2 {
                let mut edited = t.clone();
                edit(&mut edited.hops[hop]);
                assert!(verify(&edited).is_err(), "edit {n} of hop {hop}");
            }
        }
    }

    /// A hop its parent's holder tags correctly is still refused when it widens the parent: the
    /// chain walk's attenuation check is the compiled `attenuates64`. (A hop cannot drop a
    /// parent's caveat at all: the wire carries only the bodies a hop adds.)
    #[test]
    fn a_correctly_tagged_hop_that_widens_is_not_an_attenuation() {
        let widen = |edit: fn(&mut AuthGrant)| {
            let mut t = issuer()
                .mint(
                    seat(),
                    vec![
                        Caveat::MaxSpendMicroUsd(10),
                        Caveat::ExpiresAtUnixS(2_000),
                        Caveat::PathPrefixes(vec!["/v1".into()]),
                    ],
                )
                .unwrap()
                .attenuate(vec![Caveat::Methods(vec!["GET".into()])])
                .unwrap();
            let parent = t.grant();
            let mut child = AuthGrant {
                holder: 0,
                ..parent.clone()
            };
            edit(&mut child);
            let key = hop_key(&t.key, None, &child, &[]);
            child.holder = principal(&key);
            t.hops.push(Hop {
                scope: child.scope,
                ops_mask: child.ops_mask,
                offset: child.offset,
                cap: child.cap,
                expiry_era: child.expiry_era,
                bodies: vec![],
                tag: tag(&t.key, &t.host, &link_message(&parent, &child)),
            });
            t.key = key;
            verify(&t)
        };
        assert_eq!(widen(|_| {}), Ok(()));
        let wider: [fn(&mut AuthGrant); 4] = [
            |g| g.cap = 11,
            |g| g.expiry_era = 2_000,
            |g| g.ops_mask = ALL_METHODS,
            |g| g.offset = 1,
        ];
        for (n, edit) in wider.into_iter().enumerate() {
            assert_eq!(widen(edit), Err(AuthFailure::NotAnAttenuation), "widening {n}");
        }
    }

    #[test]
    fn a_wider_spend_cap_does_not_widen_and_an_edited_one_is_refused() {
        let i = issuer();
        let capped = i
            .mint(seat(), vec![Caveat::MaxSpendMicroUsd(1_000)])
            .unwrap();
        let mut edited = capped.clone();
        edited.hops[0].cap = 1_000_000_000;
        assert!(i.open(&edited).unwrap().verify(NOW).is_err());
        // Asking for a larger cap keeps the smaller one, and opens no second budget.
        let stacked = capped
            .attenuate(vec![Caveat::MaxSpendMicroUsd(1_000_000_000)])
            .unwrap();
        let o = i.open(&stacked).unwrap();
        assert_eq!(o.grant().cap, 1_000);
        assert_eq!(o.spend_scopes().len(), 1);
        assert_eq!(o.verify(NOW), Ok(()));
    }

    /// The seat binding is part of the first hop key.
    #[test]
    fn the_seat_binding_and_root_key_are_authenticated() {
        let t = issuer().mint(seat(), vec![]).unwrap();
        let edits: [fn(&mut SeatBinding); 4] = [
            |s| s.seat = "seat-b".into(),
            |s| s.allowed_uid = None,
            |s| s.root_epoch += 1,
            |s| s.nonce[0] ^= 1,
        ];
        for edit in edits {
            let mut edited = t.clone();
            edit(&mut edited.seat);
            // The derived last hop key is another key, so the presented key's call tag (checked
            // before the chain) does not verify.
            assert_eq!(verify(&edited), Err(AuthFailure::BadCallTag));
        }
        let other_key = Issuer::new(&[43u8; 32], HOST);
        assert!(other_key.open(&t).unwrap().verify(NOW).is_err());
        let other_host = Issuer::new(&KEY, [8u8; 32]);
        assert_eq!(
            other_host.open(&t).unwrap().verify(NOW),
            Err(AuthFailure::BadLinkTag)
        );
    }

    #[test]
    fn each_caveat_refuses_its_own_violation() {
        let i = issuer();
        let t = i.mint(seat(), all_caveats()).unwrap();
        let path = PlainPath::parse("/v1/messages").unwrap();
        let other = PlainPath::parse("/v1/complete").unwrap();
        let big = [0u8; 4097];
        let denied = |f: Facts<'_>, era: u64| match release(&i, &t, &f, era) {
            Err(Refused::Denied(why)) => why,
            other => panic!("released: {other:?}"),
        };
        assert!(denied(Facts { namespace: Namespace::Service, ..facts(&path, b"") }, NOW).contains("scope"));
        assert!(denied(Facts { row: "gemini", ..facts(&path, b"") }, NOW).contains("not in"));
        assert!(denied(Facts { method: "DELETE", ..facts(&path, b"") }, NOW).contains("not granted"));
        assert!(denied(facts(&other, b""), NOW).contains("not under"));
        assert!(denied(Facts { model: Some("gpt-9"), ..facts(&path, b"") }, NOW).contains("not in"));
        assert!(denied(Facts { model: None, ..facts(&path, b"") }, NOW).contains("no model"));
        assert!(denied(facts(&path, &big), NOW).contains("limit 4096"));
        assert_eq!(
            release(&i, &t, &facts(&path, b""), 2_000).map(drop),
            Err(Refused::Token(AuthFailure::GrantExpired))
        );
        assert_eq!(
            i.mint(seat(), vec![Caveat::Seat("seat-b".into())]).unwrap_err(),
            TokenError::SeatMismatch {
                bound: "seat-b".into(),
                token: "seat-a".into()
            }
        );
    }

    #[test]
    fn a_namespace_and_one_row_are_one_object() {
        let i = issuer();
        let t = i
            .mint(
                seat(),
                vec![
                    Caveat::Rows(vec!["gh".into()]),
                    Caveat::Namespace(Namespace::Service),
                ],
            )
            .unwrap();
        let o = i.open(&t).unwrap();
        assert_eq!(o.grant().scope, GrantScope::Object(2, row_instance("gh")));
        assert!(o.grant().caveats.is_empty());
        assert!(o.admits_route(Namespace::Service, "gh").is_ok());
        assert!(o.admits_route(Namespace::Service, "api").is_err());
        assert!(o.admits_route(Namespace::Provider, "gh").is_err());
        // A narrowing that leaves no object or no method is refused, not issued.
        assert_eq!(
            t.clone().attenuate(vec![Caveat::Rows(vec!["api".into()])]),
            Err(TokenError::Empty("row"))
        );
        assert_eq!(
            t.clone().attenuate(vec![Caveat::Namespace(Namespace::Provider)]),
            Err(TokenError::Empty("namespace"))
        );
        let get = t.attenuate(vec![Caveat::Methods(vec!["GET".into()])]).unwrap();
        assert_eq!(
            get.attenuate(vec![Caveat::Methods(vec!["POST".into()])]),
            Err(TokenError::Empty("method"))
        );
    }

    #[test]
    fn spend_scopes_are_shared_by_descendants_and_owners_are_per_token() {
        let i = issuer();
        let parent = i.mint(seat(), vec![Caveat::MaxSpendMicroUsd(10)]).unwrap();
        let child = parent
            .clone()
            .attenuate(vec![Caveat::Methods(vec!["POST".into()])])
            .unwrap();
        let (p, c) = (i.open(&parent).unwrap(), i.open(&child).unwrap());
        assert_eq!(p.spend_scopes(), c.spend_scopes());
        assert_ne!(p.owner(), c.owner());
        assert_ne!(p.spend_scopes()[0].id, *parent.key);
        assert_ne!(p.owner(), *parent.key);
        // The same narrowing of the same token is the same token.
        let again = parent
            .clone()
            .attenuate(vec![Caveat::Methods(vec!["POST".into()])])
            .unwrap();
        assert_eq!(again.encode(), child.encode());
        let other = i
            .mint(
                SeatBinding {
                    nonce: [1u8; 16],
                    ..seat()
                },
                vec![Caveat::MaxSpendMicroUsd(10)],
            )
            .unwrap();
        let o = i.open(&other).unwrap();
        assert_ne!(p.spend_scopes(), o.spend_scopes());
        assert_ne!(p.owner(), o.owner());
        // Bodies and limits are read off the chain.
        let t = i
            .mint(
                seat(),
                vec![Caveat::ExpiresAtUnixS(900), Caveat::MaxRequestBytes(50)],
            )
            .unwrap()
            .attenuate(vec![Caveat::ExpiresAtUnixS(700), Caveat::MaxRequestBytes(80)])
            .unwrap();
        let v = i.open(&t).unwrap();
        assert_eq!((v.expires_at_unix_s(), v.max_request_bytes()), (Some(700), Some(50)));
        assert_eq!((p.expires_at_unix_s(), p.max_request_bytes()), (None, None));
    }

    #[test]
    fn a_reconcile_hop_owns_the_tickets_of_its_land_sibling() {
        let i = issuer();
        let parent = i.mint(seat(), vec![Caveat::MaxSpendMicroUsd(3)]).unwrap();
        let routes = |land: bool| WorkerRoutes {
            claim: None,
            done: None,
            land: land.then(|| "forge".into()),
            reconcile: (!land).then(|| "forge".into()),
        };
        // The routes in a hop of their own, and in the hop that also narrows the budget.
        for spend in [None, Some(Caveat::MaxSpendMicroUsd(2))] {
            let hop = |land: bool| {
                let mut caveats: Vec<Caveat> = spend.iter().cloned().collect();
                caveats.push(Caveat::WorkerRoutes(routes(land)));
                parent.clone().attenuate(caveats).unwrap()
            };
            let (land, reconcile) = (hop(true), hop(false));
            let (l, r) = (i.open(&land).unwrap(), i.open(&reconcile).unwrap());
            let forward = Invocation::Forward(CallKind::Buffered);
            let lid = l.ticket_identity(forward);
            assert_eq!(l.ticket_identity(Invocation::Reconcile), lid);
            assert_eq!(r.ticket_identity(Invocation::Reconcile), lid);
            assert_ne!(r.ticket_identity(forward).0, lid.0);
            assert_eq!(r.spend_scopes().len(), l.spend_scopes().len());
        }
    }

    #[test]
    fn worker_routes_and_git_refs_are_discharged_per_call() {
        let i = issuer();
        let t = i
            .mint(
                seat(),
                vec![
                    Caveat::GitRef {
                        repo: "forge".into(),
                        reference: "refs/heads/main".into(),
                    },
                    Caveat::WorkerRoutes(WorkerRoutes {
                        claim: None,
                        done: None,
                        land: Some("forge".into()),
                        reconcile: None,
                    }),
                ],
            )
            .unwrap();
        let path = PlainPath::parse("/git/land").unwrap();
        let land = |reference: &str| GitLand {
            repo: "forge".into(),
            reference: reference.into(),
            expected_old: "1".repeat(40),
            new_oid: "2".repeat(40),
        };
        let main = land("refs/heads/main");
        let other = land("refs/heads/other");
        fn call<'a>(path: &'a PlainPath, g: &'a GitLand, invocation: Invocation) -> Facts<'a> {
            Facts {
                namespace: Namespace::Service,
                row: "forge",
                git_land: Some(g),
                invocation,
                ..facts(path, b"")
            }
        }
        let forward = Invocation::Forward(CallKind::Buffered);
        release(&i, &t, &call(&path, &main, forward), NOW).unwrap();
        assert!(release(&i, &t, &call(&path, &other, forward), NOW).is_err());
        assert!(release(&i, &t, &call(&path, &main, Invocation::Reconcile), NOW).is_err());
        let pods = Facts {
            row: "pods",
            ..call(&path, &main, forward)
        };
        assert!(release(&i, &t, &pods, NOW).is_err());
    }

    #[test]
    fn guardrail_policies_are_bodies_the_broker_checks() {
        let policy = GuardrailPolicy {
            policy_id: [0x11; 32],
            descriptor_pin: [0x22; 32],
            verifier_pk: [0x33; 32],
        };
        let caveat = Caveat::GuardrailPolicy(policy);
        let enc = encode_body(&caveat).unwrap();
        assert_eq!((enc.len(), enc[0]), (97, 12));
        assert_eq!(decode_body(&enc).unwrap(), caveat);
        assert!(decode_body(&enc[..96]).is_err());
        assert!(decode_body(&[&enc[..], &[0]].concat()).is_err());
        let json = serde_json::to_value(&caveat).unwrap();
        assert_eq!(
            json,
            serde_json::json!({
                "guardrail_policy": {
                    "policy_id": "11".repeat(32),
                    "descriptor_pin": "22".repeat(32),
                    "verifier_pk": "33".repeat(32),
                }
            })
        );
        assert_eq!(serde_json::from_value::<Caveat>(json).unwrap(), caveat);

        let i = issuer();
        let second = GuardrailPolicy {
            policy_id: [0x44; 32],
            ..policy
        };
        let wire = i
            .mint(seat(), vec![])
            .unwrap()
            .attenuate(vec![caveat.clone()])
            .unwrap()
            .attenuate(vec![Caveat::GuardrailPolicy(second)])
            .unwrap()
            .encode();
        let t = Token::decode(&wire).unwrap();
        let o = i.open(&t).unwrap();
        assert_eq!(o.guardrail_policies(), vec![&policy, &second]);
        let path = PlainPath::parse("/v1/messages").unwrap();
        let only_first = |p: &GuardrailPolicy| {
            if *p == policy {
                Ok(())
            } else {
                Err("receipt is for another policy".to_owned())
            }
        };
        let Err(Refused::Denied(why)) = o.release(&facts(&path, b""), NOW, &only_first) else {
            panic!("released with one guardrail policy unmet")
        };
        assert!(why.contains("another policy"), "{why}");
        o.release(&facts(&path, b""), NOW, &|_| Ok(())).unwrap();
        // An edited policy changes the hop key.
        let mut edited = t.clone();
        edited.hops[1].bodies[0] = Caveat::GuardrailPolicy(GuardrailPolicy {
            verifier_pk: [0x99; 32],
            ..policy
        });
        assert!(i.open(&edited).unwrap().verify(NOW).is_err());
    }

    #[test]
    fn malformed_tokens_and_unusable_caveats_fail_eagerly() {
        assert_eq!(Token::decode("sk-ant-xyz").unwrap_err(), TokenError::Prefix);
        assert!(Token::decode("kga_!!!").is_err());
        assert!(Token::decode("kga_").is_err());
        let i = issuer();
        let wire = i.mint(seat(), all_caveats()).unwrap().encode();
        assert!(Token::decode(&wire[..wire.len() - 3]).is_err());
        let mut raw = URL_SAFE_NO_PAD.decode(&wire[4..]).unwrap();
        raw.push(0);
        assert!(Token::decode(&format!("kga_{}", URL_SAFE_NO_PAD.encode(raw))).is_err());
        let bad = vec![
            Caveat::Seat("../seat".into()),
            Caveat::Rows(vec!["ok".into(), "a/b".into()]),
            Caveat::Rows(vec![]),
            Caveat::Methods(vec!["get".into()]),
            Caveat::Methods(vec!["CONNECT".into()]),
            Caveat::Methods(vec![]),
            Caveat::PathPrefixes(vec!["/ok".into(), "/a/../b".into()]),
            Caveat::PathPrefixes(vec!["/%2e".into()]),
            Caveat::PathPrefixes(vec![]),
        ];
        for caveat in bad {
            assert!(i.mint(seat(), vec![caveat.clone()]).is_err(), "{caveat:?}");
        }
        assert!(i
            .mint(seat(), vec![Caveat::PathPrefixes(vec!["/".into()])])
            .is_ok());
        let mut t = i.mint(seat(), vec![]).unwrap();
        assert!(format!("{t:?}").contains("<redacted>"));
        assert!(std::mem::needs_drop::<Token>());
        t.zeroize();
        assert_eq!(*t.key, [0; 32]);
    }
}
