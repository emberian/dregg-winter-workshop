//! Attenuable capability tokens (the `keygate` macaroon shape over TurboSHAKE256):
//!
//! ```text
//! tag_0     = H("dsig-zkstripe/cap/v1/root"   | root_key | cap_id)
//! tag_{i+1} = H("dsig-zkstripe/cap/v1/caveat" | tag_i    | enc(caveat_i))
//! ```
//!
//! The agent holds `(cap_id, caveats, tag_n)` and never the credential. Anyone holding a token
//! can append a caveat (narrowing it) but not remove one, since that needs `tag_{n-1}`. The
//! notary recomputes the chain from its root key and checks every caveat against the request.

use dsig_field::keccak::turboshake256;

use crate::ZKSTRIPE_DOMAIN;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Caveat {
    /// Exact `host:port` the request goes to.
    Host(Vec<u8>),
    /// Exact HTTP method.
    Method(Vec<u8>),
    /// The request path must start with this.
    PathPrefix(Vec<u8>),
}

impl Caveat {
    fn encode(&self) -> Vec<u8> {
        let (tag, v) = match self {
            Caveat::Host(v) => (1u8, v),
            Caveat::Method(v) => (2, v),
            Caveat::PathPrefix(v) => (3, v),
        };
        let mut out = vec![tag];
        out.extend_from_slice(&(v.len() as u32).to_le_bytes());
        out.extend_from_slice(v);
        out
    }

    fn admits(&self, host: &[u8], method: &[u8], path: &[u8]) -> bool {
        match self {
            Caveat::Host(h) => h == host,
            Caveat::Method(m) => m == method,
            Caveat::PathPrefix(p) => path.starts_with(p),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapToken {
    pub cap_id: Vec<u8>,
    pub caveats: Vec<Caveat>,
    pub tag: [u8; 32],
}

fn chain(label: &[u8], key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut input = Vec::with_capacity(label.len() + key.len() + data.len());
    input.extend_from_slice(label);
    input.extend_from_slice(key);
    input.extend_from_slice(data);
    let mut out = [0u8; 32];
    turboshake256(&input, ZKSTRIPE_DOMAIN, &mut out);
    out
}

impl CapToken {
    pub fn mint(root_key: &[u8; 32], cap_id: &[u8]) -> Self {
        Self { cap_id: cap_id.to_vec(), caveats: Vec::new(), tag: chain(b"dsig-zkstripe/cap/v1/root", root_key, cap_id) }
    }

    /// Narrow the token (no root key needed).
    pub fn attenuate(&self, caveat: Caveat) -> Self {
        let tag = chain(b"dsig-zkstripe/cap/v1/caveat", &self.tag, &caveat.encode());
        let mut caveats = self.caveats.clone();
        caveats.push(caveat);
        Self { cap_id: self.cap_id.clone(), caveats, tag }
    }

    /// The chain verifies under `root_key` and every caveat admits the request.
    pub fn admits(&self, root_key: &[u8; 32], host: &[u8], method: &[u8], path: &[u8]) -> bool {
        let mut tag = chain(b"dsig-zkstripe/cap/v1/root", root_key, &self.cap_id);
        for c in &self.caveats {
            tag = chain(b"dsig-zkstripe/cap/v1/caveat", &tag, &c.encode());
        }
        let mut diff = 0u8;
        for (a, b) in tag.iter().zip(&self.tag) {
            diff |= a ^ b;
        }
        diff == 0 && self.caveats.iter().all(|c| c.admits(host, method, path))
    }
}
