//! `PanZk.ToolCall.Capability` and the witnessed-call template parts it is made of.

use dregg_authmesh::{ObjectName, Target};

use crate::wire::{Reader, WireError, framed, le8};
use crate::{index, keccak};

/// A header's value in a call template (`PanZk.WitnessedCall.HeaderValue`): public, or the
/// credential the broker keeps (`credential i`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeaderValue {
    Shown(Vec<u8>),
    Credential(u64),
}

/// A piece of a body skeleton (`PanZk.WitnessedCall.Piece`): literal bytes, or hole `i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Lit(Vec<u8>),
    Hole(u64),
}

/// What a verifier is told about a hole (`PanZk.WitnessedCall.HoleView`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HoleView {
    /// The value, shown.
    Shown(Vec<u8>),
    /// Hidden: any UTF-8 text.
    Hidden,
    /// Hidden and bound: the value commitment of its escaped form ([`crate::commit_value`]).
    Committed(Vec<u8>),
}

impl HoleView {
    /// `viewBytes`.
    pub(crate) fn write(&self, out: &mut Vec<u8>) {
        match self {
            HoleView::Shown(v) => {
                out.push(0);
                framed(out, v);
            }
            HoleView::Hidden => out.push(1),
            HoleView::Committed(c) => {
                out.push(2);
                framed(out, c);
            }
        }
    }

    pub(crate) fn read(r: &mut Reader<'_>) -> Result<Self, WireError> {
        match r.byte()? {
            0 => Ok(HoleView::Shown(r.framed()?)),
            1 => Ok(HoleView::Hidden),
            2 => Ok(HoleView::Committed(r.framed()?)),
            _ => Err(WireError::BadTag("hole view")),
        }
    }

    /// Whether the value's bytes are kept from the notary's seats and from a verifier.
    pub fn is_private(&self) -> bool {
        !matches!(self, HoleView::Shown(_))
    }
}

/// How a response body is read (`PanZk.WitnessedCall.ResponseForm`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResponseForm {
    Json,
    EventStream,
}

/// The HTTP methods in operation-bit order (`PanZk.ToolCall.methods`).
pub fn methods() -> [&'static str; 6] {
    ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE"]
}

/// The operation bit of a method (`methodBit`).
pub fn method_bit(method: &[u8]) -> Option<u32> {
    methods().iter().position(|m| m.as_bytes() == method).map(|i| i as u32)
}

/// A capability over one call shape of one web2 server (`PanZk.ToolCall.Capability`). The body
/// is held as its skeleton (`TVal.skel`), which is what `Capability.bytes` writes and what the
/// request is rendered from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Capability {
    pub server: Vec<u8>,
    pub method: Vec<u8>,
    pub target: Vec<u8>,
    pub headers: Vec<(Vec<u8>, HeaderValue)>,
    pub skel: Vec<Piece>,
    pub pinned: Vec<(u64, HoleView)>,
    pub slots: Vec<(Vec<u8>, u64)>,
    pub form: ResponseForm,
    pub price: u64,
}

/// A registered call shape and the identity computed from it. Owning the shape
/// and lending it read-only keeps the cached fields tied to the rendered request.
pub struct PreparedCapability {
    capability: Capability,
    digest: [u8; 32],
    object: Target,
}

impl PreparedCapability {
    pub fn new(capability: Capability) -> Self {
        let (digest, object) = capability.identity();
        Self { capability, digest, object }
    }

    pub fn capability(&self) -> &Capability {
        &self.capability
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub fn object(&self) -> Target {
        self.object
    }
}

impl Capability {
    /// `Capability.bytes`.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        framed(&mut out, &self.server);
        framed(&mut out, &self.method);
        framed(&mut out, &self.target);
        le8(&mut out, self.headers.len() as u64);
        for (name, value) in &self.headers {
            framed(&mut out, name);
            match value {
                HeaderValue::Shown(v) => {
                    out.push(0);
                    framed(&mut out, v);
                }
                HeaderValue::Credential(i) => {
                    out.push(1);
                    le8(&mut out, *i);
                }
            }
        }
        le8(&mut out, self.skel.len() as u64);
        for p in &self.skel {
            match p {
                Piece::Lit(s) => {
                    out.push(0);
                    framed(&mut out, s);
                }
                Piece::Hole(i) => {
                    out.push(1);
                    le8(&mut out, *i);
                }
            }
        }
        le8(&mut out, self.pinned.len() as u64);
        for (i, v) in &self.pinned {
            le8(&mut out, *i);
            v.write(&mut out);
        }
        le8(&mut out, self.slots.len() as u64);
        for (name, i) in &self.slots {
            framed(&mut out, name);
            le8(&mut out, *i);
        }
        out.push(match self.form {
            ResponseForm::Json => 0,
            ResponseForm::EventStream => 1,
        });
        le8(&mut out, self.price);
        out
    }

    /// Read the bytes Lean's `Capability.bytes` writes. Only the canonical encoding reads.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = Reader(bytes);
        let server = r.framed()?;
        let method = r.framed()?;
        let target = r.framed()?;
        let n = r.count()?;
        let mut headers = Vec::with_capacity(n);
        for _ in 0..n {
            let name = r.framed()?;
            let value = match r.byte()? {
                0 => HeaderValue::Shown(r.framed()?),
                1 => HeaderValue::Credential(r.u64()?),
                _ => return Err(WireError::BadTag("header value")),
            };
            headers.push((name, value));
        }
        let n = r.count()?;
        let mut skel = Vec::with_capacity(n);
        for _ in 0..n {
            skel.push(match r.byte()? {
                0 => Piece::Lit(r.framed()?),
                1 => Piece::Hole(r.u64()?),
                _ => return Err(WireError::BadTag("piece")),
            });
        }
        let n = r.count()?;
        let mut pinned = Vec::with_capacity(n);
        for _ in 0..n {
            let i = r.u64()?;
            pinned.push((i, HoleView::read(&mut r)?));
        }
        let n = r.count()?;
        let mut slots = Vec::with_capacity(n);
        for _ in 0..n {
            let name = r.framed()?;
            slots.push((name, r.u64()?));
        }
        let form = match r.byte()? {
            0 => ResponseForm::Json,
            1 => ResponseForm::EventStream,
            _ => return Err(WireError::BadTag("response form")),
        };
        let price = r.u64()?;
        r.finish()?;
        let cap = Capability { server, method, target, headers, skel, pinned, slots, form, price };
        if cap.bytes() != bytes {
            return Err(WireError::NotCanonical);
        }
        Ok(cap)
    }

    /// `Capability.digest`.
    pub fn digest(&self) -> [u8; 32] {
        keccak(b"toolcall/capability/v1", &self.bytes())
    }

    /// `Capability.hostBushel`: the bushel of a host.
    pub fn host_bushel(server: &[u8]) -> u64 {
        index(&keccak(b"toolcall/host/v1", server))
    }

    /// `Capability.name`: the capability's digest as an Authmesh object name, zero-extended to
    /// 50 bytes.
    pub fn name(&self) -> ObjectName {
        ObjectName::from_bytes(&self.digest()).expect("32 of 50 bytes")
    }

    /// `Capability.objectOf`: the Authmesh object of the capability, its host's bushel and its
    /// name.
    pub fn object(&self) -> Target {
        self.identity().1
    }

    pub(crate) fn identity(&self) -> ([u8; 32], Target) {
        let digest = self.digest();
        let name = ObjectName::from_bytes(&digest).expect("32 of 50 bytes");
        (digest, Target::new(Self::host_bushel(&self.server), name))
    }

    /// `Capability.op`: the operation bit of the method.
    pub fn op(&self) -> Option<u32> {
        method_bit(&self.method)
    }

    /// `Capability.slotHole`: the hole a slot name fills (the first slot of that name).
    pub fn slot_hole(&self, name: &[u8]) -> Option<u64> {
        self.slots.iter().find(|(n, _)| n == name).map(|(_, i)| *i)
    }

    /// `Capability.view`: what a verifier is told about hole `i` of a call with slot views
    /// `args`.
    pub fn view(&self, args: &[(Vec<u8>, HoleView)], i: u64) -> HoleView {
        let caller = self
            .slots
            .iter()
            .find(|(_, h)| *h == i)
            .and_then(|(n, _)| args.iter().find(|(a, _)| a == n).map(|(_, v)| v.clone()));
        match caller {
            Some(v) => v,
            None => self.pinned.iter().find(|(h, _)| *h == i).map_or(HoleView::Hidden, |(_, v)| v.clone()),
        }
    }
}
