//! The call-tree receipt: per-hop transcript segments under salted commitments, the three proofs,
//! and the notary's XMSS signature over the header. Encoded as canonical dCBOR arrays.
//!
//! A segment is either public (its bytes and salt are in the receipt) or private (only its length
//! and leaf digest are). Each leaf is `TurboSHAKE256("dsig-zkstripe/segment/v1" | hop | role |
//! index | len | bytes | salt)` with a fresh 32-byte salt, so a private leaf hides its bytes;
//! each hop's segments are the leaves of a Merkle tree whose root the header signs.

use dsig_agg::sphincs::{N, V};
use dsig_agg::xmss::{XMSS_HEIGHT, XmssPublicKey, XmssSignature};
use dsig_field::keccak::{Digest, turboshake256};
use dsig_field::merkle::MerkleTree;
use dsig_piop::dcbor::{self, Cbor};

use crate::ZKSTRIPE_DOMAIN;

pub const RECEIPT_VERSION: u64 = 1;
/// Largest receipt a verifier reads. Honest receipts are about 6 MB: each of the three HVZK
/// proofs carries one `dsig-whir` opening per committed table plus its Libra and inverse-column
/// openings, each 0.2 to 1 MB at the 128-bit QROM schedule `WhirParams::new` selects.
pub const MAX_RECEIPT_BYTES: usize = 16 << 20;
/// Where the outbound template carries the credential the notary injects.
pub const CREDENTIAL_SLOT: &[u8] = b"{{cap}}";

/// `role` of a segment: request bytes, response head (status line and headers), response body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Request = 0,
    Head = 1,
    Body = 2,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Segment {
    Public { role: Role, bytes: Vec<u8>, salt: [u8; 32] },
    Private { role: Role, len: usize, leaf: Digest },
}

impl Segment {
    pub fn role(&self) -> Role {
        match self {
            Segment::Public { role, .. } | Segment::Private { role, .. } => *role,
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Segment::Public { bytes, .. } => bytes.len(),
            Segment::Private { len, .. } => *len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The leaf digest of segment `index` of hop `hop`.
pub fn leaf_digest(hop: u8, role: Role, index: usize, bytes: &[u8], salt: &[u8; 32]) -> Digest {
    let mut input = b"dsig-zkstripe/segment/v1".to_vec();
    input.push(hop);
    input.push(role as u8);
    input.extend_from_slice(&(index as u32).to_le_bytes());
    input.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    input.extend_from_slice(bytes);
    input.extend_from_slice(salt);
    let mut out = [0u8; 50];
    turboshake256(&input, ZKSTRIPE_DOMAIN, &mut out);
    out
}

/// One hop: its segments in transcript order (request, head, body).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HopTranscript {
    pub segments: Vec<Segment>,
}

impl HopTranscript {
    fn root_of(hop: u8, segs: &[Segment]) -> Digest {
        let mut leaves: Vec<Digest> = segs
            .iter()
            .enumerate()
            .map(|(i, s)| match s {
                Segment::Public { role, bytes, salt } => leaf_digest(hop, *role, i, bytes, salt),
                Segment::Private { leaf, .. } => *leaf,
            })
            .collect();
        let mut pad = [0u8; 50];
        turboshake256(b"dsig-zkstripe/segment-pad/v1", ZKSTRIPE_DOMAIN, &mut pad);
        leaves.resize(leaves.len().max(1).next_power_of_two(), pad);
        MerkleTree::new(leaves).root()
    }

    /// Root over every segment.
    pub fn root(&self, hop: u8) -> Digest {
        Self::root_of(hop, &self.segments)
    }

    /// Root over the request segments only (what exists before the request is sent).
    pub fn request_root(&self, hop: u8) -> Digest {
        let n = self.segments.iter().take_while(|s| s.role() == Role::Request).count();
        Self::root_of(hop, &self.segments[..n])
    }

    pub fn by_role(&self, role: Role) -> impl Iterator<Item = &Segment> {
        self.segments.iter().filter(move |s| s.role() == role)
    }

    /// Concatenation of the public bytes of `role`, or `None` if any of them is private.
    pub fn public_bytes(&self, role: Role) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        for s in self.by_role(role) {
            match s {
                Segment::Public { bytes, .. } => out.extend_from_slice(bytes),
                Segment::Private { .. } => return None,
            }
        }
        Some(out)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub call_id: [u8; 16],
    pub notary_pk: XmssPublicKey,
    /// `json`, `policy`, `exfil` descriptor pins the proofs were made against.
    pub pins: [[u8; 32]; 3],
    pub policy_manifest: [u8; 32],
    pub hops: [HopTranscript; 3],
    /// [`dsig_piop::ZkPiopProof::to_bytes`] of the `json`, `policy` and `exfil` proofs.
    pub proofs: [Vec<u8>; 3],
    pub signature: XmssSignature,
}

impl Receipt {
    /// The 32-byte message the notary signs.
    pub fn header_message(&self) -> [u8; 32] {
        let mut input = b"dsig-zkstripe/receipt-header/v1".to_vec();
        input.extend_from_slice(&RECEIPT_VERSION.to_le_bytes());
        input.extend_from_slice(&self.call_id);
        input.extend_from_slice(&self.notary_pk.to_bytes());
        self.pins.iter().for_each(|p| input.extend_from_slice(p));
        input.extend_from_slice(&self.policy_manifest);
        for (h, hop) in self.hops.iter().enumerate() {
            input.extend_from_slice(&hop.root(h as u8));
        }
        for p in &self.proofs {
            let mut d = [0u8; 32];
            let mut pi = b"dsig-zkstripe/proof/v1".to_vec();
            pi.extend_from_slice(p);
            turboshake256(&pi, ZKSTRIPE_DOMAIN, &mut d);
            input.extend_from_slice(&d);
        }
        let mut out = [0u8; 32];
        turboshake256(&input, ZKSTRIPE_DOMAIN, &mut out);
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let b = |x: &[u8]| Cbor::Bytes(x.to_vec());
        let u = |x: u64| Cbor::Uint(x);
        let seg = |s: &Segment| match s {
            Segment::Public { role, bytes, salt } => Cbor::Array(vec![u(0), u(*role as u64), b(bytes), b(salt)]),
            Segment::Private { role, len, leaf } => Cbor::Array(vec![u(1), u(*role as u64), u(*len as u64), b(leaf)]),
        };
        let sig = &self.signature;
        let v = Cbor::Array(vec![
            u(RECEIPT_VERSION),
            b(&self.call_id),
            Cbor::Array(vec![b(&self.notary_pk.pk_seed), b(&self.notary_pk.root), u(self.notary_pk.tree)]),
            Cbor::Array(self.pins.iter().map(|p| b(p)).collect()),
            b(&self.policy_manifest),
            Cbor::Array(self.hops.iter().map(|h| Cbor::Array(h.segments.iter().map(seg).collect())).collect()),
            Cbor::Array(self.proofs.iter().map(|p| b(p)).collect()),
            Cbor::Array(vec![
                u(sig.leaf as u64),
                u(sig.counter as u64),
                b(&sig.wots.concat()),
                b(&sig.path.concat()),
            ]),
        ]);
        let mut out = Vec::new();
        dcbor::encode(&v, &mut out);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() > MAX_RECEIPT_BYTES {
            return None;
        }
        let v = dcbor::decode(bytes)?;
        let mut re = Vec::new();
        dcbor::encode(&v, &mut re);
        if re != bytes {
            return None;
        }
        let Cbor::Array(top) = v else { return None };
        let [ver, call_id, pk, pins, manifest, hops, proofs, sig] = <[Cbor; 8]>::try_from(top).ok()?;
        if ver != Cbor::Uint(RECEIPT_VERSION) {
            return None;
        }
        let call_id = fixed_bytes::<16>(&call_id)?;
        let [seed, root, tree] = <[Cbor; 3]>::try_from(array(pk)?).ok()?;
        let notary_pk = XmssPublicKey { pk_seed: fixed_bytes::<N>(&seed)?, root: fixed_bytes::<N>(&root)?, tree: uint(&tree)? };
        let pins: [Cbor; 3] = array(pins)?.try_into().ok()?;
        let pins = [fixed_bytes::<32>(&pins[0])?, fixed_bytes::<32>(&pins[1])?, fixed_bytes::<32>(&pins[2])?];
        let policy_manifest = fixed_bytes::<32>(&manifest)?;
        let hops: [Cbor; 3] = array(hops)?.try_into().ok()?;
        let mut parsed = Vec::with_capacity(3);
        for h in hops {
            let mut segments = Vec::new();
            for s in array(h)? {
                let [kind, role, a, b] = <[Cbor; 4]>::try_from(array(s)?).ok()?;
                let role = match uint(&role)? {
                    0 => Role::Request,
                    1 => Role::Head,
                    2 => Role::Body,
                    _ => return None,
                };
                segments.push(match uint(&kind)? {
                    0 => Segment::Public { role, bytes: bytes_of(&a)?.to_vec(), salt: fixed_bytes::<32>(&b)? },
                    1 => Segment::Private { role, len: usize::try_from(uint(&a)?).ok()?, leaf: fixed_bytes::<50>(&b)? },
                    _ => return None,
                });
            }
            parsed.push(HopTranscript { segments });
        }
        let hops: [HopTranscript; 3] = parsed.try_into().ok()?;
        let proofs: [Cbor; 3] = array(proofs)?.try_into().ok()?;
        let proofs = [bytes_of(&proofs[0])?.to_vec(), bytes_of(&proofs[1])?.to_vec(), bytes_of(&proofs[2])?.to_vec()];
        let [leaf, counter, wots, path] = <[Cbor; 4]>::try_from(array(sig)?).ok()?;
        let (wots, path) = (bytes_of(&wots)?, bytes_of(&path)?);
        if wots.len() != V * N || path.len() != XMSS_HEIGHT * N {
            return None;
        }
        let signature = XmssSignature {
            leaf: u32::try_from(uint(&leaf)?).ok()?,
            counter: u32::try_from(uint(&counter)?).ok()?,
            wots: core::array::from_fn(|i| wots[i * N..(i + 1) * N].try_into().unwrap()),
            path: core::array::from_fn(|i| path[i * N..(i + 1) * N].try_into().unwrap()),
        };
        Some(Self { call_id, notary_pk, pins, policy_manifest, hops, proofs, signature })
    }
}

fn array(v: Cbor) -> Option<Vec<Cbor>> {
    match v {
        Cbor::Array(xs) => Some(xs),
        _ => None,
    }
}

fn uint(v: &Cbor) -> Option<u64> {
    match v {
        Cbor::Uint(n) => Some(*n),
        _ => None,
    }
}

fn bytes_of(v: &Cbor) -> Option<&[u8]> {
    match v {
        Cbor::Bytes(b) => Some(b),
        _ => None,
    }
}

fn fixed_bytes<const L: usize>(v: &Cbor) -> Option<[u8; L]> {
    bytes_of(v)?.try_into().ok()
}
