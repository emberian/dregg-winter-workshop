//! The call-tree receipt: per-hop transcript segments under salted commitments, two HVZK proofs
//! (Hop 1 JSON and Hop 3 exfiltration; Hop 2 is 100%-public and verified deterministically), and
//! the transcript signer's XMSS signature over the header. Encoded as canonical dCBOR arrays.
//!
//! A segment is either:
//! * **Public**: its raw bytes and 32-byte salt are in the receipt; its leaf is
//!   `TurboSHAKE256("dsig-zkstripe/segment/v1" | hop | role | index | len | bytes | salt)`.
//! * **Private**: its length and 4-limb (`244`-bit) hiding width-16 `Poseidon2` commitment
//!   ([`crate::commit::WordCommitment`]) are in the receipt; its leaf is
//!   `TurboSHAKE256("dsig-zkstripe/private-segment/v2" | hop | role | index | len | commitment)`.
//!
//! Each hop's segments are the leaves of a Merkle tree whose root the XMSS header signs. Because
//! the XMSS signature covers the transcript header (including every private `WordCommitment`) and
//! NOT the proofs, the transcript signing authority and the receipt prover are cleanly separated:
//! an untrusted prover holding a genuine broker-signed transcript cannot substitute secret or PII
//! bytes because both Hop 1 and Hop 3 prove the exact signed `WordCommitment`s in-circuit.

use dsig_agg::sphincs::{N, V};
use dsig_agg::xmss::{XMSS_HEIGHT, XmssPublicKey, XmssSignature};
use dsig_field::Fp;
use dsig_field::fp::P as FP_MODULUS;
use dsig_field::keccak::{Digest, turboshake256};
use dsig_field::merkle::MerkleTree;
use dsig_field::dcbor::{self, Cbor};

use crate::ZKSTRIPE_DOMAIN;
use crate::commit::WordCommitment;

pub const RECEIPT_VERSION: u64 = 2;
/// Largest receipt a verifier reads. Honest receipts carry two HVZK proofs (Hop 1 JSON and
/// Hop 3 exfil — Hop 2 is 100%-public and has zero ZK proof bytes).
pub const MAX_RECEIPT_BYTES: usize = 8 << 20;
/// Where the outbound template carries the credential slot.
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
    Private { role: Role, len: usize, commitment: WordCommitment },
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

/// The leaf digest of a public segment `index` of hop `hop`.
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

/// The leaf digest of a private segment `index` of hop `hop`, committing to its length and
/// in-circuit hiding `Poseidon2` [`WordCommitment`].
pub fn private_leaf_digest(hop: u8, role: Role, index: usize, len: usize, commitment: &WordCommitment) -> Digest {
    let mut input = b"dsig-zkstripe/private-segment/v2".to_vec();
    input.push(hop);
    input.push(role as u8);
    input.extend_from_slice(&(index as u32).to_le_bytes());
    input.extend_from_slice(&(len as u32).to_le_bytes());
    for limb in commitment {
        input.extend_from_slice(&limb.value().to_le_bytes());
    }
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
                Segment::Private { role, len, commitment } => private_leaf_digest(hop, *role, i, *len, commitment),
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

/// Canonical 32-byte transcript header message signed by the transcript signer's XMSS key.
pub fn transcript_header_message(
    call_id: &[u8; 16],
    signer_pk: &XmssPublicKey,
    pins: &[[u8; 32]; 3],
    policy_manifest: &[u8; 32],
    hops: &[HopTranscript; 3],
) -> [u8; 32] {
    let mut input = b"dsig-zkstripe/receipt-header/v2".to_vec();
    input.extend_from_slice(&RECEIPT_VERSION.to_le_bytes());
    input.extend_from_slice(call_id);
    input.extend_from_slice(&signer_pk.to_bytes());
    pins.iter().for_each(|p| input.extend_from_slice(p));
    input.extend_from_slice(policy_manifest);
    for (h, hop) in hops.iter().enumerate() {
        input.extend_from_slice(&hop.root(h as u8));
    }
    let mut out = [0u8; 32];
    turboshake256(&input, ZKSTRIPE_DOMAIN, &mut out);
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub call_id: [u8; 16],
    pub signer_pk: XmssPublicKey,
    /// `json`, `policy`, `exfil` descriptor pins the receipt was built against.
    pub pins: [[u8; 32]; 3],
    pub policy_manifest: [u8; 32],
    pub hops: [HopTranscript; 3],
    /// [`dsig_piop::ZkPiopProof::to_bytes`] of the Hop-1 (`json`) and Hop-3 (`exfil`) proofs.
    /// Hop 2 has zero private segments and is verified deterministically without a ZK proof.
    pub proofs: [Vec<u8>; 2],
    pub signature: XmssSignature,
}

impl Receipt {
    /// The 32-byte transcript header message signed by `signer_pk`.
    pub fn header_message(&self) -> [u8; 32] {
        transcript_header_message(&self.call_id, &self.signer_pk, &self.pins, &self.policy_manifest, &self.hops)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let b = |x: &[u8]| Cbor::Bytes(x.to_vec());
        let u = |x: u64| Cbor::Uint(x);
        let seg = |s: &Segment| match s {
            Segment::Public { role, bytes, salt } => Cbor::Array(vec![u(0), u(*role as u64), b(bytes), b(salt)]),
            Segment::Private { role, len, commitment } => Cbor::Array(vec![
                u(1),
                u(*role as u64),
                u(*len as u64),
                Cbor::Array(commitment.iter().map(|c| u(c.value())).collect()),
            ]),
        };
        let sig = &self.signature;
        let v = Cbor::Array(vec![
            u(RECEIPT_VERSION),
            b(&self.call_id),
            Cbor::Array(vec![b(&self.signer_pk.pk_seed), b(&self.signer_pk.root), u(self.signer_pk.tree)]),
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
        let signer_pk = XmssPublicKey { pk_seed: fixed_bytes::<N>(&seed)?, root: fixed_bytes::<N>(&root)?, tree: uint(&tree)? };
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
                    1 => {
                        let len = usize::try_from(uint(&a)?).ok()?;
                        let limbs: [Cbor; 4] = array(b)?.try_into().ok()?;
                        let mut commitment = [Fp::ZERO; 4];
                        for (dst, limb) in commitment.iter_mut().zip(&limbs) {
                            let val = uint(limb)?;
                            if val >= FP_MODULUS {
                                return None;
                            }
                            *dst = Fp::new(val);
                        }
                        Segment::Private { role, len, commitment }
                    }
                    _ => return None,
                });
            }
            parsed.push(HopTranscript { segments });
        }
        let hops: [HopTranscript; 3] = parsed.try_into().ok()?;
        let proofs: [Cbor; 2] = array(proofs)?.try_into().ok()?;
        let proofs = [bytes_of(&proofs[0])?.to_vec(), bytes_of(&proofs[1])?.to_vec()];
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
        Some(Self { call_id, signer_pk, pins, policy_manifest, hops, proofs, signature })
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
