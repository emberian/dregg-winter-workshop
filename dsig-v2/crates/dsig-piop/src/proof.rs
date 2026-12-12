//! Proof bytes. The descriptor fixes the proof's shape, so the encoding carries no lengths
//! except for commitment blobs: `u32 LE length | bytes` per committed table, then the prover
//! messages as 40-byte canonical `Ext5` encodings, in transcript order. The verifier reads the
//! bytes as it replays the transcript, rejects any non-canonical element, and rejects trailing
//! bytes. Writing and absorbing happen in one call on each side, so the prover's and the
//! verifier's transcripts cannot drift apart.

use crate::verifier::VerifyError;
use dsig_field::ext5::EXT_BYTES;
use dsig_field::{Ext5, WordChannel};

/// Largest accepted commitment blob.
pub const MAX_COMMITMENT_BYTES: usize = 1 << 20;

/// A serialized proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof(Vec<u8>);

impl Proof {
    /// Wrap received bytes; [`crate::verify`] parses them strictly.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

#[derive(Default)]
pub(crate) struct Writer(Vec<u8>);

impl Writer {
    pub(crate) fn exts<T: WordChannel>(&mut self, t: &mut T, label: &[u8], values: &[Ext5]) {
        for v in values {
            self.0.extend_from_slice(&v.to_bytes());
        }
        t.absorb_field(label, values);
    }

    pub(crate) fn blob<T: WordChannel>(&mut self, t: &mut T, label: &[u8], bytes: &[u8]) {
        assert!(bytes.len() <= MAX_COMMITMENT_BYTES, "commitment larger than MAX_COMMITMENT_BYTES");
        self.0.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        self.0.extend_from_slice(bytes);
        t.absorb_bytes(label, bytes);
    }

    pub(crate) fn finish(self) -> Proof {
        Proof(self.0)
    }
}

pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(proof: &'a Proof) -> Self {
        Self { bytes: &proof.0, at: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], VerifyError> {
        let end = self.at.checked_add(n).filter(|e| *e <= self.bytes.len()).ok_or(VerifyError::Truncated)?;
        let s = &self.bytes[self.at..end];
        self.at = end;
        Ok(s)
    }

    pub(crate) fn exts<T: WordChannel>(&mut self, t: &mut T, label: &[u8], n: usize) -> Result<Vec<Ext5>, VerifyError> {
        let raw = self.take(n.checked_mul(EXT_BYTES).ok_or(VerifyError::Truncated)?)?;
        let values = raw
            .chunks_exact(EXT_BYTES)
            .map(|c| Ext5::from_bytes(c.try_into().unwrap()).ok_or(VerifyError::NonCanonical))
            .collect::<Result<Vec<_>, _>>()?;
        t.absorb_field(label, &values);
        Ok(values)
    }

    pub(crate) fn blob<T: WordChannel>(&mut self, t: &mut T, label: &[u8]) -> Result<Vec<u8>, VerifyError> {
        let len = u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        if len > MAX_COMMITMENT_BYTES {
            return Err(VerifyError::CommitmentTooLarge);
        }
        let bytes = self.take(len)?.to_vec();
        t.absorb_bytes(label, &bytes);
        Ok(bytes)
    }

    pub(crate) fn finish(self) -> Result<(), VerifyError> {
        if self.at == self.bytes.len() { Ok(()) } else { Err(VerifyError::TrailingBytes) }
    }
}
