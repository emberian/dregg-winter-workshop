//! One private, deterministic snapshot per wallet and directory scope.
//! The digest must come from independent, rollback-protected storage.
//! A copied digest next to the book offers no freshness guarantee.

use super::{ct_eq_32, sha256, PetnameBook};

const MAGIC: &[u8; 8] = b"DRGPNB01";
const HEADER: usize = MAGIC.len() + 4;
const MAX_PINS: usize = 4096;
const MAX_LABEL: usize = 256;
const MAX_HINT: usize = 512;
const NO_HINT: u16 = u16::MAX;
const FIXED: usize = 2 + 2 + 32 + 50 + 8 + 8;

/// Limit reads to this many bytes plus one to detect oversize input.
pub const PETNAME_SNAPSHOT_MAX_BYTES: usize = HEADER + MAX_PINS * (FIXED + MAX_LABEL + MAX_HINT);

/// Errors omit the private label, hint and cryptographic identities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PetnameSnapshotError {
    Limit,
    DigestMismatch,
    Malformed,
    InvalidPin,
    NonCanonicalOrder,
}

impl std::fmt::Display for PetnameSnapshotError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Limit => "petname snapshot limit exceeded",
            Self::DigestMismatch => "petname snapshot differs from trusted head",
            Self::Malformed => "malformed petname snapshot",
            Self::InvalidPin => "invalid or conflicting petname pin",
            Self::NonCanonicalOrder => "unordered petname snapshot",
        })
    }
}
impl std::error::Error for PetnameSnapshotError {}

use PetnameSnapshotError as Error;

fn take<'a>(buf: &mut &'a [u8], n: usize) -> Result<&'a [u8], Error> {
    let (part, rest) = buf.split_at_checked(n).ok_or(Error::Malformed)?;
    *buf = rest;
    Ok(part)
}

fn field<const N: usize>(buf: &mut &[u8]) -> Result<[u8; N], Error> {
    take(buf, N)?.try_into().map_err(|_| Error::Malformed)
}

fn text<'a>(buf: &mut &'a [u8], len: u16, max: usize) -> Result<&'a str, Error> {
    if usize::from(len) > max {
        return Err(Error::Limit);
    }
    std::str::from_utf8(take(buf, usize::from(len))?).map_err(|_| Error::Malformed)
}

impl PetnameBook {
    /// Encode at most 4096 pins in ascending skeleton order. Labels and optional
    /// display hints have limits of 256 and 512 UTF-8 bytes. V1 integers are
    /// little endian. Only original fields are stored, never derived indexes.
    /// The returned SHA-256 covers the versioned encoding, including the count.
    /// Keep the bytes private and atomically advance the independently stored
    /// digest only after the corresponding bytes are durably available.
    pub fn snapshot(&self) -> Result<(Vec<u8>, [u8; 32]), Error> {
        if self.len() > MAX_PINS {
            return Err(Error::Limit);
        }
        let mut bytes = Vec::with_capacity(HEADER + self.len() * FIXED);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&(self.len() as u32).to_le_bytes());
        for pin in self.by_skeleton.values() {
            let label = pin.display_petname.as_bytes();
            let hint = pin.canonical_name_hint.as_deref().map(str::as_bytes);
            if label.len() > MAX_LABEL || hint.is_some_and(|h| h.len() > MAX_HINT) {
                return Err(Error::Limit);
            }
            bytes.extend_from_slice(&(label.len() as u16).to_le_bytes());
            bytes.extend_from_slice(&hint.map_or(NO_HINT, |h| h.len() as u16).to_le_bytes());
            bytes.extend_from_slice(&pin.owner_auth_root);
            bytes.extend_from_slice(&pin.pinned_name_key);
            bytes.extend_from_slice(&pin.min_record_seq.to_le_bytes());
            bytes.extend_from_slice(&pin.last_verified_epoch.to_le_bytes());
            bytes.extend_from_slice(label);
            bytes.extend_from_slice(hint.unwrap_or_default());
        }
        let digest = sha256(&bytes);
        Ok((bytes, digest))
    }

    /// Restore a complete book against the latest digest for this wallet and
    /// directory. Keep the current book on failure. A valid old snapshot with
    /// its own old digest cannot be distinguished from a legitimate backup.
    pub fn restore(bytes: &[u8], expected_digest: [u8; 32]) -> Result<Self, Error> {
        if bytes.len() > PETNAME_SNAPSHOT_MAX_BYTES {
            return Err(Error::Limit);
        }
        if !ct_eq_32(&sha256(bytes), &expected_digest) {
            return Err(Error::DigestMismatch);
        }
        let mut buf = bytes.strip_prefix(MAGIC).ok_or(Error::Malformed)?;
        let count = u32::from_le_bytes(field(&mut buf)?) as usize;
        if count > MAX_PINS {
            return Err(Error::Limit);
        }
        let mut book = Self::new();
        let mut previous = String::new();
        for _ in 0..count {
            let label_len = u16::from_le_bytes(field(&mut buf)?);
            let hint_len = u16::from_le_bytes(field(&mut buf)?);
            let owner = field(&mut buf)?;
            let key = field(&mut buf)?;
            let seq = u64::from_le_bytes(field(&mut buf)?);
            let epoch = u64::from_le_bytes(field(&mut buf)?);
            let label = text(&mut buf, label_len, MAX_LABEL)?;
            let hint = match hint_len {
                NO_HINT => None,
                n => Some(text(&mut buf, n, MAX_HINT)?.to_owned()),
            };
            // Recompute each skeleton and enforce all three unique indexes
            // through the same admission path as interactive pinning.
            let pin = book
                .pin_petname(label, owner, key, hint, seq)
                .map_err(|_| Error::InvalidPin)?;
            if pin.skeleton <= previous {
                return Err(Error::NonCanonicalOrder);
            }
            previous.clone_from(&pin.skeleton);
            book.by_skeleton
                .get_mut(&previous)
                .expect("new pin")
                .last_verified_epoch = epoch;
        }
        if !buf.is_empty() {
            return Err(Error::Malformed);
        }
        Ok(book)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn one(label: &str, owner: u8, key: u8) -> Vec<u8> {
        let mut b = PetnameBook::new();
        b.pin_petname(label, [owner; 32], [key; 50], None, 1)
            .unwrap();
        b.snapshot().unwrap().0
    }

    fn reject(bytes: &[u8]) -> Error {
        PetnameBook::restore(bytes, sha256(bytes)).unwrap_err()
    }

    #[test]
    fn deterministic_roundtrip_preserves_both_cursors_and_rotated_indexes() {
        let mut books = [PetnameBook::new(), PetnameBook::new()];
        for (i, labels) in [["Alice", "Bób"], ["Bób", "Alice"]].iter().enumerate() {
            let b = &mut books[i];
            for &label in labels {
                let (id, hint) = if label == "Alice" {
                    (1, Some(String::new()))
                } else {
                    (2, None)
                };
                b.pin_petname(label, [id; 32], [id; 50], hint, 4).unwrap();
            }
            b.by_skeleton.get_mut("bob").unwrap().last_verified_epoch = u64::MAX;
        }
        let (old, old_head) = books[0].snapshot().unwrap();
        assert_eq!(books[1].snapshot().unwrap(), (old.clone(), old_head));
        books[0].confirm_owner_rotation("Bob", [3; 32], 9).unwrap();
        let (data, head) = books[0].snapshot().unwrap();
        assert_eq!(
            PetnameBook::restore(&old, head).unwrap_err(),
            Error::DigestMismatch
        );
        let mut b = PetnameBook::restore(&data, head).unwrap();
        assert_eq!(b.snapshot().unwrap(), (data, head));
        assert_eq!(
            b.get_by_petname("alice")
                .unwrap()
                .unwrap()
                .canonical_name_hint
                .as_deref(),
            Some("")
        );
        assert!(b.petname_for_owner(&[2; 32]).is_none());
        let bob = b.get_by_petname("bob").unwrap().unwrap();
        assert_eq!(b.petname_for_owner(&[3; 32]), Some(bob));
        assert_eq!((bob.min_record_seq, bob.last_verified_epoch), (9, u64::MAX));
        assert!(bob.canonical_name_hint.is_none());
        assert!(b.pin_petname("other", [4; 32], [2; 50], None, 0).is_err());
    }

    #[test]
    fn ambiguous_or_reordered_records_are_refused_even_if_rehashed() {
        let first = one("Alice", 1, 1);
        for (label, owner, key, error) in [
            ("ａ｜ｉｃｅ", 2, 2, Error::InvalidPin),
            ("Bob", 1, 2, Error::InvalidPin),
            ("Bob", 2, 1, Error::InvalidPin),
            ("Aaron", 2, 2, Error::NonCanonicalOrder),
        ] {
            let mut bad = first.clone();
            bad[MAGIC.len()..HEADER].copy_from_slice(&2u32.to_le_bytes());
            bad.extend_from_slice(&one(label, owner, key)[HEADER..]);
            assert_eq!(reject(&bad), error);
        }
    }

    #[test]
    fn private_snapshot_enforces_size_shape_and_utf8() {
        let (empty, head) = PetnameBook::new().snapshot().unwrap();
        assert!(PetnameBook::restore(&empty, head).unwrap().is_empty());
        let mut bytes = one("Alice", 1, 1);
        for end in 0..bytes.len() {
            assert_eq!(reject(&bytes[..end]), Error::Malformed);
        }
        bytes.push(0);
        assert_eq!(reject(&bytes), Error::Malformed);
        bytes.pop();
        *bytes.last_mut().unwrap() = 0xff;
        assert_eq!(reject(&bytes), Error::Malformed);
        bytes[HEADER..HEADER + 2].copy_from_slice(&u16::MAX.to_le_bytes());
        assert_eq!(reject(&bytes), Error::Limit);
        let mut bad_count = empty;
        bad_count[MAGIC.len()..].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(reject(&bad_count), Error::Limit);
        assert_eq!(
            PetnameBook::restore(&vec![0; PETNAME_SNAPSHOT_MAX_BYTES + 1], head).unwrap_err(),
            Error::Limit
        );
        for (label, hint) in [
            ("a".repeat(MAX_LABEL + 1), None),
            ("a".to_owned(), Some("b".repeat(MAX_HINT + 1))),
        ] {
            let mut b = PetnameBook::new();
            b.pin_petname(&label, [2; 32], [3; 50], hint, 0).unwrap();
            assert_eq!(b.snapshot().unwrap_err(), Error::Limit);
        }
    }
}
