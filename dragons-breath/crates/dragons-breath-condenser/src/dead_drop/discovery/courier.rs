//! Established-channel delivery. The transport ticket is opaque apart from
//! its public receipt prefix. No dependency on the native network client.
use super::{DeadDropError, DiscoveryNote, Zeroize, DISCOVERY_ROW_PLAIN, KIND_COURIER};
use crate::dead_drop::Receipt;

pub const COURIER_TICKET_BYTES: usize = Receipt::BYTES + 32;
const VERSION: u8 = 1;
// Kind | version | application context | expected object digest | ticket | zeros.
const END: usize = 2 + 32 + 32 + COURIER_TICKET_BYTES;

/// An encrypted discovery row carries this capability to its recipient.
/// Obtain the ticket bytes via [`DiscoveryNote::select_courier`] only after
/// independently identifying the operation and the object to retrieve.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CourierTicket {
    context: [u8; 32],
    object_digest: [u8; 32],
    bytes: [u8; COURIER_TICKET_BYTES],
}

impl std::fmt::Debug for CourierTicket {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CourierTicket(<private>)")
    }
}

impl Drop for CourierTicket {
    fn drop(&mut self) {
        self.bytes.zeroize();
    }
}

impl CourierTicket {
    fn new(context: [u8; 32], object_digest: [u8; 32], ticket: &[u8]) -> Option<Self> {
        let bytes: [u8; COURIER_TICKET_BYTES] = ticket.try_into().ok()?;
        let receipt = Receipt::from_bytes(&bytes[..Receipt::BYTES])?;
        if context == [0; 32]
            || object_digest == [0; 32]
            || receipt.address == [0; 32]
            || bytes[Receipt::BYTES..] == [0; 32]
        {
            return None;
        }
        Some(Self {
            context,
            object_digest,
            bytes,
        })
    }

    fn epoch(&self) -> u64 {
        u64::from_le_bytes(self.bytes[..8].try_into().unwrap())
    }

    pub(super) fn encode(&self) -> [u8; DISCOVERY_ROW_PLAIN] {
        let mut out = [0; DISCOVERY_ROW_PLAIN];
        out[..2].copy_from_slice(&[KIND_COURIER, VERSION]);
        out[2..34].copy_from_slice(&self.context);
        out[34..66].copy_from_slice(&self.object_digest);
        out[66..END].copy_from_slice(&self.bytes);
        out
    }

    pub(super) fn decode(raw: &[u8; DISCOVERY_ROW_PLAIN]) -> Option<Self> {
        if raw[..2] != [KIND_COURIER, VERSION] || raw[END..].iter().any(|&x| x != 0) {
            return None;
        }
        Self::new(
            raw[2..34].try_into().ok()?,
            raw[34..66].try_into().ok()?,
            &raw[66..END],
        )
    }
}

impl DiscoveryNote {
    /// Bind an 80-byte receipt and decryption key to the same epoch as the
    /// directory row. The nonzero context should commit to a protocol version,
    /// application, scope and operation. The nonzero object digest identifies
    /// the application payload, independently of the outer transport seal.
    pub fn courier_ticket(
        context: [u8; 32],
        object_digest: [u8; 32],
        ticket: &[u8],
    ) -> Result<Self, DeadDropError> {
        CourierTicket::new(context, object_digest, ticket)
            .map(Self::CourierTicket)
            .ok_or(DeadDropError::BadParams(
                "invalid courier ticket, context or object digest",
            ))
    }

    pub(super) fn valid_in_epoch(&self, epoch: u64) -> bool {
        !matches!(self,Self::CourierTicket(c) if c.epoch()!=epoch)
    }

    /// Select one private ticket from the opened spill buckets. Exact retries,
    /// including independently resealed rows, yield one result. Two distinct
    /// tickets for identical coordinates require reconciliation. Never select
    /// by row order. The caller must still verify the fetched object's digest
    /// and enforce freshness, authorization and local single consumption.
    pub fn select_courier(
        notes: &[Self],
        epoch: u64,
        context: [u8; 32],
        object_digest: [u8; 32],
    ) -> Result<Option<[u8; COURIER_TICKET_BYTES]>, DeadDropError> {
        if context == [0; 32] || object_digest == [0; 32] {
            return Err(DeadDropError::BadParams(
                "missing expected courier context or object digest",
            ));
        }
        let mut selected = None;
        for note in notes {
            let Self::CourierTicket(candidate) = note else {
                continue;
            };
            if candidate.epoch() != epoch
                || candidate.context != context
                || candidate.object_digest != object_digest
            {
                continue;
            }
            if selected.is_some_and(|prior: &CourierTicket| prior != candidate) {
                return Err(DeadDropError::Integrity);
            }
            selected = Some(candidate);
        }
        Ok(selected.map(|c| c.bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dead_drop::{
        discovery::{
            bucket_rows, discovery_pir_bodies, BushelDiscoveryDrop, DeadDropPirDirectory,
            DISCOVERY_ROW_BYTES,
        },
        dpf_answer, os_rng, xor_reconstruct, DpfKey,
    };

    const EPOCH: u64 = 29;
    const EXPECTED: [u8; 32] = [14; 32];
    const CONTEXT: [u8; 32] = [9; 32];

    fn ticket() -> [u8; COURIER_TICKET_BYTES] {
        let receipt = Receipt {
            epoch: EPOCH,
            slot: 13,
            address: [5; 32],
        };
        let mut bytes = [6; COURIER_TICKET_BYTES];
        bytes[..Receipt::BYTES].copy_from_slice(&receipt.to_bytes());
        bytes
    }

    #[test]
    fn courier_ticket_is_canonical_and_private() {
        let bytes = ticket();
        let make = |t: &[u8]| DiscoveryNote::courier_ticket(CONTEXT, EXPECTED, t);
        let note = make(&bytes).unwrap();
        assert_eq!(
            format!("{note:?}"),
            "CourierTicket(CourierTicket(<private>))"
        );
        let canonical = note.encode().unwrap();
        assert_eq!(DiscoveryNote::decode(&canonical), Some(note));
        assert!(make(&bytes[..79]).is_err());
        assert!(make(&[1; 81]).is_err());
        assert!(DiscoveryNote::courier_ticket([0; 32], EXPECTED, &bytes).is_err());
        assert!(DiscoveryNote::courier_ticket(CONTEXT, [0; 32], &bytes).is_err());
        let mut empty_key = bytes;
        empty_key[Receipt::BYTES..].fill(0);
        assert!(make(&empty_key).is_err());
        for pos in [1, END, DISCOVERY_ROW_PLAIN - 1] {
            let mut changed = canonical;
            changed[pos] ^= 1;
            assert!(DiscoveryNote::decode(&changed).is_none());
        }
        let mut other = bytes;
        other[16] ^= 1;
        let mut conflicts = [make(&bytes).unwrap(), make(&other).unwrap()];
        for _ in 0..2 {
            assert!(matches!(
                DiscoveryNote::select_courier(&conflicts, EPOCH, CONTEXT, EXPECTED),
                Err(DeadDropError::Integrity)
            ));
            conflicts.reverse();
        }
    }

    #[test]
    fn courier_dpf_pickup_from_spill_deduplicates_resealed_rows() {
        let (n, capacity) = (64, 2);
        let mut rng = os_rng();
        let channel = BushelDiscoveryDrop::new(&[1; 32], b"sender->recipient");
        let wrong = BushelDiscoveryDrop::new(&[1; 32], b"recipient->sender");
        let bytes = ticket();
        let note = DiscoveryNote::courier_ticket(CONTEXT, EXPECTED, &bytes).unwrap();
        assert!(channel.seal_row(EPOCH + 1, n, &note, &mut rng).is_err());
        let (buckets, row) = channel.seal_row(EPOCH, n, &note, &mut rng).unwrap();
        let (_, retry) = channel.seal_row(EPOCH, n, &note, &mut rng).unwrap();
        let anchor = buckets[0];
        assert!(buckets.iter().any(|&b| b != anchor));
        let mut bent = row;
        bent[94] ^= 1;
        for invalid in [&bent[..], &row[..row.len() - 1]] {
            assert!(channel.open_bucket(EPOCH, anchor, invalid).is_empty());
        }
        assert!(wrong.open_bucket(EPOCH, anchor, &row).is_empty());
        assert!(channel.open_bucket(EPOCH + 1, anchor, &row).is_empty());
        assert!(channel.open_bucket(EPOCH, anchor ^ 1, &row).is_empty());
        let freeze = |rows: [[u8; DISCOVERY_ROW_BYTES]; 2]| {
            let mut board = DeadDropPirDirectory::new(EPOCH, n, capacity).unwrap();
            for i in 1..=capacity {
                board
                    .deposit(anchor, &[i as u8; DISCOVERY_ROW_BYTES])
                    .unwrap();
            }
            for raw in rows {
                board.deposit_spill(&buckets, &raw).unwrap();
            }
            board.freeze().unwrap()
        };
        let a = freeze([row, retry]);
        let b = freeze([retry, row]);
        assert_eq!(a.digest(), b.digest());
        let mut opened = Vec::new();
        for bucket in buckets {
            let [q0, q1] = discovery_pir_bodies(EPOCH, n, bucket, &mut rng).unwrap();
            let x = dpf_answer(a.board(), &DpfKey::from_bytes(&q0[8..]).unwrap()).unwrap();
            let y = dpf_answer(b.board(), &DpfKey::from_bytes(&q1[8..]).unwrap()).unwrap();
            let rows = bucket_rows(EPOCH, capacity, &xor_reconstruct(&x, &y)).unwrap();
            opened.extend(channel.open_bucket(EPOCH, anchor, &rows));
        }
        assert!(opened.len() >= 2);
        let pick = |e, c, d| DiscoveryNote::select_courier(&opened, e, c, d).unwrap();
        assert!(pick(EPOCH, CONTEXT, EXPECTED) == Some(bytes));
        assert!(pick(EPOCH + 1, CONTEXT, EXPECTED).is_none());
        assert!(pick(EPOCH, [10; 32], EXPECTED).is_none());
        assert!(pick(EPOCH, CONTEXT, [15; 32]).is_none());
    }
}
