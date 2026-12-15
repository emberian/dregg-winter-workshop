//! EVM → native SOL. One permanent outcome PDA for each canonical
//! `CrossChainCoReceiptTerms` hash. The program authenticates the Solana
//! side only. A solver must check origin funding and finality separately.
//!
//! Payload after opcode: genesis[32], tier, Solidity-packed terms[376].
//! FILL appends DRGINV02[169] and the solver's EVM payee[20]. This is a
//! public deposit. The terms pin the entire invoice including its capsule.

use crate::{keccak::Keccak256Oracle, row_vault::deposit_leaf};

pub const FILL: u8 = 30;
pub const EXPIRE: u8 = 31;
pub const MAGIC: &[u8; 8] = b"JSP2REV1";
pub const TERMS: usize = 376;
pub const INVOICE: usize = 169;
pub const FILLED: u8 = 1;
pub const EXPIRED: u8 = 2;

/// A view of the destination-relevant fields. Use the full packed bytes
/// for the ID, including the maker's nonce and the opaque origin fields.
pub struct Order<'a> {
    pub intent_id: [u8; 32],
    pub expiry: u64,
    scope: &'a [u8],
    amount: u64,
    invoice_pin: &'a [u8],
    commitment: &'a [u8],
}

impl<'a> Order<'a> {
    pub fn parse(h: &impl Keccak256Oracle, terms: &'a [u8], scope: &[u8; 32]) -> Option<Self> {
        if terms.len() != TERMS
            || terms[..32] == [0; 32]
            || terms[..32] == *scope
            || terms[32..64] != *scope
            || terms[64..96] == [0; 32] // origin nullifier
            || terms[96..128] != [0; 32] // native ETH
            || terms[128..144] == [0; 16]
            || terms[144..176] != [0; 32] // native SOL
            || terms[184..192] == [0; 8]
            || terms[192..224] == [0; 32] // receivePrecommit
            || terms[224..256] == [0; 32] // ownerRoot
            || terms[256..288] == [0; 32] // targetProceedsCm
            || terms[288..296] == [0; 8]
            || terms[344..] == [0; 32]
        {
            return None;
        }
        let amount = u128::from_be_bytes(terms[176..192].try_into().ok()?);
        Some(Self {
            intent_id: h.keccak256_slices(&[b"DRGXC/TERMS/v1", terms]),
            expiry: u64::from_be_bytes(terms[288..296].try_into().ok()?),
            scope: &terms[32..64],
            amount: amount.try_into().ok()?,
            invoice_pin: &terms[192..224],
            commitment: &terms[256..288],
        })
    }

    /// Convert a pinned invoice to the ordinary DEPOSIT-with-capsule payload.
    /// Neither a pin alone nor a caller-selected commitment proves the amount.
    pub fn deposit(
        &self,
        h: &impl Keccak256Oracle,
        genesis: &[u8; 32],
        tier: u8,
        invoice: &[u8],
    ) -> Option<[u8; 129]> {
        if invoice.len() != INVOICE
            || &invoice[..8] != b"DRGINV02"
            || invoice[8] != tier
            || &invoice[9..41] != self.scope
            || invoice[41..49] != self.amount.to_le_bytes()
            || invoice[49..81] == [0; 32]
            || &invoice[105..137] != self.commitment
            || h.keccak256(invoice) != self.invoice_pin
            || deposit_leaf(
                h,
                self.amount,
                invoice[49..81].try_into().ok()?,
                invoice[81..105].try_into().ok()?,
            ) != self.commitment
        {
            return None;
        }
        let mut payload = [0; 129];
        payload[..32].copy_from_slice(genesis);
        payload[32] = tier;
        payload[33..97].copy_from_slice(&invoice[41..105]);
        payload[97..].copy_from_slice(&invoice[137..]);
        Some(payload)
    }

    /// Clock and payee distinguish the two disjoint terminal branches.
    pub fn accepts(&self, outcome: &Outcome) -> bool {
        outcome.intent_id == self.intent_id
            && outcome.payer != [0; 32]
            && match outcome.kind {
                FILLED => outcome.timestamp <= self.expiry && outcome.payee != [0; 20],
                EXPIRED => outcome.timestamp > self.expiry && outcome.payee == [0; 20],
                _ => false,
            }
    }
}

/// Exact bytes for the checkpoint reader. The signer funds the note and
/// rent on fill. Anyone can pay the rent to seal an expired empty order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub intent_id: [u8; 32],
    pub kind: u8,
    pub timestamp: u64,
    pub payer: [u8; 32],
    pub payee: [u8; 20],
}

impl Outcome {
    pub const LEN: usize = 101;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0; Self::LEN];
        out[..8].copy_from_slice(MAGIC);
        out[8..40].copy_from_slice(&self.intent_id);
        out[40] = self.kind;
        out[41..49].copy_from_slice(&self.timestamp.to_be_bytes());
        out[49..81].copy_from_slice(&self.payer);
        out[81..].copy_from_slice(&self.payee);
        out
    }

    pub fn decode(order: &Order<'_>, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::LEN || &bytes[..8] != MAGIC {
            return None;
        }
        let outcome = Self {
            intent_id: bytes[8..40].try_into().ok()?,
            kind: bytes[40],
            timestamp: u64::from_be_bytes(bytes[41..49].try_into().ok()?),
            payer: bytes[49..81].try_into().ok()?,
            payee: bytes[81..].try_into().ok()?,
        };
        order.accepts(&outcome).then_some(outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    const SCOPE: [u8; 32] = [7; 32];

    fn fixture() -> ([u8; TERMS], [u8; INVOICE]) {
        let amount = 0x0102030405060708u64;
        let mut invoice = [9; INVOICE];
        invoice[..8].copy_from_slice(b"DRGINV02");
        invoice[8] = 1;
        invoice[9..41].copy_from_slice(&SCOPE);
        invoice[41..49].copy_from_slice(&amount.to_le_bytes());
        invoice[105..137].copy_from_slice(&deposit_leaf(&H, amount, &[9; 32], &[9; 24]));
        let mut terms = [5; TERMS];
        terms[32..64].copy_from_slice(&SCOPE);
        terms[96..128].fill(0);
        terms[144..176].fill(0);
        terms[176..192].copy_from_slice(&u128::from(amount).to_be_bytes());
        terms[192..224].copy_from_slice(&H.keccak256(&invoice));
        terms[256..288].copy_from_slice(&invoice[105..137]);
        terms[288..296].copy_from_slice(&11u64.to_be_bytes());
        (terms, invoice)
    }

    #[test]
    fn pin_and_exact_native_note_are_both_required() {
        let (mut terms, mut invoice) = fixture();
        let order = Order::parse(&H, &terms, &SCOPE).unwrap();
        let data = order.deposit(&H, &[6; 32], 1, &invoice).unwrap();
        assert_eq!(&data[33..97], &invoice[41..105]);
        assert_eq!(&data[97..], &invoice[137..]);
        for i in 0..INVOICE {
            invoice[i] ^= 1;
            assert!(order.deposit(&H, &[6; 32], 1, &invoice).is_none());
            invoice[i] ^= 1;
        }
        assert!(Order::parse(&H, &terms, &[8; 32]).is_none());
        for i in [96, 144, 176] {
            terms[i] = 1;
            assert!(Order::parse(&H, &terms, &SCOPE).is_none());
            terms[i] = 0;
        }
        // Even an exact pin cannot endorse a leaf that fails to open.
        invoice[81] ^= 1;
        terms[192..224].copy_from_slice(&H.keccak256(&invoice));
        assert!(
            Order::parse(&H, &terms, &SCOPE)
                .unwrap()
                .deposit(&H, &[6; 32], 1, &invoice)
                .is_none()
        );
    }

    #[test]
    fn strict_outcome_boundaries() {
        let (terms, _) = fixture();
        let order = Order::parse(&H, &terms, &SCOPE).unwrap();
        let mut out = Outcome {
            intent_id: order.intent_id,
            kind: FILLED,
            timestamp: 11,
            payer: [3; 32],
            payee: [4; 20],
        };
        assert_eq!(Outcome::decode(&order, &out.encode()), Some(out));
        out.timestamp += 1;
        assert!(Outcome::decode(&order, &out.encode()).is_none());
        out.kind = EXPIRED;
        assert!(Outcome::decode(&order, &out.encode()).is_none());
        out.payee.fill(0);
        assert_eq!(Outcome::decode(&order, &out.encode()), Some(out));
        out.timestamp -= 1;
        assert!(Outcome::decode(&order, &out.encode()).is_none());
    }
}
