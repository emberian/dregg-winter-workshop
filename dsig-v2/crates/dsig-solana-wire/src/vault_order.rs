// SPDX-License-Identifier: AGPL-3.0-or-later
//! An order from an EVM chain, filled by a deposit in a bridge vault.
//!
//! A maker locks its funds there under [`TERMS`] bytes of terms, whose hash is the order's id. Here a solver makes the deposit the terms ask for
//! and the program writes beside it, at `[MAGIC, id]`, a record that stays ([`Outcome`]): filled, for this payee, at this time. After the terms'
//! time anybody may have the program write that the order expired. Either takes the one account, so an order has one record
//! (Lean `SolanaSquaredBook/OrderFill`: `records_agree`, `filled_is_delivered`, `expired_is_not_delivered`). The escrow pays by it, or gives back.
//!
//! What to deposit is the [`Invoice`], which the terms name by its hash: the vault, lamports, the account in its ledger, and who has the
//! lamports back should the vault be frozen before a batch takes them in. That last is not the solver's to say, or it would be paid by the
//! escrow and have its lamports back too (`tooth_depositor_names_the_holder`).
//!
//! The program knows nothing of the escrow: a solver looks, on its own node, that it is funded and final before it fills.

use crate::keccak::{Digest, Keccak256Oracle};

/// Data after either: genesis hash, the terms; and to fill, the invoice and the payee's address on the other chain.
pub const FILL: u8 = 67;
pub const EXPIRE: u8 = 68;
/// The evidence path (`consensus`, the bank captures) reads records by this tag.
pub const MAGIC: &[u8; 8] = b"JSP2REV1";
pub const TERMS: usize = 376;
pub const FILLED: u8 = 1;
pub const EXPIRED: u8 = 2;
pub const INVOICE_TAG: &[u8; 8] = b"SSQINV01";
/// The tag, the scope, and a deposit's data as `bridge_vault::DEPOSIT` takes it: lamports, the account, who has them back.
pub const INVOICE: usize = 8 + 32 + DEPOSIT;
const DEPOSIT: usize = 8 + 50 + 32;

/// The name of a vault of `program` on the cluster of `genesis`, for the other chain.
pub fn scope(h: &impl Keccak256Oracle, program: &[u8; 32], genesis: &[u8; 32], vault: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[b"DRGPOOL5/SCOPE/v1", program, genesis, vault])
}

/// What an order's deposit is to be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invoice {
    pub scope: Digest,
    pub amount: u64,
    /// The account of the vault's ledger, as [`crate::bridge_vault::D_TO`] has it.
    pub to: [u8; 50],
    /// Who has the lamports back from a vault frozen before a batch took them in.
    pub back: [u8; 32],
}

impl Invoice {
    pub fn encode(&self) -> [u8; INVOICE] {
        let mut b = [0; INVOICE];
        b[..8].copy_from_slice(INVOICE_TAG);
        b[8..40].copy_from_slice(&self.scope);
        b[40..48].copy_from_slice(&self.amount.to_le_bytes());
        b[48..98].copy_from_slice(&self.to);
        b[98..].copy_from_slice(&self.back);
        b
    }

    pub fn decode(b: &[u8; INVOICE]) -> Option<Self> {
        let at = |i: usize| b[i..i + 32].try_into().expect("32 bytes");
        (b[..8] == INVOICE_TAG[..]).then(|| Self {
            scope: at(8),
            amount: u64::from_le_bytes(b[40..48].try_into().expect("8 bytes")),
            to: b[48..98].try_into().expect("50 bytes"),
            back: at(98),
        })
    }

    /// What the terms name it by.
    pub fn pin(&self, h: &impl Keccak256Oracle) -> Digest {
        h.keccak256(&self.encode())
    }
}

/// What a maker says of its order, besides the deposit it asks for. Who has the ether back is an address of that chain, since the escrow takes the order
/// from that address alone: no 32 bytes of anything else can be put there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    /// The escrow's own name, which it was deployed with.
    pub origin: [u8; 32],
    pub nullifier: [u8; 32],
    pub wei: u128,
    pub maker: [u8; 20],
    /// Unix seconds.
    pub expiry: u64,
    /// For whoever watches the escrow. Neither program reads it.
    pub bus: [u8; 48],
    pub nonce: [u8; 32],
}

impl Ask {
    /// The terms under which `wei` pays for the deposit `i`.
    pub fn terms(&self, h: &impl Keccak256Oracle, i: &Invoice) -> [u8; TERMS] {
        let (mut t, pin) = ([0; TERMS], i.pin(h));
        t[..32].copy_from_slice(&self.origin);
        t[32..64].copy_from_slice(&i.scope);
        t[64..96].copy_from_slice(&self.nullifier);
        t[128..144].copy_from_slice(&self.wei.to_be_bytes());
        t[176..192].copy_from_slice(&u128::from(i.amount).to_be_bytes());
        t[192..224].copy_from_slice(&pin);
        t[236..256].copy_from_slice(&self.maker);
        t[256..288].copy_from_slice(&pin);
        t[288..296].copy_from_slice(&self.expiry.to_be_bytes());
        t[296..344].copy_from_slice(&self.bus);
        t[344..].copy_from_slice(&self.nonce);
        t
    }
}

/// The calls of the escrow on the other chain (Lean `Dreggference.Evm.OrderEscrow`). `evm-order-escrow` runs the escrow's bytes on what is made here.
pub mod escrow {
    use super::{Outcome, TERMS};

    /// The selectors of `fund()` and `settle()` (`OrderEscrow.Sel`).
    pub const FUND: [u8; 4] = [0xb6, 0x0d, 0x42, 0x88];
    pub const REFUND: [u8; 4] = [0x59, 0x0e, 0x1a, 0xe3];
    pub const SETTLE: [u8; 4] = [0x11, 0xda, 0x60, 0xb4];
    pub const TERMS_TAG: &[u8; 14] = b"DRGXC/TERMS/v1";
    pub const ACCOUNT_TAG: &[u8; 19] = b"JSP2REV1/ACCOUNT/v1";
    pub const FUND_CALL: usize = 4 + TERMS_TAG.len() + TERMS;
    pub const SETTLE_CALL: usize = FUND_CALL + ACCOUNT_TAG.len() + 3 * 32 + Outcome::LEN;

    fn join<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
        let (mut out, mut at) = ([0; N], 0);
        for p in parts {
            out[at..at + p.len()].copy_from_slice(p);
            at += p.len();
        }
        assert!(at == N, "fixed widths");
        out
    }

    /// The maker's call, which carries the wei of the terms.
    pub fn fund(terms: &[u8; TERMS]) -> [u8; FUND_CALL] {
        join(&[&FUND, TERMS_TAG, terms])
    }

    /// No record or gate is needed after the escrow's refund deadline.
    pub fn refund(terms: &[u8; TERMS]) -> [u8; FUND_CALL] {
        join(&[&REFUND, TERMS_TAG, terms])
    }

    /// Anybody's call, with no value, to pay by the order's record, which `program` keeps at `record` on the cluster of `genesis`.
    pub fn settle(terms: &[u8; TERMS], program: &[u8; 32], genesis: &[u8; 32], record: &[u8; 32], outcome: &Outcome) -> [u8; SETTLE_CALL] {
        join(&[&SETTLE, TERMS_TAG, terms, ACCOUNT_TAG, program, genesis, record, &outcome.encode()])
    }
}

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

    /// The data of the deposit that fills it: the invoice's, which is the one both fields of the terms name.
    pub fn deposit<'i>(&self, h: &impl Keccak256Oracle, invoice: &'i [u8; INVOICE]) -> Option<&'i [u8]> {
        let i = Invoice::decode(invoice)?;
        let pin = h.keccak256(invoice);
        (i.scope == *self.scope && i.amount == self.amount && i.back != [0; 32] && pin == *self.invoice_pin && pin == *self.commitment)
            .then_some(&invoice[40..])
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

    fn order(i: &Invoice) -> [u8; TERMS] {
        Ask { origin: [5; 32], nullifier: [5; 32], wei: 5, maker: [5; 20], expiry: 11, bus: [5; 48], nonce: [5; 32] }.terms(&H, i)
    }

    #[test]
    fn the_calls_of_the_escrow() {
        for (name, selector) in [("fund()", escrow::FUND), ("settle()", escrow::SETTLE)] {
            assert_eq!(H.keccak256(name.as_bytes())[..4], selector);
        }
        assert_eq!((escrow::FUND_CALL, escrow::SETTLE_CALL), (394, 610));
        let t = order(&Invoice { scope: SCOPE, amount: 3, to: [9; 50], back: [8; 32] });
        assert_eq!(t[224..256], [[0; 12].as_slice(), &[5; 20]].concat());
    }

    #[test]
    fn a_fill_is_the_deposit_the_terms_name() {
        let i = Invoice { scope: SCOPE, amount: 0x0102030405060708, to: [9; 50], back: [8; 32] };
        let (b, t) = (i.encode(), order(&i));
        assert_eq!(Invoice::decode(&b), Some(i));
        let o = Order::parse(&H, &t, &SCOPE).unwrap();
        assert_eq!(o.deposit(&H, &b).unwrap(), &b[40..]);
        for at in 0..INVOICE {
            let mut b = b;
            b[at] ^= 1;
            assert!(o.deposit(&H, &b).is_none(), "byte {at}");
        }
        // An invoice the terms do name, for other lamports, another vault, or nobody to have them back.
        for other in [Invoice { amount: 1, ..i }, Invoice { scope: [6; 32], ..i }, Invoice { back: [0; 32], ..i }] {
            let mut t = t;
            t[192..224].copy_from_slice(&other.pin(&H));
            t[256..288].copy_from_slice(&other.pin(&H));
            assert!(Order::parse(&H, &t, &SCOPE).unwrap().deposit(&H, &other.encode()).is_none());
        }
        assert!(Order::parse(&H, &t, &[8; 32]).is_none());
        for at in [96, 144, 176] {
            let mut t = t;
            t[at] = 1;
            assert!(Order::parse(&H, &t, &SCOPE).is_none());
        }
    }

    #[test]
    fn strict_outcome_boundaries() {
        let terms = order(&Invoice { scope: SCOPE, amount: 3, to: [9; 50], back: [8; 32] });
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
