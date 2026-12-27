// SPDX-License-Identifier: AGPL-3.0-or-later
//! From ether to a private note, by an order (Lean `Dreggference.Evm.ShieldedIntentOnboarding`).
//!
//! A maker has ether and nothing on Solana. Its wallet opens an account of the ledger, which costs nothing, and draws a note of its own. The order
//! ([`dsig_solana_wire::vault_order`]) asks for a deposit to that account, and its terms name the note ([`Plan`]). A solver fills it. Then the wallet, whose
//! key alone signs for the account, pays the lamports into the note (`shielded_amm::Op::Shield`), with the fee out of what arrived.
//!
//! **A fill is of the deposit and not of the note.** The solver's record says that the vault has the lamports for the account. It cannot say that the note is made:
//! that is the maker's own step, for which its wallet is open. Until then the lamports are in its public account.
//!
//! **With no second step of the maker's.** The invoice's account can be a [`NoteBox`]: one that nobody has a key of, and whose lamports go into the note of
//! the terms and nowhere else ([`Plan::for_box`]). A solver fills by the vault as before, the escrow pays by the vault's record as before, and whoever has the note's opening then lands
//! the note, with the fee out of the deposit. The maker signs nothing after `fund`. The note is made after the fill and not with it.
//!
//! **In one step.** Where the ledger itself keeps the orders' records, the solver makes the note: [`NoteDesk::fill`] takes a [`DirectShieldedFill`], pays the
//! solver's lamports into the very note that the terms name, and writes the order's record, both or neither (Lean `Fills`,
//! `one_step_direct_note_onboarding_atomic`). The maker's wallet does nothing after `fund`. The vault's program on Solana cannot do this: the tree of notes is
//! an account of the ledger, and no transaction writes on both. **No ledger has a [`NoteDesk`] among its accounts yet, and no gate on Ethereum reads one's records.**
//! Until both do, a solver who pays a note this way has no record that an escrow pays by.
//!
//! **What the maker approves is one transaction of its Ethereum wallet**, [`Plan::fund_call`] with the ether. The escrow takes an order from the maker's address and
//! from no signature. The EIP-712 digest here ([`Plan::typed_digest`]) is of the same order in ERC-7683's words, for a maker who offers it to solvers before it is funded; it
//! moves nothing, and a solver fills by the escrow's word alone.
//!
//! `dreggference/web/src/evm_onboarding.ts` makes the same bytes, and both are held to `tests/data/evm_onboarding.json`.

use std::collections::BTreeMap;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{Ask, EXPIRED, FILLED, INVOICE, Invoice, Order, Outcome, TERMS, escrow};

use super::NATIVE;
use super::note_box::NoteBox;
use super::shielded_amm::{Made, Opening, Shielded};
use super::shielded_note::{self, note_asset};
use super::step::{Root, wide};

type Word = [u8; 32];

/// Lean `planTag`.
const PLAN_TAG: &[u8; 16] = b"DRGXC/ONBOARD/v1";
const MEMO_TAG: &[u8; 13] = b"DRGXC/MEMO/v1";

/// The typed data's own part. Its hash is ERC-7683's `orderDataType`.
pub const INTENT_TYPE: &str = "ShieldedIntent(uint256 sellWei,uint64 lamports,bytes32 note,bytes32 memo,bytes32 order,bytes32 invoice)";
const ORDER_TYPE: &str = "GaslessCrossChainOrder(address originSettler,address user,uint256 nonce,uint256 originChainId,uint32 openDeadline,uint32 fillDeadline,bytes32 orderDataType,ShieldedIntent orderData)";
const DOMAIN_TYPE: &str = "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)";
pub const DOMAIN_NAME: &str = "Solana2 private order";
pub const DOMAIN_VERSION: &str = "1";
/// The terms, the invoice and the memo's digest: ERC-7683's `orderData`, all that a solver needs to fill.
pub const ORDER_DATA: usize = TERMS + INVOICE + 32;

fn keccak(parts: &[&[u8]]) -> Word {
    HostKeccak256.keccak256_slices(parts)
}

/// What an order's terms say of the note's sealed record: the encapsulation and the body that its owner finds it by.
pub fn memo_digest(ciphertext: &[u8], body: &[u8; 40]) -> Word {
    keccak(&[MEMO_TAG, &(ciphertext.len() as u32).to_be_bytes(), ciphertext, body])
}

/// What an order for a private note is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The escrow's own name, which it was deployed with.
    pub origin: Word,
    pub maker: [u8; 20],
    pub wei: u128,
    /// The deposit: the vault, lamports, the account that the maker's wallet opened, and whose address on Solana has them back from a vault that froze first.
    pub invoice: Invoice,
    /// Unix seconds.
    pub expiry: u64,
    /// Drawn for this order. The wallet makes the note of it, so whoever has the wallet's secret and the terms makes the note again.
    pub nullifier: Word,
    /// The note's commitment.
    pub note: Word,
    /// [`memo_digest`] of its record.
    pub memo: Word,
}

/// Why bytes are no order for a private note, or a record is not its.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The terms are not ones that the vault's program reads, for this vault and this invoice.
    Terms,
    /// The terms do not name this note, record and account: their nonce is another's.
    Plan,
    /// The bytes are not laid out as ours are.
    Encoding,
    /// An expiry beyond ERC-7683's 32 bits.
    Expiry,
    /// The record is not under the vault's program, or is another order's.
    Record,
    /// The note is not the one that the terms name, or is not of their lamports.
    Note,
    /// The order is for another account of notes, or for a vault.
    Desk,
    /// A fill after the order's time or for nobody, or an expiry before it.
    Time,
    /// The order has its record.
    Closed,
    /// The account does not take the note.
    Full,
}

impl Plan {
    /// Lean `planBytes`, hashed.
    pub fn nonce(&self) -> Word {
        keccak(&[PLAN_TAG, &self.note, &self.memo, &self.invoice.to, &self.nullifier])
    }

    /// The 376 bytes, if the vault's program reads them.
    pub fn terms(&self) -> Result<[u8; TERMS], Refused> {
        if self.note == [0; 32] || self.maker == [0; 20] || self.invoice.to == [0; 50] {
            return Err(Refused::Terms);
        }
        let mut bus = [0; 48];
        bus[..32].copy_from_slice(&self.note);
        let ask = Ask { origin: self.origin, nullifier: self.nullifier, wei: self.wei, maker: self.maker, expiry: self.expiry, bus, nonce: self.nonce() };
        let t = ask.terms(&HostKeccak256, &self.invoice);
        let order = Order::parse(&HostKeccak256, &t, &self.invoice.scope).ok_or(Refused::Terms)?;
        order.deposit(&HostKeccak256, &self.invoice.encode()).ok_or(Refused::Terms)?;
        Ok(t)
    }

    /// Read an order for a private note. Every byte of the terms is accounted for: they are the ones this plan makes.
    pub fn read(terms: &[u8; TERMS], invoice: &[u8; INVOICE], memo: &Word) -> Result<Self, Refused> {
        let word = |at: usize| -> Word { terms[at..at + 32].try_into().expect("32 bytes") };
        let plan = Self {
            origin: word(0),
            maker: terms[236..256].try_into().expect("20 bytes"),
            wei: u128::from_be_bytes(terms[128..144].try_into().expect("16 bytes")),
            invoice: Invoice::decode(invoice).ok_or(Refused::Encoding)?,
            expiry: u64::from_be_bytes(terms[288..296].try_into().expect("8 bytes")),
            nullifier: word(64),
            note: word(296),
            memo: *memo,
        };
        if plan.nonce() != word(344) {
            return Err(Refused::Plan);
        }
        if plan.terms()? != *terms { Err(Refused::Terms) } else { Ok(plan) }
    }

    /// The order's id, which is the slot of its word in the escrow and the seed of its record on Solana.
    pub fn id(&self) -> Result<Word, Refused> {
        Ok(keccak(&[escrow::TERMS_TAG, &self.terms()?]))
    }

    /// The maker's call of the escrow, which carries [`Plan::wei`].
    pub fn fund_call(&self) -> Result<[u8; escrow::FUND_CALL], Refused> {
        Ok(escrow::fund(&self.terms()?))
    }

    /// The plan with its deposit for a box of its note, in the account of notes `notes`, for a note of `lamports` and `fee` for the ledger. The maker then has nothing to do
    /// after it paid the escrow. `None` for no lamports, or too many.
    pub fn for_box(self, notes: Root, lamports: u64, fee: u64) -> Option<(Self, NoteBox)> {
        let b = NoteBox { notes, note: self.note, lamports, fee, memo: self.memo };
        let amount = b.takes()? as u64;
        Some((Self { invoice: Invoice { amount, to: wide(&b.address()), ..self.invoice }, ..self }, b))
    }

    /// The box that the deposit is for, if it is one of this plan's note and pays `fee`, in the account `notes`. A solver who is to land the note asks this before it fills, and
    /// so does a maker's wallet of a plan that another program made.
    pub fn is_for_box(&self, notes: Root, fee: u64) -> Option<NoteBox> {
        let b = NoteBox { notes, note: self.note, lamports: self.invoice.amount.checked_sub(fee)?, fee, memo: self.memo };
        (b.takes().is_some() && self.invoice.to == wide(&b.address())).then_some(b)
    }

    /// The order's record, `data` of an account that `owner` has. `program` is the vault's. That the account is in a final bank, at the address that the program
    /// derives from the order's id, is for the caller to know.
    pub fn record(&self, program: &Word, owner: &Word, data: &[u8]) -> Result<Outcome, Refused> {
        if owner != program {
            return Err(Refused::Record);
        }
        let terms = self.terms()?;
        let order = Order::parse(&HostKeccak256, &terms, &self.invoice.scope).ok_or(Refused::Terms)?;
        Outcome::decode(&order, data).ok_or(Refused::Record)
    }

    /// What the order came to: whether the deposit was made. Then it is the maker's to pay it into the note.
    pub fn filled(&self, program: &Word, owner: &Word, data: &[u8]) -> Result<bool, Refused> {
        match self.record(program, owner, data)?.kind {
            FILLED => Ok(true),
            EXPIRED => Ok(false),
            _ => Err(Refused::Record),
        }
    }

    // --- ERC-7683 ---

    fn deadline(&self) -> Result<u32, Refused> {
        self.expiry.try_into().map_err(|_| Refused::Expiry)
    }

    pub fn order_data(&self) -> Result<[u8; ORDER_DATA], Refused> {
        let mut out = [0; ORDER_DATA];
        out[..TERMS].copy_from_slice(&self.terms()?);
        out[TERMS..TERMS + INVOICE].copy_from_slice(&self.invoice.encode());
        out[TERMS + INVOICE..].copy_from_slice(&self.memo);
        Ok(out)
    }

    /// `abi.encode(OnchainCrossChainOrder)`.
    pub fn onchain_order(&self) -> Result<Vec<u8>, Refused> {
        let head = [number(0x20), number(self.deadline()?.into()), keccak(&[INTENT_TYPE.as_bytes()]), number(0x60)];
        Ok([head.as_flattened(), &dynamic(&self.order_data()?)].concat())
    }

    /// `abi.encode(GaslessCrossChainOrder)` for the escrow at `escrow` on the chain `chain`.
    pub fn gasless_order(&self, chain: u64, escrow: &[u8; 20]) -> Result<Vec<u8>, Refused> {
        let by = number(self.deadline()?.into());
        let head = [number(0x20), address(escrow), address(&self.maker), self.nonce(), number(chain.into()), by, by, keccak(&[INTENT_TYPE.as_bytes()]), number(0x100)];
        Ok([head.as_flattened(), &dynamic(&self.order_data()?)].concat())
    }

    /// Read [`Plan::gasless_order`], and refuse any other bytes: the plan, the chain and the escrow.
    pub fn read_gasless(b: &[u8]) -> Result<(Self, u64, [u8; 20]), Refused> {
        let word = |i: usize| -> Result<&Word, Refused> { b.get(32 * i..32 * i + 32).and_then(|w| w.try_into().ok()).ok_or(Refused::Encoding) };
        let data = Self::read_data(b.get(320..320 + ORDER_DATA).ok_or(Refused::Encoding)?)?;
        let (settler, chain) = (word(1)?[12..].try_into().expect("20 bytes"), u64::from_be_bytes(word(4)?[24..].try_into().expect("8 bytes")));
        if data.gasless_order(chain, &settler)? != b { Err(Refused::Encoding) } else { Ok((data, chain, settler)) }
    }

    /// Read [`Plan::onchain_order`], and refuse any other bytes.
    pub fn read_onchain(b: &[u8]) -> Result<Self, Refused> {
        let data = Self::read_data(b.get(160..160 + ORDER_DATA).ok_or(Refused::Encoding)?)?;
        if data.onchain_order()? != b { Err(Refused::Encoding) } else { Ok(data) }
    }

    /// Read [`Plan::order_data`].
    pub fn read_data(b: &[u8]) -> Result<Self, Refused> {
        let b: &[u8; ORDER_DATA] = b.try_into().map_err(|_| Refused::Encoding)?;
        let (terms, rest) = b.split_first_chunk::<TERMS>().expect("the terms");
        let (invoice, memo) = rest.split_first_chunk::<INVOICE>().expect("the invoice");
        Self::read(terms, invoice, memo.try_into().expect("32 bytes"))
    }

    /// What an Ethereum wallet signs of the order by `eth_signTypedData_v4`, in the domain of the escrow.
    pub fn typed_digest(&self, chain: u64, escrow: &[u8; 20]) -> Result<Word, Refused> {
        let domain = keccak(&[
            &keccak(&[DOMAIN_TYPE.as_bytes()]),
            &keccak(&[DOMAIN_NAME.as_bytes()]),
            &keccak(&[DOMAIN_VERSION.as_bytes()]),
            &number(chain.into()),
            &address(escrow),
        ]);
        let intent = keccak(&[
            &keccak(&[INTENT_TYPE.as_bytes()]),
            &number(self.wei),
            &number(self.invoice.amount.into()),
            &self.note,
            &self.memo,
            &self.id()?,
            &self.invoice.pin(&HostKeccak256),
        ]);
        let by = number(self.deadline()?.into());
        let order = keccak(&[
            &keccak(&[ORDER_TYPE.as_bytes(), INTENT_TYPE.as_bytes()]),
            &address(escrow),
            &address(&self.maker),
            &self.nonce(),
            &number(chain.into()),
            &by,
            &by,
            &keccak(&[INTENT_TYPE.as_bytes()]),
            &intent,
        ]);
        Ok(keccak(&[b"\x19\x01", &domain, &order]))
    }
}

// --- In one step ---

const DESK_TAG: &[u8; 20] = b"DRGXC/NOTES/SCOPE/v1";

/// A solver's fill that makes the maker's note.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectShieldedFill {
    pub plan: Plan,
    /// The note, opened. The maker tells its solver this: a commitment by itself does not say what it is worth.
    pub note: DrgPool5Note,
    /// The solver's account of the ledger, which pays, and the solver's address on the other chain, which the escrow pays.
    pub payer: Root,
    pub payee: [u8; 20],
}

/// An account of notes with the records of the orders it took (Lean `NoteDesk`). An order has one record.
#[derive(Clone)]
pub struct NoteDesk {
    notes: Shielded,
    address: Root,
    records: BTreeMap<Word, Outcome>,
}

impl NoteDesk {
    /// The desk with no records at the account `address` of notes in the ledger `inst`. `None` if `notes` is another account.
    pub fn new(notes: Shielded, inst: &Root, address: Root) -> Option<Self> {
        (notes.scope() == shielded_note::scope(inst, &address)).then(|| Self { notes, address, records: BTreeMap::new() })
    }

    /// Its name in an order's terms. No vault has it, so an order for this desk is filled in no vault, and the other way round.
    pub fn scope(&self) -> Word {
        keccak(&[DESK_TAG, &self.notes.scope()])
    }

    pub fn notes(&self) -> &Shielded {
        &self.notes
    }

    pub fn record(&self, order: &Word) -> Option<&Outcome> {
        self.records.get(order)
    }

    /// The desk with the record of `plan`'s order, if the order is for this desk, has none yet, and takes this one.
    fn closed(&self, plan: &Plan, kind: u8, now: u64, payer: &Root, payee: [u8; 20]) -> Result<Self, Refused> {
        let terms = plan.terms()?;
        if plan.invoice.scope != self.scope() || plan.invoice.to != wide(&self.address) {
            return Err(Refused::Desk);
        }
        let order = Order::parse(&HostKeccak256, &terms, &plan.invoice.scope).ok_or(Refused::Terms)?;
        let outcome = Outcome { intent_id: order.intent_id, kind, timestamp: now, payer: shielded_note::bytes(payer), payee };
        if !order.accepts(&outcome) {
            return Err(Refused::Time);
        }
        let mut next = self.clone();
        if next.records.insert(order.intent_id, outcome).is_some() { Err(Refused::Closed) } else { Ok(next) }
    }

    /// Fill an order at `now`, in Unix seconds, in the ledger's `slot`: the desk after it, and the leg of its notes, in a transaction of the solver's account and
    /// this one. `nonce` is the number of the solver's account, whose holder signs the transaction. Nobody else signs anything.
    pub fn fill(&self, f: &DirectShieldedFill, nonce: u64, now: u64, slot: u64) -> Result<(Self, Made), Refused> {
        let (n, plan) = (&f.note, &f.plan);
        if n.commitment() != plan.note || n.asset_id != note_asset(NATIVE) || !n.is_standard() || n.amount != plan.invoice.amount {
            return Err(Refused::Note);
        }
        let mut next = self.closed(plan, FILLED, now, &f.payer, f.payee)?;
        let opening = Opening { exits: vec![], keys: vec![f.payer, self.address] };
        let made = self.notes.shield(vec![*n], nonce, opening, slot).map_err(|_| Refused::Full)?;
        next.notes = made.after.clone();
        Ok((next, made))
    }

    /// Record that `plan`'s order was filled by nobody in its time. Anybody may, whose account is `payer`.
    pub fn expire(&self, plan: &Plan, payer: &Root, now: u64) -> Result<Self, Refused> {
        self.closed(plan, EXPIRED, now, payer, [0; 20])
    }
}

fn number(n: u128) -> Word {
    let mut w = [0; 32];
    w[16..].copy_from_slice(&n.to_be_bytes());
    w
}

fn address(a: &[u8; 20]) -> Word {
    let mut w = [0; 32];
    w[12..].copy_from_slice(a);
    w
}

/// ABI `bytes`: the length, and the bytes with zeros after them to a whole word.
fn dynamic(b: &[u8]) -> Vec<u8> {
    let mut out = number(b.len() as u128).to_vec();
    out.extend_from_slice(b);
    out.resize(32 + b.len().next_multiple_of(32), 0);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::vault_order::scope;

    const PROGRAM: Word = [0x11; 32];
    const ESCROW: [u8; 20] = [0xe5; 20];

    fn plan() -> Plan {
        let mut to = [0; 50];
        to[..32].copy_from_slice(&[0x44; 32]);
        Plan {
            origin: [0x77; 32],
            maker: [0xa1; 20],
            wei: 25_000_000_000_000_000,
            invoice: Invoice { scope: scope(&HostKeccak256, &PROGRAM, &[0x22; 32], &[0x33; 32]), amount: 500_005_000, to, back: [0x55; 32] },
            expiry: 1_800_000_000,
            nullifier: [0x66; 32],
            note: [0x88; 32],
            memo: memo_digest(&[0x99; 1568], &[0xaa; 40]),
        }
    }

    /// The bytes that the page makes of the same order (`dreggference/web/scripts/onboarding-check.mjs`).
    #[test]
    fn evm_onboarding_vectors() {
        let v = include_str!("../../../panzk-zkvm/tests/data/evm_onboarding.json");
        let is = |name: &str, b: &[u8]| {
            let hex: String = b.iter().map(|b| format!("{b:02x}")).collect();
            assert!(v.contains(&format!("\"{name}\": \"{hex}\"")), "{name}");
        };
        let p = plan();
        is("terms", &p.terms().unwrap());
        is("invoice", &p.invoice.encode());
        is("memo", &p.memo);
        is("id", &p.id().unwrap());
        is("fundCall", &p.fund_call().unwrap());
        is("onchainOrder", &p.onchain_order().unwrap());
        is("gaslessOrder", &p.gasless_order(1, &ESCROW).unwrap());
        is("typedDigest", &p.typed_digest(1, &ESCROW).unwrap());
    }

    #[test]
    fn evm_onboarding_reads_only_its_own_orders() {
        let p = plan();
        let (t, i) = (p.terms().unwrap(), p.invoice.encode());
        assert_eq!(Plan::read(&t, &i, &p.memo), Ok(p));
        for at in 0..TERMS {
            let mut t = t;
            t[at] ^= 1;
            // Another escrow, maker, amount of ether or expiry is another order that is as good; it has another id.
            match Plan::read(&t, &i, &p.memo) {
                Ok(q) => assert!(matches!(at, 0..32 | 128..144 | 236..256 | 288..296) && q.id() != p.id(), "byte {at}"),
                Err(_) => assert!(!matches!(at, 0..32 | 128..144 | 236..256 | 288..296), "byte {at}"),
            }
        }
        for at in 0..INVOICE {
            let mut i = i;
            i[at] ^= 1;
            assert!(Plan::read(&t, &i, &p.memo).is_err(), "byte {at} of the invoice");
        }
        assert_eq!(Plan::read(&t, &i, &[1; 32]), Err(Refused::Plan));
        let (on, off) = (p.onchain_order().unwrap(), p.gasless_order(1, &ESCROW).unwrap());
        assert_eq!((Plan::read_onchain(&on), Plan::read_gasless(&off)), (Ok(p), Ok((p, 1, ESCROW))));
        for b in [&on, &off] {
            let mut more = b.clone();
            more.push(0);
            assert!(Plan::read_onchain(&more).is_err() && Plan::read_gasless(&more).is_err());
            // The padding.
            *more.get_mut(b.len() - 1).unwrap() = 1;
            assert!(Plan::read_onchain(&more[..b.len()]).is_err() && Plan::read_gasless(&more[..b.len()]).is_err());
        }
        assert_eq!(Plan { expiry: 1 << 32, ..p }.onchain_order(), Err(Refused::Expiry));
        assert_eq!(Plan { note: [0; 32], ..p }.terms(), Err(Refused::Terms));
    }

    #[test]
    fn evm_onboarding_record_is_the_orders_own() {
        let p = plan();
        let fill = Outcome { intent_id: p.id().unwrap(), kind: FILLED, timestamp: p.expiry, payer: [3; 32], payee: [4; 20] };
        let over = Outcome { kind: EXPIRED, timestamp: p.expiry + 1, payee: [0; 20], ..fill };
        assert_eq!(p.filled(&PROGRAM, &PROGRAM, &fill.encode()), Ok(true));
        assert_eq!(p.filled(&PROGRAM, &PROGRAM, &over.encode()), Ok(false));
        for bad in [Outcome { timestamp: p.expiry + 1, ..fill }, Outcome { timestamp: p.expiry, ..over }, Outcome { intent_id: [1; 32], ..fill }] {
            assert_eq!(p.filled(&PROGRAM, &PROGRAM, &bad.encode()), Err(Refused::Record));
        }
        assert_eq!(p.filled(&PROGRAM, &[9; 32], &fill.encode()), Err(Refused::Record));
    }

    const INST: Root = [5; 4];
    const NOTES: Root = [8, 1, 1, 1];
    const SOLVER: Root = [9; 4];

    /// The deposit of the terms is for the note's box, by its address alone, and any change of the box is another order.
    #[test]
    fn evm_onboarding_box_is_named_by_the_terms() {
        let p = plan();
        let (q, b) = p.for_box(NOTES, 500_000_000, 5_000).unwrap();
        assert_eq!((q.invoice.amount, q.note, q.invoice.back), (500_005_000, p.note, p.invoice.back));
        assert_eq!(Plan::read(&q.terms().unwrap(), &q.invoice.encode(), &q.memo), Ok(q));
        assert_eq!(q.is_for_box(NOTES, 5_000), Some(b));
        assert_eq!(Plan { memo: [42; 32], ..q }.is_for_box(NOTES, 5_000), None);
        assert_eq!((q.is_for_box(NOTES, 5_001), q.is_for_box(SOLVER, 5_000), p.is_for_box(NOTES, 5_000)), (None, None, None));
        assert_eq!(Plan { note: [1; 32], ..q }.is_for_box(NOTES, 5_000), None);
        for other in [p.for_box(SOLVER, 500_000_000, 5_000), p.for_box(NOTES, 499_999_999, 5_001)] {
            assert_ne!(other.unwrap().0.id(), q.id());
        }
        assert!(p.for_box(NOTES, 0, 5_000).is_none() && p.for_box(NOTES, u64::MAX, 1).is_none());
    }

    /// A desk, an order for a note there, and its fill.
    fn direct() -> (NoteDesk, DirectShieldedFill) {
        let key = shielded_note::ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: None };
        assert!(NoteDesk::new(Shielded::new(key, INST, NOTES, 0), &INST, SOLVER).is_none());
        let desk = NoteDesk::new(Shielded::new(key, INST, NOTES, 0), &INST, NOTES).unwrap();
        let note = DrgPool5Note::standard(note_asset(NATIVE), 500_000_000, [0x21; 32], [0x43; 24]);
        let invoice = Invoice { scope: desk.scope(), amount: note.amount, to: wide(&NOTES), back: [0x55; 32] };
        let plan = Plan { invoice, note: note.commitment(), ..plan() };
        (desk, DirectShieldedFill { plan, note, payer: SOLVER, payee: [4; 20] })
    }

    /// The note is in the tree when the record is there, by a leg that the ledger's receivers take, in a transaction of the solver's account and the notes'.
    #[test]
    fn evm_onboarding_direct_fill_makes_the_note_and_the_record() {
        use super::super::fission::Book;
        use super::super::shielded_note::shield_salt;
        use super::super::step::tx_of;
        use super::super::{Delta, LegStatement};
        let (desk, f) = direct();
        let (after, made) = desk.fill(&f, 3, f.plan.expiry, 1).unwrap();
        let id = f.plan.id().unwrap();
        assert_eq!((desk.record(&id), desk.notes().find(&f.plan.note)), (None, None));
        assert_eq!(after.notes().find(&f.plan.note), Some(0));
        let record = after.record(&id).unwrap();
        assert_eq!((record.kind, record.payee), (FILLED, f.payee));
        // The escrow's reader takes the record's bytes for this order.
        assert_eq!(f.plan.filled(&PROGRAM, &PROGRAM, &record.encode()), Ok(true));
        let st = LegStatement {
            tx: wide(&tx_of(&shield_salt(&[f.note], 3), &[], [SOLVER, NOTES].into_iter())),
            key: wide(&NOTES),
            nonce: 0,
            slot: 1,
            before: wide(&desk.notes().commitment()),
            after: wide(&after.notes().commitment()),
            deltas: vec![Delta { asset: NATIVE, delta: 500_000_000 }, Delta { asset: 7, delta: 0 }],
        };
        let takes = |st: &LegStatement| made.leg.verify(&INST, st, &Book::default(), dsig_binfield::BinZkProfile::Everyday80);
        takes(&st).unwrap();
        // For less than the note is worth, it is not made.
        let mut less = st;
        less.deltas[0].delta -= 1;
        assert!(takes(&less).is_err());
    }

    #[test]
    fn evm_onboarding_direct_fill_is_of_the_terms_note_alone() {
        let (desk, f) = direct();
        let at = f.plan.expiry;
        let no = |f: &DirectShieldedFill, now| desk.fill(f, 0, now, 1).err();
        for note in [
            DrgPool5Note { amount: 1, ..f.note },
            DrgPool5Note { owner_root: [1; 32], ..f.note },
            DrgPool5Note { asset_id: note_asset(7), ..f.note },
            DrgPool5Note { salt: [0; 24], ..f.note },
        ] {
            assert_eq!(no(&DirectShieldedFill { note, ..f }, at), Some(Refused::Note));
        }
        // Terms that do name the note, which is worth more or less than they ask, or has a tag.
        for note in [DrgPool5Note { amount: f.note.amount + 1, ..f.note }, DrgPool5Note { app_tag: [1; 32], ..f.note }] {
            let plan = Plan { note: note.commitment(), ..f.plan };
            assert_eq!(no(&DirectShieldedFill { note, plan, ..f }, at), Some(Refused::Note));
        }
        assert_eq!(no(&f, at + 1), Some(Refused::Time));
        assert_eq!(no(&DirectShieldedFill { payee: [0; 20], ..f }, at), Some(Refused::Time));
        // An order for a vault, or for another account here.
        let vault = scope(&HostKeccak256, &PROGRAM, &[0x22; 32], &[0x33; 32]);
        for invoice in [Invoice { scope: vault, ..f.plan.invoice }, Invoice { to: [1; 50], ..f.plan.invoice }] {
            assert_eq!(no(&DirectShieldedFill { plan: Plan { invoice, ..f.plan }, ..f }, at), Some(Refused::Desk));
        }
        // And no vault takes an order for the desk.
        assert!(Order::parse(&HostKeccak256, &f.plan.terms().unwrap(), &vault).is_none());
    }

    #[test]
    fn evm_onboarding_direct_order_has_one_record() {
        let (desk, f) = direct();
        let at = f.plan.expiry;
        assert_eq!(desk.expire(&f.plan, &SOLVER, at).err(), Some(Refused::Time));
        let filled = desk.fill(&f, 0, at, 1).unwrap().0;
        assert_eq!(filled.fill(&f, 1, at, 1).err(), Some(Refused::Closed));
        assert_eq!(filled.expire(&f.plan, &SOLVER, at + 1).err(), Some(Refused::Closed));
        let expired = desk.expire(&f.plan, &SOLVER, at + 1).unwrap();
        assert_eq!(f.plan.filled(&PROGRAM, &PROGRAM, &expired.record(&f.plan.id().unwrap()).unwrap().encode()), Ok(false));
        // Whatever clock a fill is said to have been by.
        assert_eq!(expired.fill(&f, 0, at, 1).err(), Some(Refused::Closed));
        assert_eq!(expired.notes().find(&f.plan.note), None);
    }
}
