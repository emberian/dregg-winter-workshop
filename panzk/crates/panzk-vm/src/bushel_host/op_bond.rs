//! Operator bonds and the non-interactive column-scan slash on the host's own ledger.
//!
//! An operator moves units of its ledger balance into a bond and pins with it the hash of the
//! `ML-DSA-44` key it signs stream receipts with and the model it serves. A challenger holding a
//! receipt that key signed, and the scan opening of one output cell the receipt commits to
//! falsely ([`dreggference_wire::scan_slash`]), slashes the bond in one operation. The verifier
//! is the one the Solana program runs; what that program takes from its accounts, this ledger
//! takes as follows:
//! * **the worker's signature**: [`PqAttestation`] over the receipt digest, by the key whose
//!   hash the bond pins. No classical signature is checked.
//! * **the model**: the [`ServedModel`] the operator pinned, so an operator is judged against
//!   the weights it bonded to serve. A client checks that pin before it pays the operator.
//! * **slash-once**: the set of receipt digests already slashed.
//! * **custody**: the bounty is credited to the challenger's balance on the host's
//!   [`VaultLedger`]; the rest of the slash leaves the ledger ([`BondLedger::burned`]).
//!
//! A receipt is slashable for as long as the bond behind it holds units, bonded or unbonding;
//! an unbonding amount is withdrawable [`BOND_UNBOND_ERAS`] after the request. Every operation
//! is tagged by the principal it acts for and shares the vault ledger's sequence numbers and
//! hash chain.

use std::collections::{BTreeMap, BTreeSet};

use dreggference_wire::col_dispute::dispute58::ScaleMode;
use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_wire::protocol::{DEFAULT_SLASH_BPS, MAX_MANIFEST_MATRICES, compute_slash_split};
use dreggference_wire::receipt::{
    ManifestEntry, StreamReceipt, WorkerReceiptBinding, WorkerStreamReceiptBody, manifest_root_from_path_bytes,
    sha256,
};
use dreggference_wire::scan_slash::{ScanError, ScanFraud, ScanStatement, verify_scan_fraud};

use super::pay_vault::{AccountId, Reader, VaultLedger, VaultRefusal};
use super::{BushelHost, CallAuthenticator, Digest50, FloorChecker, PrincipalId, digest50};

/// Share of a bond (bonded and unbonding) one proven false receipt slashes.
pub const BOND_SLASH_BPS: u16 = DEFAULT_SLASH_BPS;
/// Eras between an unbond request and its withdrawal, in which the amount is still slashable.
pub const BOND_UNBOND_ERAS: u64 = 4;

/// The model an operator bonds to serve: what a scan opening is judged against.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServedModel {
    pub model_id: u64,
    /// Matrices of the model: `1`, or the leaf count of its manifest.
    pub num_layers: u32,
    /// Dimensions of the matrix of a single-matrix model; a manifest carries its own.
    pub dim_k: u32,
    pub dim_n: u32,
    /// [`ScaleMode`] of every matrix of the model.
    pub scale_mode: u8,
    pub scale_shift_s: i8,
    /// Column-tree root of the one matrix, or the manifest root of a multi-matrix model.
    pub w_mat_root: [u8; 32],
}

impl ServedModel {
    pub const LEN: usize = 8 + 4 + 4 + 4 + 1 + 1 + 32;

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.model_id.to_le_bytes());
        out.extend_from_slice(&self.num_layers.to_le_bytes());
        out.extend_from_slice(&self.dim_k.to_le_bytes());
        out.extend_from_slice(&self.dim_n.to_le_bytes());
        out.push(self.scale_mode);
        out.extend_from_slice(&self.scale_shift_s.to_le_bytes());
        out.extend_from_slice(&self.w_mat_root);
    }

    fn read(r: &mut Reader) -> Option<Self> {
        Some(Self {
            model_id: r.u64()?,
            num_layers: r.u32()?,
            dim_k: r.u32()?,
            dim_n: r.u32()?,
            scale_mode: r.u8()?,
            scale_shift_s: i8::from_le_bytes([r.u8()?]),
            w_mat_root: r.arr32()?,
        })
    }

    fn pinnable(&self) -> bool {
        self.w_mat_root != [0u8; 32]
            && (1..=MAX_MANIFEST_MATRICES).contains(&self.num_layers)
            && ScaleMode::from_u8(self.scale_mode).is_some()
    }
}

/// One operator's bond.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperatorBond {
    pub bonded: u64,
    /// Requested out of the bond; withdrawable at `unbond_ready_era`, slashable until then.
    pub unbonding: u64,
    pub unbond_ready_era: u64,
    /// `SHA-256` of the `ML-DSA-44` key the operator signs receipts with.
    pub mldsa44_pk_hash: [u8; 32],
    pub model: ServedModel,
    /// Receipts of this operator proven false.
    pub slashes: u32,
}

impl OperatorBond {
    pub const LEN: usize = 8 * 3 + 32 + ServedModel::LEN + 4;

    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::LEN);
        for v in [self.bonded, self.unbonding, self.unbond_ready_era] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&self.mldsa44_pk_hash);
        self.model.write(&mut out);
        out.extend_from_slice(&self.slashes.to_le_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let bond = Self {
            bonded: r.u64()?,
            unbonding: r.u64()?,
            unbond_ready_era: r.u64()?,
            mldsa44_pk_hash: r.arr32()?,
            model: ServedModel::read(&mut r)?,
            slashes: r.u32()?,
        };
        r.end()?;
        Some(bond)
    }

    /// Everything a slash can reach.
    pub fn at_risk(&self) -> Option<u64> {
        self.bonded.checked_add(self.unbonding)
    }
}

/// A receipt, the operator's signature on it, and the opening that proves one of its cells
/// false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScanSlashClaim {
    /// The bonded operator's account.
    pub operator: AccountId,
    pub receipt: StreamReceipt,
    /// `Some` for a receipt signed in its `DRGCHN/SRCPT/v2` form.
    pub binding: Option<WorkerReceiptBinding>,
    /// The disputed matrix's entry and its path bytes under the manifest root, for a
    /// multi-matrix model.
    pub manifest: Option<(ManifestEntry, Vec<u8>)>,
    /// The operator's `ML-DSA-44` key and its signature over the receipt's attestation.
    pub attestation: PqAttestation,
    /// [`dreggference_wire::scan_slash::host::build_opening`] of the false cell.
    pub opening: Vec<u8>,
}

impl ScanSlashClaim {
    /// The digest the operator signed: the receipt's own, or its `v2` body's.
    pub fn receipt_digest(&self) -> [u8; 32] {
        match self.binding {
            Some(binding) => { WorkerStreamReceiptBody::from_dispute_receipt(&self.receipt, binding).digest(sha256)
            }
            None => self.receipt.digest(sha256),
        }
    }

    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        out.extend_from_slice(&self.operator);
        out.extend_from_slice(&self.receipt.encode());
        match &self.binding {
            None => out.push(0),
            Some(binding) => {
                out.push(1);
                out.extend_from_slice(&binding.ed448_pk);
                out.extend_from_slice(&binding.mldsa44_pk_hash);
            }
        }
        match &self.manifest {
            None => out.push(0),
            Some((entry, path)) => {
                out.push(1);
                out.extend_from_slice(&entry.encode());
                out.extend_from_slice(&u16::try_from(path.len()).ok()?.to_le_bytes());
                out.extend_from_slice(path);
            }
        }
        out.extend_from_slice(&self.attestation.pk);
        out.extend_from_slice(&self.attestation.signature);
        out.extend_from_slice(&u32::try_from(self.opening.len()).ok()?.to_le_bytes());
        out.extend_from_slice(&self.opening);
        Some(())
    }

    fn read(r: &mut Reader) -> Option<Self> {
        let operator = r.arr32()?;
        let receipt = StreamReceipt::decode(r.take(StreamReceipt::LEN)?)?;
        let binding = match r.u8()? {
            0 => None,
            1 => Some(WorkerReceiptBinding { ed448_pk: r.take(57)?.try_into().ok()?, mldsa44_pk_hash: r.arr32()? }),
            _ => return None,
        };
        let manifest = match r.u8()? {
            0 => None,
            1 => {
                let entry = ManifestEntry::decode(r.take(ManifestEntry::LEN)?)?;
                let len = u16::from_le_bytes(r.take(2)?.try_into().ok()?);
                Some((entry, r.take(usize::from(len))?.to_vec()))
            }
            _ => return None,
        };
        let attestation = PqAttestation::read(r.take(PqAttestation::LEN)?)?;
        let len = usize::try_from(r.u32()?).ok()?;
        let opening = r.take(len)?.to_vec();
        Some(Self { operator, receipt, binding, manifest, attestation, opening })
    }
}

/// One operation on the bond ledger. Each acts for the principal that tags it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BondOp {
    /// Move `amount` of the caller's balance into its bond. The first bond pins the key hash
    /// and the model; a later one must name the same pins.
    Bond { amount: u64, mldsa44_pk_hash: [u8; 32], model: ServedModel },
    /// Start the unbonding clock on `amount` of the caller's bond (and on anything already
    /// unbonding).
    RequestUnbond { amount: u64 },
    /// Take the caller's unbonding amount once its clock has run.
    WithdrawUnbond,
    /// Slash `claim.operator` and pay the caller the bounty.
    ScanSlash(Box<ScanSlashClaim>),
}

impl BondOp {
    /// Canonical encoding: a kind byte, then the fields in declaration order. `None` for a
    /// claim whose manifest path or opening is too long to frame.
    pub fn bytes(&self) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        match self {
            BondOp::Bond { amount, mldsa44_pk_hash, model } => {
                out.push(0);
                out.extend_from_slice(&amount.to_le_bytes());
                out.extend_from_slice(mldsa44_pk_hash);
                model.write(&mut out);
            }
            BondOp::RequestUnbond { amount } => {
                out.push(1);
                out.extend_from_slice(&amount.to_le_bytes());
            }
            BondOp::WithdrawUnbond => out.push(2),
            BondOp::ScanSlash(claim) => {
                out.push(3);
                claim.write(&mut out)?;
            }
        }
        Some(out)
    }

    /// Strict inverse of [`Self::bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let op = match r.u8()? {
            0 => BondOp::Bond { amount: r.u64()?, mldsa44_pk_hash: r.arr32()?, model: ServedModel::read(&mut r)? },
            1 => BondOp::RequestUnbond { amount: r.u64()? },
            2 => BondOp::WithdrawUnbond,
            3 => BondOp::ScanSlash(Box::new(ScanSlashClaim::read(&mut r)?)),
            _ => return None,
        };
        r.end()?;
        Some(op)
    }
}

/// A bond operation as it arrives: `principal` is who it acts for, `seq` that principal's next
/// ledger sequence number (the one its vault operations use), `tag` its tag over
/// [`Self::message`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedBondOp {
    pub principal: PrincipalId,
    pub seq: u64,
    pub op: BondOp,
    pub tag: Vec<u8>,
}

impl SignedBondOp {
    /// The message `principal` tags to carry out the operation with encoding `op_bytes` at
    /// `seq`.
    pub fn message_of(principal: PrincipalId, seq: u64, op_bytes: &[u8]) -> Digest50 {
        digest50(b"bushel.opbond.op", &[&principal.to_le_bytes(), &seq.to_le_bytes(), op_bytes])
    }

    /// `principal u64 || seq u64 || tag_len u16 || tag || op`.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        let tag_len = u16::try_from(self.tag.len()).ok()?;
        let mut out = Vec::new();
        out.extend_from_slice(&self.principal.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&tag_len.to_le_bytes());
        out.extend_from_slice(&self.tag);
        out.extend_from_slice(&self.op.bytes()?);
        Some(out)
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let principal = r.u64()?;
        let seq = r.u64()?;
        let tag_len = u16::from_le_bytes(r.take(2)?.try_into().ok()?);
        let tag = r.take(usize::from(tag_len))?.to_vec();
        let op = BondOp::from_bytes(r.0)?;
        Some(Self { principal, seq, op, tag })
    }
}

/// What a proven false receipt cost its operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanSlashed {
    pub receipt_digest: [u8; 32],
    pub fraud: ScanFraud,
    /// Units taken from the bond: `bounty + burned`.
    pub slashed: u64,
    /// Credited to the challenger.
    pub bounty: u64,
    /// Removed from the ledger.
    pub burned: u64,
}

/// What an accepted operation did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BondOutcome {
    Bonded { bonded: u64 },
    UnbondRequested { unbonding: u64, ready_era: u64 },
    Withdrawn { amount: u64 },
    Slashed(ScanSlashed),
}

impl BondOutcome {
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            BondOutcome::Bonded { bonded } => {
                out.push(0);
                out.extend_from_slice(&bonded.to_le_bytes());
            }
            BondOutcome::UnbondRequested { unbonding, ready_era } => {
                out.push(1);
                out.extend_from_slice(&unbonding.to_le_bytes());
                out.extend_from_slice(&ready_era.to_le_bytes());
            }
            BondOutcome::Withdrawn { amount } => {
                out.push(2);
                out.extend_from_slice(&amount.to_le_bytes());
            }
            BondOutcome::Slashed(s) => {
                out.push(3);
                out.extend_from_slice(&s.receipt_digest);
                out.extend_from_slice(&s.fraud.row_t.to_le_bytes());
                out.extend_from_slice(&s.fraud.col_j.to_le_bytes());
                for v in [s.fraud.y_claimed, s.fraud.y_actual, s.slashed, s.bounty, s.burned] {
                    out.extend_from_slice(&v.to_le_bytes());
                }
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let outcome = match r.u8()? {
            0 => BondOutcome::Bonded { bonded: r.u64()? },
            1 => BondOutcome::UnbondRequested { unbonding: r.u64()?, ready_era: r.u64()? },
            2 => BondOutcome::Withdrawn { amount: r.u64()? },
            3 => {
                let receipt_digest = r.arr32()?;
                let (row_t, col_j) = (r.u32()?, r.u32()?);
                let fraud = ScanFraud { row_t, col_j, y_claimed: r.u64()?, y_actual: r.u64()? };
                BondOutcome::Slashed(ScanSlashed {
                    receipt_digest,
                    fraud,
                    slashed: r.u64()?,
                    bounty: r.u64()?,
                    burned: r.u64()?,
                })
            }
            _ => return None,
        };
        r.end()?;
        Some(outcome)
    }
}

/// Why an operation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BondRefusal {
    /// The tag, the sequence number, or the balance movement was refused by the vault ledger.
    Ledger(VaultRefusal),
    /// The operation has no byte form to tag.
    Unencodable,
    /// A zero amount, or pins that cannot be judged against.
    InvalidTerms,
    /// A bond exists under other pins.
    PinMismatch,
    NoBond,
    /// More than the bonded amount.
    InsufficientBond,
    /// Nothing is unbonding, or its clock has not run.
    UnbondWindow,
    /// An operator may not collect the bounty of its own slash.
    SelfChallenge,
    /// The receipt is not this operator's, or not for its pinned model.
    ReceiptMismatch,
    /// The disputed matrix does not open under the pinned model.
    BadManifest,
    /// The signature is not the pinned key's over this receipt.
    BadAttestation,
    AlreadySlashed,
    /// The opening does not prove a fault.
    Scan(ScanError),
    /// The slash share of what the bond holds rounds to nothing.
    NothingToSlash,
    Overflow,
}

impl From<VaultRefusal> for BondRefusal {
    fn from(e: VaultRefusal) -> Self {
        Self::Ledger(e)
    }
}

/// The operator bonds of one host.
#[derive(Clone, Debug, Default)]
pub struct BondLedger {
    bonds: BTreeMap<AccountId, OperatorBond>,
    /// Digests of receipts already slashed.
    slashed: BTreeSet<[u8; 32]>,
    burned: u128,
}

impl BondLedger {
    pub fn bond(&self, operator: &AccountId) -> Option<&OperatorBond> {
        self.bonds.get(operator)
    }

    pub fn is_slashed(&self, receipt_digest: &[u8; 32]) -> bool {
        self.slashed.contains(receipt_digest)
    }

    /// Every unit held in a bond, bonded or unbonding.
    pub fn total_bonded(&self) -> u128 {
        self.bonds.values().map(|b| u128::from(b.bonded) + u128::from(b.unbonding)).sum()
    }

    /// Units slashes have removed from the ledger.
    pub fn burned(&self) -> u128 {
        self.burned
    }

    /// Whether `claim` proves a receipt of its operator false, for `challenger`.
    fn judge(&self, challenger: &AccountId, claim: &ScanSlashClaim) -> Result<ScanSlashed, BondRefusal> {
        let bond = self.bonds.get(&claim.operator).ok_or(BondRefusal::NoBond)?;
        if challenger == &claim.operator {
            return Err(BondRefusal::SelfChallenge);
        }
        let receipt = &claim.receipt;
        // A `v2` digest names the operator by its key hash; a `v1` digest by its account.
        let named = match &claim.binding {
            Some(binding) => binding.mldsa44_pk_hash == bond.mldsa44_pk_hash,
            None => receipt.worker == claim.operator,
        };
        if !named || receipt.model_id != bond.model.model_id {
            return Err(BondRefusal::ReceiptMismatch);
        }
        let (w_mat_root, dim_k, dim_n) = match &claim.manifest {
            None if bond.model.num_layers == 1 && receipt.matrix_idx == 0 => {
                (bond.model.w_mat_root, bond.model.dim_k, bond.model.dim_n)
            }
            Some((entry, path))
                if entry.matrix_idx == receipt.matrix_idx
                    && entry.matrix_ptq1_root != [0u8; 32]
                    && manifest_root_from_path_bytes(sha256, bond.model.num_layers, entry, path)
                        == Some(bond.model.w_mat_root) =>
            {
                (entry.matrix_ptq1_root, entry.dim_k, entry.dim_n)
            }
            _ => return Err(BondRefusal::BadManifest),
        };
        let receipt_digest = claim.receipt_digest();
        if self.slashed.contains(&receipt_digest) {
            return Err(BondRefusal::AlreadySlashed);
        }
        if claim.attestation.pk_hash(sha256) != bond.mldsa44_pk_hash || !claim.attestation.verify(&receipt_digest) {
            return Err(BondRefusal::BadAttestation);
        }
        let statement = ScanStatement {
            scale_mode: ScaleMode::from_u8(bond.model.scale_mode).ok_or(BondRefusal::InvalidTerms)?,
            scale_shift_s: bond.model.scale_shift_s,
            w_mat_root,
            query_root: receipt.query_root,
            y_root: receipt.y_root,
            m_rows: receipt.m_rows,
            dim_k,
            dim_n,
        };
        let fraud = verify_scan_fraud(sha256, &statement, &claim.opening).map_err(BondRefusal::Scan)?;
        let at_risk = bond.at_risk().ok_or(BondRefusal::Overflow)?;
        let (slashed, bounty, burned) =
            compute_slash_split(at_risk, BOND_SLASH_BPS).ok_or(BondRefusal::Overflow)?;
        if slashed == 0 {
            return Err(BondRefusal::NothingToSlash);
        }
        Ok(ScanSlashed { receipt_digest, fraud, slashed, bounty, burned })
    }

    /// Carry out `op` for `actor` at era `now`, moving units through `balances`. A refused
    /// operation changes nothing.
    fn step(
        &mut self,
        balances: &mut VaultLedger,
        actor: AccountId,
        op: &BondOp,
        now: u64,
    ) -> Result<BondOutcome, BondRefusal> {
        match op {
            BondOp::Bond { amount, mldsa44_pk_hash, model } => {
                if *amount == 0 || *mldsa44_pk_hash == [0u8; 32] || !model.pinnable() {
                    return Err(BondRefusal::InvalidTerms);
                }
                let mut bond = match self.bonds.get(&actor) {
                    Some(bond) if &bond.mldsa44_pk_hash == mldsa44_pk_hash && &bond.model == model =>
                    { *bond
                    }
                    Some(_) => return Err(BondRefusal::PinMismatch),
                    None => OperatorBond {
                        bonded: 0,
                        unbonding: 0,
                        unbond_ready_era: 0,
                        mldsa44_pk_hash: *mldsa44_pk_hash,
                        model: *model,
                        slashes: 0,
                    },
                };
                bond.bonded = bond.bonded.checked_add(*amount).ok_or(BondRefusal::Overflow)?;
                bond.at_risk().ok_or(BondRefusal::Overflow)?;
                balances.take(&actor, *amount)?;
                self.bonds.insert(actor, bond);
                Ok(BondOutcome::Bonded { bonded: bond.bonded })
            }
            BondOp::RequestUnbond { amount } => {
                let mut bond = *self.bonds.get(&actor).ok_or(BondRefusal::NoBond)?;
                if *amount == 0 {
                    return Err(BondRefusal::InvalidTerms);
                }
                bond.bonded = bond.bonded.checked_sub(*amount).ok_or(BondRefusal::InsufficientBond)?;
                bond.unbonding = bond.unbonding.checked_add(*amount).ok_or(BondRefusal::Overflow)?;
                bond.unbond_ready_era = now.checked_add(BOND_UNBOND_ERAS).ok_or(BondRefusal::Overflow)?;
                self.bonds.insert(actor, bond);
                Ok(BondOutcome::UnbondRequested { unbonding: bond.unbonding, ready_era: bond.unbond_ready_era })
            }
            BondOp::WithdrawUnbond => {
                let mut bond = *self.bonds.get(&actor).ok_or(BondRefusal::NoBond)?;
                if bond.unbonding == 0 || now < bond.unbond_ready_era {
                    return Err(BondRefusal::UnbondWindow);
                }
                let amount = bond.unbonding;
                balances.give(&actor, amount)?;
                bond.unbonding = 0;
                if bond.bonded == 0 {
                    self.bonds.remove(&actor);
                } else {
                    self.bonds.insert(actor, bond);
                }
                Ok(BondOutcome::Withdrawn { amount })
            }
            BondOp::ScanSlash(claim) => {
                let verdict = self.judge(&actor, claim)?;
                let mut bond = *self.bonds.get(&claim.operator).ok_or(BondRefusal::NoBond)?;
                balances.give(&actor, verdict.bounty)?;
                let from_bonded = bond.bonded.min(verdict.slashed);
                bond.bonded -= from_bonded;
                bond.unbonding -= verdict.slashed - from_bonded;
                bond.slashes = bond.slashes.saturating_add(1);
                self.bonds.insert(claim.operator, bond);
                self.slashed.insert(verdict.receipt_digest);
                self.burned += u128::from(verdict.burned);
                Ok(BondOutcome::Slashed(verdict))
            }
        }
    }
}

impl BondLedger {
    /// Canonical public bond state for the daemon's `DRGSPNS1` snapshot.
    pub(crate) fn snapshot_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.burned.to_le_bytes());
        out.extend_from_slice(&(self.bonds.len() as u64).to_le_bytes());
        for (account, bond) in &self.bonds {
            out.extend_from_slice(account);
            out.extend_from_slice(&bond.bytes());
        }
        out.extend_from_slice(&(self.slashed.len() as u64).to_le_bytes());
        for receipt in &self.slashed {
            out.extend_from_slice(receipt);
        }
        out
    }

    /// Strict inverse of [`Self::snapshot_bytes`].
    pub(crate) fn from_snapshot_bytes(bytes: &[u8]) -> Option<Self> {
        fn count(r: &mut Reader<'_>, width: usize) -> Option<usize> {
            let n = usize::try_from(r.u64()?).ok()?;
            (n <= r.0.len() / width).then_some(n)
        }
        let mut r = Reader(bytes);
        let burned = u128::from_le_bytes(r.take(16)?.try_into().ok()?);
        let mut bonds = BTreeMap::new();
        for _ in 0..count(&mut r, 32 + OperatorBond::LEN)? {
            let account = r.arr32()?;
            let bond = OperatorBond::from_bytes(r.take(OperatorBond::LEN)?)?;
            if bond.mldsa44_pk_hash == [0; 32]
                || !bond.model.pinnable()
                || bonds.insert(account, bond).is_some()
            {
                return None;
            }
        }
        let mut slashed = BTreeSet::new();
        for _ in 0..count(&mut r, 32)? {
            if !slashed.insert(r.arr32()?) {
                return None;
            }
        }
        r.end()?;
        Some(Self {
            bonds,
            slashed,
            burned,
        })
    }
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// The host's operator bonds.
    pub fn op_bonds(&self) -> &BondLedger {
        &self.op_bonds
    }

    /// Take one bond operation. As for a vault operation, a tag and sequence number that check
    /// are consumed whether or not the ledger then accepts the operation.
    pub fn apply_bond_op(&mut self, signed: &SignedBondOp) -> Result<BondOutcome, BondRefusal> {
        let op_bytes = signed.op.bytes().ok_or(BondRefusal::Unencodable)?;
        let message = SignedBondOp::message_of(signed.principal, signed.seq, &op_bytes);
        let actor = self.ledger_authority(signed.principal, signed.seq, &message, &signed.tag)?;
        let outcome = self.op_bonds.step(&mut self.pay_vaults, actor, &signed.op, self.anchor.now_era)?;
        self.pay_vaults.extend_head(
            b"bushel.opbond.head",
            &[&signed.principal.to_le_bytes(), &op_bytes, &outcome.bytes()],
        );
        Ok(outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{
        AnchorView, MacKeyring, MetaState, OrderingDomain, SignedVaultOp, VaultOp, principal_account, table_digest,
    };
    use dreggference_wire::col_dispute::dispute58::host::{
        MerkleTree58, build_q58_tree, build_w_mat_tree, build_y58_tree,
    };
    use dreggference_wire::col_dispute::dispute58::{
        PACKED58_SUB16_BYTES, Q_STREAM, SUB_CHUNK, addq58, eval_case_b_sub16, unpack58_sub16,
    };
    use dreggference_wire::col_dispute::{PTQ1_BLOCK_BYTES, TILE, ptq1_0_encode};
    use dreggference_wire::pq_receipt::MldsaJobKind;
    use dreggference_wire::scan_slash::host::{ScanWitness, build_opening};

    struct NoFloors;
    impl FloorChecker for NoFloors {
        fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            false
        }
        fn check_layout(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            false
        }
    }

    const ADMIN: PrincipalId = 1;
    const OPERATOR: PrincipalId = 2;
    const CHALLENGER: PrincipalId = 3;
    const MODEL_ID: u64 = 77;
    const BOND: u64 = 10_000;

    type Host = BushelHost<MacKeyring, NoFloors>;

    fn host() -> (Host, MacKeyring) {
        let mut keys = MacKeyring::new();
        for p in [ADMIN, OPERATOR, CHALLENGER] {
            keys.enroll(p, [p as u8; 32]);
        }
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [0u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut h = BushelHost::new(keys.clone(), NoFloors, meta, AnchorView { root_era: 1, now_era: 1 });
        assert!(h.bind_pay_vaults([0x5D; 32]));
        let credit = VaultOp::Credit { account: principal_account(OPERATOR), amount: BOND + 500 };
        let seq = h.pay_vaults().nonce(ADMIN);
        let message = h.signing_message( &SignedVaultOp::message_of(ADMIN, seq, &credit));
        let tag = keys.tag(ADMIN, &message).unwrap();
        h.apply_vault_op(&SignedVaultOp { principal: ADMIN, seq, op: credit, tag }).unwrap();
        (h, keys)
    }

    fn by(h: &Host, keys: &MacKeyring, principal: PrincipalId, op: BondOp) -> SignedBondOp {
        let seq = h.pay_vaults().nonce(principal);
        let message = h.signing_message(& SignedBondOp::message_of(principal, seq, &op.bytes().unwrap()));
        SignedBondOp { principal, seq, tag: keys.tag(principal, &message).unwrap(), op }
    }

    struct Lcg(u64);

    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 11
        }
    }

    /// A committed `m x k` query, a `k x n` ternary matrix, and its honest output.
    struct Instance {
        m: usize,
        k: usize,
        n: usize,
        cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
        w_mat: MerkleTree58,
        q_tree: MerkleTree58,
        q_chunks: Vec<[u8; PACKED58_SUB16_BYTES]>,
        y: Vec<u64>,
    }

    fn instance(m: usize, k: usize, n: usize) -> Instance {
        let mut rng = Lcg(0xB0D5);
        let cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> = (0..n)
            .map(|_| {
                (0..k / TILE)
                    .map(|_| {
                        let mut trits = [0i8; 128];
                        for t in trits.iter_mut() {
                            *t = (rng.next() % 3) as i8 - 1;
                        }
                        let mut block = ptq1_0_encode(&trits, 0);
                        let scale = (rng.next() % 255) as i16 - 127;
                        block[26..28].copy_from_slice(&scale.to_le_bytes());
                        block
                    })
                    .collect()
            })
            .collect();
        let half = (Q_STREAM / 2) as i64;
        let centered: Vec<i64> = (0..m * k).map(|_| (rng.next() % Q_STREAM) as i64 - half).collect();
        let (q_tree, q_chunks) = build_q58_tree(&centered, m, k).unwrap();
        let (w_mat, _) = build_w_mat_tree(&cols).unwrap();
        let steps = k / SUB_CHUNK;
        let mut y = Vec::with_capacity(m * n);
        for t in 0..m {
            for col in &cols {
                let mut acc = 0u64;
                for s in 0..steps {
                    let b = unpack58_sub16(&q_chunks[t * steps + s]).unwrap();
                    let dot = eval_case_b_sub16(&b, &col[s / 8], s % 8, ScaleMode::ColMaxNorm7Int, 0).unwrap();
                    acc = addq58(acc, dot);
                }
                y.push(acc);
            }
        }
        Instance { m, k, n, cols, w_mat, q_tree, q_chunks, y }
    }

    impl Instance {
        fn model(&self) -> ServedModel {
            ServedModel {
                model_id: MODEL_ID,
                num_layers: 1,
                dim_k: self.k as u32,
                dim_n: self.n as u32,
                scale_mode: ScaleMode::ColMaxNorm7Int as u8,
                scale_shift_s: 0,
                w_mat_root: self.w_mat.root(),
            }
        }

        /// The operator's signed receipt committing `committed`, and the claim opening cell
        /// `(t, j)` of it.
        fn claim(&self, signer: &Signer, committed: &[u64], seq: u64, t: usize, j: usize) -> ScanSlashClaim {
            let y_tree = build_y58_tree(committed).unwrap();
            let receipt = StreamReceipt {
                tab: [0u8; 32],
                worker: principal_account(OPERATOR),
                model_id: MODEL_ID,
                matrix_idx: 0,
                m_rows: self.m as u32,
                seq,
                issued_slot: 1,
                query_root: self.q_tree.root(),
                ksk_root: [0u8; 32],
                y_root: y_tree.root(),
                b_star_root: [0xB5; 32],
                fee: 0,
            };
            let witness = ScanWitness {
                m_rows: self.m as u32,
                dim_k: self.k as u32,
                dim_n: self.n as u32,
                y_tree: &y_tree,
                w_mat_tree: &self.w_mat,
                w_col: &self.cols[j],
                q_tree: &self.q_tree,
                q_chunks: &self.q_chunks,
            };
            let opening = build_opening(&witness, t as u32, j as u32, committed[t * self.n + j]).unwrap();
            ScanSlashClaim {
                operator: principal_account(OPERATOR),
                receipt,
                binding: None,
                manifest: None,
                attestation: signer.attest(&receipt.digest(sha256)),
                opening,
            }
        }
    }

    /// An operator's `ML-DSA-44` receipt key.
    struct Signer {
        pk: Vec<u8>,
        sk: dsig_mldsa::MlDsaSigningKey,
    }

    impl Signer {
        fn new(seed: u8) -> Self {
            let (pk, sk) = dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa44, &[seed; 32]);
            Self { pk, sk }
        }

        fn pk_hash(&self) -> [u8; 32] {
            sha256(&[&self.pk])
        }

        fn attest(&self, receipt_digest: &[u8; 32]) -> PqAttestation {
            let kind = MldsaJobKind::StreamReceipt;
            let sig = dsig_mldsa::ml_dsa_sign_deterministic(&self.sk, &kind.attest_message(receipt_digest), kind.ctx())
                .unwrap();
            PqAttestation { pk: self.pk.clone().try_into().unwrap(), signature: sig.try_into().unwrap() }
        }
    }

    #[test]
    fn bond_ops_roundtrip_their_encodings() {
        let inst = instance(3, 256, 128);
        let signer = Signer::new(9);
        let mut lie = inst.y.clone();
        lie[5] = addq58(lie[5], 1);
        let mut claim = inst.claim(&signer, &lie, 1, 0, 5);
        claim.binding = Some(WorkerReceiptBinding { ed448_pk: [4; 57], mldsa44_pk_hash: [5; 32] });
        claim.manifest = Some((
            ManifestEntry { matrix_idx: 3, dim_k: 128, dim_n: 128, matrix_ptq1_root: [6; 32] },
            vec![7u8; 64],
        ));
        for op in [
            BondOp::Bond { amount: 9, mldsa44_pk_hash: [1; 32], model: inst.model() },
            BondOp::RequestUnbond { amount: 4 },
            BondOp::WithdrawUnbond,
            BondOp::ScanSlash(Box::new(claim)),
        ] {
            let signed = SignedBondOp { principal: 4, seq: 2, op: op.clone(), tag: vec![1, 2, 3] };
            assert_eq!(SignedBondOp::from_bytes(&signed.to_bytes().unwrap()), Some(signed));
            assert_eq!(BondOp::from_bytes(&[&op.bytes().unwrap()[..], &[0u8][..]].concat()), None);
        }
        let bond = OperatorBond {
            bonded: 1,
            unbonding: 2,
            unbond_ready_era: 3,
            mldsa44_pk_hash: [8; 32],
            model: inst.model(),
            slashes: 4,
        };
        assert_eq!(bond.bytes().len(), OperatorBond::LEN);
        assert_eq!(OperatorBond::from_bytes(&bond.bytes()), Some(bond));
        let slashed = BondOutcome::Slashed(ScanSlashed {
            receipt_digest: [9; 32],
            fraud: ScanFraud { row_t: 1, col_j: 2, y_claimed: 3, y_actual: 4 },
            slashed: 10,
            bounty: 5,
            burned: 5,
        });
        for outcome in [
            BondOutcome::Bonded { bonded: 1 },
            BondOutcome::UnbondRequested { unbonding: 2, ready_era: 3 },
            BondOutcome::Withdrawn { amount: 4 },
            slashed,
        ] {
            assert_eq!(BondOutcome::from_bytes(&outcome.bytes()), Some(outcome));
        }
    }

    #[test]
    fn a_false_receipt_slashes_once_and_an_honest_one_never() {
        let (mut h, keys) = host();
        let inst = instance(3, 256, 128);
        let signer = Signer::new(9);
        let (operator, challenger) = (principal_account(OPERATOR), principal_account(CHALLENGER));
        let total = |h: &Host| { h.pay_vaults().total_units() + h.op_bonds().total_bonded() + h.op_bonds().burned()
        };
        let minted = total(&h);

        let bond = BondOp::Bond { amount: BOND, mldsa44_pk_hash: signer.pk_hash(), model: inst.model() };
        assert_eq!(h.apply_bond_op(&by(&h, &keys, OPERATOR, bond)), Ok(BondOutcome::Bonded { bonded: BOND }));
        assert_eq!(h.pay_vaults().balance(&operator), 500);
        // A second bond under another key is refused; the pins of a live bond do not move.
        let repin = BondOp::Bond { amount: 1, mldsa44_pk_hash: [1; 32], model: inst.model() };
        assert_eq!(h.apply_bond_op(&by(&h, &keys, OPERATOR, repin)), Err(BondRefusal::PinMismatch));

        // The honest output convicts nobody, whichever cell is opened.
        let honest = inst.claim(&signer, &inst.y, 1, 1, 7);
        let slash = |h: &mut Host, who: PrincipalId, claim: &ScanSlashClaim| {
            let signed = by(h, &keys, who, BondOp::ScanSlash(Box::new(claim.clone())));
            h.apply_bond_op(&signed)
        };
        assert_eq!(slash(&mut h, CHALLENGER, &honest), Err(BondRefusal::Scan(ScanError::MatchesHonest)));

        let mut lie = inst.y.clone();
        lie[inst.n + 7] = addq58(lie[inst.n + 7], 1);
        let claim = inst.claim(&signer, &lie, 2, 1, 7);
        // Not the operator itself, not under a key the bond does not pin, not with a signature
        // over another receipt, and not for an opening of a cell the receipt has right.
        assert_eq!(slash(&mut h, OPERATOR, &claim), Err(BondRefusal::SelfChallenge));
        let forged = ScanSlashClaim { attestation: Signer::new(10).attest(&claim.receipt_digest()), ..claim.clone() };
        assert_eq!(slash(&mut h, CHALLENGER, &forged), Err(BondRefusal::BadAttestation));
        let other = ScanSlashClaim { receipt: StreamReceipt { seq: 3, ..claim.receipt }, ..claim.clone() };
        assert_eq!(slash(&mut h, CHALLENGER, &other), Err(BondRefusal::BadAttestation));
        let right_cell = inst.claim(&signer, &lie, 2, 0, 0);
        assert_eq!(slash(&mut h, CHALLENGER, &right_cell), Err(BondRefusal::Scan(ScanError::MatchesHonest)));
        let foreign = ScanSlashClaim { receipt: StreamReceipt { model_id: MODEL_ID + 1, ..claim.receipt }, ..claim.clone() };
        assert_eq!(slash(&mut h, CHALLENGER, &foreign), Err(BondRefusal::ReceiptMismatch));
        assert_eq!(h.op_bonds().bond(&operator).unwrap().bonded, BOND, "a refused claim moves nothing");

        // Unbonding does not take units out of a slash's reach.
        let unbond = by(&h, &keys, OPERATOR, BondOp::RequestUnbond { amount: BOND });
        assert_eq!(
            h.apply_bond_op(&unbond),
            Ok(BondOutcome::UnbondRequested { unbonding: BOND, ready_era: 1 + BOND_UNBOND_ERAS })
        );
        let early = by(&h, &keys, OPERATOR, BondOp::WithdrawUnbond);
        assert_eq!(h.apply_bond_op(&early), Err(BondRefusal::UnbondWindow));

        let Ok(BondOutcome::Slashed(verdict)) = slash(&mut h, CHALLENGER, &claim) else {
            panic!("the false receipt slashes");
        };
        let (slashed, bounty, burned) = compute_slash_split(BOND, BOND_SLASH_BPS).unwrap();
        assert!(bounty > 0 && burned > 0 && slashed == bounty + burned && slashed < BOND);
        assert_eq!((verdict.slashed, verdict.bounty, verdict.burned), (slashed, bounty, burned));
        assert_eq!((verdict.fraud.row_t, verdict.fraud.col_j), (1, 7));
        assert_eq!(verdict.fraud.y_actual, inst.y[inst.n + 7]);
        assert_eq!(h.pay_vaults().balance(&challenger), bounty);
        let after = *h.op_bonds().bond(&operator).unwrap();
        assert_eq!((after.bonded, after.unbonding, after.slashes), (0, BOND - slashed, 1));
        assert!(h.op_bonds().is_slashed(&claim.receipt_digest()));
        assert_eq!(slash(&mut h, CHALLENGER, &claim), Err(BondRefusal::AlreadySlashed));
        assert_eq!(total(&h), minted, "every unit is in a balance, a vault, a bond, or burned");

        // What the slash left comes back once the clock has run, and the emptied bond is gone.
        h.set_anchor(AnchorView { root_era: 1, now_era: 1 + BOND_UNBOND_ERAS });
        let withdraw = by(&h, &keys, OPERATOR, BondOp::WithdrawUnbond);
        assert_eq!(h.apply_bond_op(&withdraw), Ok(BondOutcome::Withdrawn { amount: BOND - slashed }));
        assert!(h.op_bonds().bond(&operator).is_none());
        assert_eq!(h.pay_vaults().balance(&operator), 500 + BOND - slashed);
        assert_eq!(total(&h), minted);
    }
}
