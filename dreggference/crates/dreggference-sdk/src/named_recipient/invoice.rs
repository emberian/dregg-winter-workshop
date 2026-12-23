// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private, recipient-issued bills: a deposit in a SolanaSquared vault, or an
//! EVM note. An independent ML-DSA-44 billing key signs one in the context of
//! one scoped directory entry. A single entry can serve many payments without
//! publishing an identifier per sale.
//!
//! The billing key is the Authmesh principal the scoped entry's name resolves
//! to: the record's owner_cap_commit is its principal pin, so the payer pins
//! one value for the name, the billing key and its grants, and the same
//! principal controls updates of the entry. Authenticate the directory
//! checkpoint, era, contact and pin at enrollment. Scoped registration by
//! itself accepts a supplied owner root.
//! Keep the signature, alias, bill number and approval snapshot private. An
//! order's fill publishes the invoice: lamports, the recipient's account in
//! the vault's ledger, and who has them back if the vault is frozen first.
//! Forward funding publishes the order, including the EVM note owner.
use super::*;
use crate::{
    dreggfi_router::ChainDomain,
    oblivious_naming::{petname_confusable_skeleton, principal_pin, pinned_principal},
    vault_order::{Invoice, OrderVault, INVOICE},
};
use dregg_authmesh::PrincipalId;
use dreggference_wire::{mldsa44::mldsa44_verify, pq_receipt::PqAttestation, receipt::sha256};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};

use panzk_passkey::prf_custody::{
    compute_owner_root, seal_note_discovery, FaceIdPrfCustody, NoteDiscoveryEnvelope,
};
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};
use zeroize::Zeroizing;

type Hash = [u8; 32];
const MAGIC: &[u8; 8] = b"DRGNAM03";
/// The invoice that the order names and its fill publishes, then the bill's number, which stays between payer and recipient.
const WIRE: usize = INVOICE + 32;
const MAX_ALIAS: usize = 256;
const HEADER: usize = 8 + 1568 + 32 * 6 + 50 + 8 * 3;
/// ML-DSA-44 context, separate from receipts, orders and spending authority.
pub const INVOICE_CONTEXT: &[u8] = b"dreggference/named-vault-invoice/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvoiceError {
    Contact(ContactError),
    InvalidInvoice,
    WrongIssuer,
    BadSignature,
    BadEnvelope,
    ApprovalMismatch,
    InvalidSnapshot,
}
impl std::fmt::Display for InvoiceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "invoice refused ({self:?})")
    }
}
impl std::error::Error for InvoiceError {}

/// Recipient-side input to an external ML-DSA-44 signer. The name key
/// must be for a pairwise scoped-secret contact. Never send its salt.
#[derive(Clone, Copy)]
pub struct InvoiceBinding {
    pub directory_scope: Hash,
    pub name_key: [u8; 50],
    pub dir_id: Hash,
    pub record_seq: u64,
    pub lease_era: u64,
}

impl InvoiceBinding {
    /// Sign this digest under INVOICE_CONTEXT after local issuance.
    pub fn message(&self, invoice: &[u8; WIRE]) -> Hash {
        self.digest(INVOICE_CONTEXT, invoice)
    }

    fn digest(&self, context: &[u8], invoice: &[u8]) -> Hash {
        sha256(&[
            context,
            &self.directory_scope,
            &self.name_key,
            &self.dir_id,
            &self.record_seq.to_le_bytes(),
            &self.lease_era.to_le_bytes(),
            &HostKeccak256.keccak256(invoice),
        ])
    }
}

/// What a recipient asks to be paid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bill {
    pub amount: u64,
    /// The recipient's account in the vault's ledger.
    pub to: [u8; 50],
    /// The recipient's Solana address, which has the lamports back from a
    /// vault frozen before a batch took them in.
    pub back: Hash,
    /// A fresh number for every payment asked for, and the same one when a
    /// bill is sent again: the payer pays a bill once ([`Reviewed::id`]).
    pub number: Hash,
}

impl Bill {
    fn encode(&self, vault: &OrderVault) -> [u8; WIRE] {
        let mut raw = [0; WIRE];
        raw[..INVOICE].copy_from_slice(
            &Invoice {
                scope: vault.scope(),
                amount: self.amount,
                to: self.to,
                back: self.back,
            }
            .encode(),
        );
        raw[INVOICE..].copy_from_slice(&self.number);
        raw
    }

    fn decode(raw: &[u8; WIRE]) -> Option<(Hash, Self)> {
        let i = Invoice::decode(raw.first_chunk()?)?;
        Some((
            i.scope,
            Self {
                amount: i.amount,
                to: i.to,
                back: i.back,
                number: *raw.last_chunk()?,
            },
        ))
    }
}

/// An independent billing signer. It needs no spending or viewing secrets.
/// Keep the random 32-byte seed private and separate from the wallet PRF.
pub struct InvoiceIssuer {
    pk: [u8; dreggference_wire::mldsa44::MLDSA44_PK_LEN],
    sk: MlDsaSigningKey,
}

impl InvoiceIssuer {
    pub fn from_seed(seed: &Hash) -> Self {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, seed);
        Self {
            pk: pk.try_into().expect("ML-DSA-44 key"),
            sk,
        }
    }

    /// The principal pin to register as the scoped record's owner_cap_commit
    /// and to give the payer at enrollment.
    pub fn authority(&self) -> Hash {
        principal_pin(&self.pk)
    }

    /// The Authmesh principal of the billing key.
    pub fn principal(&self) -> PrincipalId {
        pinned_principal(&self.authority())
    }

    pub fn verifying_key(&self) -> &[u8; dreggference_wire::mldsa44::MLDSA44_PK_LEN] {
        &self.pk
    }

    /// Bill for a deposit of `vault`. Only the recipient can say whose account
    /// `to` is, and that `back` is an address of its own.
    pub fn attest(
        &self,
        binding: InvoiceBinding,
        recipient: &WalletPublicDescriptor,
        vault: OrderVault,
        bill: &Bill,
    ) -> Result<IncomingInvoice, InvoiceError> {
        if recipient.verify().is_err() || recipient.dir_id != binding.dir_id {
            return Err(InvoiceError::Contact(ContactError::WrongKey));
        }
        let raw = bill.encode(&vault);
        validate(&raw, &vault, bill.amount)?;
        Ok(IncomingInvoice {
            invoice: raw,
            attestation: self.sign(binding, INVOICE_CONTEXT, &raw),
        })
    }

    fn sign(&self, binding: InvoiceBinding, context: &[u8], raw: &[u8]) -> PqAttestation {
        let signature = ml_dsa_sign_deterministic(&self.sk, &binding.digest(context, raw), context)
            .expect("fixed, short ML-DSA context");
        PqAttestation {
            pk: self.pk,
            signature: signature.try_into().expect("ML-DSA-44 signature"),
        }
    }
}

pub type IncomingInvoice = SignedInvoice<WIRE>;

/// Untrusted until reviewed against the enrolled identity. Anyone can
/// encrypt to a public descriptor. The envelope carries no contact label,
/// name key, directory slot or local approval identifier.
pub struct SignedInvoice<const N: usize> {
    pub invoice: [u8; N],
    pub attestation: PqAttestation,
}

impl<const N: usize> SignedInvoice<N> {
    const TAG: &[u8; 8] = b"DRGBIL01";
    const END: usize = 8 + N;
    const LEN: usize = Self::END + PqAttestation::LEN;

    /// Use a fresh payer return address to avoid a stable transport ID.
    pub fn seal(&self, payer: &WalletPublicDescriptor) -> Result<Vec<u8>, InvoiceError> {
        payer.verify().map_err(|_| InvoiceError::BadEnvelope)?;
        let mut buf = Zeroizing::new(vec![0; Self::LEN]);
        buf[..8].copy_from_slice(Self::TAG);
        buf[8..Self::END].copy_from_slice(&self.invoice);
        self.attestation.write(&mut buf[Self::END..]);
        seal_note_discovery(&payer.ek_1024, &payer.dir_id, &buf)
            .and_then(|e| e.encode())
            .map_err(|_| InvoiceError::BadEnvelope)
    }

    /// The same PRF unlock can reopen the retained encrypted reply offline.
    /// Reopening does not authorize another payment.
    pub fn open(payer: &FaceIdPrfCustody, wire: &[u8]) -> Result<Self, InvoiceError> {
        use InvoiceError::BadEnvelope;
        let buf = NoteDiscoveryEnvelope::decode(wire)
            .and_then(|e| payer.open_note_discovery(&e))
            .map_err(|_| BadEnvelope)?;
        if buf.len() != Self::LEN || !buf.starts_with(Self::TAG) {
            return Err(BadEnvelope);
        }
        Ok(Self {
            invoice: buf[8..Self::END].try_into().unwrap(),
            attestation: PqAttestation::read(&buf[Self::END..]).ok_or(BadEnvelope)?,
        })
    }
}

#[derive(Clone, Copy)]
pub struct InvoiceRequest<'a> {
    pub contact: ContactPin<'a>,
    pub issuer: Hash,
    pub vault: OrderVault,
    pub amount: u64,
}

/// Local review only. No spend, route or delegation is authorized here.
pub type InvoiceReview = Reviewed<OrderVault, WIRE>;
pub type ApprovedInvoice = Approved<OrderVault, WIRE>;

pub struct Reviewed<V, const N: usize> {
    magic: &'static [u8; 8],
    binding: InvoiceBinding,
    alias: String,
    descriptor: WalletPublicDescriptor,
    issuer: Hash,
    epoch: u64,
    checkpoint: Hash,
    vault: V,
    raw: [u8; N],
}

/// Immutable destination for the intent book. Approval authenticates the
/// destination only. The wallet must separately authorize price and route,
/// and reserve the output commitment to prevent duplicate funding.
pub struct Approved<V, const N: usize>(Reviewed<V, N>);

impl<V, const N: usize> std::ops::Deref for Approved<V, N> {
    type Target = Reviewed<V, N>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl UnifiedAddressResolver {
    /// A missing or withheld answer fails closed. An unverified invoice
    /// cannot advance the saved contact's epoch or sequence cursor.
    pub fn review_invoice(
        book: &mut PetnameBook,
        request: InvoiceRequest<'_>,
        mode: &NamingScopeMode,
        current_era: u64,
        pir: OnlinePirResolution<'_>,
        invoice: &[u8],
        signature: &PqAttestation,
    ) -> Result<InvoiceReview, InvoiceError> {
        Self::review_signed(
            book,
            request.contact,
            request.issuer,
            mode,
            current_era,
            pir,
            invoice,
            signature,
            request.vault,
            MAGIC,
            INVOICE_CONTEXT,
            |raw, _| validate(raw, &request.vault, request.amount),
        )
    }

    fn review_signed<V, const N: usize>(
        book: &mut PetnameBook,
        contact: ContactPin<'_>,
        issuer: Hash,
        mode: &NamingScopeMode,
        current_era: u64,
        pir: OnlinePirResolution<'_>,
        invoice: &[u8],
        signature: &PqAttestation,
        vault: V,
        magic: &'static [u8; 8],
        context: &[u8],
        check: impl FnOnce(&[u8; N], &Hash) -> Result<(), InvoiceError>,
    ) -> Result<Reviewed<V, N>, InvoiceError> {
        use InvoiceError::*;
        if !matches!(mode, NamingScopeMode::ScopedSecret { secret_salt, .. } if *secret_salt != [0;32])
            || contact.petname.len() > MAX_ALIAS
        {
            return Err(Contact(ContactError::WrongName));
        }
        if issuer != principal_pin(&signature.pk) {
            return Err(WrongIssuer);
        }
        let raw: [u8; N] = invoice.try_into().map_err(|_| InvalidInvoice)?;
        let root = *pir.trusted_root;
        if root != pir.mirror.directory_root {
            return Err(Contact(ContactError::LookupFailed));
        }
        let mut staged = book.clone();
        let (descriptor, resolved) =
            Self::resolve_pinned_record(&mut staged, contact, mode, current_era, pir)
                .map_err(Contact)?;
        if resolved.principal(&signature.pk).is_none() {
            return Err(WrongIssuer);
        }
        let review = Reviewed {
            magic,
            binding: InvoiceBinding {
                directory_scope: root.directory_scope,
                name_key: resolved.name_key,
                dir_id: descriptor.dir_id,
                record_seq: resolved.record.record_seq,
                lease_era: resolved.record.lease_era,
            },
            descriptor,
            issuer,
            alias: contact.petname.to_owned(),
            epoch: root.epoch,
            checkpoint: root.root_digest,
            vault,
            raw,
        };
        check(&raw, &review.descriptor.owner_root)?;
        if !mldsa44_verify(
            &signature.pk,
            &review.binding.digest(context, &raw),
            context,
            &signature.signature,
        ) {
            return Err(BadSignature);
        }
        *book = staged;
        Ok(review)
    }
}

fn validate(raw: &[u8; WIRE], vault: &OrderVault, amount: u64) -> Result<(), InvoiceError> {
    Bill::decode(raw)
        .filter(|(scope, b)| {
            *scope == vault.scope()
                && b.amount == amount
                && amount != 0
                && b.to[..32] != [0; 32]
                && b.back != [0; 32]
                && b.number != [0; 32]
        })
        .map(drop)
        .ok_or(InvoiceError::InvalidInvoice)
}

impl<V, const N: usize> Reviewed<V, N> {
    pub fn petname(&self) -> &str {
        &self.alias
    }
    pub fn descriptor(&self) -> &WalletPublicDescriptor {
        &self.descriptor
    }
    pub fn binding(&self) -> InvoiceBinding {
        self.binding
    }
    pub fn issuer(&self) -> Hash {
        self.issuer
    }
}

impl InvoiceReview {
    pub fn domain(&self) -> ChainDomain {
        ChainDomain::Solana {
            cluster_genesis: self.vault.genesis,
            program_id: self.vault.program.to_bytes(),
            pool_id: self.vault.vault.to_bytes(),
        }
    }
    pub fn vault(&self) -> OrderVault {
        self.vault
    }
    /// Native SOL.
    pub fn asset(&self) -> Hash {
        [0; 32]
    }
    pub fn bill(&self) -> Bill {
        Bill::decode(&self.raw).expect("checked at review").1
    }
    pub fn amount(&self) -> u64 {
        self.bill().amount
    }
    /// What a solver needs to fill the order.
    pub fn invoice(&self) -> &[u8; INVOICE] {
        self.raw.first_chunk().unwrap()
    }
    /// What the order's terms name the invoice by.
    pub fn invoice_pin(&self) -> Hash {
        HostKeccak256.keccak256(self.invoice())
    }
    /// The bill: the payment book pays it once. Two bills of one amount to one
    /// account have one invoice, and differ in their numbers. Never on chain.
    pub fn id(&self) -> Hash {
        sha256(&[b"DRG/BILL/v1", &self.raw])
    }
}

impl<V, const N: usize> Reviewed<V, N> {
    fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(HEADER + N + self.alias.len());
        bytes.extend_from_slice(self.magic);
        bytes.extend_from_slice(&self.raw);
        bytes.extend_from_slice(&self.descriptor.ek_1024);
        for word in [
            self.descriptor.pk_prf,
            self.descriptor.guardian_policy_root,
            self.binding.dir_id,
            self.binding.directory_scope,
            self.issuer,
            self.checkpoint,
        ] {
            bytes.extend_from_slice(&word);
        }
        bytes.extend_from_slice(&self.binding.name_key);
        for n in [self.binding.record_seq, self.binding.lease_era, self.epoch] {
            bytes.extend_from_slice(&n.to_le_bytes());
        }
        bytes.extend_from_slice(self.alias.as_bytes());
        bytes
    }

    /// Local confirmation token. Includes exact alias, checkpoint and
    /// delivery keys as well as the full invoice. Never put it on chain.
    pub fn pin(&self) -> Hash {
        sha256(&[&self.encode()])
    }

    /// Compare against the pin returned by the wallet's confirmation UI.
    pub fn approve(
        self,
        approved_pin: Hash,
        current_era: u64,
    ) -> Result<Approved<V, N>, InvoiceError> {
        if self.binding.lease_era <= current_era {
            return Err(InvoiceError::Contact(ContactError::Expired));
        }
        if self.pin() != approved_pin {
            return Err(InvoiceError::ApprovalMismatch);
        }
        Ok(Approved(self))
    }
}

impl ApprovedInvoice {
    /// Resume an existing intent from its approved destination, even after
    /// alias rotation or directory downtime. Never accept a pin supplied
    /// alongside untrusted bytes. This does not renew a lease or approve a
    /// new payment. Check the action's deadline and progress separately.
    pub fn restore(
        vault: OrderVault,
        bytes: &[u8],
        approved_pin: Hash,
    ) -> Result<Self, InvoiceError> {
        let result = Self::decode(vault, MAGIC, bytes, approved_pin)?;
        let (_, bill) = Bill::decode(&result.raw).ok_or(InvoiceError::InvalidSnapshot)?;
        validate(&result.raw, &vault, bill.amount)?;
        Ok(result)
    }
}

impl<V, const N: usize> Approved<V, N> {
    pub const MAX_SNAPSHOT_LEN: usize = HEADER + N + MAX_ALIAS;

    /// Private storage. Keep the independently authenticated approval pin
    /// with the intent, and persist the advanced PetnameBook separately.
    pub fn snapshot(&self) -> Vec<u8> {
        self.encode()
    }

    fn decode(
        vault: V,
        magic: &'static [u8; 8],
        bytes: &[u8],
        approved_pin: Hash,
    ) -> Result<Self, InvoiceError> {
        use InvoiceError::InvalidSnapshot;
        if !(HEADER + N + 1..=Self::MAX_SNAPSHOT_LEN).contains(&bytes.len())
            || !bytes.starts_with(magic)
            || sha256(&[bytes]) != approved_pin
        {
            return Err(InvalidSnapshot);
        }
        fn take<const N: usize>(buf: &mut &[u8]) -> Result<[u8; N], InvoiceError> {
            let (value, rest) = buf.split_first_chunk::<N>().ok_or(InvalidSnapshot)?;
            *buf = rest;
            Ok(*value)
        }
        let mut buf = &bytes[magic.len()..];
        let raw: [u8; N] = take(&mut buf)?;
        let ek_1024 = take(&mut buf)?;
        let pk_prf = take(&mut buf)?;
        let guardian_policy_root = take(&mut buf)?;
        let descriptor = WalletPublicDescriptor {
            owner_root: compute_owner_root(&pk_prf, &guardian_policy_root),
            ek_1024,
            pk_prf,
            guardian_policy_root,
            dir_id: take(&mut buf)?,
        };
        descriptor.verify().map_err(|_| InvalidSnapshot)?;
        let directory_scope = take(&mut buf)?;
        let issuer = take(&mut buf)?;
        let checkpoint = take(&mut buf)?;
        let binding = InvoiceBinding {
            directory_scope,
            dir_id: descriptor.dir_id,
            name_key: take(&mut buf)?,
            record_seq: u64::from_le_bytes(take(&mut buf)?),
            lease_era: u64::from_le_bytes(take(&mut buf)?),
        };
        let epoch = u64::from_le_bytes(take(&mut buf)?);
        let alias = std::str::from_utf8(buf).map_err(|_| InvalidSnapshot)?;
        petname_confusable_skeleton(alias).map_err(|_| InvalidSnapshot)?;
        let review = Reviewed {
            magic,
            binding,
            alias: alias.to_owned(),
            descriptor,
            issuer,
            epoch,
            checkpoint,
            vault,
            raw,
        };
        Ok(Self(review))
    }
}

#[path = "eth.rs"]
mod eth;
pub use eth::*;
