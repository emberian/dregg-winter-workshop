// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private billing signature for a public ETH → SOL deposit to a memo-bound note box.
//!
//! Enroll the name key and ML-DSA principal independently. Agree on a fresh nullifier for
//! each bill and keep it across retries. The payer verifies the request before funding.
//! Only the ordinary Plan goes to the escrow and solver. The solver must authenticate
//! funding and the gate's admitted root on the specified chain independently.
//!
//! A vault fill and its record go together. Whoever has the opening and discovery record
//! can land the note after the deposit arrives. See Lean Dreggference.NamedCrosschainInvoice.

use super::evm_onboarding::{Plan, memo_digest};
use super::note_box::NoteBox;
use super::shielded_note::{Hash, NoteRecord, note_asset, pay_to};
use super::step::{LIMIT, Root};
use super::NATIVE;
use dark_pouw::stream_reinspire::BsgsPrestagedMasks;
use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};
use dsig_realcrypto::mlkem1024::DK_BYTES;
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{self, FILLED, Invoice, MAGIC, escrow};
use oblivious_naming::{
    DirectoryRoot, EpochPirClient, EpochPirMirror, NamingScopeMode, ObliviousLookupResult,
    PaymentAddress, PrincipalPin, principal_pin,
};
use solana_address::Address;

const CONTEXT: &[u8] = b"solana-squared/named-crosschain-invoice/v1";
type EvmAddress = [u8; 20];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Request,
    Signature,
    Directory,
    Recipient,
    Expired,
    Funding,
    Cost,
    Spread,
    Outcome,
    Path,
}

/// Deployments approved by the payer. The escrow uses CrosschainDeploy.originOf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub src_chain_id: u64,
    pub escrow: EvmAddress,
    pub gate: EvmAddress,
    pub program: Hash,
    pub genesis: Hash,
    pub vault: Hash,
    pub notes: Root,
}

impl Route {
    fn origin(&self) -> Hash {
        H.keccak256_slices(&[b"DRGXC/ORIGIN/v1", &[0; 24], &self.src_chain_id.to_be_bytes(), &[0; 12], &self.gate])
    }

    fn token_origin(&self, token: EvmAddress) -> Hash {
        H.keccak256_slices(&[b"DRGXC/TOKEN/v1", &[0; 24], &self.src_chain_id.to_be_bytes(), &self.escrow, &self.gate, &token])
    }

    fn scope(&self) -> Hash {
        vault_order::scope(&H, &self.program, &self.genesis, &self.vault)
    }

    fn outcome_address(&self, id: &Hash) -> Hash {
        Address::find_program_address(&[MAGIC, id], &Address::from(self.program)).0.to_bytes()
    }
}

/// Payer-approved fields. The directory name, pin and sequence stay off chain.
/// amount is in wei or token base units. lamports is the net note value, fee the additional landing fee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    pub name_key: [u8; 50],
    pub principal_pin: PrincipalPin,
    pub min_record_seq: u64,
    pub route: Route,
    /// Zero for OrderEscrow, the immutable asset address for TokenOrderEscrow.
    pub token: EvmAddress,
    pub amount: u128,
    pub maker: EvmAddress,
    pub lamports: u64,
    pub fee: u64,
    /// Who receives a queued deposit if the Solana vault freezes.
    pub back: Hash,
    pub expiry: u64,
    pub nullifier: Hash,
}

/// Untrusted until compiled. The recipient issues the note and its regular discovery
/// record together. A signature over a commitment alone cannot attest decryptability.
#[derive(Clone)]
pub struct NamedCrosschainInvoice {
    pub request: Request,
    pub note: DrgPool5Note,
    pub record: NoteRecord,
    /// Digest of the entire diversified address, including the payment index.
    pub address_digest: Hash,
    pub public_key: [u8; MLDSA44_PK_LEN],
    pub signature: [u8; MLDSA44_SIG_LEN],
}

/// A reviewed plan. Keep the original note and record for the permissionless LandNote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompiledInvoice {
    plan: Plan,
    route: Route,
    note_box: NoteBox,
}

impl CompiledInvoice {
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    pub fn note_box(&self) -> &NoteBox {
        &self.note_box
    }

    pub fn route(&self) -> &Route {
        &self.route
    }
}

impl NamedCrosschainInvoice {
    /// The billing key's independently enrolled Authmesh pin. Keep the seed separate
    /// from viewing and spending keys.
    pub fn principal_pin(seed: &Hash) -> PrincipalPin {
        let (pk, _) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, seed);
        principal_pin(&pk)
    }

    /// Recipient side. Use its own payment address and fresh private coins for each bill.
    pub fn issue(request: Request, recipient: &PaymentAddress, seed: &Hash, coins: &Hash) -> Result<Self, Refused> {
        if request.token != [0; 20] { return Err(Refused::Request); }
        Self::sign(request, recipient, seed, coins)
    }

    /// Request an exact-transfer token on the companion escrow. Approve
    /// this escrow for the requested base units and send fund with no ETH.
    pub fn issue_token(request: Request, recipient: &PaymentAddress, seed: &Hash, coins: &Hash) -> Result<Self, Refused> {
        if request.token == [0; 20] { return Err(Refused::Request); }
        Self::sign(request, recipient, seed, coins)
    }

    fn sign(request: Request, recipient: &PaymentAddress, seed: &Hash, coins: &Hash) -> Result<Self, Refused> {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, seed);
        if principal_pin(&pk) != request.principal_pin {
            return Err(Refused::Signature);
        }
        let (note, record) = pay_to(recipient, NATIVE, request.lamports, coins).map_err(|_| Refused::Recipient)?;
        let mut bill = Self {
            request, note, record, address_digest: H.keccak256(&recipient.0),
            public_key: pk.try_into().map_err(|_| Refused::Signature)?,
            signature: [0; MLDSA44_SIG_LEN],
        };
        let (_, message) = bill.signing_input()?;
        bill.signature = ml_dsa_sign_deterministic(&sk, &message, CONTEXT)
            .and_then(|s| s.try_into().ok()).ok_or(Refused::Signature)?;
        Ok(bill)
    }

    /// One encoding on both sides. The typed digest includes chain, contract, maker,
    /// amount, expiry, note, memo, invoice pin and the complete order id.
    fn signing_input(&self) -> Result<(CompiledInvoice, Hash), Refused> {
        let r = &self.request;
        let route = r.route;
        if !matches!(route.src_chain_id, 1 | 8453 | 4663)
            || route.escrow == [0; 20] || route.gate == [0; 20] || route.escrow == route.gate
            || route.program == [0; 32] || route.genesis == [0; 32] || route.vault == [0; 32]
            || route.notes == [0; 4] || r.name_key == [0; 50] || r.name_key == [0xff; 50]
            || r.expiry > u32::MAX.into()
        {
            return Err(Refused::Request);
        }
        if self.note.asset_id != note_asset(NATIVE) || !self.note.is_standard() || self.note.amount != r.lamports {
            return Err(Refused::Recipient);
        }
        let memo = memo_digest(&self.record.kem[..], &self.record.body);
        let plan = Plan {
            origin: if r.token == [0; 20] { route.origin() } else { route.token_origin(r.token) }, maker: r.maker, wei: r.amount, expiry: r.expiry, nullifier: r.nullifier,
            invoice: Invoice { scope: route.scope(), amount: 0, to: [0; 50], back: r.back },
            note: self.note.commitment(), memo,
        };
        let (plan, note_box) = plan.for_box(route.notes, r.lamports, r.fee).ok_or(Refused::Request)?;
        if plan.invoice.amount >= LIMIT || memo == [0; 32] || !note_box.accepts_record(Some(&self.record)) {
            return Err(Refused::Recipient);
        }
        let order = plan.typed_digest(route.src_chain_id, &route.escrow).map_err(|_| Refused::Request)?;
        let message = H.keccak256_slices(&[
            CONTEXT, &r.name_key, &r.principal_pin, &r.min_record_seq.to_le_bytes(), &r.token, &self.address_digest, &order,
        ]);
        Ok((CompiledInvoice { plan, route, note_box }, message))
    }

    /// Signed-only path. Supply the wallet's own approved request, never the one
    /// copied out of an incoming invoice. This checks no directory freshness.
    pub fn compile(&self, expected: &Request, now: u64) -> Result<CompiledInvoice, Refused> {
        if &self.request != expected || principal_pin(&self.public_key) != expected.principal_pin {
            return Err(Refused::Request);
        }
        if now >= expected.expiry {
            return Err(Refused::Expired);
        }
        let (compiled, message) = self.signing_input()?;
        if !mldsa44_verify(&self.public_key, &message, CONTEXT, &self.signature) {
            return Err(Refused::Signature);
        }
        Ok(compiled)
    }

    /// Also open the live name against a trusted checkpoint. Both gap and record
    /// paths are checked inside lookup_mode. A publicly constructible lookup result
    /// alone cannot establish inclusion. Keep the returned sequence as a floor.
    pub fn compile_with_directory(
        &self, expected: &Request, now: u64, lookup: DirectoryLookup<'_>,
    ) -> Result<(CompiledInvoice, u64), Refused> {
        let compiled = self.compile(expected, now)?;
        let DirectoryLookup { client, mirror, gap, records, checkpoint, mode, reader, owner, era } = lookup;
        if mode.derive_name_key().map_err(|_| Refused::Directory)? != expected.name_key {
            return Err(Refused::Directory);
        }
        let ObliviousLookupResult::Found(found) = client.lookup_mode(mirror, gap, records, checkpoint, mode, reader)
            .map_err(|_| Refused::Directory)? else { return Err(Refused::Directory) };
        let record = &found.record;
        // A global handle's owner_cap_commit is its guardian root. The independently
        // pinned billing key is still mandatory, as is the owner's payment endpoint.
        if found.owner_auth_root != owner || record.record_seq < expected.min_record_seq
            || record.lease_era <= era || (found.namespace.names_a_principal() && found.principal(&self.public_key).is_none())
        {
            return Err(Refused::Directory);
        }
        if record.payment_address().is_none_or(|a| a.owner_root() != self.note.owner_root || H.keccak256(&a.0) != self.address_digest) {
            return Err(Refused::Recipient);
        }
        Ok((compiled, record.record_seq))
    }
}

/// Use GlobalHandle for @handle, ScopedPublic with the enrolled organization root
/// and label "pay" for @org/pay. The wallet authenticates checkpoint, era and owner.
pub struct DirectoryLookup<'a> {
    pub client: &'a mut EpochPirClient,
    pub mirror: &'a EpochPirMirror,
    pub gap: &'a BsgsPrestagedMasks,
    pub records: &'a BsgsPrestagedMasks,
    pub checkpoint: &'a DirectoryRoot,
    pub mode: &'a NamingScopeMode,
    pub reader: Option<&'a [u8; DK_BYTES]>,
    pub owner: Hash,
    pub era: u64,
}

/// Final escrow read for exactly one order, from the solver's trusted chain client.
/// The solver must also check that the vault is live and the order still unfilled.
#[derive(Clone, Copy)]
pub struct Funding {
    pub chain: u64,
    pub escrow: EvmAddress,
    pub order_id: Hash,
    pub word: Hash,
}

#[derive(Clone, Copy)]
pub struct Costs {
    /// Aggregate gas for all calls charged to the solver, including settlement.
    pub gas: u64,
    pub wei_per_gas: u128,
    /// Other source costs, including any L1 data fee.
    pub extra_wei: u128,
    /// Solana transaction fees and rent at risk, excluding the deposit itself.
    pub extra_lamports: u64,
}

/// Local limits and conversion price. Never use a price supplied by a counterparty.
#[derive(Clone, Copy)]
pub struct SolverQuoteValidator {
    pub route: Route,
    pub payer: Hash,
    pub payee: EvmAddress,
    pub wei_per_sol: u128,
    pub max_landing_fee: u64,
    pub max_debit_lamports: u64,
    pub max_gas: u64,
    pub max_fees_wei: u128,
    pub min_spread_wei: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedFill {
    plan: Plan,
    route: Route,
    payer: Hash,
    payee: EvmAddress,
    pub debit_lamports: u64,
    pub fees_wei: u128,
    pub net_spread_wei: u128,
}

impl SolverQuoteValidator {
    /// The public order, note opening and record suffice. The solver needs no name or
    /// billing signature. The landing fee is already in the vault's deposit.
    pub fn validate(
        &self, plan: &Plan, note: &DrgPool5Note, record: &NoteRecord, funding: Funding, costs: Costs, now: u64,
    ) -> Result<ValidatedFill, Refused> {
        self.validate_origin(self.route.origin(), plan, note, record, funding, costs, now)
    }

    /// TokenOrderEscrow binds the asset and contract into its own order
    /// domain. All price, fee and spread inputs are in token base units.
    pub fn validate_token(
        &self, token: EvmAddress, plan: &Plan, note: &DrgPool5Note, record: &NoteRecord, funding: Funding, costs: Costs, now: u64,
    ) -> Result<ValidatedFill, Refused> {
        if token == [0; 20] {
            return Err(Refused::Funding);
        }
        let origin = self.route.token_origin(token);
        self.validate_origin(origin, plan, note, record, funding, costs, now)
    }

    fn validate_origin(
        &self, origin: Hash, plan: &Plan, note: &DrgPool5Note, record: &NoteRecord, funding: Funding, costs: Costs, now: u64,
    ) -> Result<ValidatedFill, Refused> {
        let id = plan.id().map_err(|_| Refused::Request)?;
        let mut funded = [0; 32];
        funded[31] = 1;
        if funding.chain != self.route.src_chain_id || funding.escrow != self.route.escrow
            || funding.order_id != id || funding.word != funded || self.payer == [0; 32] || self.payee == [0; 20]
            || plan.origin != origin || plan.invoice.scope != self.route.scope()
        {
            return Err(Refused::Funding);
        }
        if now > plan.expiry {
            return Err(Refused::Expired);
        }
        let fee = plan.invoice.amount.checked_sub(note.amount).ok_or(Refused::Recipient)?;
        let b = plan.is_for_box(self.route.notes, fee).ok_or(Refused::Recipient)?;
        if plan.memo == [0; 32] || !b.accepts_record(Some(record)) || note.commitment() != b.note
            || note.asset_id != note_asset(NATIVE) || !note.is_standard()
        {
            return Err(Refused::Recipient);
        }
        let debit = plan.invoice.amount.checked_add(costs.extra_lamports).ok_or(Refused::Cost)?;
        let fees = costs.wei_per_gas.checked_mul(costs.gas.into())
            .and_then(|gas| gas.checked_add(costs.extra_wei)).ok_or(Refused::Cost)?;
        if fee > self.max_landing_fee || plan.invoice.amount >= LIMIT || debit > self.max_debit_lamports
            || costs.gas > self.max_gas || fees > self.max_fees_wei || self.wei_per_sol == 0
        {
            return Err(Refused::Cost);
        }
        // Round the solver's SOL cost up to a whole wei.
        let sol = self.wei_per_sol.checked_mul(debit.into()).ok_or(Refused::Cost)?.div_ceil(1_000_000_000);
        let spread = plan.wei.checked_sub(sol).and_then(|w| w.checked_sub(fees))
            .filter(|&w| w >= self.min_spread_wei).ok_or(Refused::Spread)?;
        Ok(ValidatedFill {
            plan: *plan, route: self.route, payer: self.payer, payee: self.payee,
            debit_lamports: debit, fees_wei: fees, net_spread_wei: spread,
        })
    }
}

/// A depth-16 opening under an independently authenticated, already admitted
/// WhirOrderGate root. The u16 index excludes paths with ignored high bits.
#[derive(Clone, Copy)]
pub struct RecordPath {
    pub index: u16,
    pub siblings: [Hash; 16],
}

impl RecordPath {
    pub fn root(&self, mut leaf: Hash) -> Hash {
        for (level, sibling) in self.siblings.iter().enumerate() {
            leaf = if (self.index >> level) & 1 == 0 {
                H.keccak256_slices(&[&leaf, sibling])
            } else {
                H.keccak256_slices(&[sibling, &leaf])
            };
        }
        leaf
    }
}

/// Send prove_leaf to the gate, then settle to the escrow, both with zero value.
/// Root admission and its WHIR proof are upstream of this opening.
#[derive(Debug, PartialEq, Eq)]
pub struct WhirOrderGateFillWitness {
    pub prove_leaf: [u8; 100 + 32 * 16],
    pub settle: [u8; escrow::SETTLE_CALL],
}

impl ValidatedFill {
    /// Data of the vault instruction. A competing fill can still win the record.
    pub fn fill_data(&self) -> Vec<u8> {
        let terms = self.plan.terms().expect("validated terms");
        [&[vault_order::FILL][..], &self.route.genesis, &terms, &self.plan.invoice.encode(), &self.payee].concat()
    }

    /// Recheck the final record, including its owner, PDA, payee and time. An
    /// expiry or a competing solver's receipt cannot justify this solver's payout.
    pub fn witness(
        &self, address: Hash, owner: Hash, data: &[u8], admitted_root: Hash, path: &RecordPath,
    ) -> Result<WhirOrderGateFillWitness, Refused> {
        let outcome = self.plan.record(&self.route.program, &owner, data).map_err(|_| Refused::Outcome)?;
        if outcome.kind != FILLED || outcome.payee != self.payee || outcome.payer != self.payer
            || address != self.route.outcome_address(&outcome.intent_id)
        {
            return Err(Refused::Outcome);
        }
        let settle = escrow::settle(&self.plan.terms().expect("validated terms"),
            &self.route.program, &self.route.genesis, &address, &outcome);
        let leaf = H.keccak256(&settle[escrow::FUND_CALL..]);
        if leaf == [0; 32] || admitted_root == [0; 32] || path.root(leaf) != admitted_root {
            return Err(Refused::Path);
        }
        let mut prove_leaf = [0; 100 + 32 * 16];
        prove_leaf[..4].copy_from_slice(&[0x88, 0xf9, 0x87, 0x98]);
        prove_leaf[4..36].copy_from_slice(&admitted_root);
        prove_leaf[36..68].copy_from_slice(&leaf);
        prove_leaf[98..100].copy_from_slice(&path.index.to_be_bytes());
        prove_leaf[100..].copy_from_slice(path.siblings.as_flattened());
        Ok(WhirOrderGateFillWitness { prove_leaf, settle })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::shielded_amm::{Opening, Shielded, ShieldedKey};
    use dark_pouw::{stream_reinspire::BsgsSubringConfig, xof::SeedSource};
    use dregg_onion::hornet::AffineSurbMode;
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_field::rng::XofRng;
    use dsig_realcrypto::{mlkem1024::MlKem1024DecapsKey, mlkem_diversified::Wallet};
    use dsig_slab::micro_voleith::MicroVoleithProfile;
    use dsig_solana_wire::vault_order::{EXPIRED, Outcome};
    use oblivious_naming::{
        ACTION_REGISTER, ACTION_UPDATE, NamingRecord, ObliviousDirectory, SealedNamingRecord, Solana2Endpoints,
        ZeroRevealProofBackend, ZeroRevealTx, ZeroRevealWitnessInput, derive_owner_auth_root,
        prove_zero_reveal_action_with_rng,
    };
    use zeroize::Zeroizing;

    const BILLING: Hash = [1; 32];
    const SK: Hash = [2; 32];
    const NOW: u64 = 1_800_000_000;

    fn recipient() -> (Wallet, PaymentAddress) {
        let wallet = Wallet::from_seed(&[3; 32], &pool5_pk_prf(&SK));
        let address = wallet.address(&wallet.index(&[4; 8]));
        (wallet, address)
    }

    fn request() -> Request {
        Request {
            name_key: NamingScopeMode::GlobalHandle { handle: "alice".into() }.derive_name_key().unwrap(),
            principal_pin: NamedCrosschainInvoice::principal_pin(&BILLING), min_record_seq: 3,
            route: Route {
                src_chain_id: 8453, escrow: [5; 20], gate: [6; 20], program: [7; 32],
                genesis: [8; 32], vault: [9; 32], notes: [10; 4],
            },
            token: [0; 20], amount: 2_000_000, maker: [11; 20], lamports: 1_000_000,
            fee: 5_000, back: [12; 32], expiry: NOW + 60, nullifier: [13; 32],
        }
    }

    fn issue(req: Request) -> NamedCrosschainInvoice {
        NamedCrosschainInvoice::issue(req, &recipient().1, &BILLING, &[14; 32]).unwrap()
    }

    #[test]
    fn named_crosschain_invoice_refuses_replacement_or_replay() {
        let req = request();
        let bill = issue(req);
        let other = Wallet::from_seed(&[90; 32], &pool5_pk_prf(&[91; 32]));
        let thief = other.address(&other.index(&[92; 8]));
        let mut changed = bill.clone();
        (changed.note, changed.record) = pay_to(&thief, NATIVE, req.lamports, &[93; 32]).unwrap();
        changed.address_digest = H.keccak256(&thief.0);
        assert_eq!(changed.compile(&req, NOW), Err(Refused::Signature));
        let mut changed = bill.clone();
        changed.record.body[1] ^= 1;
        assert_eq!(changed.compile(&req, NOW), Err(Refused::Signature));
        let mut changed = bill.clone();
        changed.record.kem[0] ^= 1;
        assert_eq!(changed.compile(&req, NOW), Err(Refused::Signature));
        let mut changed = bill.clone();
        changed.record.cm[0] ^= 1;
        assert_eq!(changed.compile(&req, NOW), Err(Refused::Recipient));
        let mut changed = bill.clone();
        changed.signature[0] ^= 1;
        assert_eq!(changed.compile(&req, NOW), Err(Refused::Signature));
        let mut changed = bill.clone();
        changed.public_key[0] ^= 1;
        assert_eq!(changed.compile(&req, NOW), Err(Refused::Request));
        for alter in [
            Request { name_key: [3; 50], ..req }, Request { min_record_seq: 2, ..req },
            Request { route: Route { src_chain_id: 1, ..req.route }, ..req },
            Request { route: Route { escrow: [15; 20], ..req.route }, ..req },
            Request { route: Route { gate: [16; 20], ..req.route }, ..req },
            Request { route: Route { notes: [17; 4], ..req.route }, ..req },
            Request { route: Route { vault: [18; 32], ..req.route }, ..req },
            Request { expiry: NOW + 1, ..req }, Request { nullifier: [7; 32], ..req },
            Request { amount: 3_000_000, ..req }, Request { fee: 4_999, ..req },
            Request { back: [19; 32], ..req }, Request { maker: [20; 20], ..req },
        ] {
            // Even if presented as the expected request, the old signature fails.
            let mut changed = bill.clone();
            changed.request = alter;
            assert_eq!(changed.compile(&alter, NOW), Err(Refused::Signature));
            assert_eq!(bill.compile(&alter, NOW), Err(Refused::Request));
        }
        assert_eq!(bill.compile(&req, req.expiry), Err(Refused::Expired));
        assert!(NamedCrosschainInvoice::issue(Request { token: [1; 20], ..req }, &recipient().1, &BILLING, &[0; 32]).is_err());
    }

    #[test]
    fn named_crosschain_invoice_org_pay_uses_both_directory_openings() {
        let mut directory = ObliviousDirectory::new([1; 32], 8, 16).unwrap();
        let owner = [31; 32];
        let reader = MlKem1024DecapsKey::keygen_from_seed(&[32; 32], &[33; 32]);
        let reader_key = reader.to_bytes();
        let mode = NamingScopeMode::ScopedPublic { owner_root: owner, label: "pay".into() };
        let req = Request { min_record_seq: 0, name_key: mode.derive_name_key().unwrap(), ..request() };
        let addr = recipient().1;
        let record = NamingRecord {
            ek_mlkem1024: addr.ek().try_into().unwrap(), pk_prf: pool5_pk_prf(&SK),
            onion_intro_surb: vec![], onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: req.principal_pin, lease_era: 8, record_seq: 0,
            solana2: Some(Solana2Endpoints { account: [34; 32], solana: req.back, payment_index: addr.index() }),
        };
        directory.register_scoped_public(&owner, "pay", owner, reader.encapsulation_key(), &record, [35; 32]).unwrap();
        let root = directory.finalize_epoch(5).unwrap();
        let entropy = SeedSource::FixedForBenchmark(b"named-invoice");
        let cfg = BsgsSubringConfig::everyday80();
        let mirror = EpochPirMirror::compile_snapshot_for_testing(&directory, cfg, 3, [36; 32], &entropy).unwrap();
        let mut client = EpochPirClient::new_for_testing(cfg, [36; 32], &entropy).unwrap();
        let (gap, records) = mirror.prestage_client(&client).unwrap();
        let mut open = |bill: &NamedCrosschainInvoice, checkpoint: &DirectoryRoot, era| {
            bill.compile_with_directory(&bill.request, NOW, DirectoryLookup {
                client: &mut client, mirror: &mirror, gap: &gap, records: &records,
                checkpoint, mode: &mode, reader: Some(&reader_key), owner, era,
            })
        };
        let bill = issue(req);
        assert_eq!(open(&bill, &root, 7).unwrap(), (bill.compile(&req, NOW).unwrap(), 0));
        assert_eq!(open(&bill, &root, 8), Err(Refused::Directory));
        assert_eq!(open(&issue(Request { min_record_seq: 1, ..req }), &root, 7), Err(Refused::Directory));
        let other = recipient().0;
        let other_bill = NamedCrosschainInvoice::issue(req, &other.address(&other.index(&[38; 8])), &BILLING, &[39; 32]).unwrap();
        assert_eq!(open(&other_bill, &root, 7), Err(Refused::Recipient));
        assert_eq!(open(&bill, &DirectoryRoot { record_root: [0; 50], ..root }, 7), Err(Refused::Directory));
        assert_eq!(open(&bill, &DirectoryRoot { gap_root: [0; 50], ..root }, 7), Err(Refused::Directory));
    }

    /// One epoch of a directory, as a mirror serves it to one client.
    struct Served {
        root: DirectoryRoot,
        mirror: EpochPirMirror,
        client: EpochPirClient,
        gap: BsgsPrestagedMasks,
        records: BsgsPrestagedMasks,
    }

    impl Served {
        fn new(directory: &mut ObliviousDirectory, slot: u64) -> Self {
            let root = directory.finalize_epoch(slot).unwrap();
            let entropy = SeedSource::FixedForBenchmark(b"named-invoice");
            let cfg = BsgsSubringConfig::everyday80();
            let mirror = EpochPirMirror::compile_snapshot_for_testing(directory, cfg, 3, [36; 32], &entropy).unwrap();
            let client = EpochPirClient::new_for_testing(cfg, [36; 32], &entropy).unwrap();
            let (gap, records) = mirror.prestage_client(&client).unwrap();
            Self { root, mirror, client, gap, records }
        }

        /// The payer's check of `bill` against the request it approved and this epoch's record of the name.
        fn open(
            &mut self, bill: &NamedCrosschainInvoice, approved: &Request, mode: &NamingScopeMode, reader: Option<&[u8; DK_BYTES]>,
            owner: Hash, era: u64,
        ) -> Result<(CompiledInvoice, u64), Refused> {
            let lookup = DirectoryLookup {
                client: &mut self.client, mirror: &self.mirror, gap: &self.gap, records: &self.records,
                checkpoint: &self.root, mode, reader, owner, era,
            };
            bill.compile_with_directory(approved, NOW, lookup)
        }
    }

    /// Each compare of the directory's record refuses by itself: the owner root, the pin of a scoped record, and the payment address
    /// of a handle's record after its owner replaced it. A handle's record pins no billing key, and is still held to the bill's address.
    #[test]
    fn named_crosschain_invoice_directory_compares_owner_pin_and_current_address() {
        let (wallet, addr) = recipient();
        let record = |pin: Hash, address: &PaymentAddress, record_seq: u64| NamingRecord {
            ek_mlkem1024: address.ek().try_into().unwrap(), pk_prf: pool5_pk_prf(&SK),
            onion_intro_surb: vec![], onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: pin, lease_era: 8, record_seq,
            solana2: Some(Solana2Endpoints { account: [34; 32], solana: [12; 32], payment_index: address.index() }),
        };

        // An organization's `pay`: the record pins the billing key, under the organization's root.
        let owner = [31; 32];
        let reader = MlKem1024DecapsKey::keygen_from_seed(&[32; 32], &[33; 32]);
        let reader_key = reader.to_bytes();
        let mode = NamingScopeMode::ScopedPublic { owner_root: owner, label: "pay".into() };
        let req = Request { min_record_seq: 0, name_key: mode.derive_name_key().unwrap(), ..request() };
        let bill = issue(req);
        let scoped = |pin: Hash| {
            let mut directory = ObliviousDirectory::new([1; 32], 8, 16).unwrap();
            directory.register_scoped_public(&owner, "pay", owner, reader.encapsulation_key(), &record(pin, &addr, 0), [35; 32]).unwrap();
            Served::new(&mut directory, 5)
        };
        let mut pinned = scoped(req.principal_pin);
        assert_eq!(pinned.open(&bill, &req, &mode, Some(&reader_key), owner, 7), Ok((bill.compile(&req, NOW).unwrap(), 0)));
        let mut another = owner;
        another[0] ^= 1;
        assert_eq!(pinned.open(&bill, &req, &mode, Some(&reader_key), another, 7), Err(Refused::Directory));
        // The same record but for the key it pins: the billing key is not the name's.
        assert_eq!(scoped([9; 32]).open(&bill, &req, &mode, Some(&reader_key), owner, 7), Err(Refused::Directory));

        // A handle: its record commits to a guardian root and to no billing key. Its owner root is of the spending secret.
        let (scope, guardian) = ([1; 32], [41; 32]);
        let handle_owner = derive_owner_auth_root(&SK, &guardian);
        let handle = NamingScopeMode::GlobalHandle { handle: "alice".into() };
        let backend = ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128);
        let mut rng = XofRng::from_seed([42; 32]);
        let mut write = |directory: &mut ObliviousDirectory, r: &NamingRecord, action_kind: u64| {
            let sealed_record = SealedNamingRecord::seal_with_nonce("alice", &scope, &handle_owner, r, [r.record_seq as u8; 24]).unwrap();
            let input = ZeroRevealWitnessInput {
                canonical_name: Zeroizing::new(b"alice".to_vec()), sk_spend: Zeroizing::new(SK), guardian_policy_root: guardian,
                directory_scope: scope, new_owner_auth_root: handle_owner, record_ct_digest: sealed_record.ct_digest(),
                fee_nonce: r.record_seq, lease_era: r.lease_era, action_kind,
            };
            let (statement, proof) = prove_zero_reveal_action_with_rng(&input, backend, &mut rng).unwrap();
            let tx = ZeroRevealTx { statement, sealed_record, proof, expected_record_seq: r.record_seq.saturating_sub(1) };
            directory.apply_tx(&tx, &[backend]).unwrap();
        };
        let mut directory = ObliviousDirectory::new(scope, 8, 16).unwrap();
        write(&mut directory, &record(guardian, &addr, 0), ACTION_REGISTER);
        let mut first = Served::new(&mut directory, 5);
        let req = Request { min_record_seq: 0, ..request() };
        let bill = issue(req);
        assert_eq!(first.open(&bill, &req, &handle, None, handle_owner, 7), Ok((bill.compile(&req, NOW).unwrap(), 0)));
        let elsewhere = wallet.address(&wallet.index(&[38; 8]));
        let stray = NamedCrosschainInvoice::issue(req, &elsewhere, &BILLING, &[39; 32]).unwrap();
        assert_eq!(first.open(&stray, &req, &handle, None, handle_owner, 7), Err(Refused::Recipient));

        // The owner replaces the record: the next sequence, and another of its addresses. The bill for the old address is no
        // longer the name's, the one for the new address is, and its sequence is the floor to keep.
        write(&mut directory, &record(guardian, &elsewhere, 1), ACTION_UPDATE);
        let mut second = Served::new(&mut directory, 6);
        assert_eq!(second.open(&bill, &req, &handle, None, handle_owner, 7), Err(Refused::Recipient));
        let next = Request { min_record_seq: 1, ..req };
        let current = NamedCrosschainInvoice::issue(next, &elsewhere, &BILLING, &[40; 32]).unwrap();
        assert_eq!(second.open(&current, &next, &handle, None, handle_owner, 7), Ok((current.compile(&next, NOW).unwrap(), 1)));
        // The checkpoint from before the change holds the record that this bill's floor refuses.
        assert_eq!(first.open(&current, &next, &handle, None, handle_owner, 7), Err(Refused::Directory));
    }

    fn quote(c: &CompiledInvoice) -> (SolverQuoteValidator, Funding, Costs) {
        let solver = SolverQuoteValidator {
            route: c.route, payer: [41; 32], payee: [42; 20], wei_per_sol: 1_000_000_001,
            max_landing_fee: 5_000, max_debit_lamports: 1_010_000, max_gas: 200_000,
            max_fees_wei: 400_020, min_spread_wei: 589_979,
        };
        let mut word = [0; 32];
        word[31] = 1;
        let funding = Funding { chain: c.route.src_chain_id, escrow: c.route.escrow, order_id: c.plan.id().unwrap(), word };
        (solver, funding, Costs { gas: 200_000, wei_per_gas: 2, extra_wei: 20, extra_lamports: 5_000 })
    }

    #[test]
    fn named_token_order_binds_the_asset_and_escrow() {
        for chain in [1, 8453, 4663] {
            let mut req = request();
            req.route.src_chain_id = chain;
            req.token = [52; 20];
            let bill = NamedCrosschainInvoice::issue_token(req, &recipient().1, &BILLING, &[14; 32]).unwrap();
            let c = bill.compile(&req, NOW).unwrap();
            let (s, f, costs) = quote(&c);
            let verify = |token| s.validate_token(token, c.plan(), &bill.note, &bill.record, f, costs, NOW);
            assert!(verify(req.token).is_ok());
            assert_eq!(verify([53; 20]), Err(Refused::Funding));
            assert_eq!(s.validate(c.plan(), &bill.note, &bill.record, f, costs, NOW), Err(Refused::Funding));
            assert_ne!(c.plan.origin, Route { escrow: [55; 20], ..req.route }.token_origin(req.token));
        }
    }

    #[test]
    fn named_crosschain_invoice_solver_rejects_excess_costs_and_wrong_funding() {
        let req = request();
        let bill = issue(req);
        let c = bill.compile(&req, NOW).unwrap();
        let (solver, funding, costs) = quote(&c);
        let check = |s: SolverQuoteValidator, f, k, t| s.validate(c.plan(), &bill.note, &bill.record, f, k, t);
        assert_eq!(check(solver, funding, costs, req.expiry).unwrap().net_spread_wei, solver.min_spread_wei);
        assert_eq!(check(solver, funding, costs, req.expiry + 1), Err(Refused::Expired));
        for bad in [
            Funding { word: [0; 32], ..funding }, Funding { chain: 1, ..funding },
            Funding { order_id: [0; 32], ..funding }, Funding { escrow: [1; 20], ..funding },
        ] {
            assert_eq!(check(solver, bad, costs, NOW), Err(Refused::Funding));
        }
        for bad in [
            Costs { gas: 200_001, wei_per_gas: 1, ..costs }, Costs { extra_wei: 21, ..costs },
            Costs { extra_lamports: 5_001, ..costs }, Costs { wei_per_gas: u128::MAX, ..costs },
            Costs { extra_lamports: u64::MAX, ..costs },
        ] {
            assert_eq!(check(solver, funding, bad, NOW), Err(Refused::Cost));
        }
        for bad in [
            SolverQuoteValidator { max_landing_fee: 4_999, ..solver },
            SolverQuoteValidator { wei_per_sol: u128::MAX, ..solver },
        ] {
            assert_eq!(check(bad, funding, costs, NOW), Err(Refused::Cost));
        }
        for rate in [1_000_001_000, 2_000_000_000] {
            assert_eq!(check(SolverQuoteValidator { wei_per_sol: rate, ..solver }, funding, costs, NOW), Err(Refused::Spread));
        }
    }

    #[test]
    fn named_crosschain_invoice_from_signature_to_fill_gate_and_recipient() {
        for chain in [1, 8453] {
            let mut req = request();
            req.route.src_chain_id = chain;
            let bill = issue(req);
            let c = bill.compile(&req, NOW).unwrap();
            let plan = Plan::read_data(&c.plan().order_data().unwrap()).unwrap();
            let b = c.note_box();
            assert_eq!(b.memo, memo_digest(&bill.record.kem[..], &bill.record.body));
            assert_ne!(b.memo, [0; 32]);
            assert_eq!(plan.is_for_box(req.route.notes, req.fee), Some(*b));
            assert_eq!(plan.invoice.amount, req.lamports + req.fee);
            assert_eq!(plan.fund_call().unwrap()[18..], plan.terms().unwrap());

            let (solver, funding, costs) = quote(&c);
            let fill = solver.validate(&plan, &bill.note, &bill.record, funding, costs, NOW).unwrap();
            assert_eq!(fill.debit_lamports, 1_010_000);
            assert_eq!(fill.fees_wei, 400_020);
            let data = fill.fill_data();
            assert_eq!(data[0], vault_order::FILL);
            assert_eq!(data[1..33], c.route.genesis);
            let order = vault_order::Order::parse(&H, &data[33..409], &plan.invoice.scope).unwrap();
            assert_eq!(order.intent_id, funding.order_id);
            assert_eq!(order.deposit(&H, data[409..539].try_into().unwrap()).unwrap(), &plan.invoice.encode()[40..]);
            assert_eq!(data[539..], solver.payee);
            let outcome = Outcome { intent_id: order.intent_id, kind: FILLED, timestamp: req.expiry, payer: solver.payer, payee: solver.payee };
            let address = Address::find_program_address(&[MAGIC, &order.intent_id], &Address::from(c.route.program)).0.to_bytes();
            let leaf = H.keccak256_slices(&[escrow::ACCOUNT_TAG, &c.route.program, &c.route.genesis, &address, &outcome.encode()]);
            let path = RecordPath { index: 0x8001, siblings: std::array::from_fn(|i| [i as u8; 32]) };
            let mut root = H.keccak256_slices(&[&path.siblings[0], &leaf]);
            for s in &path.siblings[1..15] {
                root = H.keccak256_slices(&[&root, s]);
            }
            root = H.keccak256_slices(&[&path.siblings[15], &root]);
            let witness = |address, owner, o: Outcome, p| fill.witness(address, owner, &o.encode(), root, p);
            let w = witness(address, c.route.program, outcome, &path).unwrap();
            let selector = H.keccak256(b"proveLeaf(bytes32,bytes32,uint256,bytes32[16])");
            assert_eq!(w.prove_leaf[..4], selector[..4]);
            assert_eq!(w.prove_leaf[4..36], root);
            assert_eq!(w.prove_leaf[36..68], leaf);
            assert_eq!(w.prove_leaf[98..100], path.index.to_be_bytes());
            assert_eq!(&w.prove_leaf[100..], path.siblings.as_flattened());
            assert_eq!(w.settle, escrow::settle(&plan.terms().unwrap(), &c.route.program, &c.route.genesis, &address, &outcome));
            assert_eq!(witness([0; 32], c.route.program, outcome, &path), Err(Refused::Outcome));
            assert_eq!(witness(address, [0; 32], outcome, &path), Err(Refused::Outcome));
            let expired = Outcome { kind: EXPIRED, timestamp: req.expiry + 1, payee: [0; 20], ..outcome };
            assert!(!plan.filled(&c.route.program, &c.route.program, &expired.encode()).unwrap());
            for bad in [expired, Outcome { payer: [48; 32], ..outcome }, Outcome { payee: [49; 20], ..outcome },
                Outcome { timestamp: req.expiry + 1, ..outcome }, Outcome { intent_id: [0; 32], ..outcome }]
            {
                assert_eq!(witness(address, c.route.program, bad, &path), Err(Refused::Outcome));
            }
            let wrong = RecordPath { index: 1, ..path };
            assert_eq!(witness(address, c.route.program, outcome, &wrong), Err(Refused::Path));

            let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: None };
            let pool = Shielded::new(key, [5; 4], b.notes, 0);
            let opening = Opening { exits: vec![], keys: vec![b.address(), b.notes] };
            let made = pool.shield(vec![bill.note], 0, opening, 1).unwrap();
            let owned = bill.record.open(&recipient().0, &SK).unwrap();
            assert_eq!(made.after.find(&owned.note.commitment()), Some(0));
            assert_eq!(owned.note.amount, req.lamports);
        }
    }
}
