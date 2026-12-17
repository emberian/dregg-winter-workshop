//! Deliver a call-tree receipt to its recipient and a designated auditor.
//!
//! Use independently enrolled keys. The action's recipient identifies both
//! readers and the executor. Opening the result conveys no right to act.
//! The caller still needs Bushel to verify the evidence against the parked
//! form, authenticate the executor and check its grant. Expiry constrains
//! that action and cannot take back a previously disclosed plaintext.

pub mod issuer;

use crate::{delegated_watch::OBSERVE, dreggfi_router::draw_os_bytes, recovery_shards};
use dreggference_wire::receipt::sha256;
use panzk_passkey::prf_custody::{
    compute_authmesh_policy_id, open_audit_note_opening, open_authmesh_rabe1, seal_audit_note_opening, seal_authmesh_rabe1,
    AuthmeshRabe1Envelope, AuthmeshRoleKeypair, AuthmeshRolePublicKey, AUDIT_NONCE_BYTES,
    AUDIT_OPENING_MAGIC,
};
use panzk_zkvm::{
    agent_continuation::{AgentPendingForm, CallTreeSpec, ToolCallSpec},
    prefix_umem::RegionScope,
};
use zeroize::Zeroizing;

type Word = [u8; 32];

/// The sender needs only public keys, in recipient then auditor order.
pub struct DeliveryPolicy {
    executor_pk_hash: Word,
    readers: [AuthmeshRolePublicKey; 2],
}

impl DeliveryPolicy {
    pub fn new(
        executor_pk_hash: Word,
        recipient: AuthmeshRolePublicKey,
        auditor: AuthmeshRolePublicKey,
    ) -> Result<Self, &'static str> {
        if executor_pk_hash == [0; 32]
            || recipient.role_id == auditor.role_id
            || recipient.public_t == auditor.public_t
        {
            return Err("expected a pinned executor and two distinct readers");
        }
        let readers = [recipient, auditor];
        for reader in &readers {
            reader.verify().map_err(|_| "invalid Authmesh role key")?;
        }
        Ok(Self {
            executor_pk_hash,
            readers,
        })
    }

    /// Canonical 64-byte ASCII customer ID for the signed call tree. Bind
    /// the actual KEM keys as well as their directory handles.
    pub fn recipient(&self) -> Vec<u8> {
        let [recipient, auditor] = &self.readers;
        let id = sha256(&[
            b"dreggference/calltree/readers/v1",
            &self.executor_pk_hash,
            &recipient.role_id,
            &recipient.public_t,
            &auditor.role_id,
            &auditor.public_t,
        ]);
        id.iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
            .into_bytes()
    }

    fn context(
        &self,
        form: &AgentPendingForm,
        domain: &[u8],
    ) -> Result<(Word, Word), &'static str> {
        let ToolCallSpec::CallTree(spec) = &form.spec else {
            return Err("expected a call-tree form");
        };
        if spec.action().recipient != self.recipient() {
            return Err("delivery roster differs from the signed recipient");
        }
        let scope = RegionScope::Region {
            bushel_id: form.bushel_id,
            instance_id: dregg_authmesh::ObjectName::index(form.instance_id),
            prefix: form.result_cell.clone(),
        };
        let policy = compute_authmesh_policy_id(
            form.owner,
            &scope.canonical_bytes(),
            1 << OBSERVE,
            form.expiry_era.unwrap_or(u64::MAX),
        )
        .ok_or("a delivery policy requires an operation")?;
        // form.digest() covers the signed recipient and therefore the roster.
        Ok((policy, sha256(&[domain, &form.digest(), &policy])))
    }

    fn wrap(&self, policy: &Word, key: &Word, digest: Word) -> Result<Vec<u8>, &'static str> {
        let mut payload = Zeroizing::new([0u8; 64]);
        payload[..32].copy_from_slice(key);
        payload[32..].copy_from_slice(&digest);
        let (wrapped, _) = seal_authmesh_rabe1(policy, &self.readers, payload.as_slice(), false)
            .map_err(|_| "could not wrap receipt key")?;
        wrapped.encode().map_err(|_| "invalid Authmesh envelope")
    }

    fn unwrap_key(
        &self,
        policy: Word,
        reader: &AuthmeshRoleKeypair,
        envelope: &[u8],
    ) -> Result<(Zeroizing<Word>, Word), &'static str> {
        if !self.readers.contains(&reader.public_key()) {
            return Err("expected an enrolled delivery reader");
        }
        let wrapped =
            AuthmeshRabe1Envelope::decode(envelope).map_err(|_| "invalid Authmesh envelope")?;
        if wrapped.policy_id != policy
            || wrapped.flags != 0
            || wrapped.slots.len() != self.readers.len()
        {
            return Err("unexpected read policy");
        }
        let payload =
            open_authmesh_rabe1(reader, &wrapped).map_err(|_| "role cannot open receipt")?;
        if payload.len() != 64 {
            return Err("invalid delivery key and digest");
        }
        let mut key = Zeroizing::new([0u8; 32]);
        key.copy_from_slice(&payload[..32]);
        Ok((key, payload[32..].try_into().unwrap()))
    }

    /// The DRGRABE1 envelope has a 4 KiB ceiling. Wrap a fresh content key
    /// and the digest of a separate, full-length DRGAOPN2 ciphertext.
    pub fn seal(&self, form: &AgentPendingForm, receipt: &[u8]) -> Result<Delivery, &'static str> {
        let (policy, context) = self.context(form, DIRECT)?;
        let key = fresh_key(receipt)?;
        let ciphertext = seal_audit_note_opening(&key, &context, receipt)
            .map_err(|_| "could not seal receipt")?;
        let envelope = self.wrap(&policy, &key, sha256(&[&ciphertext]))?;
        Ok(Delivery {
            envelope,
            ciphertext,
        })
    }

    /// Use the reader's own form and public roster, independent of storage.
    /// The plaintext is still unverified evidence until the agent resumes.
    pub fn open(
        &self,
        form: &AgentPendingForm,
        reader: &AuthmeshRoleKeypair,
        delivery: &Delivery,
    ) -> Result<Zeroizing<Vec<u8>>, &'static str> {
        let (policy, context) = self.context(form, DIRECT)?;
        let overhead = AUDIT_OPENING_MAGIC.len() + AUDIT_NONCE_BYTES + 32;
        if !(overhead + 1..=overhead + CallTreeSpec::MAX_RECEIPT_BYTES)
            .contains(&delivery.ciphertext.len())
        {
            return Err("invalid receipt ciphertext length");
        }
        let (key, digest) = self.unwrap_key(policy, reader, &delivery.envelope)?;
        if digest != sha256(&[&delivery.ciphertext]) {
            return Err("receipt differs from sealed delivery");
        }
        open_audit_note_opening(&key, &context, &delivery.ciphertext)
            .map_err(|_| "receipt does not open for this form")
    }

    /// Encrypt once and distribute across three stores. The SDK's
    /// recovery_shards format bounds this path to MAX_PLAIN bytes.
    pub fn seal_split(
        &self,
        form: &AgentPendingForm,
        receipt: &[u8],
    ) -> Result<SplitDelivery, &'static str> {
        if receipt.len() > recovery_shards::MAX_PLAIN {
            return Err("receipt exceeds recovery shard capacity");
        }
        let (policy, context) = self.context(form, SPLIT)?;
        let key = fresh_key(receipt)?;
        let (manifest, shards) = recovery_shards::seal(&key, &context, receipt)
            .map_err(|_| "could not split receipt")?;
        let envelope = self.wrap(&policy, &key, manifest)?;
        Ok(SplitDelivery { envelope, shards })
    }

    /// Any two different shards matching the wrapped manifest reconstruct
    /// the receipt. Require the same Bushel evidence check as direct delivery.
    pub fn open_split(
        &self,
        form: &AgentPendingForm,
        reader: &AuthmeshRoleKeypair,
        envelope: &[u8],
        shards: &[&[u8]],
    ) -> Result<Zeroizing<Vec<u8>>, &'static str> {
        let (policy, context) = self.context(form, SPLIT)?;
        let (key, manifest) = self.unwrap_key(policy, reader, envelope)?;
        let receipt = recovery_shards::open(&key, &context, manifest, shards)
            .map_err(|_| "could not recover receipt for this form")?;
        if !(1..=CallTreeSpec::MAX_RECEIPT_BYTES).contains(&receipt.len()) {
            return Err("invalid recovered receipt length");
        }
        Ok(receipt)
    }
}

const DIRECT: &[u8] = b"dreggference/calltree/opening/v1";
const SPLIT: &[u8] = b"dreggference/calltree/split/v1";

// The native SDK OS entropy source reads /dev/urandom.
fn fresh_key(receipt: &[u8]) -> Result<Zeroizing<Word>, &'static str> {
    if !(1..=CallTreeSpec::MAX_RECEIPT_BYTES).contains(&receipt.len()) {
        return Err("call-tree receipt length outside the accepted range");
    }
    Ok(Zeroizing::new(
        draw_os_bytes().map_err(|_| "missing delivery entropy")?,
    ))
}

/// Two opaque byte strings for transport or storage. No operator key,
/// signing authority or application credential travels with them.
pub struct Delivery {
    pub envelope: Vec<u8>,
    pub ciphertext: Vec<u8>,
}

/// Keep this small role envelope available independently of the shard stores.
/// The three shards alone cannot recover the receipt.
pub struct SplitDelivery {
    pub envelope: Vec<u8>,
    pub shards: [Vec<u8>; 3],
}

/// A stable name for the bill checked by a wallet. This digest is a
/// reference to a settlement, never independent evidence of settlement.
/// The same terminal can be recovered after the host accepts later work.
pub fn settlement_reference(
    scope: Word,
    channel: Word,
    terminal: Word,
    kind: &str,
    unit: &str,
    bill: &crate::service_bill::Bill,
) -> Result<String, crate::service_bill::BillError> {
    let charge = sha256(&[
        b"dreggference/settled-charge/v1",
        &scope,
        &channel,
        &terminal,
        &sha256(&[kind.as_bytes()]),
        &sha256(&[unit.as_bytes()]),
        &sha256(&[bill.json_accounting()?.as_bytes()]),
    ]);
    Ok(charge.iter().map(|b| format!("{b:02x}")).collect())
}

impl DeliveryPolicy {
    /// Request an observation of a settled charge for these exact readers.
    /// Use the charge and amount from the buyer's independently checked
    /// balance. The transcript signer attests what it observed, not a second
    /// payment. An observation cannot debit a grant or initiate a refund.
    pub fn settlement_notice(
        &self,
        signer: dsig_calltree::XmssPublicKey,
        manifest_pin: Word,
        charge: &str,
        paid: u64,
    ) -> Result<CallTreeSpec, &'static str> {
        if paid == 0
            || charge.len() != 64
            || !charge
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        {
            return Err("expected a checked positive charge and canonical settlement reference");
        }
        let action = dsig_calltree::PublicAction {
            kind: dsig_calltree::ActionKind::Webhook,
            amount: paid,
            charge: charge.as_bytes().to_vec(),
            recipient: self.recipient(),
        };
        CallTreeSpec::new(
            dsig_calltree::TrustedPins::lean_emitted(manifest_pin),
            signer,
            action,
        )
        .map_err(|_| "invalid settlement notice")
    }
}

/// What an auditor can learn without having a signing key, a capability
/// or a live Bushel. This is an observation at the *captured* state.
/// Only the host can authorize a resume against current state.
pub struct VerifiedObservation<'a> {
    action: &'a dsig_calltree::PublicAction,
    output: [u8; 50],
}

impl VerifiedObservation<'_> {
    pub fn action(&self) -> &dsig_calltree::PublicAction {
        self.action
    }

    /// Compare this to the host's parked output, before authorizing delivery.
    pub fn output(&self) -> [u8; 50] {
        self.output
    }
}

impl DeliveryPolicy {
    /// Inspect decrypted bytes under an independently authenticated form and
    /// trusted era. The ordinary resume verifier is run with no action or
    /// capabilities. No owner tag is generated and no host is contacted.
    pub fn verify_observation<'a>(
        &self,
        form: &'a AgentPendingForm,
        mut receipt: Zeroizing<Vec<u8>>,
        now: u64,
    ) -> Result<VerifiedObservation<'a>, &'static str> {
        use panzk_zkvm::{
            agent_continuation::{verify_resume, ToolEvidence, ToolFill, ToolKernels},
            bushel_host::CapTable,
        };
        let ToolCallSpec::CallTree(spec) = &form.spec else {
            return Err("expected a call-tree form");
        };
        if spec.action().recipient != self.recipient() {
            return Err("current readers or executor differ from the expected recipient");
        }
        let mut fill = ToolFill {
            evidence: ToolEvidence::CallTree(std::mem::take(&mut *receipt)),
            action: None,
            resume_tag: Vec::new(),
        };
        let result = verify_resume(form, &fill, &ToolKernels::new(), &CapTable::new(), now);
        // Return ownership of the clear bytes to the zeroizing buffer,
        // including on verifier errors.
        if let ToolEvidence::CallTree(bytes) = &mut fill.evidence {
            std::mem::swap(&mut *receipt, bytes);
        }
        let outcome = result.map_err(|_| "call-tree observation did not verify")?;
        Ok(VerifiedObservation {
            action: spec.action(),
            output: outcome.output,
        })
    }
}
