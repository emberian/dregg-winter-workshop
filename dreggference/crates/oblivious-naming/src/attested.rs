// SPDX-License-Identifier: AGPL-3.0-or-later
//! The namespaces whose names somebody else vouches for, and delivery to whoever has none: web domains by a `pqtlsn` receipt, graduated gates by their escrow, and the
//! resolver that falls back to a gate's slot or to an escrow over the air. They bring the notary's and the committee's code with them, which a wallet in a browser
//! has no use for, so they are the feature `attested`.

use dsig_dark_coord::cuckoo_module_ble::{BleDirectoryRoot, CuckooBleCiphertext, CuckooBleContext, DaEscrowReceipt, DaIntermediatedBleEscrow, OnChainBleAnchor};
use dsig_dark_coord::gate_slot::{GateSlot, Tag};
use dsig_dark_coord::sec_gated_release::GateCondition;
use panzk_passkey::prf_custody::{compute_owner_root, seal_note_discovery, NoteDiscoveryEnvelope};
use panzk_zktls::pqtlsn_https::NotarizedJsonCall;

use super::*;

const GATE_CONDITION_TAG: &[u8] = b"DRGNAME/WIBE-GATE-CONDITION/v1";
const GATE_KEY_TAG: &[u8] = b"DRGNAME/WIBE-GATE-KEY/v2";
const GATE_AEAD_TAG: &[u8] = b"DRGNAME/WIBE-GATE-AEAD/v2";

// --- Web domains ---

pub(super) fn hex_decode_32(bytes: &[u8]) -> Option<[u8; 32]> {
    let trimmed = if bytes.len() == 66 && bytes[0] == b'"' && bytes[65] == b'"' {
        &bytes[1..65]
    } else if bytes.len() == 64 {
        bytes
    } else {
        return None;
    };
    let mut out = [0u8; 32];
    let nibble = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    };
    for i in 0..32 {
        out[i] = (nibble(trimmed[2 * i])? << 4) | nibble(trimmed[2 * i + 1])?;
    }
    Some(out)
}

/// A web domain's attestation of its owner, from a `pqtlsn` receipt of one call to the domain.
///
/// The only constructor is [`Self::verify_receipt`]: the receipt verifies under the verifier's
/// pinned notary seats, its certificate chain validates for `domain` to the verifier's roots, the
/// seats checked the certificate and SNI against `domain`, the request is
/// `GET <well_known_path>`, and the JSON response states `owner_auth_root`. The response is read
/// from the plaintext opened under the disclosed `SATS_0` ([`panzk_zktls::pqtlsn_https`]):
/// whoever checks the attestation sees the whole response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedWebAttestation {
    domain: String,
    owner_auth_root: [u8; 32],
    named_group: u16,
    statement_digest: [u8; 32],
    attestation_nullifier: [u8; 32],
}

impl VerifiedWebAttestation {
    /// Check `receipt` under `seat_pins` (SHA3-256 of each seat's ML-DSA-87 key, seat by seat), its
    /// certificate chain validated for `domain` to one of `trust_anchors` (DER roots the verifier
    /// pins), as `https://<domain><well_known_path>` serving `owner_auth_root` as the 64-hex JSON string at
    /// the top-level member `owner_json_key`, notarized at or after `not_before_unix`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_receipt(
        domain: &str,
        owner_auth_root: [u8; 32],
        receipt: &[u8],
        seat_pins: &[[u8; 32]],
        trust_anchors: &[Vec<u8>],
        well_known_path: &str,
        owner_json_key: &str,
        not_before_unix: u64,
    ) -> Result<Self, NamingError> {
        validate_web_domain(domain)?;
        let fail = |e: panzk_zktls::ZkTlsError| NamingError::WebAttestationFailed(format!("pqtlsn receipt: {e:?}"));
        let request_prefix = format!("GET {well_known_path} HTTP/1.1\r\n");
        let call = NotarizedJsonCall::read(receipt, seat_pins, trust_anchors, request_prefix.as_bytes()).map_err(fail)?;
        if call.verified.server_name != domain.as_bytes() {
            return Err(NamingError::WebAttestationFailed(
                "the notarized server is not the claimed domain".into(),
            ));
        }
        let core = &call.verified.statement.core;
        if core.time_unix < not_before_unix {
            return Err(NamingError::WebAttestationFailed("the notarization is older than allowed".into()));
        }
        let claimed_root = hex_decode_32(call.json_str(owner_json_key).map_err(fail)?.as_bytes()).ok_or_else(|| {
            NamingError::WebAttestationFailed("owner_auth_root JSON value is not 64-char hex".into())
        })?;
        if !ct_eq_32(&claimed_root, &owner_auth_root) {
            return Err(NamingError::WebAttestationFailed(
                "the domain states another owner_auth_root".into(),
            ));
        }
        let statement_digest = call.statement_digest();
        let attestation_nullifier = tshake32(&[
            b"DRGNAME/WEB-ATTEST-NF/v2",
            domain.as_bytes(),
            &owner_auth_root,
            &statement_digest,
        ]);
        Ok(Self {
            domain: domain.to_string(),
            owner_auth_root,
            named_group: core.group,
            statement_digest,
            attestation_nullifier,
        })
    }

    pub fn domain(&self) -> &str {
        &self.domain
    }

    pub fn owner_auth_root(&self) -> [u8; 32] {
        self.owner_auth_root
    }

    /// The TLS `NamedGroup` of the notarized session (one of pqtlsn's post-quantum groups,
    /// `pqtlsn_wire::table::Group`).
    pub fn named_group(&self) -> u16 {
        self.named_group
    }

    /// Keccak-256 of the signed statement.
    pub fn statement_digest(&self) -> [u8; 32] {
        self.statement_digest
    }

    pub fn attestation_nullifier(&self) -> [u8; 32] {
        self.attestation_nullifier
    }
}

// --- Graduated gates ---

/// A graduated gate's directory key and record key. Both come from the gate's condition, which a
/// payer to the gate states, and not from `gate_id`, which is public: the seats sign it
/// in every slot assignment and every release. Who may find and read the record is whoever knows
/// the condition, as a global handle's record is readable by whoever knows the handle.
struct GateRecordKeys {
    name_key: Digest50,
    aead_key: Zeroizing<[u8; 32]>,
}

impl GateRecordKeys {
    fn of(condition: &GateCondition) -> Self {
        let secret = gate_condition_digest(condition);
        let mut aead_key = Zeroizing::new([0u8; 32]);
        tshake_into(&[GATE_AEAD_TAG, &secret[..]], &mut aead_key[..]);
        Self {
            name_key: clamp_digest50_open_domain(tshake50(&[GATE_KEY_TAG, &secret[..]])),
            aead_key,
        }
    }
}

/// Every field `GateCondition::gate_id` absorbs, normalized as it normalizes them, each length
/// prefixed, so two conditions with one `gate_id` have one record. The match names every field,
/// so a field added to a condition does not compile until it is keyed here too.
fn gate_condition_digest(condition: &GateCondition) -> Zeroizing<[u8; 64]> {
    fn put(pre: &mut Vec<u8>, bytes: &[u8]) {
        pre.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        pre.extend_from_slice(bytes);
    }
    fn put_notary(pre: &mut Vec<u8>, seat_pins: &[[u8; 32]], trust_anchors: &[Vec<u8>]) {
        pre.extend_from_slice(&(seat_pins.len() as u64).to_le_bytes());
        for pin in seat_pins {
            put(pre, pin);
        }
        pre.extend_from_slice(&(trust_anchors.len() as u64).to_le_bytes());
        for anchor in trust_anchors {
            put(pre, anchor);
        }
    }
    let mut pre = Zeroizing::new(Vec::new());
    put(&mut pre, GATE_CONDITION_TAG);
    put(&mut pre, &[condition.kind_tag()]);
    match condition {
        GateCondition::TheoremVerified { env_root, goal_expr_hash, required_vk_or_cert_anchor } => {
            put(&mut pre, env_root);
            put(&mut pre, goal_expr_hash);
            put(&mut pre, required_vk_or_cert_anchor);
        }
        GateCondition::AttestedWebFact { notary_quorum_root, predicate_digest, required_notary_anchor } => {
            put(&mut pre, notary_quorum_root);
            put(&mut pre, predicate_digest);
            put(&mut pre, required_notary_anchor);
        }
        GateCondition::TemporalEpoch { beacon_scope, epoch } => {
            put(&mut pre, beacon_scope);
            put(&mut pre, &epoch.to_le_bytes());
        }
        GateCondition::PqtlsnGithubHandle { handle_lc, seat_pins, trust_anchors } => {
            put(&mut pre, handle_lc.to_ascii_lowercase().as_bytes());
            put_notary(&mut pre, seat_pins, trust_anchors);
        }
        GateCondition::PqtlsnDnsOrigin { domain_lc, well_known_path, seat_pins, trust_anchors } => {
            put(&mut pre, domain_lc.to_ascii_lowercase().as_bytes());
            put(&mut pre, well_known_path.as_bytes());
            put_notary(&mut pre, seat_pins, trust_anchors);
        }
        GateCondition::AttestedEmail { email_lc, attestor } => {
            put(&mut pre, email_lc.to_ascii_lowercase().as_bytes());
            put(&mut pre, attestor);
        }
        GateCondition::AuthmeshPolicy(gate) => put(&mut pre, &gate.bytes()),
    }
    let mut out = Zeroizing::new([0u8; 64]);
    turboshake256(&pre, NAMING_TURBOSHAKE_DOMAIN, &mut out[..]);
    out
}

impl ObliviousDirectory {
    /// **Mode 3 (`WebAttested`):** Register a WebPKI domain (e.g. `ember.software`, `*.github.io`,
    /// `gist.githubusercontent.com`, `*.bsky.network`) gated by a proof-carrying
    /// [`VerifiedWebAttestation`] from `panzk-zktls` TLS 1.3 `X25519MLKEM768`.
    pub fn register_web_attested(
        &mut self,
        attestation: &VerifiedWebAttestation,
        record: &NamingRecord,
    ) -> Result<u64, NamingError> {
        record.validate()?;
        if record.record_seq != 0 {
            return Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 0,
                got: record.record_seq,
            });
        }
        let computed_owner = compute_owner_root(&record.pk_prf, &record.owner_cap_commit);
        if !ct_eq_32(&computed_owner, &attestation.owner_auth_root()) {
            return Err(NamingError::OwnerAuthMismatch);
        }
        let name_key = derive_web_attested_name_key(attestation.domain())?;
        let sealed = SealedNamingRecord::seal_for_web_domain(
            attestation.domain(),
            &self.directory_scope,
            &attestation.owner_auth_root(),
            record,
        )?;
        self.insert_authenticated_entry(
            name_key,
            [0u8; 32],
            attestation.owner_auth_root(),
            record.lease_era,
            0,
            sealed,
            attestation.attestation_nullifier(),
        )
    }

    /// Sequence for the next verified graduation of this gate. Replaying a
    /// durable ordered graduation log must assign the same sequence as ingress.
    pub fn next_gate_record_seq(&self, condition: &GateCondition) -> Result<u64, NamingError> {
        self.next_gate_record_seq_at(&GateRecordKeys::of(condition).name_key)
    }

    fn next_gate_record_seq_at(&self, name_key: &Digest50) -> Result<u64, NamingError> {
        let Some(slot) = self.slot_by_name_key.get(name_key) else {
            return Ok(0);
        };
        self.entries_by_slot
            .get(slot)
            .ok_or(NamingError::NameNotRegistered)?
            .record_seq
            .checked_add(1)
            .ok_or(NamingError::RecordSeqOverflow)
    }

    /// A fresh nullifier is a new event, even for the same owner. Require
    /// exactly one sequence step. Keep or extend the previous lease.
    /// Register a cryptographically verified escrow graduation directly inside this
    /// [`ObliviousDirectory`] (`SortedGapTree` + `SlotRecordMerkleTree` + single-use escrow
    /// nullifier guard), replacing standalone unverified graduation maps.
    pub fn register_gate_graduated(
        &mut self,
        condition: &GateCondition,
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
        escrow_nullifier: [u8; 32],
    ) -> Result<(u64, DirectoryRoot), NamingError> {
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        self.replay_gate_graduated(condition, owner_auth_root, record, escrow_nullifier, nonce)
    }

    /// Replay a previously verified graduation from the trusted ordered log.
    /// Preserve the original nonce and exact record, including SURB bytes.
    /// New events must use [`Self::register_gate_graduated`] for fresh entropy.
    pub fn replay_gate_graduated(
        &mut self,
        condition: &GateCondition,
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
        escrow_nullifier: [u8; 32],
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<(u64, DirectoryRoot), NamingError> {
        record.validate()?;
        let computed_owner = compute_owner_root(&record.pk_prf, &record.owner_cap_commit);
        if !ct_eq_32(&computed_owner, &owner_auth_root) {
            return Err(NamingError::OwnerAuthMismatch);
        }
        if escrow_nullifier == [0u8; 32] || self.spent_fee_nullifiers.contains(&escrow_nullifier) {
            return Err(NamingError::FeeNullifierAlreadySpent);
        }
        let GateRecordKeys { name_key, aead_key } = GateRecordKeys::of(condition);
        let expected = self.next_gate_record_seq_at(&name_key)?;
        if record.record_seq != expected {
            return Err(NamingError::ExpectedRecordSeqMismatch { expected, got: record.record_seq });
        }
        let sealed_record = SealedNamingRecord::seal_with_key_and_nonce(
            &name_key,
            &aead_key,
            &self.directory_scope,
            &owner_auth_root,
            record,
            nonce,
        )?;
        let slot_idx = if let Some(&existing_slot) = self.slot_by_name_key.get(&name_key) {
            let old = self
                .entries_by_slot
                .get(&existing_slot)
                .ok_or(NamingError::NameNotRegistered)?;
            if !ct_eq_32(&old.owner_auth_root, &owner_auth_root) {
                return Err(NamingError::OwnerAuthMismatch);
            }
            if record.lease_era < old.lease_era {
                return Err(NamingError::LeaseEraRegression {
                    previous: old.lease_era,
                    got: record.lease_era,
                });
            }
            let updated = SealedDirectoryEntry {
                slot_idx: existing_slot,
                name_key,
                controller: [0u8; 32],
                owner_auth_root,
                lease_era: record.lease_era,
                record_seq: record.record_seq,
                sealed_record,
            };
            self.record_tree.set_leaf(existing_slot, updated.leaf_hash());
            self.entries_by_slot.insert(existing_slot, updated);
            existing_slot
        } else {
            let new_slot = self.gap_tree.next_free_idx();
            let _witness = self.gap_tree.apply_batch(&[name_key])?;
            let entry = SealedDirectoryEntry {
                slot_idx: new_slot,
                name_key,
                controller: [0u8; 32],
                owner_auth_root,
                lease_era: record.lease_era,
                record_seq: record.record_seq,
                sealed_record,
            };
            self.record_tree.set_leaf(new_slot, entry.leaf_hash());
            self.entries_by_slot.insert(new_slot, entry);
            self.slot_by_name_key.insert(name_key, new_slot);
            new_slot
        };
        self.spent_fee_nullifiers.insert(escrow_nullifier);
        self.advance_generation();
        Ok((slot_idx, self.directory_root()))
    }

    /// Look up and authenticate the identity graduated from the gate of `condition`.
    pub fn lookup_gate_graduated(
        &self,
        condition: &GateCondition,
    ) -> Option<(u64, [u8; 32], NamingRecord)> {
        let GateRecordKeys { name_key, aead_key } = GateRecordKeys::of(condition);
        let &slot_idx = self.slot_by_name_key.get(&name_key)?;
        let entry = self.entries_by_slot.get(&slot_idx)?;
        let rec = entry
            .sealed_record
            .open_with_key(
                &name_key,
                &aead_key,
                &self.directory_scope,
                &entry.owner_auth_root,
                entry.lease_era,
                entry.record_seq,
            )
            .ok()?;
        Some((slot_idx, entry.owner_auth_root, rec))
    }
}

// --- Delivery ---

/// Where a payment to a WebPKI / GitHub / Bluesky domain (`NamingScopeMode::WebAttested`) that is not
/// yet registered in [`ObliviousDirectory`] is escrowed: a committee slot assigned to the domain's
/// gate ([`dsig_dark_coord::gate_slot`]). The seats release it to the one-time keys the domain
/// states, so the note does not become public when it is claimed.
pub struct WebMissSlot<'a> {
    /// The slot, which every seat has assigned to the gate the fields below describe.
    pub slot: &'a GateSlot,
    /// The `pqtlsn` notary seats the claimant's receipt must verify under: SHA3-256 of each
    /// seat's ML-DSA-87 key, in seat order.
    pub seat_pins: Vec<[u8; 32]>,
    /// DER roots the domain's certificate chain must validate to.
    pub trust_anchors: Vec<Vec<u8>>,
    /// The origin-form path the domain states the claimant's `eph_root` at, bound into
    /// [`GateCondition::PqtlsnDnsOrigin`].
    pub well_known_path: String,
}

/// Configuration for air-gapped hiding-ZK `DRGBLE1` (`Phi71LnpLiteZk`) fallback when the sender has
/// no live directory / EpochPIR mirror connection.
pub struct BleAirGapContext<'a> {
    pub ctx: &'a CuckooBleContext,
    pub directory_root: &'a BleDirectoryRoot,
    /// 32-byte note key `k_note` sealed via hiding `DRGBLE1` DA escrow.
    pub k_note: [u8; 32],
    /// 32-byte hiding note commitment blinding nonce `rho`.
    pub rho: [u8; 32],
    /// 32-byte encryption seed (OS CSPRNG in production).
    pub enc_seed: [u8; 32],
}

/// Unified end-to-end delivery output returned by [`UnifiedAddressResolver::resolve_and_seal`].
#[derive(Clone, Debug)]
pub enum SealedAddressDelivery {
    /// **Directory Hit (`DRGDISC2`, 0-cohort `2,126 B`):** Verified via 2-phase `EpochPIR` +
    /// `PetnameBook` pin guard and sealed under the recipient's `ML-KEM-1024` key (`dir_id`).
    DirectoryHitDrgDisc2 {
        resolved: ResolvedNameRecord,
        pinned_petname: Option<String>,
        envelope: NoteDiscoveryEnvelope,
        wire_bytes: Vec<u8>,
    },
    /// **Web / GitHub / Bluesky Miss:** verified cryptographic gap non-existence proof + a
    /// ciphertext sealed to the committee slot `tag`, assigned to `gate_condition`
    /// ([`GateCondition::PqtlsnDnsOrigin`]).
    WebMissGateSlot {
        domain: String,
        non_existence_proof: GapNonExistenceProof,
        gate_condition: GateCondition,
        tag: Tag,
        ciphertext: Vec<u8>,
    },
    /// **Air-Gapped Fallback (hiding `Phi71LnpLiteZk` `DRGBLE1`):** Zero sender directory query;
    /// `96 B` [`OnChainBleAnchor`] + hiding 3-path `LNP-Lite` [`DaEscrowReceipt`].
    AirGappedDrgBle1 {
        recipient_id: Vec<u8>,
        anchor: OnChainBleAnchor,
        ciphertext: CuckooBleCiphertext,
        receipt: DaEscrowReceipt,
    },
}

/// Online 2-phase `EpochPIR` resolution inputs for [`UnifiedAddressResolver::resolve_and_seal`].
pub struct OnlinePirResolution<'a> {
    pub client: &'a mut EpochPirClient,
    pub mirror: &'a EpochPirMirror,
    pub prestaged_gap: &'a BsgsPrestagedMasks,
    pub prestaged_record: &'a BsgsPrestagedMasks,
    pub trusted_root: &'a DirectoryRoot,
    /// Optional authorized reader `ML-KEM-1024` decapsulation key when resolving [`NamingScopeMode::ScopedPublic`].
    pub scoped_public_reader: Option<&'a [u8; MLKEM1024_DK_BYTES]>,
}

/// Unified DreggOS address resolver connecting:
/// `PetnameBook` (confusable refusal + monotonic pin advancement)
/// → 2-phase `BsgsSubringEngine` `EpochPIR`
/// → `DRGDISC2` on Hit (`2,126 B`) / a committee slot on Web/GitHub/Bluesky Miss /
///   hiding-`Phi71LnpLiteZk` `DRGBLE1` when air-gapped.
pub struct UnifiedAddressResolver;

impl UnifiedAddressResolver {
    /// Resolve `mode` (online via 2-phase `EpochPIR` when `online` is `Some`, or air-gapped via
    /// hiding `DRGBLE1` when `online` is `None`) and seal `note_plaintext` into the appropriate
    /// post-quantum delivery envelope.
    pub fn resolve_and_seal(
        petname_book: &mut PetnameBook,
        mode: &NamingScopeMode,
        note_plaintext: &[u8],
        online: Option<OnlinePirResolution<'_>>,
        web_miss: Option<WebMissSlot<'_>>,
        ble_airgap_fallback: Option<BleAirGapContext<'_>>,
    ) -> Result<SealedAddressDelivery, NamingError> {
        let Some(pir) = online else {
            // Air-gapped path: seal directly via hiding-ZK `DRGBLE1` with zero sender directory query.
            let ble = ble_airgap_fallback.ok_or(NamingError::DeliveryFallbackUnavailable(
                "air-gapped resolution requires BleAirGapContext",
            ))?;
            let recipient_id = mode.display_label().into_bytes();
            let (anchor, ciphertext, receipt) = DaIntermediatedBleEscrow::prove(
                ble.ctx,
                ble.directory_root,
                &recipient_id,
                &ble.k_note,
                &ble.rho,
                ble.enc_seed,
            )
            .map_err(NamingError::BleEscrowFailed)?;
            return Ok(SealedAddressDelivery::AirGappedDrgBle1 {
                recipient_id,
                anchor,
                ciphertext,
                receipt,
            });
        };

        let lookup = pir.client.lookup_mode(
            pir.mirror,
            pir.prestaged_gap,
            pir.prestaged_record,
            pir.trusted_root,
            mode,
            pir.scoped_public_reader,
        )?;

        match lookup {
            ObliviousLookupResult::Found(resolved) => {
                // Verify pin AND monotonically advance `min_record_seq` + `last_verified_epoch`.
                let pinned_petname = petname_book
                    .verify_resolved_mode_and_advance(mode, &resolved, pir.trusted_root.epoch)?
                    .map(|p| p.display_petname.clone());
                let envelope = seal_note_discovery(
                    &resolved.record.ek_mlkem1024,
                    &resolved.record.dir_id(),
                    note_plaintext,
                )
                .map_err(|e| NamingError::MalformedRecord(match e {
                    _ => "DRGDISC2 seal_note_discovery failed",
                }))?;
                let wire_bytes = envelope
                    .encode()
                    .map_err(|_| NamingError::MalformedRecord("DRGDISC2 encode failed"))?;
                Ok(SealedAddressDelivery::DirectoryHitDrgDisc2 {
                    resolved,
                    pinned_petname,
                    envelope,
                    wire_bytes,
                })
            }
            ObliviousLookupResult::NotFound(non_exist) => {
                verify_non_existence_proof(&non_exist, pir.trusted_root)?;
                if let NamingScopeMode::WebAttested { domain } = mode {
                    if is_web_miss_domain(domain) {
                        if let Some(miss) = web_miss {
                            let gate_condition = GateCondition::PqtlsnDnsOrigin {
                                domain_lc: domain.clone(),
                                well_known_path: miss.well_known_path.clone(),
                                seat_pins: miss.seat_pins.clone(),
                                trust_anchors: miss.trust_anchors.clone(),
                            };
                            if *miss.slot.gate_id() != gate_condition.gate_id() {
                                return Err(NamingError::DeliveryFallbackUnavailable(
                                    "the slot is assigned to another gate",
                                ));
                            }
                            let ciphertext =
                                miss.slot.seal(note_plaintext).map_err(NamingError::GateSealFailed)?;
                            return Ok(SealedAddressDelivery::WebMissGateSlot {
                                domain: domain.clone(),
                                non_existence_proof: non_exist,
                                gate_condition,
                                tag: miss.slot.tag(),
                                ciphertext,
                            });
                        }
                    }
                }
                if let Some(ble) = ble_airgap_fallback {
                    let recipient_id = mode.display_label().into_bytes();
                    let (anchor, ciphertext, receipt) = DaIntermediatedBleEscrow::prove(
                        ble.ctx,
                        ble.directory_root,
                        &recipient_id,
                        &ble.k_note,
                        &ble.rho,
                        ble.enc_seed,
                    )
                    .map_err(NamingError::BleEscrowFailed)?;
                    return Ok(SealedAddressDelivery::AirGappedDrgBle1 {
                        recipient_id,
                        anchor,
                        ciphertext,
                        receipt,
                    });
                }
                Err(NamingError::NameNotRegistered)
            }
        }
    }
}
