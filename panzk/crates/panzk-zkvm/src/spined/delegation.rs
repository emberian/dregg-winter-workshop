//! Fixed-policy handoff from an embedded Bushel to a private spined node.
//! The operator supplies the public deployment and authenticated initial
//! checkpoint out of band. Never take either pin from the journal itself.
use super::*;
use crate::{
    bushel_cap_fold::ZkUniformBlindVcAuthenticator,
    uniform_blind_vc::{UniformCapRecord, encode_folded_call},
    zktls_oracle::PqTlsnOracleCaveat,
};
use qsag_cred::tab::PqVerifierKey;

pub(super) type Advance = dyn Fn(Digest50, Digest50) -> io::Result<()> + Send + Sync;

pub(super) fn is_turn(packet: &[u8]) -> bool {
    matches!(packet.first(), Some(&OP_SUBMIT_TURN | &OP_SUBMIT_FOLDED))
}

/// One object, one credential snapshot and one mandatory oracle. No issuer,
/// grantor, holder or notary secrets are needed to reopen or audit.
pub struct Deployment {
    pub genesis: SpinedGenesis,
    pub issuer: [u8; MLDSA44_PK_LEN],
    pub credentials: [u8; 32],
    pub min_epoch: u64,
    pub registry: [u8; 32],
    pub owner: PrincipalId,
    pub root: UniformCapRecord,
    pub object: (BushelId, InstanceId),
    /// The proof profile the node checks folded calls and credentials at.
    pub profile: BinZkProfile,
    pub terms: PqTlsnOracleCaveat,
    pub registration: Vec<u8>,
    pub initial: Digest50,
}

/// The result of replaying a private copy, including the first accepted
/// answer for the requested packet even if later retries were refused.
pub struct Audit {
    host: DaemonHost,
    pub answer: Option<RecoveredTurn>,
    pub head: Digest50,
}

/// Evidence about a past authorization. The holder still needs a new
/// signature, a current grant and fresh approval for the next operation.
pub struct RecoveredTurn {
    pub receipt: TurnOutcome,
    pub owner: PrincipalId,
    pub delegate: PrincipalId,
    pub object: (BushelId, InstanceId),
    pub statement: crate::uniform_blind_vc::UniformBlindVcStatement,
    pub approvals: Vec<(PrincipalId, u64)>,
}

/// Current state for the object of a recovered turn, read at one head.
/// Tab deltas are independent of spendable vault balances.
#[derive(Debug, PartialEq, Eq)]
pub struct TabPosition {
    pub tab: crate::bushel_host::TabState,
    pub sequence: u64,
    pub payer_balance: u64,
    pub payee_balance: u64,
    pub spent: Vec<(PrincipalId, u64)>,
}

impl Audit {
    pub fn tab_position(&self) -> Option<TabPosition> {
        use crate::bushel_host::principal_account;
        let turn = self.answer.as_ref()?;
        let (class, instance) = turn.object;
        let bushel = self.host.bushel_host();
        let tab = *bushel.tab(class, instance)?;
        let vaults = bushel.pay_vaults();
        Some(TabPosition {
            payer_balance: vaults.balance(&principal_account(tab.payer)),
            payee_balance: vaults.balance(&principal_account(tab.payee)),
            sequence: bushel.tab_seq(class, instance)?,
            tab,
            spent: turn
                .approvals
                .iter()
                .copied()
                .filter(|&(verifier, nonce)| bushel.discharge_consumed(verifier, nonce))
                .collect(),
        })
    }

    pub fn host(&self) -> &DaemonHost {
        &self.host
    }
}

fn packet_id(packet: &[u8]) -> Digest50 {
    digest50_framed(b"spined/folded-request/v1", &[packet])
}

/// Save this locator before submission. It identifies the exact signed
/// request including its proof and discharges, even after a lost reply.
pub fn request_id(call: &SignedCall<NodeProof>) -> Result<Digest50, SpinedError> {
    Ok(packet_id(&request(call)?))
}

fn request(call: &SignedCall<NodeProof>) -> Result<Vec<u8>, SpinedError> {
    let mut packet = vec![OP_SUBMIT_FOLDED];
    packet.extend(encode_folded_call(call).map_err(malformed_settlement)?);
    Ok(packet)
}

impl SpineRpcClient {
    pub fn submit_folded(
        &mut self,
        call: &SignedCall<NodeProof>,
    ) -> Result<TurnOutcome, SpinedError> {
        self.turn(&request(call)?)
    }
}

fn invalid(e: impl std::fmt::Debug) -> SpinedError {
    SpinedError::Genesis(format!("delegated deployment: {e:?}"))
}

impl Deployment {
    // Distinct genesis grammar. A missing deployment cannot silently open
    // this history as an ordinary daemon, which takes no folded call.
    fn frame(&self) -> Vec<u8> {
        let mut frame = b"DRGDELG1".to_vec();
        frame.extend(digest50_framed(
            b"spined/delegation/v2",
            &[
                &self.genesis.to_bytes(),
                &self.issuer,
                &self.credentials,
                &self.min_epoch.to_le_bytes(),
                &self.registry,
                &self.owner.to_le_bytes(),
                &self.root.cap_id(),
                &self.object.0.to_le_bytes(),
                &self.object.1.to_le_bytes(),
                &[self.profile.id()],
                &self.terms.digest(),
                &self.initial,
            ],
        ));
        frame
    }

    fn base(&self, checkpoint: &[u8]) -> Result<DaemonHost, SpinedError> {
        if self.genesis.transition.is_some()
            || self.root.parent != [0; 32]
            || !self.root.is_valid_interval()
        {
            return Err(invalid(
                "expected fixed grant root and no transition stream",
            ));
        }
        let profile = self.profile;
        let mut host = self
            .genesis
            .build_at(profile, NodeAuthenticator::Ordinary)?;
        let mut auth = ZkUniformBlindVcAuthenticator::new(
            PqVerifierKey::mldsa44(self.issuer.to_vec()).map_err(invalid)?,
            self.registry,
            profile,
        )
        .map_err(invalid)?;
        auth.pin_issuer_snapshot(self.credentials, self.min_epoch);
        let era = host.state().era_ring.era;
        auth.set_current_slot(era);
        for pk in &self.genesis.principals {
            auth.enroll(PqVerifierKey::mldsa44(pk.to_vec()).map_err(invalid)?)
                .map_err(invalid)?;
        }
        auth.pin_root(
            self.owner,
            &self.root,
            GrantScope::on(crate::bushel_host::cell_target(self.object.0, self.object.1)),
        )
        .map_err(invalid)?;
        let bushel = host.bushel_host_mut();
        *bushel.authenticator_mut() = NodeAuthenticator::Delegated(Arc::new(auth));
        bushel
            .register_pqtlsn_oracle_caveat(self.terms.clone(), &self.registration)
            .map_err(invalid)?;
        let condition = ThirdPartyCaveat {
            verifier: self.terms.notary,
            caveat_id: self.terms.caveat_id,
        };
        bushel
            .require_delegated_oracle(
                self.owner,
                crate::bushel_host::cell_target(self.object.0, self.object.1),
                condition,
                &self.terms.digest(),
            )
            .map_err(invalid)?;
        *bushel = BushelHost::restore_checkpoint(bushel, checkpoint, &self.initial)?;
        bushel.set_anchor(AnchorView {
            root_era: era,
            now_era: era,
        });
        // Reject a handoff from a different clock instead of rejuvenating
        // stale roots or expired approvals on a fresh spine.
        if bushel.export_checkpoint()?.1 != self.initial {
            return Err(invalid("checkpoint must be at spine genesis era"));
        }
        Ok(host)
    }

    pub fn create(&self, path: &Path, checkpoint: &[u8]) -> Result<Digest50, SpinedError> {
        self.base(checkpoint)?;
        let (frame, head) = journal_frame(JournalFormat::Tagged, &[0; 50], &self.frame())?;
        journal::publish(path, &frame)?;
        Ok(head)
    }

    fn replay(
        &self,
        file: File,
        checkpoint: &[u8],
        known: &Digest50,
        locator: Option<Digest50>,
    ) -> Result<(journal::Scan, Audit), SpinedError> {
        let mut scan = journal::Scan::new(file)?;
        if scan.format != JournalFormat::Tagged || scan.next()? != Some(self.frame().as_slice()) {
            return Err(invalid("deployment pin mismatch"));
        }
        let mut host = self.base(checkpoint)?;
        let mut answer = None;
        let mut seen = scan.head == *known;
        while let Some(bytes) = scan.next()? {
            if !is_turn(bytes) {
                return Err(invalid("unexpected non-turn frame"));
            }
            // Match live staging, including rollback on a host error.
            let mut staged = host.clone();
            let result = catch_unwind(AssertUnwindSafe(|| apply(&mut staged, bytes)))
                .map_err(|_| invalid("journal request panicked"))?;
            if let Ok(outcome) = result {
                if let MutationOutcome::Turn(turn) = outcome
                    && turn.accepted()
                    && answer.is_none()
                    && bytes[0] == OP_SUBMIT_FOLDED
                    && locator.is_some_and(|id| id == packet_id(bytes))
                {
                    let call = crate::uniform_blind_vc::decode_folded_call(&bytes[1..])
                        .map_err(malformed_settlement)?;
                    let CallAuthority::Folded(proof) = call.authority else {
                        unreachable!()
                    };
                    answer = Some(RecoveredTurn {
                        receipt: turn,
                        owner: call.root,
                        delegate: call.caller,
                        object: (call.bushel_id, call.instance_id),
                        statement: proof.statement,
                        approvals: call
                            .evidence
                            .discharges
                            .iter()
                            .map(|d| (d.token.verifier, d.token.discharge_nonce))
                            .collect(),
                    });
                }
                host = staged;
            }
            seen |= scan.head == *known;
        }
        if !seen {
            return Err(invalid("missing trusted journal prefix"));
        }
        let head = scan.head;
        Ok((scan, Audit { host, answer, head }))
    }

    /// Read-only. A trusted prefix permits discovery after a lost reply.
    /// Authenticate the returned tip separately before treating it as current.
    pub fn audit(
        &self,
        path: &Path,
        checkpoint: &[u8],
        known: &Digest50,
        locator: Digest50,
    ) -> Result<Audit, SpinedError> {
        Ok(self
            .replay(File::open(path)?, checkpoint, known, Some(locator))?
            .1)
    }

    /// Single writer. Require the exact independently retained latest head
    /// before truncating a torn tail or accepting another request.
    /// The callback must durably compare and advance the trusted head
    /// outside the restore set. It runs under the writer lock after sync
    /// and before responding. Do not reenter the daemon from the callback.
    pub fn open(
        &self,
        path: &Path,
        checkpoint: &[u8],
        latest: &Digest50,
        advance: impl Fn(Digest50, Digest50) -> io::Result<()> + Send + Sync + 'static,
    ) -> Result<Spined, SpinedError> {
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        let (scan, audit) = self.replay(file, checkpoint, latest, None)?;
        if audit.head != *latest {
            return Err(invalid("unexpected journal suffix"));
        }
        let count = scan.count as usize - 1;
        let mut node = Spined::resume(path, scan, audit.host, None, 0, count)?;
        node.advance = Some(Arc::new(advance));
        Ok(node)
    }
}

// SPB1 encodes only ordinary calls. Lift those after canonical decoding,
// without extending the proof language accepted inside a checkpoint.
pub(super) fn lift_block(block: CheckpointBlock) -> CheckpointBlock<NodeProof> {
    use crate::layerless_spine::{BushelTabTurnProof, TurnEnvelope, TurnProof::*};
    let turns = block
        .turns
        .into_iter()
        .map(|t| {
            let proof = match t.proof {
                ConservationK4(p) => ConservationK4(p),
                PermutedConservationK4(p) => PermutedConservationK4(p),
                PaywordTab(p) => PaywordTab(p),
                CoReceipt(p) => CoReceipt(p),
                BatchCoReceipt(p) => BatchCoReceipt(p),
                PureHashSlabBatch(p) => PureHashSlabBatch(p),
                PermutedConservationK4Slbz(p) => PermutedConservationK4Slbz(p),
                BushelTab(p) => BushelTab(Box::new(BushelTabTurnProof {
                    call: node_call(p.call),
                    anchor_tct_root: p.anchor_tct_root,
                    tab_state_before: p.tab_state_before,
                    tab_stmt: p.tab_stmt,
                    tab_proof: p.tab_proof,
                    conservation: p.conservation,
                })),
            };
            TurnEnvelope {
                proof,
                nfs: t.nfs,
                cms: t.cms,
                era_idx: t.era_idx,
                bucket: t.bucket,
                expiry_era: t.expiry_era,
            }
        })
        .collect();
    CheckpointBlock {
        turns,
        nft_proof: block.nft_proof,
        mortal_proofs: block.mortal_proofs,
        ephemeral_links: block.ephemeral_links,
        dpwt: block.dpwt,
        now_ms: block.now_ms,
    }
}
