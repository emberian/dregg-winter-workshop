//! Persist references, never controller authority. A live Lair and portal
//! must still own both records. Their disappearance cannot be repaired by
//! trusting a client-side copy of a purported receipt.
use super::{
    CallAuthenticator, ClientFrontier, FloorChecker, InferenceCall, InferencePolicy, LiveLease,
    Outstanding, PolicyPin, VrfServerCommitment, Word,
};
use dreggference_wire::receipt::sha256;
use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CallRef {
    id: u64,
    tick: u32,
    nonce: Word,
    pin: Word,
}
impl CallRef {
    fn from_call(call: &InferenceCall) -> Self {
        Self {
            id: call.id(),
            tick: call.local_tick(),
            nonce: call.nonce(),
            pin: call.recovery_pin(),
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    lease: Word,
    controller: Option<Word>,
    acknowledged: u32,
    last: Option<CallRef>,
    pending: Option<(Word, CallRef)>,
}

fn lease_pin(scope: Word, leaf: Word, index: u64, tag: Word) -> Word {
    sha256(&[b"paid/lease/v1", &scope, &leaf, &index.to_le_bytes(), &tag])
}

fn controller_pin(pin: PolicyPin) -> Word {
    sha256(&[
        b"paid/controller/v1",
        &pin.kernel,
        &pin.lair.to_le_bytes(),
        &pin.membrane.to_le_bytes(),
        &pin.book,
    ])
}

fn authenticate(custody: &Word, body: &[u8]) -> blake3::Hash {
    let mut h = blake3::Hasher::new_keyed(custody);
    h.update(b"paid/client-frontier/v1").update(body).finalize()
}

impl ClientFrontier {
    /// A missing or rejected callback never authorizes a payment retry.
    pub fn confirmed_pending<A: CallAuthenticator, F: FloorChecker>(
        &self,
        policy: &InferencePolicy<'_, A, F>,
    ) -> Result<(u32, Word), String> {
        let pending = self
            .pending
            .as_ref()
            .ok_or("no outstanding inference request")?;
        policy
            .checkpoint(&pending.call)
            .map_err(|_| "unconfirmed callback, no payment retry".to_string())
    }

    /// Store the private bytes atomically. Keep the latest returned pin
    /// independently, e.g. at the controller. A MAC cannot prevent rollback.
    pub fn seal(&self, custody: &Word) -> Result<(Vec<u8>, Word), String> {
        if *custody == [0; 32] {
            return Err("missing custody".into());
        }
        let record = Record {
            lease: lease_pin(self.scope, self.leaf, self.index, self.terms.app_tag()),
            controller: self.policy.map(controller_pin),
            acknowledged: self.acknowledged,
            last: self.last.as_deref().map(CallRef::from_call),
            pending: self
                .pending
                .as_ref()
                .map(|p| (p.offer.0, CallRef::from_call(&p.call))),
        };
        let mut data = serde_json::to_vec(&record).map_err(|e| e.to_string())?;
        let mac = authenticate(custody, &data);
        data.extend_from_slice(mac.as_bytes());
        let pin = sha256(&[&data]);
        Ok((data, pin))
    }

    /// Require a fresh, independently checked lease and the original
    /// controller. A receipt that was evicted or revoked fails closed.
    pub fn restore<A: CallAuthenticator, F: FloorChecker>(
        data: &[u8],
        expected_pin: Word,
        custody: &Word,
        lease: &LiveLease,
        policy: &InferencePolicy<'_, A, F>,
    ) -> Result<Self, String> {
        if !(33..=4096).contains(&data.len())
            || *custody == [0; 32]
            || sha256(&[data]) != expected_pin
        {
            return Err("missing or stale frontier".into());
        }
        let (body, tag) = data.split_at(data.len() - 32);
        if authenticate(custody, body) != blake3::Hash::from_bytes(tag.try_into().unwrap()) {
            return Err("frontier authentication failed".into());
        }
        super::check_resume_era(lease, policy.portal.current_era())?;
        let record: Record = serde_json::from_slice(body).map_err(|_| "malformed frontier")?;
        let pin = PolicyPin {
            kernel: policy.portal.vk_kernel(),
            lair: policy.lair.lair_id,
            membrane: policy.membrane,
            book: policy.constraint_book,
        };
        // Before the first request an unbound controller is normal. Keep
        // any explicit pin, and require one once a call has been admitted.
        let controller = record.controller.map(|_| pin);
        let tick = record.last.as_ref().map_or(0, |last| last.tick);
        if record.lease != lease_pin(lease.scope, lease.leaf, lease.index, lease.terms.app_tag())
            || record.controller != controller.map(controller_pin)
            || (controller.is_none() && (record.last.is_some() || record.pending.is_some()))
            || u64::from(tick) > lease.terms.max_ticks
            || !matches!(tick.checked_sub(record.acknowledged), Some(0 | 1))
        {
            return Err("frontier differs from lease, controller or tick".into());
        }
        let recover = |r: CallRef| {
            policy
                .retained_call(r.id, r.tick, r.nonce, r.pin)
                .map_err(|e| e.to_string())
        };
        let last = if let Some(last) = record.last {
            let (call, _) = recover(last)?;
            policy.checkpoint(&call).map_err(|e| e.to_string())?;
            Some(Arc::new(call))
        } else {
            None
        };
        let pending = if let Some((offer, r)) = record.pending {
            if record.acknowledged != tick
                || tick.checked_add(1) != Some(r.tick)
                || u64::from(r.tick) > lease.terms.max_ticks
            {
                return Err("outstanding call does not follow the last acknowledgement".into());
            }
            let (call, request) = recover(r)?;
            Some(Outstanding {
                call: Arc::new(call),
                offer: VrfServerCommitment(offer),
                request,
            })
        } else {
            None
        };
        Ok(Self {
            scope: lease.scope,
            terms: lease.terms,
            leaf: lease.leaf,
            index: lease.index,
            policy: controller,
            acknowledged: record.acknowledged,
            last,
            pending,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::{
        meter::{InferenceMeter, WorkerJournal, WorkerMeter},
        tests::synth_bonsai_model,
        StapledReplayModel,
    };
    use crate::paid_service::config;
    use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
    mod observer {
        include!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../dreggference-sdk/tests/support/observer.rs"
        ));
    }

    #[test]
    fn recorded_initial_frontier_advances_bank_and_retries_cleanly() {
        use super::super::{Funding, PaidClient};
        use crate::bonsai_engine::meter::ControllerHistory;
        let dir = tempfile::tempdir().unwrap();
        let journal = dir.path().join("payer");
        let custody = [51; 32];
        let weights = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let model = StapledReplayModel::commit(&weights).unwrap();
        let prompt = [3, 4];
        let meter = InferenceMeter::new(
            &model,
            &config(),
            &prompt,
            65536,
            [1; 32],
            5,
            2,
            500,
            [2; 32],
            [3; 32],
            &journal,
            &custody,
        )
        .unwrap();
        let terms = *meter.terms();
        let admit = |slot| {
            LiveLease::admit_confirmed([1; 32], [9; 32], 1, terms, [7; 32], [8; 24], |_, _, _| {
                Ok(slot)
            })
            .unwrap()
            .0
        };
        let mut client = PaidClient {
            heartbeat: None,
            publication_floor: std::sync::atomic::AtomicU64::new(0),
            meter,
            scope: [1; 32],
            funding: Funding::Draft,
            failed: false,
            policy: None,
            acknowledged: 0,
            last: None,
            pending: None,
        };
        let grant = client.approval_summary([9; 32]).unwrap();
        client.approve(&grant).unwrap();
        client.bind(&admit(20)).unwrap();

        let mut lair = observer::observer(20);
        let mut registry = MembraneRegistry::new();
        registry.create_membrane(1, lair.lair_id, [4; 50]).unwrap();
        let genesis = || AnchorPortalHost::new([5; 32], 20, 6, false).unwrap();
        let mut portal = genesis();
        let mut policy = InferencePolicy {
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: [4; 50],
            publication: None,
        };
        let mut history = ControllerHistory::new(&policy, [1; 32], terms).unwrap();
        let (first, pin) = client.checkpoint(&policy, &mut history, &custody).unwrap();
        assert!(history.is_empty());
        assert!(client.frontier().unwrap().policy.is_none());
        // A preselected controller is also preserved without any call.
        let mut selected = client.frontier().unwrap();
        selected.policy = Some(client.check_policy(&policy).unwrap());
        let (bytes, expected) = selected.seal(&custody).unwrap();
        let opened =
            ClientFrontier::restore(&bytes, expected, &custody, &admit(20), &policy).unwrap();
        assert!(opened.policy == selected.policy);
        drop(client);
        let bank = admit(21);
        let (mut client, mut history) = PaidClient::resume_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &first,
            pin,
        )
        .unwrap();
        assert_eq!(policy.portal.current_era(), 21);
        assert!(client.tokens().is_empty());
        // Failure before publication: no challenge was returned, the
        // independently retained pin and buyer file both still name tick 0.
        let offer = VrfServerCommitment([11; 32]);
        let original = std::fs::read(&journal).unwrap();
        let wrong = [72; 32];
        assert!(client.checkpoint(&policy, &mut history, &wrong).is_err());
        assert!(client
            .request_recorded(&mut policy, offer, &mut history, &wrong, |_, _| panic!(
                "invalid custody published"
            ))
            .is_err());
        assert!(policy.portal.async_powercall(1).is_none());
        assert!(history.is_empty());
        assert_eq!(std::fs::read(&journal).unwrap(), original);
        let mut unpublished = None;
        assert!(client
            .request_recorded(&mut policy, offer, &mut history, &custody, |body, _| {
                assert_eq!(std::fs::read(&journal).unwrap(), original);
                unpublished = Some(body);
                Err("pin publication failed".into())
            })
            .is_err());
        assert!(client.request(&mut policy, offer).is_err());
        drop(client);
        *policy.portal = genesis();
        *policy.lair = observer::observer(20);
        assert_eq!(std::fs::read(&journal).unwrap(), original);
        assert!(PaidClient::resume_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &unpublished.unwrap(),
            pin
        )
        .is_err());
        let (mut client, mut history) = PaidClient::resume_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &first,
            pin,
        )
        .unwrap();
        assert!(client.pending_offer().is_none());

        // Crash after publication but before updating the payer. A failed
        // callback is deliberately ambiguous: only the independent pin
        // decides whether the staged record can be used.
        let mut published = None;
        assert!(client
            .request_recorded(&mut policy, offer, &mut history, &custody, |body, pin| {
                published = Some((body, pin));
                Err("lost publication acknowledgement".into())
            })
            .is_err());
        assert_eq!(std::fs::read(&journal).unwrap(), original);
        let (pending, latest) = published.unwrap();
        // Compare the challenge with the exact authenticated controller
        // record. Neither the unpinned attempt nor a new RNG draw is usable.
        let n = u32::from_le_bytes(pending[..4].try_into().unwrap()) as usize;
        let front = &pending[4..4 + n];
        let pinned =
            ClientFrontier::restore(front, sha256(&[front]), &custody, &bank, &policy).unwrap();
        let nonce = pinned.pending.unwrap().call.nonce();
        let old = pin;
        let pin = latest;
        drop(client);
        *policy.portal = genesis();
        *policy.lair = observer::observer(20);

        // Authenticate and replay a real pending call, then fail at the
        // payer journal. Retry without constructing another policy instance.
        let bank = admit(22);
        // Inspecting a result at the exact admission crash boundary must
        // not install the pending nonce in the payer journal.
        let err = PaidClient::replay_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &pending,
            pin,
            Some(1),
        )
        .err()
        .unwrap();
        assert_eq!(err, "purchase has no completely acknowledged result");
        assert_eq!(policy.portal.current_era(), 20);
        assert!(policy.portal.async_powercall(1).is_none());
        assert_eq!(std::fs::read(&journal).unwrap(), original);
        assert!(PaidClient::resume_recorded_inner(
            &model,
            &[4, 3],
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &pending,
            pin
        )
        .is_err());
        assert_eq!(policy.portal.current_era(), 20);
        assert!(policy.portal.async_powercall(1).is_none());
        assert!(policy.lair.soons.get(1).is_none());
        assert!(!policy.lair.soons.is_settled(1));
        assert_eq!(std::fs::read(&journal).unwrap(), original);
        let (mut resumed, mut history) = PaidClient::resume_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &pending,
            pin,
        )
        .unwrap();
        assert_eq!(policy.portal.current_era(), 22);
        assert!(resumed
            .fulfill_recorded(
                &mut policy,
                Vec::new(),
                &mut history,
                &wrong,
                |_, _| panic!("invalid custody paid")
            )
            .is_err());
        assert_eq!(resumed.pending_offer(), Some(offer));
        let repaired = std::fs::read(&journal).unwrap();
        assert_ne!(repaired, original);
        assert!(resumed
            .request_recorded(
                &mut policy,
                VrfServerCommitment([12; 32]),
                &mut history,
                &custody,
                |_, _| panic!("replaced admitted offer")
            )
            .is_err());
        assert_eq!(
            resumed
                .request_recorded(&mut policy, offer, &mut history, &custody, |_, _| panic!(
                    "published duplicate"
                ))
                .unwrap(),
            nonce
        );
        assert!(resumed.tokens().is_empty());
        drop(resumed);
        *policy.portal = genesis();
        *policy.lair = observer::observer(20);
        // A stale controller cannot erase a challenge once the payer has
        // committed it, even if its old pin is supplied as authoritative.
        assert!(PaidClient::resume_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &first,
            old
        )
        .is_err());
        assert_eq!(std::fs::read(&journal).unwrap(), repaired);
        let (resumed, history) = PaidClient::resume_recorded_inner(
            &model,
            &prompt,
            65536,
            &bank,
            &journal,
            &custody,
            &mut policy,
            &pending,
            pin,
        )
        .unwrap();
        assert_eq!(history.len(), 1);
        assert_eq!(resumed.pending_offer(), Some(offer));
        assert_eq!(std::fs::read(&journal).unwrap(), repaired);
    }

    #[test]
    fn pending_frontier_needs_live_controller_and_exact_decision() {
        let dir = tempfile::tempdir().unwrap();
        let journal = dir.path().join("payer");
        let custody = [51; 32];
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let verifier = StapledReplayModel::commit(&model).unwrap();
        let cfg = config();
        let prompt = [3, 4];
        let mut client = InferenceMeter::new(
            &verifier, &cfg, &prompt, 65536, [1; 32], 5, 2, 500, [2; 32], [3; 32], &journal,
            &custody,
        )
        .unwrap();
        let terms = *client.terms();
        let (lease, _) =
            LiveLease::admit_confirmed([1; 32], [9; 32], 1, terms, [7; 32], [8; 24], |_, _, _| {
                Ok(20)
            })
            .unwrap();
        let mut worker = WorkerMeter::open(
            lease.scope,
            lease.leaf,
            lease.asset,
            [2; 32],
            2,
            terms,
            &lease.secret,
            lease.salt,
            WorkerJournal::Create(&dir.path().join("worker")),
        )
        .unwrap();
        let mut generation = worker.generation(&model, &cfg, &prompt, 65536).unwrap();
        let mut lair = observer::observer(20);
        let mut registry = MembraneRegistry::new();
        registry.create_membrane(1, lair.lair_id, [4; 50]).unwrap();
        let mut portal = AnchorPortalHost::new([5; 32], 20, 6, false).unwrap();
        let mut policy = InferencePolicy {
            lair: &mut lair,
            portal: &mut portal,
            registry: &registry,
            membrane: 1,
            constraint_book: [4; 50],
            publication: None,
        };
        let offer = worker.offer(20).unwrap();
        let call = policy.request(&mut client, offer).unwrap();
        let nonce = call.nonce();
        let request = policy
            .portal
            .async_powercall(call.id())
            .unwrap()
            .request_port_commit48;
        let frontier = ClientFrontier {
            scope: lease.scope,
            terms,
            leaf: lease.leaf,
            index: lease.index,
            policy: Some(PolicyPin {
                kernel: [5; 32],
                lair: policy.lair.lair_id,
                membrane: 1,
                book: [4; 50],
            }),
            acknowledged: 0,
            last: None,
            pending: Some(Outstanding {
                call: Arc::new(call),
                offer,
                request,
            }),
        };
        let (bytes, pin) = frontier.seal(&custody).unwrap();
        drop((client, frontier));
        let mut changed = bytes.clone();
        changed[5] ^= 1;
        assert!(
            ClientFrontier::restore(&changed, sha256(&[&changed]), &custody, &lease, &policy)
                .is_err()
        );
        assert!(ClientFrontier::restore(&bytes, [0; 32], &custody, &lease, &policy).is_err());
        let restored = ClientFrontier::restore(&bytes, pin, &custody, &lease, &policy).unwrap();
        assert!(restored.confirmed_pending(&policy).is_err());
        let pending = restored.pending.as_ref().unwrap();
        assert_eq!(pending.offer, offer);
        assert_eq!(pending.call.nonce(), nonce);
        let mut resumed = InferenceMeter::resume(
            &verifier,
            &cfg,
            &prompt,
            65536,
            lease.scope,
            terms,
            &journal,
            &custody,
            0,
            [0; 32],
            Some(nonce),
        )
        .unwrap();
        let (_, response) = generation.respond(&mut worker, nonce, 20).unwrap();
        let digest = sha256(&[&response]);
        let (_, frame) = policy
            .fulfill(&mut resumed, &pending.call, response)
            .unwrap();
        assert_eq!(restored.confirmed_pending(&policy).unwrap(), (1, digest));
        assert!(worker.acknowledge(&frame.to_wire_bytes()).unwrap());
        let next = policy
            .request(&mut resumed, worker.offer(20).unwrap())
            .unwrap();
        assert_ne!(next.id(), pending.call.id());
        assert_eq!(resumed.released(), 1);
        // Directly supplied in-memory handles must not bypass the same
        // window as sealed frontiers. Assert the precise refusal so a
        // missing record or the test model cannot masquerade as success.
        drop(resumed);
        let test_verifier =
            crate::paid_service::PaidVerifier(verifier, crate::paid_service::BONSAI_2B);
        for (era, reason) in [
            (19, "controller predates the confirmed lease"),
            (500, "lease expired before resume"),
        ] {
            *policy.portal = AnchorPortalHost::new([5; 32], era, 6, false).unwrap();
            let direct = super::super::PaidClient::resume(
                &test_verifier,
                &prompt,
                65536,
                &lease,
                &journal,
                &custody,
                &policy,
                restored.clone(),
            );
            assert_eq!(direct.err().as_deref(), Some(reason));
            let sealed = ClientFrontier::restore(&bytes, pin, &custody, &lease, &policy);
            assert_eq!(sealed.err().as_deref(), Some(reason));
        }
        // Same portal identity, but no retained request. Never reconstruct
        // controller authority from authenticated buyer bytes alone.
        *policy.portal = AnchorPortalHost::new([5; 32], 20, 6, false).unwrap();
        assert!(ClientFrontier::restore(&bytes, pin, &custody, &lease, &policy).is_err());
    }
}
