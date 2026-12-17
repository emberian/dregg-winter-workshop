//! The responder receives public registrations alone. Each reader has an
//! independent custody root. Neither reader needs the executor's signing key.
use dreggference_sdk::{calltree_delivery::DeliveryPolicy, dreggfi_router::draw_os_bytes};
use panzk_passkey::prf_custody::{AuthmeshRoleKeypair, FaceIdPrfCustody};
use panzk_zkvm::agent_continuation::AgentPendingForm;

pub(super) struct Roles {
    executor: [u8; 32],
    recipient: AuthmeshRoleKeypair,
    auditor: AuthmeshRoleKeypair,
}

impl Roles {
    pub(super) fn new(executor: [u8; 32]) -> Self {
        let reader = |role: &[u8]| {
            FaceIdPrfCustody::from_prf_secret(draw_os_bytes().unwrap())
                .unwrap()
                .derive_authmesh_role_key(role)
        };
        Self {
            executor,
            recipient: reader(b"calltree-recipient"),
            auditor: reader(b"calltree-auditor"),
        }
    }

    pub(super) fn policy(&self) -> DeliveryPolicy {
        DeliveryPolicy::new(
            self.executor,
            self.recipient.public_key(),
            self.auditor.public_key(),
        )
        .unwrap()
    }

    pub(super) fn role(&self) -> Vec<u8> {
        self.policy().recipient()
    }

    pub(super) fn deliver(&self, form: &AgentPendingForm, receipt: &[u8]) -> Vec<u8> {
        let policy = self.policy();
        let direct = policy.seal(form, receipt).unwrap();
        let audit = policy.open(form, &self.auditor, &direct).unwrap();
        let answer = policy.open(form, &self.recipient, &direct).unwrap();
        assert!(audit.as_slice() == receipt && *answer == *audit);
        eprintln!(
            "Authmesh delivered {} bytes to two readers via {} B envelope and {} B ciphertext",
            receipt.len(),
            direct.envelope.len(),
            direct.ciphertext.len()
        );
        drop((direct, audit, answer));

        let split = policy.seal_split(form, receipt).unwrap();
        let envelope = super::courier::pickup(&split.envelope);
        assert!(envelope == split.envelope);
        let [first, second, parity] = split.shards;
        // Each reader reconstructs without one of the two systematic stores.
        let audit = policy
            .open_split(form, &self.auditor, &envelope, &[&parity, &second])
            .unwrap();
        let answer = policy
            .open_split(form, &self.recipient, &envelope, &[&first, &parity])
            .unwrap();
        assert!(audit.as_slice() == receipt && *answer == *audit);
        eprintln!(
            "Authmesh recovered {} bytes from two distinct pairs with {} B envelope and [{}, {}, {}] B shards",
            answer.len(), envelope.len(), first.len(), second.len(), parity.len()
        );
        let checked = policy.verify_observation(form, audit, super::ERA).unwrap();
        assert_eq!(checked.action().recipient, policy.recipient());
        assert_eq!(
            checked.output(),
            panzk_zkvm::agent_continuation::ToolEvidence::CallTree(answer.to_vec()).output_digest()
        );
        answer.to_vec()
    }
}
