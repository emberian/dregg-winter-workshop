//! Transfer only the paid prefix needed to continue a sampled generation.
//!
//! This packet discloses prior token IDs to the authorized successor. Send
//! it over a private channel. The digest must arrive from an authenticated
//! controller independently of these bytes. It is not a proof of the history.
//! The earlier worker's channel secret, PayWords and KV state stay behind.
use super::super::{engine_err, InferenceError, StapledStepChain};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms, receipt::sha256};

type Digest = [u8; 32];
/// Recovery and audit work bound per generation. Each funded channel
/// independently enforces the (smaller) registered circuit tick limit.
pub const MAX_GENERATION_STEPS: usize = 256;
const MAGIC: &[u8; 8] = b"DRGHNDO1";
const HEADER: usize = 8 + 5 * 32 + 4;

/// Authorization is scoped to one receiving lease, one generation and one
/// paid boundary. The authorizing controller retains the digest separately.
/// Replaying the packet cannot move the successor's local payment cursor.
#[derive(Clone)]
pub struct GenerationHandoff {
    source: Digest,
    destination: Digest,
    plan: Digest,
    prompt: Digest,
    chain: Digest,
    temperature_q16: u32,
    tokens: Vec<u32>,
}

fn destination(scope: Digest, terms: &Pool5PayWordChannelTerms) -> Digest {
    sha256(&[b"DRGHNDO1/to", &scope, &terms.app_tag()])
}

fn source(
    scope: Digest,
    terms: &Pool5PayWordChannelTerms,
    tick: u32,
    response: Digest,
    request: &[u8; 48],
    previous: Option<Digest>,
) -> Digest {
    sha256(&[
        b"DRGHNDO1/from",
        &scope,
        &terms.app_tag(),
        &tick.to_le_bytes(),
        &response,
        request,
        &[u8::from(previous.is_some())],
        &previous.unwrap_or_default(),
    ])
}

impl GenerationHandoff {
    pub(super) fn issue(
        from: &super::InferenceMeter<'_>,
        to: &super::InferenceMeter<'_>,
        request: &[u8; 48],
        tokens: Vec<u32>,
    ) -> Result<Self, InferenceError> {
        let scope = from.channel.current_voucher().allowance_id;
        if scope != to.channel.current_voucher().allowance_id
            || from.plan_digest() != to.plan_digest()
            || from.chain().prompt_digest() != to.chain().prompt_digest()
            || from.temperature_q16 != to.temperature_q16
        {
            return Err(engine_err("handoff job or scope mismatch"));
        }
        Self::from_verified_prefix(
            scope,
            from.terms(),
            from.released(),
            from.last_response_digest(),
            request,
            from.handoff_digest(),
            to.terms(),
            from.plan_digest(),
            from.chain().prompt_digest(),
            from.chain().digest(),
            from.temperature_q16,
            tokens,
        )
    }

    /// Used after replaying the predecessor independently, never to bless
    /// caller-supplied tokens without checking a trusted controller grant.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_verified_prefix(
        scope: Digest,
        from: &Pool5PayWordChannelTerms,
        tick: u32,
        response: Digest,
        request: &[u8; 48],
        previous: Option<Digest>,
        to: &Pool5PayWordChannelTerms,
        plan: Digest,
        prompt_digest: Digest,
        chain_digest: Digest,
        temperature_q16: u32,
        tokens: Vec<u32>,
    ) -> Result<Self, InferenceError> {
        let h = Self {
            source: source(scope, from, tick, response, request, previous),
            destination: destination(scope, to),
            plan,
            prompt: prompt_digest,
            chain: chain_digest,
            temperature_q16,
            tokens,
        };
        if h.tokens.is_empty()
            || h.tokens.len() >= MAX_GENERATION_STEPS
            || tick == 0
            || tick as usize > h.tokens.len()
            || u64::from(tick) > from.max_ticks
            || previous.is_some() != (h.tokens.len() > tick as usize)
            || !h.valid_chain()
            || from.payer_refund_owner_root != to.payer_refund_owner_root
            || from.payee_owner_root == to.payee_owner_root
            || from.pay_root == to.pay_root
        {
            return Err(engine_err(
                "handoff does not match successor, policy or prefix",
            ));
        }
        Ok(h)
    }

    pub fn tokens(&self) -> &[u32] {
        &self.tokens
    }
    pub fn chain_digest(&self) -> Digest {
        self.chain
    }

    pub fn targets(&self, terms: &Pool5PayWordChannelTerms, scope: Digest) -> bool {
        self.destination == destination(scope, terms)
    }

    pub fn matches_job(&self, plan: Digest, prompt: Digest, temperature_q16: u32) -> bool {
        self.plan == plan && self.prompt == prompt && self.temperature_q16 == temperature_q16
    }

    pub fn matches_source(
        &self,
        scope: Digest,
        terms: &Pool5PayWordChannelTerms,
        tick: u32,
        response: Digest,
        request: &[u8; 48],
        previous: Option<Digest>,
    ) -> bool {
        self.source == source(scope, terms, tick, response, request, previous)
    }

    fn valid_chain(&self) -> bool {
        let mut chain = StapledStepChain::new(self.prompt);
        for (i, &token) in self.tokens.iter().enumerate() {
            chain.advance(i as u64, token);
        }
        chain.digest() == self.chain
    }

    pub(super) fn worker_session(&self, lease: &Digest) -> Digest {
        sha256(&[b"DRGHNDO1/worker", lease, &self.digest()])
    }

    pub fn digest(&self) -> Digest {
        sha256(&[&self.to_bytes()])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(HEADER + 4 * self.tokens.len());
        out.extend_from_slice(MAGIC);
        for digest in [
            &self.source,
            &self.destination,
            &self.plan,
            &self.prompt,
            &self.chain,
        ] {
            out.extend_from_slice(digest);
        }
        out.extend_from_slice(&self.temperature_q16.to_le_bytes());
        for token in &self.tokens {
            out.extend_from_slice(&token.to_le_bytes());
        }
        out
    }

    /// The expected digest comes from the controller's retained grant. Do
    /// not derive it from the worker, an unauthenticated file or the packet.
    pub fn from_bytes(wire: &[u8], expected: Digest) -> Result<Self, InferenceError> {
        if !wire.starts_with(MAGIC)
            || !(HEADER + 4..HEADER + 4 * MAX_GENERATION_STEPS).contains(&wire.len())
            || (wire.len() - HEADER) % 4 != 0
            || sha256(&[wire]) != expected
        {
            return Err(engine_err("unexpected handoff packet or grant"));
        }
        let word = |i: usize| wire[8 + 32 * i..8 + 32 * (i + 1)].try_into().unwrap();
        let h = Self {
            source: word(0),
            destination: word(1),
            plan: word(2),
            prompt: word(3),
            chain: word(4),
            temperature_q16: u32::from_le_bytes(wire[HEADER - 4..HEADER].try_into().unwrap()),
            tokens: wire[HEADER..]
                .chunks_exact(4)
                .map(|v| u32::from_le_bytes(v.try_into().unwrap()))
                .collect(),
        };
        if !h.valid_chain() {
            return Err(engine_err("handoff selection chain mismatch"));
        }
        Ok(h)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_lease_can_transfer_without_resetting_the_global_step() {
        let terms = |owner| {
            Pool5PayWordChannelTerms::open_from_seed(
                &[owner; 32],
                16,
                1,
                600,
                [owner; 32],
                [42; 32],
            )
            .unwrap()
        };
        let packet = |n: usize| {
            let mut chain = StapledStepChain::new([1; 32]);
            for i in 0..n {
                chain.advance(i as u64, 3);
            }
            GenerationHandoff::from_verified_prefix(
                [1; 32],
                &terms(43),
                16,
                [2; 32],
                &[3; 48],
                (n > 16).then_some([4; 32]),
                &terms(44),
                [5; 32],
                [1; 32],
                chain.digest(),
                65536,
                vec![3; n],
            )
        };
        let handoff = packet(16).unwrap();
        assert_eq!(handoff.tokens().len(), 16);
        assert!(packet(MAX_GENERATION_STEPS - 1).is_ok());
        assert!(packet(MAX_GENERATION_STEPS).is_err());
    }

    #[test]
    fn handoff_is_bounded_and_pins_both_leases_and_the_entire_chain() {
        let scope = [1; 32];
        let prompt = [2; 32];
        let plan = [3; 32];
        let request = [4; 48];
        let response = [5; 32];
        let terms = |owner| {
            Pool5PayWordChannelTerms::open_from_seed(&[owner; 32], 5, 2, 500, [owner; 32], [42; 32])
                .unwrap()
        };
        let a = terms(43);
        let b = terms(44);
        let c = terms(45);
        let mut chain = StapledStepChain::new(prompt);
        chain.advance(0, 12);
        chain.advance(1, 41);
        let grant = |to, digest| {
            GenerationHandoff::from_verified_prefix(
                scope,
                &a,
                2,
                response,
                &request,
                None,
                to,
                plan,
                prompt,
                digest,
                65536,
                vec![12, 41],
            )
        };
        assert!(grant(&a, chain.digest()).is_err());
        assert!(grant(&b, [0; 32]).is_err());
        let h = grant(&b, chain.digest()).unwrap();
        let pin = h.digest();
        let bytes = h.to_bytes();
        assert_eq!(bytes.len(), 180);
        let received = GenerationHandoff::from_bytes(&bytes, pin).unwrap();
        assert_eq!(received.chain_digest(), chain.digest());
        assert_eq!(received.tokens(), &[12, 41]);
        assert!(received.targets(&b, scope));
        assert!(!received.targets(&c, scope));
        assert!(!received.targets(&b, [9; 32]));
        assert!(received.matches_job(plan, prompt, 65536));
        assert!(!received.matches_job(plan, [0; 32], 65536));
        assert!(!received.matches_job([0; 32], prompt, 65536));
        assert!(!received.matches_job(plan, prompt, 1));
        assert!(received.matches_source(scope, &a, 2, response, &request, None));
        assert!(!received.matches_source(scope, &a, 1, response, &request, None));
        assert!(!received.matches_source(scope, &a, 2, [0; 32], &request, None));
        assert!(!received.matches_source(scope, &a, 2, response, &[0; 48], None));
        assert!(
            GenerationHandoff::from_bytes(&bytes, grant(&c, chain.digest()).unwrap().digest())
                .is_err()
        );
        let mut tampered = bytes.clone();
        tampered[HEADER] ^= 1;
        assert!(GenerationHandoff::from_bytes(&tampered, pin).is_err());
        assert!(GenerationHandoff::from_bytes(&tampered, sha256(&[&tampered])).is_err());
        for short in 0..bytes.len() {
            let malformed = &bytes[..short];
            assert!(GenerationHandoff::from_bytes(malformed, sha256(&[malformed])).is_err());
        }
    }
}
