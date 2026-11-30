//! The proof system: one SHA-256 call, one P-256 ECDSA verification and the envelope automaton
//! on one committed bit table.
//!
//! **Segments.** `glue` (`2^12` bits) holds the numbers the coprocessors share, as bits:
//!
//! ```text
//! glue[0 .. 128)        header, 16 bytes (bit j of byte d at 8 d + j)
//! glue[128 .. 2176)     body, up to 256 bytes
//! glue[2176 .. 2432)    digest, 32 bytes, as SHA-256 writes it (big-endian words)
//! glue[2432 .. 2688)    qx, 32 bytes big-endian
//! glue[2688 .. 2944)    qy, 32 bytes big-endian
//! ```
//!
//! then the SHA-256 call's blocks (`sha0 ..`, [`ShaCall`] with the XOR-AND backend), the ECDSA
//! descriptor's tables (`p256/..`, [`EcdsaCo`]) and the automaton's (`env/..`, [`DfaCo`]).
//!
//! **Wiring** ([`System::wiring`]), beyond each coprocessor's own:
//!
//! * the header bits are the statement's header, the key bits the statement's key;
//! * the SHA-256 call reads `header ‖ body` (its length is the statement's) and writes the digest;
//! * the ECDSA descriptor's deferred `qx`, `qy` are the key bits, its `e` the digest bits;
//! * the automaton's symbol `r` is body byte `r` for `r < 2 N`, and `0` after.
//!
//! So an accepting table holds a body `b` with `SHA-256(h ‖ b) = e`, a signature that
//! `ecdsaP256Verify` accepts for `e` under `Q` (`p256Ecdsa_sound`), and an automaton run that
//! accepts `b ‖ 0^(256 - 2 N)`, which is `Within demoParams` of the samples `b` encodes
//! (`envDescriptor_sound`). The wiring is tested, not proved.

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_piop::Witness;
use dsig_realcrypto::p256_ecdsa::{PublicKey, U256};
use dsig_realcrypto::p256_ecdsa_circuit::Assignment;
use dsig_realcrypto::sha256::{CompressionTrace, sha256};
use dsig_spine::piop::PiopSpineProof;
use dsig_spine::wiring::{Wiring, WiringProof};
use dsig_spine::{Bits, Layout, SegId, SpineOpening, SpineProver, SpineVerifier};
use panzk_passkey::ecdsa::{self, EcdsaCo, NUMBER_BITS};
use panzk_passkey::json::DfaCo;
use panzk_passkey::sha::{ShaBackend, ShaCall, ShaProof};

use crate::artifacts;
use crate::batch::{HEADER_LEN, Header, MAX_SAMPLES, Sample, encode, message};

const PROTOCOL: &[u8] = b"aikwua-telemetry/v1";
const TARGET: BinTarget = BinTarget::Qrom128;

const GLUE: &str = "glue";
const GLUE_VARS: usize = 12;
const HEADER_AT: usize = 0;
const BODY_AT: usize = HEADER_AT + 8 * HEADER_LEN;
const DIGEST_AT: usize = BODY_AT + 8 * 2 * MAX_SAMPLES;
const QX_AT: usize = DIGEST_AT + 256;
const QY_AT: usize = QX_AT + 256;
const _: () = assert!(QY_AT + 256 <= 1 << GLUE_VARS);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TelemetryError {
    Artifact(String),
    /// The statement is not one this system proves (a sample count outside `1 ..= 128`).
    Statement(String),
    /// No honest run exists: a wrong shape, a signature that does not verify, or a batch
    /// outside the envelope.
    Witness(String),
    Prove(String),
    Rejected { coprocessor: &'static str, reason: String },
    Opening(String),
}

/// What the verifier knows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    /// The meter's P-256 key, affine coordinates big-endian.
    pub qx: [u8; 32],
    pub qy: [u8; 32],
    pub header: Header,
    /// Samples in the batch.
    pub samples: usize,
}

/// What the prover knows: the samples and the meter's signature over the message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedBatch {
    pub samples: Vec<Sample>,
    pub r: [u8; 32],
    pub s: [u8; 32],
}

/// What a verifier checks. [`System::checks`] is the real set and [`System::verify`] uses it.
/// The fields are public so that tests can drop one check and show that it is the one refusing a
/// forgery; a verifier built from anything but [`System::checks`] does not verify the relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checks {
    pub wiring: Wiring,
    pub p256: bool,
    pub envelope: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TelemetryProof {
    pub opening: SpineOpening,
    pub sha: Vec<ShaProof>,
    pub p256: Option<PiopSpineProof>,
    pub envelope: Option<PiopSpineProof>,
    pub wiring: WiringProof,
}

impl TelemetryProof {
    /// `(total, [opening, sha, p256, envelope, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 5]) {
        let parts = [
            self.opening.byte_len(),
            self.sha.iter().map(ShaProof::byte_len).sum(),
            self.p256.as_ref().map_or(0, PiopSpineProof::byte_len),
            self.envelope.as_ref().map_or(0, PiopSpineProof::byte_len),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// Wall-clock time of each phase of the prover.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    pub witness: std::time::Duration,
    pub commit: std::time::Duration,
    pub sha: std::time::Duration,
    pub p256: std::time::Duration,
    pub envelope: std::time::Duration,
    pub wiring: std::time::Duration,
    pub open: std::time::Duration,
}

impl Timings {
    pub fn total(&self) -> std::time::Duration {
        self.witness + self.commit + self.sha + self.p256 + self.envelope + self.wiring + self.open
    }
}

/// Everything that goes into the table, honest or forged. The fields are independent so that a
/// forgery can put inconsistent values in different places.
#[derive(Clone)]
pub struct Run {
    /// `header ‖ body` as the glue segment holds it.
    pub message: Vec<u8>,
    /// The SHA-256 call's compressions.
    pub sha: Vec<CompressionTrace>,
    /// The digest as the glue segment holds it.
    pub digest: [u8; 32],
    /// The key as the glue segment holds it.
    pub qx: [u8; 32],
    pub qy: [u8; 32],
    pub p256: Assignment,
    /// The bytes the automaton runs on.
    pub body: Vec<u8>,
}

/// Everything fixed by the sample count: the coprocessors and the layout.
pub struct System {
    samples: usize,
    sha: ShaCall,
    ecdsa: EcdsaCo,
    dfa: DfaCo,
    layout: Layout,
    glue: SegId,
}

fn set_bit(words: &mut [u64], p: usize, bit: bool) {
    if bit {
        words[p / 64] |= 1 << (p % 64);
    } else {
        words[p / 64] &= !(1 << (p % 64));
    }
}

impl System {
    /// The system for batches of `samples` samples.
    pub fn new(samples: usize) -> Result<Self, TelemetryError> {
        let art = TelemetryError::Artifact;
        if !(1..=MAX_SAMPLES).contains(&samples) {
            return Err(TelemetryError::Statement(format!("{samples} samples; this system proves 1 to {MAX_SAMPLES}")));
        }
        let sha = ShaCall::new("sha", HEADER_LEN + 2 * samples, ShaBackend::XorAnd).map_err(art)?;
        let ecdsa = EcdsaCo::new("p256").map_err(|e| art(format!("{e:?}")))?;
        let dfa = DfaCo::new(artifacts::envelope(), "env").map_err(art)?;
        // `envDescriptor_sound` speaks about `2^8` symbols: the body and its zero padding.
        if dfa.rows() != 2 * MAX_SAMPLES {
            return Err(art(format!("the automaton reads {} symbols, the theorem's descriptor {}", dfa.rows(), 2 * MAX_SAMPLES)));
        }
        let mut specs = vec![(GLUE, GLUE_VARS)];
        specs.extend(sha.segments());
        specs.extend(ecdsa.segments());
        specs.extend(dfa.segments());
        let layout = Layout::new(&specs).map_err(|e| art(format!("{e:?}")))?;
        let glue = layout.id(GLUE).ok_or_else(|| art("no glue segment".into()))?;
        Ok(Self { samples, sha, ecdsa, dfa, layout, glue })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn samples(&self) -> usize {
        self.samples
    }

    fn g(&self, index: usize) -> usize {
        self.layout.position(self.glue, index)
    }

    /// Table position of bit `j` of byte `d` of `header ‖ body`.
    pub fn message_bit(&self, d: usize, j: usize) -> usize {
        self.g(HEADER_AT + 8 * d + j)
    }

    fn be_number(&self, at: usize) -> [usize; NUMBER_BITS] {
        let bytes: [[usize; 8]; 32] = core::array::from_fn(|k| core::array::from_fn(|j| self.g(at + 8 * k + j)));
        ecdsa::number_bits_of_be_bytes(&bytes)
    }

    /// Whether the automaton accepts `body` padded with zeros.
    pub fn envelope_accepts(&self, body: &[u8]) -> Result<bool, TelemetryError> {
        self.dfa.accepts(body).map_err(TelemetryError::Witness)
    }

    /// The sample count is the system's, and the key is a point of P-256. The ECDSA descriptor
    /// checks the key on the curve too (its `key` table); refusing an invalid key here keeps a
    /// malformed statement from reaching the provers at all.
    fn check_statement(&self, stmt: &Statement) -> Result<(), TelemetryError> {
        if stmt.samples != self.samples {
            return Err(TelemetryError::Statement(format!("the statement has {} samples, the system {}", stmt.samples, self.samples)));
        }
        if PublicKey::from_affine(U256::from_be_bytes(&stmt.qx), U256::from_be_bytes(&stmt.qy)).is_none() {
            return Err(TelemetryError::Statement("the meter key is not a point of P-256".into()));
        }
        Ok(())
    }

    /// Every copy and constant constraint of the statement.
    pub fn wiring(&self, stmt: &Statement) -> Result<Wiring, TelemetryError> {
        self.check_statement(stmt)?;
        let mut w = Wiring::default();
        for (d, byte) in stmt.header.bytes().into_iter().enumerate() {
            for j in 0..8 {
                w.fix(self.g(HEADER_AT + 8 * d + j), (byte >> j) & 1 == 1);
            }
        }
        for (at, number) in [(QX_AT, &stmt.qx), (QY_AT, &stmt.qy)] {
            for (d, byte) in number.iter().enumerate() {
                for j in 0..8 {
                    w.fix(self.g(at + 8 * d + j), (byte >> j) & 1 == 1);
                }
            }
        }
        self.sha.wiring(&self.layout, &mut w, |d, j| self.message_bit(d, j), |d, j| self.g(DIGEST_AT + 8 * d + j));
        self.ecdsa
            .wiring(&self.layout, &mut w, &self.be_number(QX_AT), &self.be_number(QY_AT), &self.be_number(DIGEST_AT))
            .map_err(|e| TelemetryError::Artifact(format!("{e:?}")))?;
        self.dfa
            .wiring(&self.layout, &mut w, 2 * self.samples, |r, j| self.g(BODY_AT + 8 * r + j))
            .map_err(TelemetryError::Artifact)?;
        Ok(w)
    }

    pub fn checks(&self, stmt: &Statement) -> Result<Checks, TelemetryError> {
        Ok(Checks { wiring: self.wiring(stmt)?, p256: true, envelope: true })
    }

    /// The honest run: the message, its compressions and digest, the ECDSA assignment. Fails if
    /// the batch has the wrong length or the signature does not verify under the statement's key
    /// for this message. It does not check the envelope (the automaton does).
    pub fn run(&self, stmt: &Statement, batch: &SignedBatch) -> Result<Run, TelemetryError> {
        let wit = TelemetryError::Witness;
        self.check_statement(stmt)?;
        if batch.samples.len() != self.samples {
            return Err(wit(format!("{} samples, the statement {}", batch.samples.len(), self.samples)));
        }
        let msg = message(&stmt.header, &batch.samples);
        let digest = sha256(&msg);
        let num = |b: &[u8; 32]| U256::from_be_bytes(b);
        let p256 = ecdsa::assign(&num(&stmt.qx), &num(&stmt.qy), &num(&digest), &num(&batch.r), &num(&batch.s)).map_err(|e| wit(format!("{e:?}")))?;
        let sha = self.sha.compressions(&msg).map_err(wit)?;
        Ok(Run { message: msg, sha, digest, qx: stmt.qx, qy: stmt.qy, p256, body: encode(&batch.samples) })
    }

    /// The committed table of a run, honest or not.
    pub fn table(&self, run: &Run) -> Result<Vec<u64>, TelemetryError> {
        let fail = TelemetryError::Prove;
        let mut words = vec![0u64; self.layout.words()];
        if run.message.len() > HEADER_LEN + 2 * MAX_SAMPLES {
            return Err(fail("the message does not fit the glue segment".into()));
        }
        let mut put = |at: usize, bytes: &[u8]| {
            for (d, byte) in bytes.iter().enumerate() {
                for j in 0..8 {
                    set_bit(&mut words, self.g(at + 8 * d + j), (byte >> j) & 1 == 1);
                }
            }
        };
        put(HEADER_AT, &run.message);
        put(DIGEST_AT, &run.digest);
        put(QX_AT, &run.qx);
        put(QY_AT, &run.qy);
        self.sha.fill(&self.layout, &run.sha, &mut words).map_err(fail)?;
        self.ecdsa.fill(&self.layout, &run.p256, &mut words).map_err(|e| fail(format!("{e:?}")))?;
        let env = self.dfa.witness(&run.body).map_err(fail)?;
        self.dfa.fill(&self.layout, &env, &mut words).map_err(fail)?;
        Ok(words)
    }

    pub fn wiring_holds(&self, checks: &Checks, words: &[u64]) -> bool {
        checks.wiring.holds(&Bits { layout: &self.layout, words })
    }

    /// Prove `stmt` for the honest run on `batch`. A batch outside the envelope, a signature that
    /// does not verify, or a batch of the wrong length has nothing to prove: this returns
    /// [`TelemetryError::Witness`].
    pub fn prove(&self, stmt: &Statement, batch: &SignedBatch, seed: [u8; 32]) -> Result<(TelemetryProof, Timings), TelemetryError> {
        let clock = std::time::Instant::now();
        let run = self.run(stmt, batch)?;
        if !self.envelope_accepts(&run.body)? {
            return Err(TelemetryError::Witness("the batch is outside the envelope".into()));
        }
        let words = self.table(&run)?;
        let checks = self.checks(stmt)?;
        if !self.wiring_holds(&checks, &words) {
            return Err(TelemetryError::Witness("the honest table does not satisfy the wiring".into()));
        }
        let witness = clock.elapsed();
        let (proof, mut t) = self.prove_table(stmt, &run, words, &checks, seed)?;
        t.witness = witness;
        Ok((proof, t))
    }

    /// Run the provers on any table and run. A table that does not satisfy the relations gives an
    /// error or a proof that the verifier with the same `checks` rejects.
    pub fn prove_table(&self, stmt: &Statement, run: &Run, words: Vec<u64>, checks: &Checks, seed: [u8; 32]) -> Result<(TelemetryProof, Timings), TelemetryError> {
        let fail = TelemetryError::Prove;
        let p256_witness: Witness<'static> = EcdsaCo::witness(&run.p256);
        let env_witness = self.dfa.witness(&run.body).map_err(fail)?;
        let mut times = Timings::default();
        let mut clock = std::time::Instant::now();
        let mut lap = |slot: &mut std::time::Duration| {
            *slot = clock.elapsed();
            clock = std::time::Instant::now();
        };
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL);
        let mut p = SpineProver::commit(self.layout.clone(), words, TARGET, &statement_bytes(stmt), &mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.commit);
        let sha = self.sha.prove(&mut p, &run.sha, &mut rng, &mut t).map_err(|e| fail(format!("sha: {e}")))?;
        lap(&mut times.sha);
        let p256 = if checks.p256 {
            Some(p.run(&self.ecdsa.prover(&p256_witness), &mut rng, &mut t).map_err(|e| fail(format!("p256: {e:?}")))?)
        } else {
            None
        };
        lap(&mut times.p256);
        let envelope =
            if checks.envelope { Some(p.run(&self.dfa.prover(&env_witness), &mut rng, &mut t).map_err(|e| fail(format!("envelope: {e:?}")))?) } else { None };
        lap(&mut times.envelope);
        let wiring = p.run(&checks.wiring, &mut rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        lap(&mut times.wiring);
        let opening = p.open(&mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.open);
        Ok((TelemetryProof { opening, sha, p256, envelope, wiring }, times))
    }

    pub fn verify(&self, stmt: &Statement, proof: &TelemetryProof) -> Result<(), TelemetryError> {
        self.verify_with(stmt, proof, &self.checks(stmt)?)
    }

    pub fn verify_with(&self, stmt: &Statement, proof: &TelemetryProof, checks: &Checks) -> Result<(), TelemetryError> {
        self.check_statement(stmt)?;
        let rejected = |coprocessor: &'static str| move |reason: String| TelemetryError::Rejected { coprocessor, reason };
        let presence = |coprocessor: &'static str| TelemetryError::Rejected { coprocessor, reason: "proof presence".into() };
        let mut t = BinTranscript::new(PROTOCOL);
        let mut v = SpineVerifier::new(self.layout.clone(), &proof.opening.commitment, TARGET, &statement_bytes(stmt), &mut t)
            .map_err(|e| TelemetryError::Opening(format!("{e:?}")))?;
        self.sha.verify(&mut v, &proof.sha, &mut t).map_err(rejected("sha"))?;
        let p256_public = EcdsaCo::public();
        match (checks.p256, &proof.p256) {
            (true, Some(pr)) => v.run(&self.ecdsa.verifier(&p256_public), pr, &mut t).map_err(|e| rejected("p256")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(presence("p256")),
        }
        let env_public = self.dfa.public();
        match (checks.envelope, &proof.envelope) {
            (true, Some(pr)) => v.run(&self.dfa.verifier(&env_public), pr, &mut t).map_err(|e| rejected("envelope")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(presence("envelope")),
        }
        v.run(&checks.wiring, &proof.wiring, &mut t).map_err(|e| rejected("wiring")(format!("{e:?}")))?;
        v.finish(&proof.opening.pcs, &mut t).map_err(|e| TelemetryError::Opening(format!("{e:?}")))
    }
}

/// Every public value, absorbed before the first challenge: the automaton's pin, the sample
/// count, the header and the key.
fn statement_bytes(stmt: &Statement) -> Vec<u8> {
    let mut out = b"aikwua-telemetry statement".to_vec();
    out.extend_from_slice(&artifacts::envelope_pin());
    out.extend_from_slice(&(stmt.samples as u64).to_le_bytes());
    out.extend_from_slice(&stmt.header.bytes());
    out.extend_from_slice(&stmt.qx);
    out.extend_from_slice(&stmt.qy);
    out
}
