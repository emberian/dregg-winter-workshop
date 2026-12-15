//! A verifier's durable epoch evidence. The independent auditor keeps the ordered
//! tickets. An old copy of *both* stores is indistinguishable from the original
//! prefix, so never recover the trusted tickets from this directory.
//!
//! The proof binds a host challenge to a worker receipt digest. The caller checks
//! worker signatures, authority and any required court openings separately.

use crate::SecurityTier;
use crate::pq_meter::{Digest4, fp};
use crate::state_chain::{EpochLedger, StateChainError, StateChainProof, StateChainPublic};
use dsig_field::{
    Fp,
    keccak::{sha3_256_parts, shake256_parts},
};
use dsig_piop::ZkPiopProof;
use std::{
    collections::HashSet,
    fs::{self, File},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

const MAGIC: &[u8; 8] = b"AKWDEF01";
const HEADER: usize = 8 + 3 * 32;
const MAX_BYTES: u64 = 8 << 20;

#[derive(Clone, Copy, Debug)]
pub struct Enrollment {
    pub meter_id: u32,
    pub enrolled_pk_leaf: Digest4,
    pub genesis: Digest4,
    pub tier: SecurityTier,
    pub max_energy: u64,
    pub max_high_links: u64,
}

impl Enrollment {
    /// Public policy record for the independent auditor. Little-endian numbers,
    /// then a tier byte and two canonical four-limb commitments.
    pub fn to_bytes(&self) -> [u8; 93] {
        let mut bytes = [0; 93];
        bytes[..8].copy_from_slice(b"AKWPOL01");
        bytes[8..12].copy_from_slice(&self.meter_id.to_le_bytes());
        bytes[12..20].copy_from_slice(&self.max_energy.to_le_bytes());
        bytes[20..28].copy_from_slice(&self.max_high_links.to_le_bytes());
        bytes[28] = match self.tier {
            SecurityTier::Everyday80 => 80,
            SecurityTier::Standard128 => 128,
        };
        bytes[29..61].copy_from_slice(&self.enrolled_pk_leaf.map(Fp::to_bytes).concat());
        bytes[61..].copy_from_slice(&self.genesis.map(Fp::to_bytes).concat());
        bytes
    }

    pub fn from_bytes(bytes: &[u8; 93]) -> Result<Self, Error> {
        if &bytes[..8] != b"AKWPOL01" {
            return Err(Error::BadEvidence);
        }
        Ok(Self {
            meter_id: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
            max_energy: u64::from_le_bytes(bytes[12..20].try_into().unwrap()),
            max_high_links: u64::from_le_bytes(bytes[20..28].try_into().unwrap()),
            tier: match bytes[28] {
                80 => SecurityTier::Everyday80,
                128 => SecurityTier::Standard128,
                _ => return Err(Error::BadEvidence),
            },
            enrolled_pk_leaf: read_digest(&bytes[29..61])?,
            genesis: read_digest(&bytes[61..])?,
        })
    }
}

/// Public values provided by the worker receipt verifier and the host diode.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Job {
    pub receipt: [u8; 32],
    pub diode: Digest4,
}

impl Job {
    fn evidence(&self, bytes: &[u8]) -> [u8; 32] {
        sha3_256_parts(&[
            b"aikwua/defense-evidence/v1",
            &self.receipt,
            &self.diode.map(Fp::to_bytes).concat(),
            bytes,
        ])
    }

    /// Supply this value to the meter as TransitionWitness.host_nonce_commit.
    pub fn challenge(&self) -> Digest4 {
        let mut bytes = [0; 32];
        shake256_parts(
            &[
                b"aikwua/defense-job/v1",
                &self.receipt,
                &self.diode.map(Fp::to_bytes).concat(),
            ],
            &mut bytes,
        );
        std::array::from_fn(|i| fp(u64::from_le_bytes(bytes[i * 8..][..8].try_into().unwrap())))
    }
}

/// Keep independently of the proof. Its position (1-based) is the epoch number.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Ticket {
    pub job: Job,
    pub evidence: [u8; 32],
}

impl Ticket {
    pub fn to_bytes(&self) -> [u8; 96] {
        let mut bytes = [0; 96];
        bytes[..32].copy_from_slice(&self.job.receipt);
        bytes[32..64].copy_from_slice(&self.job.diode.map(Fp::to_bytes).concat());
        bytes[64..].copy_from_slice(&self.evidence);
        bytes
    }

    pub fn from_bytes(bytes: &[u8; 96]) -> Result<Self, Error> {
        Ok(Self {
            job: Job {
                receipt: bytes[..32].try_into().unwrap(),
                diode: read_digest(&bytes[32..64])?,
            },
            evidence: bytes[64..].try_into().unwrap(),
        })
    }
}

fn read_digest(bytes: &[u8]) -> Result<Digest4, Error> {
    let mut result = [Fp::ZERO; 4];
    for (x, word) in result.iter_mut().zip(bytes.chunks_exact(8)) {
        *x = Fp::from_bytes(word.try_into().unwrap()).ok_or(Error::BadEvidence)?;
    }
    Ok(result)
}

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    Chain(StateChainError),
    Budget,
    DuplicateJob,
    BadEvidence,
    StaleTickets,
}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

#[derive(Debug)]
pub struct Admission {
    pub ticket: Ticket,
    pub verification: Duration,
    pub retention: Duration,
    pub bytes: usize,
}

pub struct Archive {
    directory: PathBuf,
    enrollment: Enrollment,
    ledger: EpochLedger,
    jobs: HashSet<[u8; 32]>,
}

impl Archive {
    /// Replay every pinned proof from genesis, rebuilding both replay sets. A
    /// missing or torn pinned proof is an error, never an implicit truncation.
    /// Use an existing, dedicated directory on a local filesystem.
    pub fn reopen(
        directory: &Path,
        enrollment: Enrollment,
        tickets: &[Ticket],
    ) -> Result<Self, Error> {
        if tickets.len() as u64 > crate::state_chain::MAX_EPOCH
            || enrollment.max_energy >= dsig_field::fp::P
            || enrollment.max_high_links >= dsig_field::fp::P
        {
            return Err(Error::Budget);
        }
        if !directory.is_dir() {
            return Err(Error::Io(io::ErrorKind::NotADirectory.into()));
        }
        let mut archive = Self {
            directory: directory.to_path_buf(),
            enrollment,
            ledger: EpochLedger::new(
                enrollment.meter_id,
                enrollment.enrolled_pk_leaf,
                enrollment.genesis,
                enrollment.tier,
            ),
            jobs: HashSet::new(),
        };
        for ticket in tickets {
            if !archive.jobs.insert(ticket.job.receipt) {
                return Err(Error::DuplicateJob);
            }
            let mut bytes = Vec::new();
            File::open(archive.next_file())?
                .take(MAX_BYTES + 1)
                .read_to_end(&mut bytes)?;
            if bytes.len() as u64 > MAX_BYTES
                || bytes.len() < HEADER
                || !bytes.starts_with(MAGIC)
                || ticket.job.evidence(&bytes) != ticket.evidence
            {
                return Err(Error::BadEvidence);
            }
            // The other fields must be reconstructed from trusted state. No
            // duplicate copy in a frame can change a cap or select a tier.
            let mut digests = bytes[MAGIC.len()..HEADER].chunks_exact(32);
            let mut digest = || read_digest(digests.next().unwrap());
            let challenge = ticket.job.challenge();
            let public = StateChainPublic {
                meter_id: enrollment.meter_id,
                enrolled_pk_leaf: enrollment.enrolled_pk_leaf,
                epoch: archive.ledger.current_epoch + 1,
                max_total_energy: enrollment.max_energy,
                max_total_high_links: enrollment.max_high_links,
                host_nonce_commit: challenge,
                prev_state_commit: archive.ledger.current_state_commit,
                next_state_commit: digest()?,
                nullifier: digest()?,
                attestation_commit: digest()?,
            };
            let proof = StateChainProof {
                tier: enrollment.tier,
                piop: ZkPiopProof::from_bytes(&bytes[HEADER..]).map_err(|_| Error::BadEvidence)?,
            };
            archive
                .ledger
                .verify_and_advance(&public, &proof, challenge)
                .map_err(Error::Chain)?;
        }
        // A restored directory can contain a later publication beyond a
        // missing intermediate file. Ignore scratch and noncanonical names.
        for entry in fs::read_dir(directory)? {
            let name = entry?.file_name();
            let Some(stem) = name.to_str().and_then(|s| s.strip_suffix(".epoch")) else {
                continue;
            };
            if let Ok(epoch) = stem.parse::<u64>() {
                if epoch > archive.ledger.current_epoch && stem == epoch.to_string() {
                    return Err(Error::StaleTickets);
                }
            }
        }
        Ok(archive)
    }

    fn next_file(&self) -> PathBuf {
        self.directory
            .join(format!("{}.epoch", self.ledger.current_epoch + 1))
    }

    pub fn head(&self) -> (u64, Digest4) {
        (self.ledger.current_epoch, self.ledger.current_state_commit)
    }

    /// Verify before writing. Publish with no replacement, then sync the
    /// containing directory before acknowledging the epoch. A failed sync is
    /// indeterminate. Recover with the original ticket from prepare().
    pub fn admit(
        &mut self,
        job: Job,
        public: &StateChainPublic,
        proof: &StateChainProof,
    ) -> Result<Admission, Error> {
        let start = Instant::now();
        if self.jobs.contains(&job.receipt) {
            return Err(Error::DuplicateJob);
        }
        if (public.max_total_energy, public.max_total_high_links)
            != (self.enrollment.max_energy, self.enrollment.max_high_links)
        {
            return Err(Error::Budget);
        }
        self.ledger
            .validate(public, proof, job.challenge())
            .map_err(Error::Chain)?;
        let verification = start.elapsed();
        let start = Instant::now();
        let (ticket, bytes) = prepare(job, public, proof)?;
        let path = self.next_file();
        // A crash may leave a pending inode. Never reopen or truncate it.
        let tmp = path.with_extension(format!(
            "pending-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let file = File::create_new(&tmp)?;
        let publish = || -> io::Result<()> {
            (&file).write_all(&bytes)?;
            file.sync_all()?;
            fs::hard_link(&tmp, &path)
        };
        let published = publish();
        fs::remove_file(&tmp)?;
        published?;
        File::open(&self.directory)?.sync_all()?;
        self.ledger.record_verified(public);
        self.jobs.insert(job.receipt);
        Ok(Admission {
            ticket,
            verification,
            retention: start.elapsed(),
            bytes: bytes.len(),
        })
    }
}

/// Compute a pending ticket before admission so a coordinator can reconcile
/// interruption after publish but before acknowledgment. Only replay or a
/// successful admission verifies the claim.
pub fn prepare(
    job: Job,
    public: &StateChainPublic,
    proof: &StateChainProof,
) -> Result<(Ticket, Vec<u8>), Error> {
    let mut bytes = MAGIC.to_vec();
    for digest in [
        public.next_state_commit,
        public.nullifier,
        public.attestation_commit,
    ] {
        for limb in digest {
            bytes.extend_from_slice(&limb.to_bytes());
        }
    }
    bytes.extend_from_slice(&proof.piop.to_bytes());
    if bytes.len() as u64 > MAX_BYTES {
        return Err(Error::BadEvidence);
    }
    Ok((
        Ticket {
            job,
            evidence: job.evidence(&bytes),
        },
        bytes,
    ))
}
