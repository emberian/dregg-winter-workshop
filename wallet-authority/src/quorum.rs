// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who signed: monotone gates over devices, each an ML-DSA-65 key or a tree of one-time leaves.

use std::collections::BTreeSet;
use std::path::PathBuf;

use dregg_belt::{BeltLatchRecord, BeltLatchState, FsBeltWal, LedgerCheckpoint};
use dsig_realcrypto::mldsa65::{self, CTILDE_BYTES};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, SigClaim, WALLET_CTX};
use pqtr_core::merkle::{self, Path, Tree};
use pqtr_core::{keccak, shake256};
use pqtr_sched::{OneTimeKey, OneTimeSignature};
use zeroize::Zeroizing;

use crate::wire::Wire;
use crate::{Digest, Refusal};

/// The most devices of a keyset, and so the width of a set of them.
pub const MAX_SIGNERS: usize = 16;

/// A signer's public name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Authority {
    /// The digest of an ML-DSA-65 key (`pq_wallet::device_digest`).
    MlDsa65(Digest),
    /// A tree of WOTS+C keys, one for each signature.
    OneTime { count: u32, root: [u8; 32] },
}

impl Authority {
    pub(crate) fn write(&self, w: &mut Wire) {
        match self {
            Self::MlDsa65(d) => w.u8(0).raw(d),
            Self::OneTime { count, root } => w.u8(1).u64(*count as u64).raw(root),
        };
    }
}

/// A signature by one leaf of an [`Authority::OneTime`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafSignature {
    pub signature: OneTimeSignature,
    pub path: Path,
}

impl LeafSignature {
    /// Bytes on the wire: the signature, the index, the siblings.
    pub fn wire_len(&self) -> usize {
        OneTimeSignature::LEN + 4 + 32 * self.path.siblings.len()
    }

    fn verify(&self, count: u32, root: &[u8; 32], signed: &Digest) -> bool {
        self.signature
            .holder_for(&leaf_message(signed, self.path.index))
            .is_some_and(|holder| self.path.verify(root, count, merkle::leaf(&holder)))
    }
}

fn leaf_message(signed: &Digest, index: u32) -> [u8; 32] {
    keccak(&[b"wallet-authority/leaf-message/v1", &index.to_le_bytes(), signed])
}

/// What a signer gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    /// A FIPS 204 signature, 3,309 bytes.
    Signature(Vec<u8>),
    /// The challenge hash of one that an aggregate will prove.
    Stripped([u8; CTILDE_BYTES]),
    Leaf(Box<LeafSignature>),
}

/// Positions in the list of signers, each with its proof.
pub type Approval = Vec<(u8, Proof)>;

/// A node of a [`Gate`]. Children are named by their place, which is before the node's own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Signer(u8),
    AtLeast(u8, Vec<u16>),
}

/// A monotone formula over signers, its last node the root. Children come before their parents, so it has no
/// cycle; a node may have several parents. A gate that can be made is closed to nobody's signatures and open to
/// everybody's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gate(Vec<Node>);

impl Gate {
    pub fn new(nodes: Vec<Node>) -> Result<Self, Refusal> {
        if nodes.is_empty() || nodes.len() > 64 {
            return Err(Refusal::Keys("a gate has 1 to 64 nodes"));
        }
        for (at, n) in nodes.iter().enumerate() {
            match n {
                Node::Signer(i) if (*i as usize) < MAX_SIGNERS => {}
                Node::Signer(_) => return Err(Refusal::Keys("a gate names a signer past the last")),
                Node::AtLeast(k, of) => {
                    let distinct: BTreeSet<_> = of.iter().collect();
                    if *k == 0 || *k as usize > of.len() || distinct.len() != of.len() || of.iter().any(|&c| c as usize >= at) {
                        return Err(Refusal::Keys("a threshold over children it does not have"));
                    }
                }
            }
        }
        Ok(Gate(nodes))
    }

    /// `need` of the first `of` signers.
    pub fn threshold(need: u8, of: u8) -> Result<Self, Refusal> {
        let mut nodes: Vec<Node> = (0..of).map(Node::Signer).collect();
        nodes.push(Node::AtLeast(need, (0..of as u16).collect()));
        Self::new(nodes)
    }

    /// Whether the signers in the set `who` open it.
    pub fn open(&self, who: u16) -> bool {
        let mut on = 0u64;
        for (at, n) in self.0.iter().enumerate() {
            let yes = match n {
                Node::Signer(i) => who >> i & 1 == 1,
                Node::AtLeast(k, of) => of.iter().filter(|&&c| on >> c & 1 == 1).count() >= *k as usize,
            };
            on |= (yes as u64) << at;
        }
        on >> (self.0.len() - 1) & 1 == 1
    }

    /// Whether it names only the first `n` signers.
    pub(crate) fn within(&self, n: usize) -> bool {
        self.0.iter().all(|x| !matches!(x, Node::Signer(i) if *i as usize >= n))
    }

    pub(crate) fn write(&self, w: &mut Wire) {
        w.list(&self.0, |w, n| match n {
            Node::Signer(i) => {
                w.u8(0).u8(*i);
            }
            Node::AtLeast(k, of) => {
                w.u8(1).u8(*k).list(of, |w, c| {
                    w.u64(*c as u64);
                });
            }
        });
    }
}

/// The signers of an approval of `signed`, as a set, and what its stripped signatures leave to an aggregate.
pub(crate) fn signers(keys: &DeviceKeys, who: &[Authority], signed: &Digest, approval: &Approval) -> Result<(u16, Vec<SigClaim>), Refusal> {
    let (mut set, mut claims) = (0u16, Vec::new());
    for (at, proof) in approval {
        let authority = who.get(*at as usize).ok_or(Refusal::Approval("no such signer"))?;
        if set >> at & 1 == 1 {
            return Err(Refusal::Approval("a signer twice"));
        }
        set |= 1 << at;
        let good = match (authority, proof) {
            (Authority::MlDsa65(d), Proof::Signature(s)) => {
                let key = keys.get(d).map_err(|_| Refusal::Approval("a key this receiver does not know"))?;
                mldsa65::verify(&key.pk.bytes, signed, WALLET_CTX, s)
            }
            (Authority::MlDsa65(d), Proof::Stripped(c_tilde)) => {
                keys.get(d).map_err(|_| Refusal::Approval("a key this receiver does not know"))?;
                claims.push(SigClaim { device: *d, signed: *signed, c_tilde: *c_tilde });
                true
            }
            (Authority::OneTime { count, root }, Proof::Leaf(s)) => s.verify(*count, root, signed),
            _ => return Err(Refusal::Approval("a proof of another kind than the signer's")),
        };
        if !good {
            return Err(Refusal::Approval("a signature does not verify"));
        }
    }
    Ok((set, claims))
}

/// The device's side of an [`Authority::OneTime`]: leaves derived from one secret, and the log that says which are
/// used. A leaf is written down with its message before its signature exists, so a device that crashes, and starts
/// again, signs that same message again or takes a later leaf.
pub struct OneTimeSigner {
    secret: Zeroizing<[u8; 32]>,
    tree: Tree,
    count: u32,
    log: FsBeltWal,
}

impl OneTimeSigner {
    fn leaf(secret: &[u8; 32], index: u32) -> OneTimeKey {
        let mut seed = Zeroizing::new([0; 32]);
        shake256(&[b"wallet-authority/leaf-seed/v1", secret, &index.to_le_bytes()], &mut *seed);
        OneTimeKey::from_seed(seed)
    }

    fn log_key(secret: &[u8; 32]) -> [u8; 32] {
        let mut key = [0; 32];
        shake256(&[b"wallet-authority/leaf-log/v1", secret], &mut key);
        key
    }

    fn over(secret: Zeroizing<[u8; 32]>, count: u32, log: FsBeltWal) -> Result<Self, Refusal> {
        let leaves = (0..count).map(|i| merkle::leaf(&Self::leaf(&secret, i).holder())).collect();
        let tree = Tree::new(leaves).ok_or(Refusal::Keys("a tree of no leaves"))?;
        Ok(Self { secret, tree, count, log })
    }

    /// A new key of `count` signatures. There must be no log at `path`.
    pub fn create(path: impl Into<PathBuf>, secret: Zeroizing<[u8; 32]>, count: u32) -> Result<Self, Refusal> {
        let log = FsBeltWal::provision_genesis(path, Self::log_key(&secret)).map_err(|e| Refusal::Latch(e.to_string()))?;
        Self::over(secret, count, log)
    }

    /// The key again after a restart. `floor` is a checkpoint kept somewhere else than the log: an older log is
    /// refused, since it has forgotten used leaves.
    pub fn open(path: impl Into<PathBuf>, secret: Zeroizing<[u8; 32]>, count: u32, floor: LedgerCheckpoint) -> Result<Self, Refusal> {
        let log = FsBeltWal::open_existing_at_least(path, Self::log_key(&secret), floor).map_err(|e| Refusal::Latch(e.to_string()))?;
        Self::over(secret, count, log)
    }

    pub fn authority(&self) -> Authority {
        Authority::OneTime { count: self.count, root: self.tree.root() }
    }

    /// Keep this outside the log's disk.
    pub fn checkpoint(&self) -> LedgerCheckpoint {
        self.log.checkpoint()
    }

    pub fn sign(&mut self, signed: &Digest) -> Result<Proof, Refusal> {
        let index = latch(&mut self.log, None, signed)?;
        let index = u32::try_from(index).ok().filter(|i| *i < self.count).ok_or(Refusal::Latch("no leaf is left".into()))?;
        let signature = Self::leaf(&self.secret, index).sign(&leaf_message(signed, index));
        let path = self.tree.path(index).expect("an index of the tree");
        Ok(Proof::Leaf(Box::new(LeafSignature { signature, path })))
    }
}

/// Bind `message` to the number `at`, or to the next free one, and return once the binding would survive a crash.
/// The last binding may be asked for again with its own message.
pub(crate) fn latch(log: &mut FsBeltWal, at: Option<u64>, message: &Digest) -> Result<u64, Refusal> {
    let failed = |e| Refusal::Latch(format!("{e:?}"));
    let state = log.load().map_err(failed)?;
    let msg_digest = keccak(&[b"wallet-authority/latched/v1", message]);
    if state.has_in_flight && state.record.msg_digest == msg_digest && at.is_none_or(|n| n == state.record.epoch) {
        return Ok(state.record.epoch);
    }
    let epoch = at.unwrap_or(state.next_epoch);
    if epoch < state.next_epoch {
        return Err(Refusal::Latch("this number is bound to another message".into()));
    }
    let next = BeltLatchState::latched(BeltLatchRecord { epoch, msg_digest, retry_salt: [0; 32] });
    log.sync_persist(&next.ok_or(Refusal::Latch("the last number".into()))?).map_err(failed)?;
    Ok(epoch)
}
