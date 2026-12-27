// SPDX-License-Identifier: AGPL-3.0-or-later
//! A contract with a bounty whose every move is shown by a closing-book program proof (`step::contract`).

use std::path::{Path, PathBuf};

use panzk_zkvm::solana_squared::step::closing::{ProgramCall, descriptor};
use panzk_zkvm::solana_squared::step::contract;
use panzk_zkvm::solana_squared::step::{Root, wide};
use panzk_zkvm::solana_squared::{NATIVE, VkAccount};

use crate::book::{unhex, why};
use crate::wire::AcrossLeg;

/// Pinned contract verifier shapes (`[contract, contract-improve]`) and canonical `.zolean`
/// Ratchet environment loaded once at `Env::new` and matched against `NetworkManifest` so all
/// committee members agree deterministically without per-move disk I/O.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenContractEnv {
    pub shapes: [Root; 2],
    pub statement: contract::Statement,
}

impl ProvenContractEnv {
    /// Resolve the verifier directory inside `artifacts` (a packaged directory's `verifier/`
    /// or a source checkout's `sem_vm/verifier/`) with no fallback outside `artifacts`.
    pub(crate) fn local_verifier_dir(artifacts: &Path) -> PathBuf {
        let flat = artifacts.join("verifier");
        if flat.is_dir() {
            flat
        } else {
            artifacts.join("sem_vm/verifier")
        }
    }

    /// Load descriptors and canonical Ratchet statement strictly from `artifacts` with no fallback directory.
    pub fn load_strict(artifacts: &Path) -> Result<Self, String> {
        Self::load_with_dir(artifacts, &Self::local_verifier_dir(artifacts))
    }

    /// Load the node's installed `[contract, contract-improve]` descriptors and canonical Ratchet statement from `artifacts`.
    pub fn load(artifacts: &Path) -> Result<Self, String> {
        let local = Self::local_verifier_dir(artifacts);
        let dir = if local.join(contract::PLAIN).join("verifier.desc").exists() {
            local
        } else {
            std::env::var_os(crate::core::ROOMS_DIR)
                .and_then(|d| PathBuf::from(d).parent().map(|p| p.join("verifier")))
                .filter(|d| d.join(contract::PLAIN).join("verifier.desc").exists())
                .unwrap_or_else(|| PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm/verifier")))
        };
        Self::load_with_dir(artifacts, &dir)
    }

    fn load_with_dir(artifacts: &Path, dir: &Path) -> Result<Self, String> {
        let shapes = [
            descriptor(dir, contract::PLAIN)?.digest(),
            descriptor(dir, contract::BETTER)?.digest(),
        ];
        let read = |name: &str| {
            std::fs::read_to_string(artifacts.join(name))
                .map_err(|e| format!("{}/{name}: {e} (scripts/emit-all panzk/zklean-vaultfloor)", artifacts.display()))
        };
        let face = panzk_zkvm::ratchet_floor::RatchetInterface::new(&read("zklean_ratchet.zlface")?, &read("zklean_ratchet.zlnames")?)
            .map_err(why)?;
        let statement = contract::Statement::of(face.env());
        Ok(Self { shapes, statement })
    }

    pub fn encode_shapes(shapes: &[Root; 2]) -> [String; 2] {
        [
            hex::encode(crate::book::address_of(&shapes[0])),
            hex::encode(crate::book::address_of(&shapes[1])),
        ]
    }

    pub fn decode_shapes(hexes: &[String; 2]) -> Result<[Root; 2], String> {
        let one = |s: &str| -> Result<Root, String> {
            let b = crate::config::decode_hex_exact::<32>("contract_shapes_hex", s)?;
            Ok(panzk_zkvm::solana_squared::step::claims::key_of(&b))
        };
        Ok([one(&hexes[0])?, one(&hexes[1])?])
    }

    pub fn encode_statement(s: &contract::Statement) -> String {
        let mut b = Vec::with_capacity(56);
        for w in s.root.iter().chain(std::iter::once(&s.depth)) {
            b.extend(w.to_le_bytes());
        }
        hex::encode(b)
    }

    pub fn decode_statement(s: &str) -> Result<contract::Statement, String> {
        let b = crate::config::decode_hex_exact::<56>("contract_ratchet_hex", s)?;
        let w = |i: usize| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        Ok(contract::Statement { root: std::array::from_fn(w), depth: w(6) })
    }
}

/// A contract with a bounty whose moves are shown by proofs ([`contract`]): what its account's key and its commitment are of.
/// No node decides anything about it: the batch's proof takes the moves' proofs in through the closing book.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenContract {
    /// The shapes that the key names (`[PLAIN, BETTER]`).
    pub shapes: [Root; 2],
    pub terms: contract::Terms,
    pub held: contract::Contract,
    /// Derived from the accepted transaction, outside the contract opening.
    pub last_upgrade: Option<Upgrade>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Upgrade {
    pub batch: String,
    pub old_cost: String,
    pub new_cost: String,
    pub paid: String,
    pub finder: String,
    pub proof_hash: String,
    pub nonce: String,
}

impl ProvenContract {
    pub fn vk(&self) -> Root {
        self.terms.key(self.shapes).bound_vk()
    }

    pub fn canonical_shapes(artifacts: &Path) -> Result<[Root; 2], String> {
        Ok(ProvenContractEnv::load(artifacts)?.shapes)
    }

    pub fn canonical_statement(artifacts: &Path) -> Result<contract::Statement, String> {
        Ok(ProvenContractEnv::load(artifacts)?.statement)
    }

    /// The contract after the move that the leg `l` is said to be, verified strictly against the
    /// manifest-pinned `[contract, contract-improve]` shapes and canonical Ratchet environment.
    /// The proof itself is checked beside this by `ProgramCall::check_node` and inside the closing book.
    pub(crate) fn after(pinned: &ProvenContractEnv, opening: &str, proof: &str, l: &AcrossLeg, at: &VkAccount, others: &[AcrossLeg], previous: Option<&Self>, batch: u64) -> Result<Self, String> {
        let o = contract::Opening::from_bytes(&unhex("a contract's move", opening)?).ok_or("not a contract's move")?;
        let raw = unhex("a contract's proof", proof)?;
        let shapes = ProgramCall::from_node_bytes(&raw)?.shapes()?;
        let shapes: [Root; 2] = shapes.try_into().map_err(|_| "a proof of another program than a contract's")?;
        if shapes != pinned.shapes {
            return Err("contract proof shapes do not match the manifest's contract verifiers".into());
        }
        if o.terms.statement != pinned.statement {
            return Err("contract terms do not pin the canonical ratchet environment".into());
        }
        let now = ProvenContract { shapes, terms: o.terms, held: o.before, last_upgrade: previous.and_then(|p| p.last_upgrade.clone()) };
        if at.vk != wide(&now.vk()) || at.commitment != wide(&now.held.commitment()) {
            return Err("not the contract as it is now".into());
        }
        let (held, gain) = now.held.after(&now.terms, &o.action).map_err(why)?;
        if (l.commitment, l.lamports, l.asset, l.amount) != (held.commitment(), gain, NATIVE, 0) {
            return Err("the leg does not move what the contract does".into());
        }
        let old_cost = panzk_zkvm::ratchet_floor::Measure::of(&now.held.circuit).cost;
        let mut next = ProvenContract { held, ..now };
        if matches!(o.action, contract::Move::Improve { .. }) {
            use panzk_zkvm::ratchet_floor::Measure;
            let other = others.iter().find(|leg| leg.account != l.account).ok_or("no finder leg")?;
            next.last_upgrade = Some(Upgrade {
                batch: batch.to_string(),
                old_cost: old_cost.to_string(),
                new_cost: Measure::of(&next.held.circuit).cost.to_string(),
                paid: (-gain).to_string(),
                finder: hex::encode(crate::book::address_of(&other.account)),
                proof_hash: blake3::hash(&raw).to_hex().to_string(),
                nonce: at.nonce.to_string(),
            });
        }
        Ok(next)
    }

    // Older B2 snapshots contain just the opening. Keep it byte-for-byte
    // for clients and store the last receipt only in the snapshot.
    pub(crate) fn snapshot(&self) -> Vec<u8> {
        let mut bytes = self.to_bytes();
        if let Some(receipt) = &self.last_upgrade {
            let extra = serde_json::to_vec(receipt).expect("a receipt of strings");
            bytes.extend(&extra);
            bytes.extend((extra.len() as u32).to_le_bytes());
            bytes.extend(b"SSQWIN01");
        }
        bytes
    }

    pub(crate) fn restore(bytes: &[u8]) -> Option<Self> {
        if let Some(c) = Self::from_bytes(bytes) { return Some(c); }
        let (body, len) = bytes.strip_suffix(b"SSQWIN01")?.split_last_chunk::<4>()?;
        let (opening, extra) = body.split_at_checked(body.len().checked_sub(u32::from_le_bytes(*len) as usize)?)?;
        let mut c = Self::from_bytes(opening)?;
        c.last_upgrade = Some(serde_json::from_slice(extra).ok()?);
        Some(c)
    }

    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut b: Vec<u8> = self.shapes.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect();
        contract::write_terms(&mut b, &self.terms);
        contract::write_contract(&mut b, &self.held);
        b
    }

    pub(crate) fn from_bytes(b: &[u8]) -> Option<Self> {
        let (names, mut r) = b.split_at_checked(64)?;
        let w = |i: usize| u64::from_le_bytes(names[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        let shapes = std::array::from_fn(|j| std::array::from_fn(|i| w(4 * j + i)));
        let c = ProvenContract { shapes, terms: contract::read_terms(&mut r)?, held: contract::read_contract(&mut r)?, last_upgrade: None };
        r.is_empty().then_some(c)
    }
}
