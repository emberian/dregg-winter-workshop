// SPDX-License-Identifier: AGPL-3.0-or-later
//! A treasury is the bound-program contract with a first circuit admitted by
//! SolanaSquared.Treasury.initial. Its key and address include that circuit.
//! The verifier can change, the owner, payment rule and reward cannot.

pub mod praod;

use std::path::{Path, PathBuf};

use clap::{Args, Subcommand};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::step::{LIMIT, Root, home_of};
use panzk_zkvm::solana_squared::step::claims::key_of;
use panzk_zkvm::solana_squared::step::closing::descriptor;
use panzk_zkvm::solana_squared::step::contract::{self, Finding, Leg, Move, Opening, Terms, With};
use panzk_zkvm::vk_refine::{CircuitDesc, Gate, Wire};
use serde::{Deserialize, Serialize};

use crate::book::{PLAIN, ProvenContract, ProvenContractEnv, address_of, circuit, unhex, why};
use crate::bounty::{At, Desk, num, text};
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::holder::Holder;
use crate::wire::{AcrossLeg, AcrossProof, MempoolAction};

#[derive(Clone, Debug, Args, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    /// Address of the owner's existing Solana² account, in hex.
    #[arg(long)]
    pub owner: String,
    /// Lamports per unit.
    #[arg(long, default_value_t = 1_000_000)]
    pub unit: u64,
    /// Units released per row.
    #[arg(long, default_value_t = 5)]
    pub share: u64,
    /// Number of rows in the initial verifier.
    #[arg(long, default_value_t = 4)]
    pub rows: u64,
    /// Allow partial payments. Use a single row for this policy.
    #[arg(long)]
    pub flexible: bool,
    /// Lamports per constraint row saved, paid from the bounty.
    #[arg(long, default_value_t = 100)]
    pub reward: u64,
    /// Distinguish treasuries with identical rules.
    #[arg(long, default_value_t = 0)]
    pub number: u64,
}

impl Policy {
    fn cap(&self) -> Result<u64, String> {
        // The solver has to find each intermediate pin. A single flexible
        // row has both pins. Exact rows determine the next pin themselves.
        if self.rows > 64 || (self.flexible && self.rows != 1) {
            return Err("use 1 to 64 exact rows or one flexible row".into());
        }
        self.unit.checked_mul(self.share).and_then(|n| n.checked_mul(self.rows))
            .filter(|n| (1..LIMIT).contains(n)).ok_or_else(|| "payment cap must be positive and below the ledger limit".into())
    }

    /// Money that goes into a treasury under this policy, with the payment that its principal is a whole number of: the exact one, or a lamport where any amount can be paid.
    fn fund(&self, principal: u64, bounty: u64) -> Result<Move, String> {
        let payment = if principal == 0 { 0 } else if self.flexible { 1 } else { self.cap()? };
        Ok(Move::Fund { principal, bounty, payment })
    }

    fn first(&self) -> Result<CircuitDesc, String> {
        self.cap()?;
        let w = Wire::Wit;
        let mut gates = vec![Gate::Mul(Wire::Lit(self.unit), Wire::Lit(self.share), w(0))];
        if self.flexible {
            gates.push(Gate::Add(w(1), w(2), w(0)));
        }
        gates.push(Gate::Add(Wire::Inp, w(u64::from(self.flexible)), Wire::Out));
        Ok(CircuitDesc { rows: self.rows, gates })
    }

    pub(crate) fn open(&self, pinned: &ProvenContractEnv) -> Result<ProvenContract, String> {
        let terms = Terms {
            owner: key_of(&decode_hex_exact("owner", &self.owner)?),
            first: self.first()?, reward: self.reward, number: self.number,
            statement: pinned.statement,
        };
        Ok(ProvenContract { shapes: pinned.shapes, held: terms.fresh(), terms, last_upgrade: None })
    }

    /// Recover the payment rule from the immutable first circuit, never
    /// from a label or a caller's description of the replacement.
    fn recover(t: &Terms) -> Result<Self, String> {
        let c = &t.first;
        let Some(Gate::Mul(Wire::Lit(unit), Wire::Lit(share), _)) = c.gates.first() else { return Err("unknown treasury policy".into()) };
        let p = Self {
            owner: hex::encode(address_of(&t.owner)), unit: *unit, share: *share, rows: c.rows,
            flexible: c.gates.len() == 3, reward: t.reward, number: t.number,
        };
        if &p.first()? != c { return Err("unknown treasury gates".into()); }
        Ok(p)
    }
}

pub(crate) fn address(c: &ProvenContract) -> Root {
    home_of(&c.vk(), None, &c.terms.fresh().commitment(), 0)
}

pub(crate) fn describe(key: &Root, c: &ProvenContract) -> Option<serde_json::Value> {
    let p = Policy::recover(&c.terms).ok()?;
    if *key != address(c) { return None; }
    Some(serde_json::json!({
        "cap": p.cap().ok()?.to_string(), "flexible": p.flexible,
        "unit": p.unit.to_string(), "share": p.share.to_string(), "rows": p.rows.to_string()
    }))
}

#[derive(Debug, Args)]
pub struct Access {
    #[command(flatten)]
    at: At,
    /// Directory containing zklean_ratchet.* and sem_vm/verifier/.
    #[arg(long)]
    artifacts: PathBuf,
}

#[derive(Debug, Args)]
pub struct Spend {
    #[command(flatten)]
    access: Access,
    /// Treasury address in hex.
    #[arg(long)]
    treasury: String,
    /// One-time wallet secret of the funder, owner or finder.
    #[arg(long)]
    key: PathBuf,
}

#[derive(Debug, Subcommand)]
pub enum TreasuryCmd {
    /// Open an empty account under an immutable payment rule.
    Create {
        #[command(flatten)]
        access: Access,
        #[command(flatten)]
        policy: Policy,
    },
    /// Pay into either balance from a one-time wallet.
    Fund {
        #[command(flatten)]
        spend: Spend,
        #[arg(long, default_value_t = 0)]
        principal: u64,
        #[arg(long, default_value_t = 0)]
        bounty: u64,
    },
    /// Release principal to the owner's signing account.
    Pay {
        #[command(flatten)]
        spend: Spend,
        #[arg(long)]
        lamports: u64,
        /// Use the original equivalent circuit to construct the witness.
        #[arg(long)]
        first: bool,
    },
    /// Replace the verifier and pay the signing finder for the rows saved.
    Upgrade {
        #[command(flatten)]
        spend: Spend,
        /// Replacement CircuitDesc code in hex. Omit both options for the bundled four-to-two or two-to-one row proofs.
        #[arg(long, requires = "theorem")]
        next: Option<String>,
        /// Exported theorem of Ratchets for the exact old and new circuits.
        #[arg(long, requires = "next")]
        theorem: Option<String>,
    },
}

impl Access {
    fn desk(&self) -> Result<(Desk, ProvenContractEnv), String> {
        let m = NetworkManifest::load(&self.at.network)?;
        let pinned = ProvenContractEnv::load_strict(&self.artifacts)?;
        if m.contract_shapes_hex.as_ref() != Some(&ProvenContractEnv::encode_shapes(&pinned.shapes))
            || m.contract_ratchet_hex.as_ref() != Some(&ProvenContractEnv::encode_statement(&pinned.statement))
        {
            return Err("the treasury descriptors or ratchet statement differ from the network manifest".into());
        }
        let d = Desk::new(&self.at)?;
        let n = d.ask("/network", None)?;
        if n["settledBy"] != "proof" || n["provenTreasuries"] != true || n["instance"] != hex::encode(address_of(&d.inst)) {
            return Err("expected the manifest's proof network with treasury support".into());
        }
        let live = d.ask("/manifest", None)?;
        if live["contract_shapes_hex"] != serde_json::json!(m.contract_shapes_hex)
            || live["contract_ratchet_hex"] != serde_json::json!(m.contract_ratchet_hex)
        {
            return Err("the node advertises different treasury verifiers than the supplied manifest".into());
        }
        Ok((d, pinned))
    }
}

/// Verify the immutable key, including both proof shapes, the environment
/// root and the address of the *empty* initial state before signing anything.
fn current(d: &Desk, pinned: &ProvenContractEnv, key: Root) -> Result<(ProvenContract, u64), String> {
    let state = d.ask("/state", None)?;
    let name = hex::encode(address_of(&key));
    let row = state["provenContracts"].as_array().into_iter().flatten().find(|c| c["address"] == name).ok_or("no proved treasury at this address")?;
    let c = ProvenContract::from_bytes(&unhex("contract", text(row, "opening")?)?).ok_or("invalid contract opening")?;
    let expected = Policy::recover(&c.terms)?.open(pinned)?;
    if c.terms != expected.terms || c.shapes != expected.shapes || key != address(&expected) {
        return Err("the account does not match the installed treasury program and policy".into());
    }
    let (at, held) = d.account(&key)?;
    if at.vk != panzk_zkvm::solana_squared::step::wide(&c.vk()) || held != c.held.commitment() || at.nonce != num(row, "nonce")? {
        return Err("treasury changed, request its current state".into());
    }
    Ok((c, at.nonce))
}

fn bundled(c: &CircuitDesc) -> Result<(Move, String), String> {
    let policy = Policy { owner: String::new(), unit: 1_000_000, share: 5, rows: 4, flexible: false, reward: 0, number: 0 };
    let two = Policy { share: 10, rows: 2, ..policy.clone() };
    let one = Policy { share: 20, rows: 1, ..policy.clone() };
    if c == &policy.first()? {
        Ok((Move::Improve { next: two.first()? }, contract::FIRST_FOLD.into()))
    } else if c == &two.first()? {
        Ok((Move::Improve { next: one.first()? }, "PanZk.ZkLean.ParetoRatchetFloor.Export.bounty_second".into()))
    } else {
        Err("no bundled improvement for this circuit. Supply --next and --theorem".into())
    }
}

/// The move that `requested` makes of the treasury as it is, or the bundled improvement.
fn spend(a: Spend, requested: Option<impl FnOnce(&ProvenContract) -> Result<Move, String>>, theorem: Option<String>) -> Result<serde_json::Value, String> {
    let (d, pinned) = a.access.desk()?;
    let who = Holder::load(&a.key, &d.inst)?;
    let dir = &a.access.artifacts;
    let key = key_of(&decode_hex_exact("treasury", &a.treasury)?);
    let (c, nonce) = current(&d, &pinned, key)?;
    let (action, theorem) = match requested {
        Some(action) => (action(&c)?, theorem),
        None => {
            let (action, name) = bundled(&c.held.circuit)?;
            (action, Some(name))
        }
    };
    let other = who.account;
    check_move(&c, other, &action)?;
    let finding = theorem.as_deref().map(|thm| Finding::read(dir, thm, &other)).transpose()?;
    praod::Context { contract: &c, inst: d.inst, key, nonce, other }.submit(&d, &who, &action, finding.as_ref(), dir)
}

fn check_move(c: &ProvenContract, other: Root, action: &Move) -> Result<(), String> {
    let policy = Policy::recover(&c.terms)?;
    match action {
        Move::Fund { principal, bounty, .. } => {
            if *principal == 0 && *bounty == 0 { return Err("nothing to fund".into()); }
            if !policy.flexible && !principal.is_multiple_of(policy.cap()?) { return Err("fund whole payments for an exact treasury".into()); }
            let max = panzk_zkvm::ratchet_floor::Measure::of(&c.held.circuit).cost.saturating_sub(1).saturating_mul(c.terms.reward.into());
            if *bounty > 0 && u128::from(*bounty) + u128::from(c.held.bounty) > max { return Err("no such bounty can be earned".into()); }
        }
        Move::Pay { lamports, .. } => {
            if c.terms.owner != other { return Err("the signing account is not this treasury's owner".into()); }
            let cap = policy.cap()?;
            if *lamports == 0 || *lamports > cap || (!policy.flexible && *lamports != cap) {
                return Err(format!("this treasury pays {}{cap} lamports", if policy.flexible { "up to " } else { "exactly " }));
            }
            if *lamports > c.held.principal {
                return Err("treasury principal is smaller than the requested payment".into());
            }
        }
        Move::Improve { next } => {
            if !contract::circuit_bounded(next) {
                return Err("replacement exceeds the circuit gate, row or witness index budget".into());
            }
            if !panzk_zkvm::ratchet_floor::Measure::of(next).ratchets(&panzk_zkvm::ratchet_floor::Measure::of(&c.held.circuit)) {
                return Err("replacement must reduce cost without increasing steps or reads".into());
            }
        }
    }
    Ok(())
}

/// The address that a treasury of `policy` has on the network whose verifiers are in `artifacts`, before it is opened.
pub(crate) fn address_of_policy(artifacts: &Path, policy: &Policy) -> Result<Root, String> {
    Ok(address(&policy.open(&ProvenContractEnv::load_strict(artifacts)?)?))
}

fn spend_at(network: &Path, artifacts: &Path, treasury: &str, key: &Path) -> Spend {
    let access = Access { at: At { network: network.to_path_buf(), node: None }, artifacts: artifacts.to_path_buf() };
    Spend { access, treasury: treasury.to_owned(), key: key.to_path_buf() }
}

/// Put `principal` and `bounty` into the treasury at `treasury` (hex) from the one-time account of the secret in `key`, as `treasury fund` does.
pub(crate) fn fund_from(network: &Path, artifacts: &Path, treasury: &str, key: &Path, principal: u64, bounty: u64) -> Result<serde_json::Value, String> {
    spend(spend_at(network, artifacts, treasury, key), Some(|c: &ProvenContract| Policy::recover(&c.terms)?.fund(principal, bounty)), None)
}

/// Pay `lamports` of the treasury at `treasury` (hex) to its owner, the one-time account of the secret in `key`, by the circuit in force, as `treasury pay` does.
pub(crate) fn pay_from(network: &Path, artifacts: &Path, treasury: &str, key: &Path, lamports: u64) -> Result<serde_json::Value, String> {
    spend(spend_at(network, artifacts, treasury, key), Some(|_: &ProvenContract| Ok(Move::Pay { lamports, first: false })), None)
}

pub fn run(cmd: TreasuryCmd) -> Result<(), String> {
    let out = match cmd {
        TreasuryCmd::Create { access, policy } => {
            let (d, pinned) = access.desk()?;
            let c = policy.open(&pinned)?;
            let receipt = d.act("/submit", |_| Ok(MempoolAction::TreasuryOpen(policy.clone())))?;
            serde_json::json!({ "address": hex::encode(address_of(&address(&c))), "cap": policy.cap()?.to_string(), "receipt": receipt })
        }
        TreasuryCmd::Fund { spend: a, principal, bounty } => spend(a, Some(|c: &ProvenContract| Policy::recover(&c.terms)?.fund(principal, bounty)), None)?,
        TreasuryCmd::Pay { spend: a, lamports, first } => spend(a, Some(|_: &ProvenContract| Ok(Move::Pay { lamports, first })), None)?,
        TreasuryCmd::Upgrade { spend: a, next, theorem } => {
            let next = next.map(|s| circuit("next", &s)).transpose()?;
            spend(a, next.map(|next| |_: &ProvenContract| Ok(Move::Improve { next })), theorem)?
        }
    };
    println!("{out}");
    Ok(())
}

/// The certificate-sized public route and a key rotation may carry exactly
/// one contract proof with one wallet signature. Keep raw programs private.
pub(crate) fn paired(a: &MempoolAction) -> bool {
    let MempoolAction::AcrossInstances { legs, fee: 0, .. } = a else { return false };
    let [one, two] = legs.as_slice() else { return false };
    let (c, w) = if matches!(one.shown, AcrossProof::Contract { .. }) { (one, two) } else { (two, one) };
    matches!(&c.shown, AcrossProof::Contract { opening_hex, proof_hex } if !opening_hex.is_empty() && !proof_hex.is_empty())
        && matches!(&w.shown, AcrossProof::OneTime(s) if !s.is_empty())
        && c.account != w.account && c.lamports.checked_add(w.lamports) == Some(0)
        && [c, w].iter().all(|l| l.asset == NATIVE && l.amount == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy() -> Policy {
        Policy { owner: hex::encode([1; 32]), unit: 1_000_000, share: 5, rows: 4, flexible: false, reward: 100, number: 7 }
    }

    #[test]
    fn initial_circuit_and_floor_agree() {
        let p = policy();
        let c = p.first().unwrap();
        assert_eq!(p.cap().unwrap(), 20_000_000);
        let (Move::Improve { next: two }, _) = bundled(&c).unwrap() else { unreachable!() };
        let (Move::Improve { next: one }, _) = bundled(&two).unwrap() else { unreachable!() };
        assert_eq!((two.rows, one.rows), (2, 1));
        assert!(bundled(&one).is_err());
        assert!(c.solve(41, 20_000_041).is_ok());
        for n in [0, 1, 19_999_999, 20_000_001] { assert!(c.solve(41, 41 + n).is_err()); }
        let flexible = Policy { flexible: true, rows: 1, ..p.clone() };
        let c = flexible.first().unwrap();
        assert!(c.solve(41, 42).is_ok() && c.solve(41, 5_000_041).is_ok());
        assert!(c.solve(41, 5_000_042).is_err());
        // Either is funded by a payment that its circuit accepts.
        for (p, principal, payment) in [(&p, 40_000_000, 20_000_000), (&flexible, 7, 1), (&p, 0, 0)] {
            let action = p.fund(principal, 5).unwrap();
            assert_eq!(action, Move::Fund { principal, bounty: 5, payment });
            let terms = Terms { owner: key_of(&[1; 32]), first: p.first().unwrap(), reward: p.reward, number: 0, statement: contract::Statement { root: [0; 6], depth: 1 } };
            assert!(terms.fresh().after(&terms, &action).is_ok());
        }
        for bad in [
            Policy { unit: 0, ..p.clone() }, Policy { rows: 0, ..p.clone() },
            Policy { unit: u64::MAX, ..p.clone() }, Policy { rows: 65, ..p.clone() },
            Policy { flexible: true, ..p.clone() }, Policy { share: 0, ..p.clone() },
            Policy { unit: LIMIT, rows: 1, share: 1, ..p.clone() },
        ] {
            assert!(bad.first().is_err());
        }
        let open = MempoolAction::TreasuryOpen(p);
        let json = serde_json::to_value(&open).unwrap();
        assert_eq!(json["kind"], "treasury_open");
        assert_eq!(serde_json::from_value::<MempoolAction>(json).unwrap(), open);
    }

    #[test]
    fn only_a_contract_and_its_one_time_payment_use_the_large_route() {
        let leg = |id, lamports, shown| AcrossLeg { account: [id; 4], commitment: PLAIN, lamports, asset: NATIVE, amount: 0, shown };
        let c = leg(1, -5, AcrossProof::Contract { opening_hex: "01".into(), proof_hex: "02".into() });
        let p = leg(2, 5, AcrossProof::OneTime("03".into()));
        let good = |legs| paired(&MempoolAction::AcrossInstances { salt: PLAIN, fee: 0, legs });
        assert!(good(vec![p.clone(), c.clone()]) && good(vec![c.clone(), p.clone()]));
        assert!(!good(vec![c.clone()]) && !good(vec![c.clone(), c.clone()]));
        assert!(!good(vec![c.clone(), p.clone(), p.clone()]));
        assert!(!good(vec![c.clone(), AcrossLeg { lamports: 6, ..p.clone() }]));
        assert!(!good(vec![c.clone(), AcrossLeg { account: c.account, ..p.clone() }]));
        assert!(!good(vec![AcrossLeg { shown: AcrossProof::Proven("00".into()), ..c.clone() }, p.clone()]));
        assert!(!paired(&MempoolAction::AcrossInstances { salt: PLAIN, fee: 1, legs: vec![c.clone(), p.clone()] }));
        assert!(!good(vec![AcrossLeg { asset: 1, ..c.clone() }, AcrossLeg { asset: 1, ..p.clone() }]));
        assert!(!good(vec![AcrossLeg { amount: 1, ..c.clone() }, AcrossLeg { amount: -1, ..p.clone() }]));
        assert!(!good(vec![AcrossLeg { shown: AcrossProof::Contract { opening_hex: String::new(), proof_hex: "02".into() }, ..c }, p]));
    }

    #[test]
    fn policy_recovery_rejects_tampered_gates_and_non_treasury_circuits() {
        let p = policy();
        let base_terms = Terms {
            owner: key_of(&[1u8; 32]), first: p.first().unwrap(), reward: p.reward, number: p.number,
            statement: contract::Statement { root: [0; 6], depth: 1 },
        };
        assert_eq!(Policy::recover(&base_terms).unwrap(), p);
        let mut wrong_gate = base_terms.clone();
        wrong_gate.first.gates.push(Gate::Add(Wire::Inp, Wire::Lit(0), Wire::Out));
        assert!(Policy::recover(&wrong_gate).is_err());
        let mut wrong_wire = base_terms.clone();
        wrong_wire.first.gates[1] = Gate::Add(Wire::Inp, Wire::Wit(1), Wire::Out);
        assert!(Policy::recover(&wrong_wire).is_err());
        let mut flex_multi_row = Terms { first: Policy { flexible: true, rows: 1, ..p.clone() }.first().unwrap(), ..base_terms };
        flex_multi_row.first.rows = 2;
        assert!(Policy::recover(&flex_multi_row).is_err());
    }
}
