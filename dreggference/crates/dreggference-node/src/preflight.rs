// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-phase Solana localnet / Devnet readiness check (`dreggference-node preflight`).
//!
//! Verifies all four deployment phases before a worker serves real traffic:
//! 1. RPC reachable + cluster genesis hash and `settle_dom` (`program_id`) reported.
//! 2. `dreggference-program`, `dreggference-col-dispute`, and `dsig-solana-sbf` executable
//!    accounts deployed and owned by a Solana BPF Loader.
//! 3. `ProtocolConfig` PDA initialized at `DRGCONF5` (`174 B`) with valid parameters and
//!    matching court program ID.
//! 4. Operator's `OperatorBond` (`DRGOPBD4`: active, `bonded_amount >= min_operator_bond`,
//!    not unbonding, `active_disputes` reported) and `OperatorNodeIdentity` (`DRGNDID1`:
//!    `verified == 1` PoP + non-zero pinned `mldsa44_pk_hash`, matching the worker's key when
//!    supplied).

use dreggference_sdk::ed448_slash::node_id_pda;
use dreggference_sdk::{config_pda, loader_program_address, operator_bond_pda};
use dreggference_wire::ed448_slash::{OperatorNodeIdentity, NODE_ID_DISC};
use dreggference_wire::protocol::{disc, OperatorBond, ProtocolConfig};
use solana_address::Address;

use crate::chain::ChainClient;

/// Legacy BPF Loader v2 (`BPFLoader2111111111111111111111111111111111`).
const BPF_LOADER_V2_ID: &str = "BPFLoader2111111111111111111111111111111111";
/// Solana Loader v4 (`LoaderV411111111111111111111111111111111111`).
const BPF_LOADER_V4_ID: &str = "LoaderV411111111111111111111111111111111111";

/// Returns `true` if `owner` is one of Solana's official BPF program loaders.
pub fn is_bpf_loader(owner: &Address) -> bool {
    if *owner == loader_program_address() {
        return true;
    }
    let s = owner.to_string();
    s == BPF_LOADER_V2_ID || s == BPF_LOADER_V4_ID
}

/// Inputs to [`run_preflight`].
#[derive(Clone, Debug)]
pub struct PreflightSpec {
    pub rpc_url: String,
    pub genesis_hash: String,
    pub program_id: Address,
    pub court_id: Option<Address>,
    pub zk_verifier_id: Option<Address>,
    pub operator: Option<Address>,
    pub expected_ed448_pk: Option<[u8; 57]>,
    pub expected_mldsa44_pk_hash: Option<[u8; 32]>,
}

/// Summary of one verified deployed BPF executable account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeployedProgramCheck {
    pub label: &'static str,
    pub address: Address,
    pub loader: Address,
}

/// Summary of Phase 4 operator on-chain readiness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorPreflightSummary {
    pub operator: Address,
    pub bonded_amount: u64,
    pub min_operator_bond: u64,
    pub unbonding_amount: u64,
    pub active: bool,
    pub active_disputes: u32,
    pub active_challenges: u32,
    pub slashed_count: u32,
    pub reputation_weight: u128,
    pub pop_verified: bool,
    pub operator_id: [u8; 32],
    pub ed448_pk: [u8; 57],
    pub mldsa44_pk_hash: [u8; 32],
    pub mldsa44_key_matched: Option<bool>,
}

/// Structured result returned by [`run_preflight`].
#[derive(Clone, Debug)]
pub struct PreflightReport {
    pub rpc_url: String,
    pub genesis_hash: String,
    pub slot: u64,
    pub settle_dom: [u8; 32],
    pub core_program: Option<DeployedProgramCheck>,
    pub court_program: Option<DeployedProgramCheck>,
    pub zk_verifier_program: Option<DeployedProgramCheck>,
    pub config: Option<ProtocolConfig>,
    pub operator: Option<OperatorPreflightSummary>,
    pub failures: Vec<String>,
}

impl PreflightReport {
    pub fn is_ok(&self) -> bool {
        self.failures.is_empty()
    }

    /// Format a concise multi-phase report suitable for operator terminals and CI logs.
    pub fn render(&self) -> String {
        let mut out = String::new();
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        out.push_str(&format!(
            "[phase 1] RPC OK | rpc={} slot={} genesis={} settle_dom={}\n",
            self.rpc_url,
            self.slot,
            self.genesis_hash,
            hex(&self.settle_dom),
        ));
        for check in [&self.core_program, &self.court_program, &self.zk_verifier_program] {
            if let Some(p) = check {
                out.push_str(&format!(
                    "[phase 2] PROGRAM OK | {}={} executable=true loader={}\n",
                    p.label, p.address, p.loader
                ));
            }
        }
        if self.zk_verifier_program.is_none()
            && !self.failures.iter().any(|f| f.contains("dsig-solana-sbf"))
        {
            out.push_str(
                "[phase 2] PROGRAM SKIP | dsig-solana-sbf not checked (pass --zk-verifier-id)\n",
            );
        }
        if let Some(cfg) = &self.config {
            out.push_str(&format!(
                "[phase 3] CONFIG OK | disc=DRGCONF5 len={} col_dispute={} dregg_mint={} min_bond={} max_bond_cap={} slash_bps={} treasury_bps={} unbond_slots={} challenge_window_slots={}\n",
                ProtocolConfig::LEN,
                Address::new_from_array(cfg.col_dispute_program_id),
                Address::new_from_array(cfg.dregg_mint),
                cfg.min_operator_bond,
                cfg.max_bond_cap,
                cfg.slash_bps,
                cfg.treasury_bps,
                cfg.unbond_slots,
                cfg.challenge_window_slots,
            ));
        }
        if let Some(op) = &self.operator {
            out.push_str(&format!(
                "[phase 4] OPERATOR BOND | operator={} disc=DRGOPBD4 active={} bonded={} min_bond={} unbonding={} active_disputes={} active_challenges={} slashed={} weight={}\n",
                op.operator,
                op.active,
                op.bonded_amount,
                op.min_operator_bond,
                op.unbonding_amount,
                op.active_disputes,
                op.active_challenges,
                op.slashed_count,
                op.reputation_weight,
            ));
            let key_match = match op.mldsa44_key_matched {
                Some(true) => "matched",
                Some(false) => "MISMATCH",
                None => "unchecked",
            };
            out.push_str(&format!(
                "[phase 4] OPERATOR IDENTITY | operator={} disc=DRGNDID1 pop_verified={} operator_id={} mldsa44_pk_hash={} worker_key={}\n",
                op.operator,
                op.pop_verified,
                hex(&op.operator_id),
                hex(&op.mldsa44_pk_hash),
                key_match,
            ));
        }
        if self.failures.is_empty() {
            out.push_str("preflight OK | all checked phases passed");
        } else {
            for f in &self.failures {
                out.push_str(&format!("[FAIL] {f}\n"));
            }
            out.push_str(&format!(
                "preflight FAILED | {} issue(s) found",
                self.failures.len()
            ));
        }
        out
    }
}

fn check_deployed_program<C: ChainClient>(
    chain: &C,
    label: &'static str,
    address: Address,
    failures: &mut Vec<String>,
) -> Option<DeployedProgramCheck> {
    match chain.get_account_info(&address) {
        Err(e) => {
            failures.push(format!("{label} ({address}): RPC query failed: {e}"));
            None
        }
        Ok(None) => {
            failures.push(format!("{label} ({address}): account not deployed on cluster"));
            None
        }
        Ok(Some(info)) => {
            let mut ok = true;
            if !info.executable {
                failures.push(format!(
                    "{label} ({address}): account exists but is NOT executable"
                ));
                ok = false;
            }
            if !is_bpf_loader(&info.owner) {
                failures.push(format!(
                    "{label} ({address}): owned by {} (expected BPF Loader)",
                    info.owner
                ));
                ok = false;
            }
            ok.then_some(DeployedProgramCheck {
                label,
                address,
                loader: info.owner,
            })
        }
    }
}

/// Run all four deployment preflight checks against any [`ChainClient`].
pub fn run_preflight<C: ChainClient>(
    chain: &C,
    spec: &PreflightSpec,
) -> Result<PreflightReport, String> {
    // Phase 1: RPC reachability + slot + genesis hash (`settle_dom`).
    let slot = chain
        .get_slot()
        .map_err(|e| format!("phase 1 (RPC getSlot) failed: {e}"))?;

    let mut report = PreflightReport {
        rpc_url: spec.rpc_url.clone(),
        genesis_hash: spec.genesis_hash.clone(),
        slot,
        settle_dom: *spec.program_id.as_array(),
        core_program: None,
        court_program: None,
        zk_verifier_program: None,
        config: None,
        operator: None,
        failures: Vec::new(),
    };

    // Phase 2a: Core `dreggference-program` executable account.
    report.core_program = check_deployed_program(
        chain,
        "dreggference-program",
        spec.program_id,
        &mut report.failures,
    );

    // Phase 2c: Optional `dsig-solana-sbf` ZK verifier executable account.
    if let Some(zk_id) = spec.zk_verifier_id {
        report.zk_verifier_program = check_deployed_program(
            chain,
            "dsig-solana-sbf",
            zk_id,
            &mut report.failures,
        );
    }

    // Phase 3: `ProtocolConfig` PDA at `DRGCONF5` (`174 B`).
    let (cfg_pda, expected_cfg_bump) = config_pda(&spec.program_id);
    match chain.get_account_info(&cfg_pda) {
        Err(e) => report
            .failures
            .push(format!("ProtocolConfig ({cfg_pda}): RPC query failed: {e}")),
        Ok(None) => report.failures.push(format!(
            "ProtocolConfig ({cfg_pda}): not initialized (expected DRGCONF5, {} B)",
            ProtocolConfig::LEN
        )),
        Ok(Some(info)) => {
            if info.owner != spec.program_id {
                report.failures.push(format!(
                    "ProtocolConfig ({cfg_pda}): owned by {} (expected {})",
                    info.owner, spec.program_id
                ));
            }
            if info.data.len() != ProtocolConfig::LEN {
                report.failures.push(format!(
                    "ProtocolConfig ({cfg_pda}): data length {} B != expected {} B (DRGCONF5)",
                    info.data.len(),
                    ProtocolConfig::LEN
                ));
            }
            if info.data.get(..8) != Some(&disc::CONFIG) {
                let got = info
                    .data
                    .get(..8)
                    .map(|d| String::from_utf8_lossy(d).into_owned())
                    .unwrap_or_else(|| "<short>".into());
                report.failures.push(format!(
                    "ProtocolConfig ({cfg_pda}): discriminator '{got}' != expected 'DRGCONF5'"
                ));
            }
            match ProtocolConfig::unpack(&info.data) {
                None => report.failures.push(format!(
                    "ProtocolConfig ({cfg_pda}): failed to unpack DRGCONF5 payload"
                )),
                Some(cfg) => {
                    if cfg.bump != expected_cfg_bump {
                        report.failures.push(format!(
                            "ProtocolConfig ({cfg_pda}): bump {} != canonical {expected_cfg_bump}",
                            cfg.bump
                        ));
                    }
                    let min_unbond =
                        ProtocolConfig::min_required_unbond_slots(cfg.challenge_window_slots);
                    if cfg.slash_bps == 0
                        || cfg.min_operator_bond == 0
                        || min_unbond.is_none_or(|m| cfg.unbond_slots < m)
                    {
                        report.failures.push(format!(
                            "ProtocolConfig ({cfg_pda}): invalid config bounds (slash_bps={}, min_bond={}, unbond_slots={})",
                            cfg.slash_bps, cfg.min_operator_bond, cfg.unbond_slots
                        ));
                    }
                    report.config = Some(cfg);
                }
            }
        }
    }

    // Phase 2b: `dreggference-col-dispute` executable account (cross-checked against ProtocolConfig).
    let cfg_court = report
        .config
        .map(|c| Address::new_from_array(c.col_dispute_program_id));
    let effective_court = match (spec.court_id, cfg_court) {
        (Some(given), Some(onchain)) => {
            if given != onchain {
                report.failures.push(format!(
                    "dreggference-col-dispute mismatch: --court-id {given} != ProtocolConfig.col_dispute_program_id {onchain}"
                ));
            }
            Some(given)
        }
        (Some(given), None) => Some(given),
        (None, Some(onchain)) => Some(onchain),
        (None, None) => {
            report.failures.push(
                "dreggference-col-dispute: cannot verify without --court-id or initialized ProtocolConfig".into(),
            );
            None
        }
    };
    if let Some(court_id) = effective_court {
        report.court_program = check_deployed_program(
            chain,
            "dreggference-col-dispute",
            court_id,
            &mut report.failures,
        );
    }

    // Phase 4: OperatorBond (`DRGOPBD4`) + OperatorNodeIdentity (`DRGNDID1`).
    if let Some(operator) = spec.operator {
        let min_bond = report
            .config
            .map(|c| c.min_operator_bond)
            .unwrap_or(0);
        let (bond_pda, expected_bond_bump) = operator_bond_pda(&spec.program_id, &operator);
        let mut bond_opt: Option<OperatorBond> = None;
        match chain.get_account_info(&bond_pda) {
            Err(e) => report
                .failures
                .push(format!("OperatorBond ({bond_pda}): RPC query failed: {e}")),
            Ok(None) => report.failures.push(format!(
                "OperatorBond ({bond_pda}): missing for operator {operator}"
            )),
            Ok(Some(info)) => {
                if info.owner != spec.program_id {
                    report.failures.push(format!(
                        "OperatorBond ({bond_pda}): owned by {} (expected {})",
                        info.owner, spec.program_id
                    ));
                }
                if info.data.len() != OperatorBond::LEN || info.data.get(..8) != Some(&disc::OPERATOR)
                {
                    report.failures.push(format!(
                        "OperatorBond ({bond_pda}): invalid layout (len={}, expected DRGOPBD4 {} B)",
                        info.data.len(),
                        OperatorBond::LEN
                    ));
                }
                match OperatorBond::unpack(&info.data) {
                    None => report.failures.push(format!(
                        "OperatorBond ({bond_pda}): failed to unpack DRGOPBD4"
                    )),
                    Some(b) => {
                        if b.operator != *operator.as_array() || b.bump != expected_bond_bump {
                            report.failures.push(format!(
                                "OperatorBond ({bond_pda}): owner/bump mismatch for {operator}"
                            ));
                        }
                        if b.active != 1 {
                            report.failures.push(format!(
                                "OperatorBond ({bond_pda}): operator {operator} is NOT active (active={})",
                                b.active
                            ));
                        }
                        if b.bonded_amount < min_bond {
                            report.failures.push(format!(
                                "OperatorBond ({bond_pda}): bonded_amount {} < min_operator_bond {min_bond}",
                                b.bonded_amount
                            ));
                        }
                        if b.unbonding_amount > 0 {
                            report.failures.push(format!(
                                "OperatorBond ({bond_pda}): operator {operator} has unbonding_amount={} (cannot open new escrows)",
                                b.unbonding_amount
                            ));
                        }
                        bond_opt = Some(b);
                    }
                }
            }
        }

        let (id_pda, expected_id_bump) = node_id_pda(&spec.program_id, &operator);
        let mut id_opt: Option<OperatorNodeIdentity> = None;
        let mut mldsa_matched: Option<bool> = None;
        match chain.get_account_info(&id_pda) {
            Err(e) => report.failures.push(format!(
                "OperatorNodeIdentity ({id_pda}): RPC query failed: {e}"
            )),
            Ok(None) => report.failures.push(format!(
                "OperatorNodeIdentity ({id_pda}): missing for operator {operator}"
            )),
            Ok(Some(info)) => {
                if info.owner != spec.program_id {
                    report.failures.push(format!(
                        "OperatorNodeIdentity ({id_pda}): owned by {} (expected {})",
                        info.owner, spec.program_id
                    ));
                }
                if info.data.len() != OperatorNodeIdentity::LEN
                    || info.data.get(..8) != Some(&NODE_ID_DISC)
                {
                    report.failures.push(format!(
                        "OperatorNodeIdentity ({id_pda}): invalid layout (len={}, expected DRGNDID1 {} B)",
                        info.data.len(),
                        OperatorNodeIdentity::LEN
                    ));
                }
                match OperatorNodeIdentity::unpack(&info.data) {
                    None => report.failures.push(format!(
                        "OperatorNodeIdentity ({id_pda}): failed to unpack DRGNDID1"
                    )),
                    Some(id) => {
                        if id.operator != *operator.as_array() || id.bump != expected_id_bump {
                            report.failures.push(format!(
                                "OperatorNodeIdentity ({id_pda}): owner/bump mismatch for {operator}"
                            ));
                        }
                        if id.verified != 1 {
                            report.failures.push(format!(
                                "OperatorNodeIdentity ({id_pda}): Ed448 PoP not ACCEPTED (verified={})",
                                id.verified
                            ));
                        }
                        if id.mldsa44_pk_hash == [0u8; 32] {
                            report.failures.push(format!(
                                "OperatorNodeIdentity ({id_pda}): mldsa44_pk_hash is all-zero (not pinned)"
                            ));
                        }
                        if let Some(expected_pk) = spec.expected_ed448_pk {
                            if id.ed448_pk != expected_pk {
                                report.failures.push(format!(
                                    "OperatorNodeIdentity ({id_pda}): on-chain ed448_pk does not match local worker key"
                                ));
                            }
                        }
                        if let Some(expected_hash) = spec.expected_mldsa44_pk_hash {
                            let matches = id.mldsa44_pk_hash == expected_hash;
                            mldsa_matched = Some(matches);
                            if !matches {
                                let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
                                report.failures.push(format!(
                                    "OperatorNodeIdentity ({id_pda}): on-chain mldsa44_pk_hash {} != local worker key hash {}",
                                    hex(&id.mldsa44_pk_hash),
                                    hex(&expected_hash)
                                ));
                            }
                        }
                        id_opt = Some(id);
                    }
                }
            }
        }

        if let (Some(b), Some(id)) = (bond_opt, id_opt) {
            report.operator = Some(OperatorPreflightSummary {
                operator,
                bonded_amount: b.bonded_amount,
                min_operator_bond: min_bond,
                unbonding_amount: b.unbonding_amount,
                active: b.active == 1,
                active_disputes: b.active_disputes,
                active_challenges: b.active_challenges,
                slashed_count: b.slashed_count,
                reputation_weight: b.reputation_weight,
                pop_verified: id.verified == 1,
                operator_id: id.operator_id,
                ed448_pk: id.ed448_pk,
                mldsa44_pk_hash: id.mldsa44_pk_hash,
                mldsa44_key_matched: mldsa_matched,
            });
        }
    }

    Ok(report)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use dreggference_sdk::operator_vault_pda;
    use dreggference_wire::protocol::{DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS};
    use solana_instruction::Instruction;
    use solana_keypair::Keypair;

    use super::*;
    use crate::chain::{AccountInfoSummary, ChainError, ProgramAccount, TxReceipt};
    use crate::operator_keys::derive_operator_keys;

    #[derive(Default)]
    struct MockChain {
        slot: u64,
        accounts: BTreeMap<Address, AccountInfoSummary>,
    }

    impl MockChain {
        fn insert_program(&mut self, addr: Address, owner: Address, executable: bool) {
            self.accounts.insert(
                addr,
                AccountInfoSummary {
                    owner,
                    lamports: 1_000_000,
                    executable,
                    data: vec![2, 0, 0, 0],
                },
            );
        }

        fn insert_data(&mut self, addr: Address, owner: Address, data: Vec<u8>) {
            self.accounts.insert(
                addr,
                AccountInfoSummary {
                    owner,
                    lamports: 1_000_000,
                    executable: false,
                    data,
                },
            );
        }
    }

    impl ChainClient for MockChain {
        fn get_slot(&self) -> Result<u64, ChainError> {
            Ok(self.slot)
        }
        fn get_account_info(&self, address: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
            Ok(self.accounts.get(address).cloned())
        }
        fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
            Ok(self.accounts.get(address).map(|a| a.data.clone()))
        }
        fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError> {
            Ok(self.accounts.get(address).map(|a| a.owner))
        }
        fn get_lamports(&self, address: &Address) -> Result<u64, ChainError> {
            Ok(self.accounts.get(address).map(|a| a.lamports).unwrap_or(0))
        }
        fn get_program_accounts(
            &self,
            _program_id: &Address,
            _discriminator: &[u8; 8],
        ) -> Result<Vec<ProgramAccount>, ChainError> {
            Ok(Vec::new())
        }
        fn send_and_confirm(
            &mut self,
            _ixs: &[Instruction],
            _payer: &Keypair,
            _signers: &[&Keypair],
        ) -> Result<TxReceipt, ChainError> {
            unreachable!("preflight is read-only")
        }
        fn request_airdrop(&mut self, _address: &Address, _lamports: u64) -> Result<String, ChainError> {
            unreachable!("preflight is read-only")
        }
    }

    fn healthy_fixture() -> (MockChain, PreflightSpec, crate::operator_keys::OperatorKeys) {
        let mut chain = MockChain {
            slot: 123_456,
            accounts: BTreeMap::new(),
        };
        let program_id = Address::new_unique();
        let court_id = Address::new_unique();
        let zk_id = Address::new_unique();
        let loader = loader_program_address();
        chain.insert_program(program_id, loader, true);
        chain.insert_program(court_id, loader, true);
        chain.insert_program(zk_id, loader, true);

        let (cfg_pda, cfg_bump) = config_pda(&program_id);
        let cfg = ProtocolConfig {
            authority: [1; 32],
            dregg_mint: [2; 32],
            builder_treasury: [3; 32],
            col_dispute_program_id: *court_id.as_array(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: MIN_UNBOND_SLOTS,
            challenge_window_slots: 14_400,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 1_000_000_000,
            dregg_decimals: 6,
            bump: cfg_bump,
        };
        let mut cfg_bytes = vec![0u8; ProtocolConfig::LEN];
        cfg.pack(&mut cfg_bytes).unwrap();
        chain.insert_data(cfg_pda, program_id, cfg_bytes);

        let keys = derive_operator_keys(&[0x55u8; 32]);
        let op = keys.operator_address();
        let (bond_pda, bond_bump) = operator_bond_pda(&program_id, &op);
        let (vault_pda, vault_bump) = operator_vault_pda(&program_id, &op);
        let bond = OperatorBond {
            operator: *op.as_array(),
            vault: *vault_pda.as_array(),
            bonded_amount: 50_000_000_000,
            unbonding_amount: 0,
            unbond_requested_slot: 0,
            unbond_ready_slot: 0,
            withdraw_locked_until_slot: 0,
            epochs_clean: 2,
            reputation_weight: 50_000_000_000,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 1,
            total_slashed: 0,
            auto_compound: 1,
            active: 1,
            bump: bond_bump,
            vault_bump,
            last_clean_epoch: 10,
        };
        let mut bond_bytes = vec![0u8; OperatorBond::LEN];
        bond.pack(&mut bond_bytes).unwrap();
        chain.insert_data(bond_pda, program_id, bond_bytes);

        let (id_pda, id_bump) = node_id_pda(&program_id, &op);
        let id = OperatorNodeIdentity {
            operator: *op.as_array(),
            operator_id: keys.operator_id().0,
            ed448_pk: keys.ed448_verifying_key().0,
            x448_pk: keys.x448_public_key().0,
            pq_root: keys.pq_root,
            verified: 1,
            bump: id_bump,
            mldsa44_pk_hash: keys.mldsa44_pk_hash(),
        };
        let mut id_bytes = vec![0u8; OperatorNodeIdentity::LEN];
        id.pack(&mut id_bytes).unwrap();
        chain.insert_data(id_pda, program_id, id_bytes);

        let spec = PreflightSpec {
            rpc_url: "https://api.devnet.solana.com".into(),
            genesis_hash: "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG".into(),
            program_id,
            court_id: Some(court_id),
            zk_verifier_id: Some(zk_id),
            operator: Some(op),
            expected_ed448_pk: Some(keys.ed448_verifying_key().0),
            expected_mldsa44_pk_hash: Some(keys.mldsa44_pk_hash()),
        };
        (chain, spec, keys)
    }

    #[test]
    fn preflight_passes_all_four_phases_when_cluster_and_operator_are_ready() {
        let (chain, spec, _) = healthy_fixture();
        let rep = run_preflight(&chain, &spec).unwrap();
        assert!(rep.is_ok(), "unexpected failures: {:?}", rep.failures);
        assert_eq!(rep.slot, 123_456);
        assert_eq!(rep.operator.as_ref().unwrap().active_disputes, 1);
        assert_eq!(rep.operator.as_ref().unwrap().mldsa44_key_matched, Some(true));
        let rendered = rep.render();
        assert!(rendered.contains("DRGCONF5"));
        assert!(rendered.contains("DRGOPBD4"));
        assert!(rendered.contains("DRGNDID1"));
        assert!(rendered.contains("preflight OK"));
    }

    #[test]
    fn preflight_catches_non_executable_program_bad_config_unverified_pop_and_key_mismatch() {
        let (mut chain, mut spec, _keys) = healthy_fixture();
        // Break ZK verifier executable flag.
        let zk = spec.zk_verifier_id.unwrap();
        chain.accounts.get_mut(&zk).unwrap().executable = false;

        // Break config discriminator (legacy DRGCONF4).
        let (cfg_pda, _) = config_pda(&spec.program_id);
        chain.accounts.get_mut(&cfg_pda).unwrap().data[..8].copy_from_slice(b"DRGCONF4");

        // Break operator identity PoP and expected ML-DSA-44 hash.
        let op = spec.operator.unwrap();
        let (id_pda, _) = node_id_pda(&spec.program_id, &op);
        chain.accounts.get_mut(&id_pda).unwrap().data[217] = 0; // verified = 0
        spec.expected_mldsa44_pk_hash = Some([0xFF; 32]);

        let rep = run_preflight(&chain, &spec).unwrap();
        assert!(!rep.is_ok());
        let joined = rep.failures.join("\n");
        assert!(joined.contains("dsig-solana-sbf") && joined.contains("NOT executable"));
        assert!(joined.contains("DRGCONF4"));
        assert!(joined.contains("PoP not ACCEPTED"));
        assert!(joined.contains("mldsa44_pk_hash"));
    }
}
