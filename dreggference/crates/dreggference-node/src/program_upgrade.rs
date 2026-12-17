// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a core-program upgrade on Devnet is checked against.
//!
//! [`LiveFixture`] is the state the wallet journeys read, recorded read-only from the cluster by
//! `dreggfi-devnetd upgrade-fixtures`: the Pool5 pool and its asset and token vaults, the mints,
//! the four frozen verifier-key accounts, the Spine vault, the clock, and the SHA-256 of both
//! deployed program images. The replay test `dreggference-sdk --test devnet_upgrade_replay` loads
//! those accounts at their live addresses under the new image and runs a deposit, a JoinSplit, a
//! PayWord close and a Spine assertion against them.
//!
//! A frozen key account is the verifier's header followed by the key payload the SDK compiles in.
//! The fixture keeps the header and names the payload; [`LiveAccount::bytes`] rebuilds the account
//! and checks it against the length and SHA-256 read from the cluster, so the reconstruction is
//! byte-for-byte the live account or the load fails.
//!
//! [`arm_probe`] is one empty instruction per opcode. `dreggfi-devnetd program-arms` simulates all
//! 256 against the live program (signature-free) and compares the answers with [`EXPECTED_ARMS`],
//! the table the replay test reads off the built image in the in-process VM.

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_instruction::Instruction;

pub const FIXTURE_SCHEMA: &str = "dreggfi-upgrade-fixture/1";

/// Answers of the built image to [`arm_probe`], one `opcode<TAB>answer` line per opcode.
pub const EXPECTED_ARMS: &str = include_str!("../../dreggference-program/deploy/arms.tsv");

/// Core-program images: `sha256  bytes  name` lines, the built image and the images deployed
/// before it. The digest is over the ELF, which is `programdata[45..45 + bytes]` once deployed.
pub const IMAGE_SUMS: &str = include_str!("../../dreggference-program/deploy/SHA256SUMS");

/// `(sha256, bytes, name)` of every recorded image.
pub fn recorded_images() -> Vec<(&'static str, usize, &'static str)> {
    IMAGE_SUMS
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .filter_map(|l| {
            let mut f = l.split_whitespace();
            Some((f.next()?, f.next()?.parse().ok()?, f.next()?))
        })
        .collect()
}

/// The recorded image a deployed `programdata[45..]` holds: the ELF of that length, then zeros.
pub fn recorded_image(image: &[u8]) -> Option<&'static str> {
    recorded_images().into_iter().find_map(|(sha, bytes, name)| {
        let (elf, pad) = (image.get(..bytes)?, &image[bytes..]);
        (pad.iter().all(|b| *b == 0) && sha256_hex(elf) == sha).then_some(name)
    })
}

/// The four frozen verifier-key registrations of a Devnet Pool5 deployment:
/// `(payload, digest the pool pins)`.
pub fn registered_key(name: &str) -> Option<(&'static [u8], [u8; 32])> {
    use dreggference_wire::coreceipt_flash::coreceipt_fill_d12_vk;
    use dreggference_wire::pool5_joinsplit::{pool5_joinsplit_sbf_vk, Pool5JoinSplitForm};
    use dreggference_wire::pool5_payword::pool5_payword_d12_vk;
    use panzk_passkey_wasm::pool5::{pool5_spend_vk, Pool5DepthMode};
    Some(match name {
        "coreceipt" => {
            let (payload, pin) = coreceipt_fill_d12_vk();
            (payload.as_slice(), *pin)
        }
        "joinsplit" => pool5_joinsplit_sbf_vk(
            dreggference_wire::pool5::POOL5_QUAD_DEPTH,
            Pool5JoinSplitForm::Flat,
        )?,
        "spend" => {
            let (payload, pin) = pool5_spend_vk(Pool5DepthMode::ProductionD12);
            (payload.as_slice(), *pin)
        }
        "payword" => (
            pool5_payword_d12_vk().0.as_slice(),
            dreggference_sdk::pool_tab::payword::sbf_key_digest(),
        ),
        _ => return None,
    })
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct LiveFixture {
    pub schema: String,
    pub cluster_genesis: String,
    /// Context slot of the account reads, and the cluster clock at that slot.
    pub slot: u64,
    pub epoch: u64,
    pub unix_timestamp: i64,
    pub program: String,
    pub programdata: String,
    pub upgrade_authority: String,
    /// SHA-256 and length of `programdata[45..]`, the bytes `solana program dump` writes.
    pub program_sha256: String,
    pub program_len: usize,
    pub verifier: String,
    pub verifier_programdata: String,
    pub verifier_sha256: String,
    pub verifier_len: usize,
    pub pool_id: String,
    pub accounts: Vec<LiveAccount>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct LiveAccount {
    /// `pool`, `config`, `spine_vault`, `vault:<mint>`, `token_vault:<mint>`, `mint:<mint>` or
    /// `key:<registration>`.
    pub role: String,
    pub address: String,
    pub owner: String,
    pub lamports: u64,
    pub executable: bool,
    pub rent_epoch: u64,
    pub len: usize,
    pub sha256: String,
    /// Base64 of the whole account, or of the header that precedes `key`'s payload.
    pub data: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub key: Option<String>,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

impl LiveAccount {
    /// Record `data`. A key account whose body after `header_len` equals the named payload keeps
    /// only its header; any other body is kept whole.
    pub fn record(
        role: String,
        address: &Address,
        owner: &Address,
        lamports: u64,
        executable: bool,
        rent_epoch: u64,
        data: &[u8],
        key: Option<(&str, usize)>,
    ) -> Self {
        let named = key.filter(|(name, header)| {
            registered_key(name).is_some_and(|(payload, _)| data.get(*header..) == Some(payload))
        });
        let kept = named.map_or(data, |(_, header)| &data[..header]);
        Self {
            role,
            address: address.to_string(),
            owner: owner.to_string(),
            lamports,
            executable,
            rent_epoch,
            len: data.len(),
            sha256: sha256_hex(data),
            data: BASE64.encode(kept),
            key: named.map(|(name, _)| name.to_owned()),
        }
    }

    pub fn address(&self) -> Result<Address, String> {
        self.address.parse().map_err(|e| format!("{}: {e:?}", self.role))
    }

    pub fn owner(&self) -> Result<Address, String> {
        self.owner.parse().map_err(|e| format!("{}: {e:?}", self.role))
    }

    /// The live account data, checked against the recorded length and SHA-256.
    pub fn bytes(&self) -> Result<Vec<u8>, String> {
        let mut data = BASE64.decode(&self.data).map_err(|e| format!("{}: {e}", self.role))?;
        if let Some(name) = &self.key {
            let (payload, _) =
                registered_key(name).ok_or_else(|| format!("{}: unknown key {name}", self.role))?;
            data.extend_from_slice(payload);
        }
        if data.len() != self.len || sha256_hex(&data) != self.sha256 {
            return Err(format!(
                "{}: rebuilt account differs from the live account ({} of {} bytes)",
                self.role,
                data.len(),
                self.len
            ));
        }
        Ok(data)
    }
}

impl LiveFixture {
    pub fn account(&self, role: &str) -> Result<&LiveAccount, String> {
        self.accounts
            .iter()
            .find(|a| a.role == role)
            .ok_or_else(|| format!("fixture has no {role} account"))
    }
}

/// One empty instruction: the opcode byte, no body, no accounts.
pub fn arm_probe(program: &Address, op: u8) -> Instruction {
    Instruction { program_id: *program, accounts: vec![], data: vec![op] }
}

/// The answer of a simulated probe from its JSON-RPC `err` value: `ok`, or the instruction error
/// as the runtime's enum prints it (`NotEnoughAccountKeys`, `Custom(1)`, ...).
pub fn answer_from_rpc(err: &Value) -> String {
    fn variant(v: &Value) -> String {
        match v {
            Value::Null => "ok".into(),
            Value::String(s) => s.clone(),
            Value::Object(m) if m.len() == 1 => {
                let (name, inner) = m.iter().next().unwrap();
                match inner {
                    Value::Number(n) => format!("{name}({n})"),
                    Value::String(s) => format!("{name}({s:?})"),
                    other => format!("{name}({other})"),
                }
            }
            other => other.to_string(),
        }
    }
    match err.get("InstructionError").and_then(Value::as_array) {
        Some(pair) if pair.len() == 2 => variant(&pair[1]),
        _ => variant(err),
    }
}

/// `opcode -> answer` from an `opcode<TAB>answer` table.
pub fn parse_arms(table: &str) -> Result<Vec<(u8, String)>, String> {
    let rows: Vec<(u8, String)> = table
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let (op, answer) = l.split_once('\t').ok_or_else(|| format!("bad row {l:?}"))?;
            Ok((op.parse::<u8>().map_err(|e| format!("{op}: {e}"))?, answer.to_owned()))
        })
        .collect::<Result<_, String>>()?;
    if rows.len() != 256 || rows.iter().enumerate().any(|(i, (op, _))| usize::from(*op) != i) {
        return Err("the arms table lists opcodes 0..=255 in order".into());
    }
    Ok(rows)
}

pub fn format_arms(answers: &[String]) -> String {
    let mut out = String::from("# opcode\tanswer of the built image to one empty instruction\n");
    for (op, answer) in answers.iter().enumerate() {
        out.push_str(&format!("{op}\t{answer}\n"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn rpc_answers_print_as_the_runtime_enum() {
        assert_eq!(answer_from_rpc(&json!({"InstructionError": [0, {"Custom": 1}]})), "Custom(1)");
        assert_eq!(
            answer_from_rpc(&json!({"InstructionError": [0, "NotEnoughAccountKeys"]})),
            "NotEnoughAccountKeys"
        );
        assert_eq!(answer_from_rpc(&Value::Null), "ok");
        assert_eq!(answer_from_rpc(&json!("AccountNotFound")), "AccountNotFound");
    }

    #[test]
    fn the_expected_table_covers_every_opcode() {
        let rows = parse_arms(EXPECTED_ARMS).unwrap();
        assert_eq!(format_arms(&rows.into_iter().map(|r| r.1).collect::<Vec<_>>()), EXPECTED_ARMS);
    }

    #[test]
    fn a_key_account_keeps_its_header_and_rebuilds_exactly() {
        let (payload, _) = registered_key("payword").unwrap();
        let mut data = vec![7u8; 96];
        data.extend_from_slice(payload);
        let (a, o) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]));
        let acct = LiveAccount::record("key:payword".into(), &a, &o, 5, false, 0, &data, Some(("payword", 96)));
        assert_eq!(acct.key.as_deref(), Some("payword"));
        assert_eq!(BASE64.decode(&acct.data).unwrap().len(), 96);
        assert_eq!(acct.bytes().unwrap(), data);
        data[200] ^= 1;
        let other = LiveAccount::record("key:payword".into(), &a, &o, 5, false, 0, &data, Some(("payword", 96)));
        assert_eq!(other.key, None);
        assert_eq!(other.bytes().unwrap(), data);
        let mut wrong = acct.clone();
        wrong.sha256 = other.sha256.clone();
        assert!(wrong.bytes().is_err());
    }
}
