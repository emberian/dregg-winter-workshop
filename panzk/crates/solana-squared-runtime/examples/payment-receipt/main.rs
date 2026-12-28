// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check one public two-leg payment. See docs/guide/following.md for the trust boundary.

use std::{io::Read, path::PathBuf, process::ExitCode, time::Duration};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use clap::Parser;
use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256};
use panzk_zkvm::{sem_vm::SemOutcome, solana_squared::step::{LIMIT, Root, ZERO, narrow, step_book, wide}};
use serde_json::{Value, json};
use solana_squared_runtime::{
    config::{L1ExecutionKind, NetworkManifest},
    explorer::{Item, batch_evidence, plain_transaction},
    l1::execution_name,
    wire::read_header,
};

type Check<T> = Result<T, &'static str>;

#[derive(Parser)]
#[command(about = "Check a public payment against a pinned direct proof vault. Public inputs only.")]
struct Args {
    #[arg(long)]
    manifest: PathBuf,
    #[arg(long)]
    manifest_sha256: String,
    /// Public light server base URL.
    #[arg(long)]
    node: String,
    /// Independently trusted Solana RPC, on the pinned cluster.
    #[arg(long)]
    rpc: String,
    #[command(flatten)]
    payment: Payment,
}

#[derive(Clone, clap::Args)]
struct Payment {
    #[arg(long)]
    seq: u64,
    /// Transaction digest, like both account addresses in lowercase hex.
    #[arg(long)]
    tx: String,
    #[arg(long)]
    from: String,
    #[arg(long)]
    to: String,
    /// Signed nonce of the debit.
    #[arg(long)]
    nonce: u64,
    /// Signed nonce of the credit.
    #[arg(long)]
    to_nonce: u64,
    /// Net lamports credited, excluding the fee.
    #[arg(long)]
    lamports: u64,
    #[arg(long)]
    fee: u64,
    #[arg(long, default_value_t = 0)]
    asset: u64,
    #[arg(long, default_value_t = 0)]
    tokens: u64,
}

struct Pins {
    vault: [u8; 32],
    program: [u8; 32],
    anchor: v::Handoff,
    instance: Root,
    execution: [u8; 32],
}

impl Pins {
    fn of(m: &NetworkManifest) -> Check<Self> {
        let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
        if m.proof_programs().is_some() || room.starts_with("custody:") {
            return Err("unsupported-custody-profile");
        }
        let vault = m.vault_address().map_err(|_| "bad-vault-pin")?;
        let program = m.program_id().map_err(|_| "bad-owner-pin")?;
        let anchor = m.handoff().map_err(|_| "bad-anchor")?;
        if anchor.instance != vault {
            return Err("anchor-vault-mismatch");
        }
        let instance = m.step_chain().map_err(|_| "incompatible-ledger-instance")?.instance();
        let execution = execution_name(m).map_err(|_| "unsupported-execution")?;
        Ok(Self { vault, program, anchor, instance, execution })
    }
}

impl Payment {
    fn validate(&self) -> Check<()> {
        if [&self.tx, &self.from, &self.to].iter().any(|s| {
            s.len() != 64 || !s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        }) || self.from == self.to || self.lamports.saturating_add(self.fee) >= LIMIT
            || self.tokens >= LIMIT || (self.tokens == 0) != (self.asset == 0)
            || (self.lamports == 0 && self.tokens == 0)
        {
            return Err("invalid-payment-expectation");
        }
        Ok(())
    }

    // The transaction digest names salt, exits and ordered accounts. It does not
    // fix the signed moves. Match the entire transaction, including both nonces.
    fn matches(&self, items: &[Item]) -> bool {
        let leg = |item: &Item, who: &str, n: u64, cash: i64, units: i64| {
            matches!(item, Item::Leg { account, nonce, lamports, asset, amount, signed: true, floor: None, .. }
                if account == who && nonce == &n.to_string() && lamports == &cash.to_string()
                    && asset == &self.asset.to_string() && amount == &units.to_string())
        };
        let (cash, units) = (self.lamports as i64, self.tokens as i64);
        matches!(items, [a, b, Item::Fee { lamports }]
            if leg(a, &self.from, self.nonce, -cash - self.fee as i64, -units)
                && leg(b, &self.to, self.to_nonce, cash, units) && lamports == &self.fee.to_string())
    }
}

fn wallet(request: Value, blob: &[u8]) -> Check<Value> {
    let answer = solana2_wallet::call(request.to_string().as_bytes(), blob).map_err(|_| "wallet-refused")?;
    serde_json::from_str(&answer.to_string()).map_err(|_| "wallet-reply")
}

fn certified(pins: &Pins, p: &Payment, b: &Value) -> Check<String> {
    let field = |k: &str| b[k].as_str().ok_or("missing-batch-field");
    let header = read_header(&hex::decode(field("header_hex")?).map_err(|_| "bad-header")?)
        .map_err(|_| "unsupported-header-wire")?;
    if header.instance != pins.vault || header.seq != p.seq {
        return Err("wrong-vault-or-index");
    }
    // Bound the opening plan before the native wire decoder constructs it.
    if !matches!(field("availability_hex")?.get(..2).and_then(|s| u8::from_str_radix(s, 16).ok()), Some(0..=20))
        || field("data_hex")?.len() > 2 << 20
    {
        return Err("unsupported-batch-size");
    }
    let mut blob = batch_evidence(b).map_err(|_| "unsupported-batch-wire")?;
    let light = blob.len();
    blob.extend(hex::decode(field("data_hex")?).map_err(|_| "bad-tape")?);
    let checked = wallet(json!({"verifyBatch":{"anchor":hex::encode(pins.anchor.to_bytes()),"light":light}}), &blob)
        .map_err(|_| "certificate-or-publication-refused")?;
    let digest = hex::encode(header.digest(&HostKeccak256));
    if checked["digest"] != digest {
        return Err("different-verified-header");
    }

    let (chunks, tail) = blob[light..].as_chunks::<8>();
    if !tail.is_empty() || chunks.len() % 2 != 0 {
        return Err("bad-tape");
    }
    let words = chunks.iter().map(|w| u64::from_le_bytes(*w)).collect::<Vec<_>>();
    let items = plain_transaction(&words, &p.tx).ok_or("no-unique-plain-transaction")?;
    if !p.matches(&items) {
        return Err("different-payment");
    }

    // verifyBatch authenticates the publication. Run the actual step book too:
    // it checks the account openings, signatures, moves, fee and transaction name.
    let pre = narrow(&header.prev_state).ok_or("unsupported-state")?;
    let s = step_book().execute_with_args(0, 0, 0, &pins.instance, 1 << 16, pre, words)
        .map_err(|_| "replay-failed")?.statement;
    if s.outcome != SemOutcome::Ok || wide(&s.settled_root) != header.post_state {
        return Err("replay-refused-or-wrong-root");
    }
    if s.outs.get(1..5) != Some(ZERO.as_slice()) {
        return Err("unsupported-external-claims");
    }
    Ok(digest)
}

fn settlement(pins: &Pins, seq: u64, digest: &str, rpc: impl FnOnce(Value) -> Check<Value>) -> Check<&'static str> {
    let answer = rpc(json!({"jsonrpc":"2.0", "id":1, "method":"getAccountInfo",
        "params":[bs58::encode(pins.vault).into_string(), {"commitment":"finalized","encoding":"base64"}]}))?;
    if answer["jsonrpc"] != "2.0" || answer["id"] != 1 || answer.get("error").is_some()
        || !answer["result"]["context"]["slot"].is_u64()
    {
        return Err("unavailable-finalized-account");
    }
    let account = &answer["result"]["value"];
    if account.is_null() {
        return Err("missing-finalized-account");
    }
    if account["executable"] != false || account["owner"] != bs58::encode(pins.program).into_string() {
        return Err("wrong-vault-owner-or-type");
    }
    let data = &account["data"];
    if data.as_array().map(Vec::len) != Some(2) || data[1] != "base64" {
        return Err("unsupported-account-encoding");
    }
    let raw = STANDARD.decode(data[0].as_str().ok_or("bad-account")?).map_err(|_| "bad-account")?;
    let vault = wallet(json!("vault"), &raw).map_err(|_| "unsupported-vault-wire")?;
    if raw[v::V_ENTRIES] != 0 || raw[v::V_EXECUTION..v::V_WINDOW] != pins.execution {
        return Err("unsupported-vault-or-wrong-execution");
    }
    let at = wallet(json!({"settledDigest":{"seq":seq.to_string()}}), &raw)?;
    if at == digest {
        Ok("finalized")
    } else if !at.is_null() {
        Err("different-settled-header")
    } else if vault["settled"].as_str().and_then(|s| s.parse::<u64>().ok()).is_some_and(|n| n <= seq) {
        Ok("certified")
    } else {
        Err("outside-retention")
    }
}

fn public_url(s: &str) -> Check<String> {
    let url = reqwest::Url::parse(s).map_err(|_| "bad-url")?;
    if !url.username().is_empty() || url.password().is_some() || url.query().is_some() || url.fragment().is_some()
        || !(url.scheme() == "https" || (url.scheme() == "http" && matches!(url.host_str(), Some("127.0.0.1" | "[::1]" | "localhost"))))
    {
        return Err("need-public-https-or-loopback");
    }
    Ok(url.to_string())
}

fn read(answer: Result<ureq::Response, ureq::Error>, max: u64, unavailable: &'static str) -> Check<Value> {
    let response = answer.map_err(|_| unavailable)?;
    if response.status() != 200 {
        return Err(unavailable);
    }
    let mut bytes = vec![];
    response.into_reader().take(max + 1).read_to_end(&mut bytes).map_err(|_| unavailable)?;
    if bytes.len() as u64 > max {
        return Err("response-too-large");
    }
    serde_json::from_slice(&bytes).map_err(|_| unavailable)
}

fn run(args: &Args) -> Check<(&'static str, String)> {
    let p = &args.payment;
    p.validate()?;
    let m = NetworkManifest::load_pinned(&args.manifest, &args.manifest_sha256).map_err(|_| "unreadable-or-unpinned-manifest")?;
    let pins = Pins::of(&m)?;
    let (node, rpc) = (public_url(&args.node)?, public_url(&args.rpc)?);
    let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(10)).redirects(0).build();
    let url = format!("{}/light/batch/{}", node.trim_end_matches('/'), p.seq);
    let batch = read(agent.get(&url).call(), 8 << 20, "batch-unavailable")?;
    let digest = certified(&pins, p, batch.get("ok").filter(|v| v.is_object()).ok_or("batch-unavailable")?)?;
    let status = settlement(&pins, p.seq, &digest, |request| {
        read(agent.post(&rpc).send_json(request), 64 << 10, "rpc-unavailable")
    })?;
    Ok((status, digest))
}

fn main() -> ExitCode {
    let args = Args::parse();
    let mut result = json!({"seq":args.payment.seq.to_string(), "withdrawal":"not-checked",
        "assumes":"trusted finalized RPC and unchanged pinned vault program"});
    let code = match run(&args) {
        Ok((status, digest)) => {
            result["status"] = json!(status);
            result["header"] = json!(digest);
            result["tx"] = json!(args.payment.tx);
            if status == "finalized" { 0 } else { 1 }
        }
        Err(reason) => {
            result["status"] = json!("inconclusive");
            result["reason"] = json!(reason);
            2
        }
    };
    println!("{result}");
    ExitCode::from(code)
}

#[cfg(test)]
mod tests;
