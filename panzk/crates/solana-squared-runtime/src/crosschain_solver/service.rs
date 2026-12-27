// SPDX-License-Identifier: AGPL-3.0-or-later
//! One operator, vault and settlement asset per process. Orders can be
//! untrusted. Configuration, keys, signer RPC and checkpoint pins are local.
use std::cell::RefCell;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use dreggference_wire::solana_fill::evidence::state::{header, storage_word};
use dsig_solana_wire::bridge_vault::DEPOSIT_SEED;
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{MAGIC, escrow};
use panzk_zkvm::solana_squared::evm_onboarding::Plan;
use panzk_zkvm::solana_squared::market_evidence::Seen;
use panzk_zkvm::solana_squared::reverse_order::{Move, ReverseLeg, Stage, Terms};
use panzk_zkvm::solana_squared::named_crosschain_invoice::{Costs, Funding, RecordPath, Route, SolverQuoteValidator, ValidatedFill};
use panzk_zkvm::solana_squared::shielded_amm::{NoteRecord, shield_salt};
use panzk_zkvm::solana_squared::step::{Root, wide};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::admission::{Batch, GAS_LIMIT, call, word};
use super::evm::Evm;
pub use super::evm::Contract;
use super::{Address, Word};
use crate::book::{PoolEnv, address_of, flows_of};
use crate::bounty::{At, Desk, num};
use crate::chain_relayer::{ChainRelayer, Http, Ledger, Node, Open, RelayerConfig};
use crate::chains::{ChainsConfig, Followed, Pins};
use crate::claims::Act;
use crate::config::{NetworkManifest, decode_hex_exact, load_solana_keypair};
use crate::l1::{L1Action, L1Adapter, L1Rpc, SolanaRpcL1Client};
use crate::wire::{MempoolAction, PaidNote, ShieldedRecordWire, read_header};

/// Run the cross-chain solver. All paths are relative to the working directory.
#[derive(clap::Parser)]
pub struct Args {
    /// Private JSON configuration.
    #[arg(long)]
    pub config: PathBuf,
    /// Process the inbox once. Return failure if any file was refused.
    #[arg(long)]
    pub once: bool,
    /// Require Solana account proofs under a Standard128 receipt stream.
    /// Without this, use the operator's finalized Solana RPC.
    #[cfg(feature = "slot-receipts")]
    #[arg(long)]
    pub slot_receipts: Option<PathBuf>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub network: PathBuf,
    pub payer_key: PathBuf,
    pub orders: PathBuf,
    pub state: PathBuf,
    pub chains: ChainsConfig,
    pub relayer: RelayerConfig,
    pub chain_id: u64,
    pub signer_rpc: String,
    pub payee: Address,
    pub genesis: Word,
    pub escrow: Contract,
    pub gate: Contract,
    pub verifier: Contract,
    pub delivery: Contract,
    pub token: Address,
    pub records_wprg: PathBuf,
    pub vk_digest: Word,
    pub max_fee_per_gas: u64,
    pub max_debit_lamports: u64,
    pub max_landing_fee: u64,
    /// Input and output prices in base units of this route's asset per SOL.
    pub buy_per_sol: u64,
    pub sell_per_sol: u64,
    pub min_spread: u64,
    pub extra_lamports: u64,
    /// Additional costs for native orders. For token orders, include
    /// conversion of the full gas cap to token units in this number.
    pub extra_cost: u64,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    pub seq: u64,
    pub bank_hash: Word,
    pub anchor: Word,
    pub index: u16,
    pub siblings: [Word; 16],
}

/// No private name, spending key, arbitrary L1 instruction or EVM calldata.
#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Intent {
    Fill {
        order_data_hex: String,
        note: PaidNote,
        record: ShieldedRecordWire,
        batch: Option<Box<Opening>>,
    },
    /// Pay an order whose lamports are locked in the ledger, and collect them by the receipt.
    Deliver {
        /// [`Terms::to_bytes`].
        terms_hex: String,
    },
    /// Give an order's lamports back to its owner's note, once a final block shows that nobody paid it in time.
    Refund {
        terms_hex: String,
        note: PaidNote,
        record: Option<ShieldedRecordWire>,
    },
    /// Wallet-generated proof. Only the owner can authorize the exit.
    Cashout {
        to: Word,
        lamports: u64,
        fee: u64,
        spend_wire_hex: String,
        change: Option<ShieldedRecordWire>,
        admission_hex: Option<String>,
    },
}

// Keep the solver's independently verified view even on a network that
// runs no markets. ChainRelayer checks each action before we apply it.
#[derive(Clone)]
struct View {
    pins: Pins,
    held: Rc<RefCell<Followed>>,
    here: Root,
}

impl Ledger for View {
    fn here(&self) -> Root { self.here }
    fn followed(&self) -> Result<Followed, String> { Ok(self.held.borrow().clone()) }
    fn open(&self) -> Result<Vec<Open>, String> { Ok(vec![]) }
    fn hand_in(&self, act: Act) -> Result<(), String> {
        let Act::Follow { of } = act else { return Err("unexpected market action".into()) };
        self.held.borrow_mut().take(&self.pins, &of)?;
        Ok(())
    }
}

struct Solver {
    cfg: Config,
    payer: Keypair,
    l1: SolanaRpcL1Client,
    node: Desk,
    /// The same node, for what the network follows of other chains.
    network: Node,
    evm: Evm,
    route: Route,
    wprg: Vec<u8>,
    openings: Option<PathBuf>,
    // Retain authenticated observations while older slots leave the
    // bounded history. On restart the receiver replays its checkpoint.
    verified: RefCell<std::collections::BTreeMap<Word, (u64, Word)>>,
}

/// Seconds that a payment has to be in time by when it is sent. One that comes too late reverts, and costs its gas.
const LEAD: u64 = 60;

/// Where a payment out of the ledger is, and the batch that made it once the vault has paid.
struct Left {
    status: String,
    paid: Option<u64>,
}

/// What the slot of an order's receipt has after a block that the network follows.
struct Receipt {
    block: u64,
    hash: Word,
    word: Word,
    account: Vec<Vec<u8>>,
    storage: Vec<Vec<u8>>,
}

fn io(e: std::io::Error) -> String { e.to_string() }

fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, String> {
    if fs::metadata(path).map_err(io)?.len() > 16 << 20 {
        return Err("input exceeds 16 MiB".into());
    }
    serde_json::from_slice(&fs::read(path).map_err(io)?).map_err(|e| e.to_string())
}

impl Solver {
    fn open(cfg: Config) -> Result<Self, String> {
        let manifest = NetworkManifest::load(&cfg.network)?;
        let desk = || Desk::new(&At { network: cfg.network.clone(), node: cfg.relayer.node_url.clone() });
        let (node, network) = (desk()?, Node(desk()?));
        let payer = load_solana_keypair(&cfg.payer_key)?;
        let l1 = SolanaRpcL1Client::from_manifest(&manifest, Some(&cfg.payer_key), None)?;
        let route = Route {
            src_chain_id: cfg.chain_id, escrow: cfg.escrow.address, gate: cfg.gate.address,
            program: l1.program_id, genesis: cfg.genesis, vault: l1.vault_address,
            notes: PoolEnv::of(&manifest)?.ok_or("network has no shielded pool")?.notes,
        };
        let evm = Evm {
            from: cfg.payee, chain: cfg.chain_id, url: cfg.signer_rpc.clone(),
            http: Http::new(cfg.relayer.most_bytes), max_fee: cfg.max_fee_per_gas,
        };
        if evm.from == [0; 20] || cfg.sell_per_sol == 0 || cfg.buy_per_sol < cfg.sell_per_sol
            || !cfg.relayer.ethereum.iter().any(|s| s.chain_id == cfg.chain_id)
        {
            return Err("invalid solver, price or finality source".into());
        }
        let wprg = fs::read(&cfg.records_wprg).map_err(io)?;
        if dsig_solana_wire::prover::encode_vk_payload(&wprg, &[], &[]).1 != cfg.vk_digest {
            return Err("unrecognized records circuit".into());
        }
        Ok(Self { cfg, payer, l1, node, network, evm, route, wprg, openings: None, verified: RefCell::default() })
    }

    /// A record is immutable and a deposit key is unique to one order.
    /// An old inclusion of either suffices only for that order. The current
    /// finalized account must agree, including the exact balance.
    fn included(&self, seen: &Seen, address: Word, account: &crate::l1::L1Account, batch: Option<&Opening>) -> Result<(), String> {
        let Some(dir) = &self.openings else { return Ok(()) };
        let key = H.keccak256_slices(&[
            &self.route.genesis, &address, &account.owner, &[account.executable as u8],
            &account.lamports.to_le_bytes(), &account.data,
        ]);
        if let Some(&(slot, bank)) = self.verified.borrow().get(&key) {
            if batch.is_none_or(|b| b.seq == slot && b.bank_hash == bank) { return Ok(()) }
        }
        let path = dir.join(format!("{}.acctproof", hex::encode(address)));
        if fs::metadata(&path).map_err(io)?.len() > 32 << 20 { return Err("oversized account proof".into()); }
        let proof = panzk_zkvm::solana_slot::account_proof::AccountInfoProof::from_bytes(&fs::read(path).map_err(io)?)?;
        let anchor = seen.solana.get(&self.route.genesis).and_then(|s| s.iter().find(|a| a.slot == proof.slot))
            .ok_or("waiting for verified slot receipt")?;
        if batch.is_some_and(|b| b.seq != anchor.slot || b.bank_hash != anchor.bank_hash) {
            return Err("gate batch and account proof name different banks".into());
        }
        let a = proof.verify(anchor)?;
        if a.pubkey != address || a.owner != account.owner || a.executable || account.executable
            || a.lamports != account.lamports || a.data != account.data
        {
            return Err("account proof does not match the order".into());
        }
        self.verified.borrow_mut().insert(key, (anchor.slot, anchor.bank_hash));
        Ok(())
    }

    fn path(&self, id: &Word, step: &str) -> PathBuf {
        self.cfg.state.join(format!("{}.{step}", hex::encode(id)))
    }

    fn save(&self, id: &Word, step: &str, info: Value) -> Result<(), String> {
        let mut file = tempfile::NamedTempFile::new_in(&self.cfg.state).map_err(io)?;
        serde_json::to_writer(&mut file, &info).map_err(|e| e.to_string())?;
        file.as_file().sync_all().map_err(io)?;
        file.persist(self.path(id, step)).map_err(|e| e.to_string())?;
        fs::File::open(&self.cfg.state).and_then(|d| d.sync_all()).map_err(io)
    }

    fn submit(&self, action: MempoolAction) -> Result<Value, String> {
        let body = serde_json::to_value(action).map_err(|e| e.to_string())?;
        self.node.ask("/submit", Some(&body))
    }

    fn fill(&self, seen: &Seen, plan: Plan, note: PaidNote, record: ShieldedRecordWire, opening: Option<Box<Opening>>) -> Result<String, String> {
        let id = plan.id().map_err(|e| format!("order: {e:?}"))?;
        let c = &self.cfg;
        let funded = self.evm.proven(seen, c.escrow, id)?;
        if funded == word(2) {
            return Ok("escrow closed by a fill or expiry".into());
        }
        if funded != word(1) {
            return Ok("waiting for final funding".into());
        }
        if !record.sized() || record.sealed_hex.is_some() || note.asset != panzk_zkvm::solana_squared::NATIVE {
            return Err("invalid note or discovery record".into());
        }
        let n = note.note()?;
        let r = NoteRecord {
            cm: decode_hex_exact("commitment", &record.commitment_hex)?,
            kem: Box::new(decode_hex_exact("ciphertext", &record.ciphertext_hex)?),
            body: decode_hex_exact("body", &record.body_hex)?,
        };
        let program = Pubkey::from(self.route.program);
        let at = Pubkey::find_program_address(&[MAGIC, &id], &program).0;
        let account = self.l1.rpc.finalized_accounts(&[at])?.remove(0);
        let clock = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
        let time = match &account {
            Some(a) => plan.record(&self.route.program, &a.owner, &a.data).map_err(|e| format!("record: {e:?}"))?.timestamp,
            None => {
                let clock = self.l1.rpc.accounts(&[clock])?.remove(0).ok_or("missing Solana clock")?;
                u64::from_le_bytes(clock.data.get(32..40).ok_or("short clock")?.try_into().unwrap())
            }
        };
        let gas = 2 * GAS_LIMIT + 800_000;
        let costs = Costs {
            gas, wei_per_gas: if c.token == [0; 20] { c.max_fee_per_gas.into() } else { 0 },
            extra_wei: c.extra_cost.into(), extra_lamports: c.extra_lamports,
        };
        let validator = SolverQuoteValidator {
            route: self.route, payer: self.payer.pubkey().to_bytes(), payee: c.payee,
            wei_per_sol: c.buy_per_sol.into(), max_landing_fee: c.max_landing_fee, max_debit_lamports: c.max_debit_lamports,
            max_gas: gas, max_fees_wei: u128::from(gas) * costs.wei_per_gas + costs.extra_wei,
            min_spread_wei: c.min_spread.into(),
        };
        let funding = Funding { chain: c.chain_id, escrow: c.escrow.address, order_id: id, word: funded };
        let fill = if c.token == [0; 20] {
            validator.validate(&plan, &n, &r, funding, costs, time)
        } else {
            validator.validate_token(c.token, &plan, &n, &r, funding, costs, time)
        }.map_err(|e| format!("quote refused: {e:?}"))?;
        let box_path = format!("/light/account/{}", hex::encode(&plan.invoice.to[..32]));
        let Some(a) = account else {
            let vault = self.l1.observe_vault()?;
            if vault.frozen || self.l1.rpc.accounts(&[at])?.remove(0).is_some() {
                return Ok("waiting for live vault or final record".into());
            }
            // The same box can receive more than one deposit. Record
            // which nonce this order found before committing the funds.
            if !self.path(&id, "before").exists() {
                let b = self.node.ask(&box_path, None)?;
                let nonce = if b["nonce"].is_null() { 0 } else { num(&b, "nonce")? };
                self.save(&id, "before", json!(nonce))?;
            }
            self.evm.proven(seen, c.gate, word(0))?;
            if self.evm.proven(seen, c.verifier, word(0))? == word(0) {
                return Err("verifier has no commitment contract".into());
            }
            if c.token != [0; 20] {
                let token = self.evm.preview(c.escrow.address, &call("token()", &[]))?;
                if token.len() != 32 || token[12..] != c.token {
                    return Err("escrow takes a different token".into());
                }
            }
            let key = self.route.vault;
            let deposit = Pubkey::find_program_address(&[DEPOSIT_SEED, &key, &vault.deposits_total_count.to_le_bytes()], &program).0;
            let ix = Instruction {
                program_id: program,
                accounts: vec![
                    AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(Pubkey::from(key), false),
                    AccountMeta::new(deposit, false), AccountMeta::new_readonly(Pubkey::default(), false), AccountMeta::new(at, false),
                ],
                data: fill.fill_data(),
            };
            self.l1.send(&[ix], &[&self.payer], 1_000_000)?;
            return Ok(format!("filled {} at {at}", hex::encode(id)));
        };
        self.included(seen, at.to_bytes(), &a, opening.as_deref())?;
        let outcome = plan.record(&self.route.program, &a.owner, &a.data).map_err(|e| format!("record: {e:?}"))?;
        if outcome.payer != validator.payer || outcome.payee != c.payee {
            return Err("order expired or filled by a competitor".into());
        }
        // LandNote returns a preconfirmation. Only the published note
        // and matching discovery material complete this step.
        let cm = hex::encode(n.commitment());
        let state = self.node.ask("/state", None)?;
        let of = &state["of"];
        let b = self.node.ask(&box_path, None)?;
        let nonce = if b["nonce"].is_null() { 0 } else { num(&b, "nonce")? };
        let before = self.path(&id, "before");
        let prior = if before.exists() { read::<u64>(&before)? } else { 0 };
        if !b.is_null() && num(&b, "lamports")? >= plan.invoice.amount {
            let pending = self.path(&id, "landing");
            if pending.exists() && read::<u64>(&pending)? >= num(&state, "batches")? {
                return Ok("waiting for note publication".into());
            }
            let fee = plan.invoice.amount.checked_sub(note.amount).ok_or("note exceeds deposit")?;
            let v = self.submit(MempoolAction::LandNote {
                salt: shield_salt(&[n], nonce), memo: plan.memo, note, fee, record: Some(record),
            })?;
            let seq = num(&v, "seq")?;
            self.save(&id, "landing", json!(seq))?;
            return Ok(format!("waiting for note in batch {seq}"));
        }
        if nonce <= prior || !of["leaves"].as_array().is_some_and(|l| l.iter().any(|s| s == &cm)) {
            return Ok("waiting for the deposit and note".into());
        }
        if !of["records"].as_array().is_some_and(|l| l.iter().any(|v| {
            v["commitment"] == cm && v["ciphertext"] == record.ciphertext_hex
                && v["body"] == record.body_hex && v["sealed"].is_null()
        })) {
            return Err("note lacks its discovery record".into());
        }
        let Some(b) = opening else { return Ok("note landed, waiting for record path".into()) };
        let settle = escrow::settle(&plan.terms().map_err(|e| format!("{e:?}"))?, &self.route.program, &c.genesis, &at.to_bytes(), &outcome);
        let path = RecordPath { index: b.index, siblings: b.siblings };
        let root = path.root(H.keccak256(&settle[escrow::FUND_CALL..]));
        let batch = Batch { seq: b.seq, bank_hash: b.bank_hash, anchor: b.anchor, root };
        self.settle(id, fill, at.to_bytes(), a.owner, &a.data, path, batch)
    }

    fn settle(&self, id: Word, fill: ValidatedFill, at: Word, owner: Word, data: &[u8], path: RecordPath, batch: Batch) -> Result<String, String> {
        let (c, evm) = (&self.cfg, &self.evm);
        let (gate, verifier) = (c.gate.address, c.verifier.address);
        let witness = fill.witness(at, owner, data, batch.root, &path).map_err(|e| format!("record: {e:?}"))?;
        if evm.latest(c.escrow.address, id)? == word(2) {
            return Ok("waiting for final settlement".into());
        }
        if !evm.marked(gate, "admitted(bytes32)", batch.root)? {
            if !evm.marked(gate, "anchored(bytes32)", batch.anchor)? {
                return Ok("waiting for anchor authority".into());
            }
            // A fresh proof has fresh randomness. Keep the packet to
            // reuse the paid marker on restart between the two calls.
            let key = H.keccak256_slices(&[
                b"DRGXC/STAGED/v1", &word(c.chain_id), &gate, &verifier, &c.vk_digest,
                &batch.root, &batch.anchor, &batch.bank_hash, &word(batch.seq),
            ]);
            let cache = self.path(&key, "calls");
            let (stage, admit) = if cache.exists() {
                let [a, b]: [String; 2] = read(&cache)?;
                (hex::decode(a).map_err(|e| e.to_string())?, hex::decode(b).map_err(|e| e.to_string())?)
            } else {
                let proof = batch.prove(&self.route.program, &c.genesis, &self.wprg, c.vk_digest)?;
                let preview = evm.preview(verifier, proof.preview())?;
                let (stage, admit) = proof.transactions(&preview)?;
                self.save(&key, "calls", json!([hex::encode(&stage), hex::encode(&admit)]))?;
                (stage, admit)
            };
            // KeccakSlab.Sound.Crank.marker: key, statement, digest and
            // the PCS selector, 64 state words and offset.
            let marker = H.keccak256_slices(&[
                stage.get(4..68).ok_or("truncated stage")?, stage.get(100..132).ok_or("missing digest")?,
                admit.get(164..164 + 4 + 65 * 32).ok_or("truncated packet")?,
            ]);
            if evm.latest(verifier, marker)? != word(1) {
                evm.send(verifier, &stage, 0, GAS_LIMIT)?;
            }
            evm.send(gate, &admit, 0, GAS_LIMIT)?;
        }
        let leaf = H.keccak256(&witness.settle[escrow::FUND_CALL..]);
        if !evm.marked(gate, "known(bytes32)", leaf)? {
            evm.send(gate, &witness.prove_leaf, 0, 300_000)?;
        }
        evm.send(c.escrow.address, &witness.settle, 0, 500_000)?;
        Ok("waiting for final settlement".into())
    }

    fn terms(&self, terms_hex: &str) -> Result<Terms, String> {
        let t = Terms::from_bytes(&decode_hex_exact("terms_hex", terms_hex)?);
        t.fits()?;
        if t.chain_id != self.cfg.chain_id || t.delivery != self.cfg.delivery.address || t.notes != self.route.notes {
            return Err("an order of another chain, contract or ledger".into());
        }
        Ok(t)
    }

    /// Where the order is in the last certified batch. The node checks the account's opening under the certificate before it answers.
    fn stage(&self, t: &Terms) -> Result<Option<Stage>, String> {
        let v = self.node.ask(&format!("/light/account/{}", hex::encode(address_of(&t.address()))), None)?;
        Ok([Stage::Open, Stage::Funded, Stage::Closed].into_iter().find(|s| v["commitment_hex"] == hex::encode(&wide(&t.commitment(*s))[..32])))
    }

    /// The last block of the EVM chain that the network has as final, and the proof of the order's receipt slot after it.
    fn receipt(&self, t: &Terms) -> Result<Receipt, String> {
        let followed = self.network.followed()?;
        let blocks = &followed.ethereum.get(&t.chain_id).ok_or("the network has no final block of the chain yet")?.blocks;
        let (block, state) = blocks.iter().last().ok_or("the network has no final block of the chain yet")?;
        let slot = t.slot(&self.node.inst);
        let (account, mut paths) = self.evm.http.proof(&self.evm.url, &t.delivery, &[slot], block).map_err(|e| e.to_string())?;
        let storage = paths.pop().unwrap_or_default();
        let word = storage_word(state, &t.delivery, &slot, &account, &storage)?;
        Ok(Receipt { block, hash: *blocks.block_hash(block).ok_or("no such block")?, word, account, storage })
    }

    /// Pay only what is locked already. Until the network follows a block with the receipt nothing is collected, and after that nobody can take it back.
    fn deliver(&self, seen: &Seen, t: Terms) -> Result<String, String> {
        let c = &self.cfg;
        let id = t.order(&self.node.inst);
        // Each order's lamports arrive at an address of their own, so that what is there is this order's and no other's of the same amount.
        let key = Keypair::new_from_array(*blake3::keyed_hash(self.payer.secret_bytes(), &id).as_bytes());
        let me = key.pubkey().to_bytes();
        if self.path(&id, "collected").exists() {
            return Ok(format!("collected {}", hex::encode(id)));
        }
        let lamports = t.pays().ok_or("an amount")?;
        let stage = self.stage(&t)?;
        if matches!(stage, None | Some(Stage::Open)) {
            return Ok("waiting for the order's lamports".into());
        }
        if self.path(&id, "paid").exists() {
            let r = if stage == Some(Stage::Funded) { Some(self.receipt(&t)?) } else { None };
            if r.as_ref().is_some_and(|r| r.word == word(0)) {
                return Ok("waiting for the network to follow a block with the receipt".into());
            }
            let out = self.leave(id, me, lamports, |_| Ok(stage == Some(Stage::Closed)), || {
                let r = r.ok_or("the order was settled")?;
                let action = Move::Paid { block: r.block, claimant: r.word, account: r.account, storage: r.storage, salt: [r.block, 0, 0, 0] };
                Ok(MempoolAction::ReverseOrderSettle { leg_hex: hex::encode(ReverseLeg { terms: t, action }.to_bytes()), refund: None, record: None })
            })?;
            let Some(n) = out.paid else { return Ok(out.status) };
            let there = self.l1.rpc.finalized_accounts(&[key.pubkey()])?.remove(0).map_or(0, |a| a.lamports);
            if there >= lamports {
                let ix = solana_system_interface::instruction::transfer(&key.pubkey(), &self.payer.pubkey(), there);
                self.l1.send(&[ix], &[&self.payer, &key], 30_000)?;
                self.save(&id, "sent", json!(n))?;
                return Ok("waiting for finalized collection".into());
            }
            if there != 0 || !self.path(&id, "sent").exists() {
                return Ok(out.status);
            }
            self.save(&id, "collected", json!({"order":hex::encode(id), "batch":n}))?;
            return Ok(format!("collected {}", hex::encode(id)));
        }
        if stage == Some(Stage::Closed) {
            return Ok("settled without this solver".into());
        }
        let available = u128::from(c.sell_per_sol) * u128::from(lamports) / 1_000_000_000;
        let gas = if c.token == [0; 20] { 300_000 * u128::from(c.max_fee_per_gas) } else { 0 };
        let costs = [u128::from(c.min_spread), c.extra_cost.into(), gas].into_iter().try_fold(t.amount, u128::checked_add);
        if t.asset != c.token || costs.is_none_or(|n| available < n) || t.recipient == c.payee {
            return Err("reverse order outside price or size limits".into());
        }
        // The code at the finalized head is the configured contract's.
        let slot = t.slot(&self.node.inst);
        let mut there = self.evm.proven(seen, c.delivery, slot)?;
        if there == word(0) {
            there = self.evm.latest(c.delivery.address, slot)?;
        }
        if there == word(0) {
            if self.evm.now()?.saturating_add(LEAD) > t.expiry {
                return Err("too late to pay this order".into());
            }
            self.evm.send(c.delivery.address, &t.deliver_call(&self.node.inst, &me), if c.token == [0; 20] { t.amount } else { 0 }, 300_000)?;
        } else if there != me {
            return Err("order paid by a competitor".into());
        }
        // From here on anybody may hand in the receipt, so the search for its batch begins here.
        self.save(&id, "search", json!(num(&self.node.ask("/status", None)?, "batches")?))?;
        self.save(&id, "paid", json!({"order":hex::encode(id), "slot":hex::encode(slot)}))?;
        Ok("paid, waiting for a final block with the receipt".into())
    }

    /// Nothing here is the solver's: anybody may show that nobody paid.
    fn refund(&self, t: Terms, note: PaidNote, record: Option<ShieldedRecordWire>) -> Result<String, String> {
        match self.stage(&t)? {
            Some(Stage::Funded) => {}
            Some(Stage::Closed) => return Ok("settled".into()),
            _ => return Ok("waiting for the order's lamports".into()),
        }
        let r = self.receipt(&t)?;
        if r.word != word(0) {
            return Err("the order was paid".into());
        }
        let raw = self.evm.http.header(&self.evm.url, &r.hash).map_err(|e| e.to_string())?.ok_or("no such header")?;
        if header(&raw, &r.hash)?.timestamp <= t.expiry {
            return Ok("waiting for a final block after the order's time".into());
        }
        let action = Move::Unpaid { header: raw, account: r.account, storage: r.storage };
        self.submit(MempoolAction::ReverseOrderSettle { leg_hex: hex::encode(ReverseLeg { terms: t, action }.to_bytes()), refund: Some(note), record })?;
        Ok("refunded".into())
    }

    fn cashout(&self, id: Word, to: Word, lamports: u64, action: MempoolAction) -> Result<String, String> {
        let MempoolAction::ShieldedExit { spend_wire_hex, .. } = &action else { return Err("not an exit".into()) };
        let bytes = hex::decode(spend_wire_hex).map_err(|e| e.to_string())?;
        let spend = panzk_zkvm::solana_squared::shielded_amm::Spend::from_bytes(&bytes).ok_or("invalid exit proof")?;
        let done = |state: &Value| {
            let spent = state["of"]["spent"].as_array().ok_or("no spent notes")?;
            Ok(spend.nullifiers.iter().all(|nf| {
                let h = hex::encode(nf);
                spent.iter().any(|s| s == &h)
            }))
        };
        self.leave(id, to, lamports, done, || Ok(action)).map(|x| x.status)
    }

    /// Hand in what pays `lamports` to `to` above, once: `done` says whether the ledger has it already. Then claim them from the vault.
    fn leave(
        &self, id: Word, to: Word, lamports: u64, done: impl FnOnce(&Value) -> Result<bool, String>, action: impl FnOnce() -> Result<MempoolAction, String>,
    ) -> Result<Left, String> {
        let waits = |status: String| Ok(Left { status, paid: None });
        let journal = self.path(&id, "exit");
        let seq = if journal.exists() {
            read::<u64>(&journal)?
        } else {
            // Save the lower bound before submission. A lost
            // reply is recoverable without making another withdrawal.
            let cursor = self.path(&id, "search");
            let state = self.node.ask("/state", None)?;
            let end = num(&state, "batches")?;
            let start = if cursor.exists() { read::<u64>(&cursor)? } else {
                self.save(&id, "search", json!(end))?;
                end
            };
            if !done(&state)? {
                let result = self.submit(action()?)?;
                if let Ok(seq) = num(&result, "seq") {
                    self.save(&id, "exit", json!(seq))?;
                }
                return waits("waiting for exit to be published".into());
            }
            let last = end.min(start.saturating_add(32));
            let mut found = None;
            for n in start..last {
                let v = self.node.ask(&format!("/light/batch/{n}"), None)?;
                let raw = hex::decode(v["data_hex"].as_str().ok_or("missing batch")?).map_err(|e| e.to_string())?;
                if flows_of(&raw).ok_or("malformed batch")?.1.iter().any(|x| x.recipient == to && x.lamports() == lamports) {
                    found = Some(n);
                    break;
                }
            }
            let Some(seq) = found else {
                if last > start { self.save(&id, "search", json!(last))?; }
                return waits("waiting for the exit batch".into());
            };
            self.save(&id, "exit", json!(seq))?;
            seq
        };
        if self.l1.observe_vault()?.seq <= seq && self.node.ask(&format!("/light/batch/{seq}"), None)?["settled"] != true {
            return waits(format!("waiting for exit batch {seq}"));
        }
        let paid = self.l1.settled_with(seq, |n| {
            let v = self.node.ask(&format!("/light/batch/{n}"), None)?;
            let decode = |k: &str| hex::decode(v[k].as_str().unwrap_or("")).map_err(|e| e.to_string());
            Ok((read_header(&decode("header_hex")?)?, flows_of(&decode("data_hex")?).ok_or("bad batch")?.1))
        })?;
        if let Some(all) = paid {
            let matches = |&i: &usize| all.exits[i].recipient == to && all.exits[i].lamports() == lamports;
            let mut matching = all.own.clone().filter(matches).peekable();
            matching.peek().ok_or("batch does not contain the requested SOL exit")?;
            let unclaimed = self.l1.unclaimed(all.outbox, all.exits.len())?;
            for index in matching.filter(|i| unclaimed.contains(i)) {
                self.l1.execute_action(&L1Action::ClaimExit { first: all.outbox, exits: all.exits.clone(), index })?;
            }
        }
        Ok(Left { status: format!("SOL exit paid by batch {seq}"), paid: Some(seq) })
    }

    fn process(&self, seen: &Seen, request: Intent) -> Result<String, String> {
        match request {
            Intent::Fill { order_data_hex, note, record, batch } => {
                let data = hex::decode(order_data_hex).map_err(|e| e.to_string())?;
                let plan = Plan::read_data(&data).map_err(|e| format!("bad order: {e:?}"))?;
                self.fill(seen, plan, note, record, batch)
            }
            Intent::Deliver { terms_hex } => self.deliver(seen, self.terms(&terms_hex)?),
            Intent::Refund { terms_hex, note, record } => self.refund(self.terms(&terms_hex)?, note, record),
            Intent::Cashout { to, lamports, fee, spend_wire_hex, change, admission_hex } => {
                let id = H.keccak256(&hex::decode(&spend_wire_hex).map_err(|e| e.to_string())?);
                self.cashout(id, to, lamports, MempoolAction::ShieldedExit {
                    to_hex: hex::encode(to), lamports, fee, spend_wire_hex, change, admission_hex,
                })
            }
        }
    }
}

pub fn run(args: Args) -> Result<(), String> {
    let solver = Solver::open(read(&args.config)?)?;
    #[cfg(feature = "slot-receipts")]
    let (solver, mut stream) = {
        let mut solver = solver;
        let stream = args.slot_receipts.as_deref().map(|p| super::receipts::Stream::open(p, solver.cfg.genesis)).transpose()?;
        if let Some(s) = &stream {
            if !solver.cfg.relayer.solana.is_empty() {
                return Err("choose one source of Solana finality for the solver".into());
            }
            solver.openings = Some(s.directory.clone());
        }
        (solver, stream)
    };
    let cfg = &solver.cfg;
    fs::create_dir_all(&cfg.state).map_err(io)?;
    let lock = fs::File::create(cfg.state.join("solver.lock")).map_err(io)?;
    lock.try_lock().map_err(|_| "solver state already in use")?;
    let pins = Pins::of(&cfg.chains)?;
    let view = View { pins: pins.clone(), held: Rc::default(), here: solver.node.inst };
    let mut relay = ChainRelayer::new(cfg.relayer.clone(), pins, view.clone())?;
    let mut seen = Seen::default();
    loop {
        let tick = relay.tick(Instant::now());
        for (chain, e) in &tick.refused {
            eprintln!("{chain:?}: {e}");
        }
        let mut failed = false;
        #[cfg(feature = "slot-receipts")]
        if let Some(stream) = &mut stream {
            let mut held = view.held.borrow_mut();
            if let Err(e) = stream.tick(held.solana.entry(cfg.genesis).or_default()) {
                failed = true;
                eprintln!("Solana receipt: {e}");
            }
        }
        view.held.borrow().seen(&mut seen);
        for entry in fs::read_dir(&cfg.orders).map_err(io)? {
            let path = entry.map_err(io)?.path();
            if path.extension().is_none_or(|x| x != "json") || !path.is_file() { continue }
            match read(&path).and_then(|request| solver.evm.check_chain().and_then(|_| solver.process(&seen, request))) {
                Ok(status) => println!("{}: {status}", path.display()),
                Err(e) => {
                    failed = true;
                    eprintln!("{}: {e}", path.display());
                }
            }
        }
        if args.once {
            return if failed || !tick.refused.is_empty() { Err("one or more requests failed".into()) } else { Ok(()) };
        }
        let interval = Duration::from_millis(cfg.relayer.poll_interval_ms.max(250));
        #[cfg(feature = "slot-receipts")]
        if let Some(stream) = &mut stream {
            // Continue receiving during the EVM poll interval. A missing
            // receipt blocks its children, never the other chains.
            let start = Instant::now();
            while start.elapsed() < interval {
                let mut held = view.held.borrow_mut();
                match stream.tick(held.solana.entry(cfg.genesis).or_default()) {
                    Ok(true) => continue,
                    Ok(false) => std::thread::sleep(Duration::from_millis(100)),
                    Err(_) => { std::thread::sleep(interval.saturating_sub(start.elapsed())); break }
                }
            }
            continue;
        }
        std::thread::sleep(interval);
    }
}
