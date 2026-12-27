// SPDX-License-Identifier: AGPL-3.0-or-later
//! What Solana has of a vault: every transaction that named it, read into what it did, and for each settled batch those that wrote and checked its proof.
//!
//! A settlement names the account of the work beside which the batch settled ([`crate::l1::VaultClient`]), and every transaction of that work names it too. So
//! whoever has the vault's address finds all of them, and nothing here is a node's word.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use dsig_solana_wire::bridge_vault::{self as vault, HANDOFF_BODY, HEADER_BYTES, Header};
use dsig_solana_wire::{crossing, samasika};
use panzk_zkvm::solana_squared::evidence::Address;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;

use crate::l1::{HttpRpc, decode_transaction};

/// What a cluster lists in one answer: signatures, and whole transactions where it has a call for those.
const LISTED: usize = 1000;
const WHOLE: usize = 100;
/// Transactions asked for at once, where each is a call. The nodes ask the same cluster.
const AT_ONCE: usize = 6;

/// What a transaction did to the vault. Addresses are as Solana writes them; accounts of the ledger are in hex.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "snake_case")]
pub enum Act {
    Opened,
    /// Lamports put into the queue for an account of the ledger. They go back to `back` if no batch can take them in.
    Deposit { index: u64, to: String, lamports: String, back: String },
    /// Another entry of the queue: a message, a Solana account, or a token account.
    Entry { index: u64, what: String },
    /// The batches from `first` to `seq`, by one settlement.
    Settled { first: u64, seq: u64 },
    /// An exit paid, of those that were settled at once from batch `seq` on.
    Paid { seq: u64, exit: u32, to: String, lamports: String },
    HandedOver { epoch: u64, members: Vec<String>, quorum: u32, fault_bound: u32 },
    Staked { staker: String, amount: String },
    Unstaked { staker: String, amount: String },
    Released { staker: String },
    Slashed { staker: String },
    Certified,
    Frozen,
    /// An entry that a frozen vault gave back.
    Reclaimed { to: String },
    /// An account's lamports, or a note's, paid out of a frozen vault.
    Escaped { to: String },
    /// Records closed, and what pages have no word for.
    Other { op: u8 },
}

/// A transaction that named the vault.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VaultTx {
    pub signature: String,
    pub slot: u64,
    /// Seconds since 1970, by the block.
    pub at: Option<i64>,
    pub payer: String,
    pub units: u64,
    pub fee: u64,
    pub acts: Vec<Act>,
}

/// What a transaction of a batch's settlement did.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Part {
    Open,
    Write,
    Check,
    Tell,
    Settle,
    Close,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Row {
    pub signature: String,
    pub slot: u64,
    pub part: Part,
    pub units: u64,
    pub fee: u64,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub failed: bool,
}

/// How L1 came to take a batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum By {
    /// It checked a proof.
    Proof,
    /// It ran the batch's items.
    Run,
    /// It took the word of the committee, or of the stakers.
    Word,
}

/// How a batch settled, or some at once, summed up over all of its transactions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Settlement {
    /// The first of the batches, and the last.
    pub first: u64,
    pub seq: u64,
    pub signature: String,
    pub slot: u64,
    pub at: Option<i64>,
    /// Who signed the settlement and paid for the work before it.
    pub settler: String,
    pub by: By,
    /// The account that the proof was written into. Each batch of a payer has it at the same address: it stays from one to the next, or is closed with the settlement.
    pub work: Option<String>,
    /// Where the proof's key is on L1, and the digest that the vault knows it by.
    pub key: Option<String>,
    pub key_digest: Option<String>,
    pub proof_bytes: u64,
    /// The slot and the time of its first transaction.
    pub first_slot: u64,
    pub first_at: Option<i64>,
    pub transactions: u64,
    pub units: u64,
    pub fees: u64,
    /// The header that settled, the last batch's.
    pub header_hex: String,
}

/// One thing read from L1, in the order in which it happened there.
#[derive(Clone, Debug)]
pub enum News {
    Settlement(Settlement, Vec<Row>),
    Vault(VaultTx),
}

/// A call of the vault's program.
struct Call {
    accounts: Vec<Address>,
    data: Vec<u8>,
}

struct Tx {
    signature: String,
    slot: u64,
    at: Option<i64>,
    payer: Address,
    units: u64,
    fee: u64,
    failed: bool,
    calls: Vec<Call>,
}

fn name(a: &Address) -> String {
    bs58::encode(a).into_string()
}

fn u64_in(b: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?))
}

/// The transaction `v`, as `getTransaction` has it in base 64, with its calls of `program`: those that it makes, and those that programs it calls make.
fn read(v: &Value, signature: &str, program: &Address) -> Result<Tx, String> {
    let no = |what: &str| format!("transaction {signature}: {what}");
    let bytes = v["transaction"][0].as_str().and_then(|t| BASE64.decode(t).ok()).ok_or_else(|| no("not in base 64"))?;
    let tx = decode_transaction(&bytes)?;
    let mut keys: Vec<Address> = tx.message.static_account_keys().iter().map(|k| k.to_bytes()).collect();
    let meta = &v["meta"];
    for of in ["writable", "readonly"] {
        for k in meta["loadedAddresses"][of].as_array().into_iter().flatten() {
            keys.push(k.as_str().and_then(|k| k.parse::<Pubkey>().ok()).ok_or_else(|| no("an account that is no address"))?.to_bytes());
        }
    }
    let mut calls = Vec::new();
    let mut call = |at: usize, accounts: &mut dyn Iterator<Item = usize>, data: Vec<u8>| -> Option<()> {
        if keys.get(at)? == program {
            calls.push(Call { accounts: accounts.map(|i| keys.get(i).copied()).collect::<Option<_>>()?, data });
        }
        Some(())
    };
    let empty = Vec::new();
    let inner = meta["innerInstructions"].as_array().unwrap_or(&empty);
    for (n, i) in tx.message.instructions().iter().enumerate() {
        call(i.program_id_index.into(), &mut i.accounts.iter().map(|a| usize::from(*a)), i.data.clone()).ok_or_else(|| no("an account it does not name"))?;
        for i in inner.iter().filter(|x| x["index"] == n).flat_map(|x| x["instructions"].as_array().into_iter().flatten()) {
            let accounts: Option<Vec<usize>> = i["accounts"].as_array().into_iter().flatten().map(|a| a.as_u64()?.try_into().ok()).collect();
            let data = i["data"].as_str().and_then(|d| bs58::decode(d).into_vec().ok());
            let (Some(accounts), Some(data), Some(at)) = (accounts, data, i["programIdIndex"].as_u64()) else { return Err(no("a call that does not read")) };
            call(at as usize, &mut accounts.into_iter(), data).ok_or_else(|| no("an account it does not name"))?;
        }
    }
    Ok(Tx {
        signature: signature.into(),
        slot: v["slot"].as_u64().ok_or_else(|| no("no slot"))?,
        at: v["blockTime"].as_i64(),
        payer: *keys.first().ok_or_else(|| no("no payer"))?,
        units: meta["computeUnitsConsumed"].as_u64().unwrap_or(0),
        fee: meta["fee"].as_u64().unwrap_or(0),
        failed: !meta["err"].is_null(),
        calls,
    })
}

/// What reads a vault's transactions, in their order.
pub struct Reader {
    rpc: HttpRpc,
    program: Address,
    vault: Address,
    /// The last transaction read that named the vault, and the last settlement beside each account of work.
    last: Option<String>,
    works: HashMap<String, String>,
    /// Entries that L1's queue has had, and batches that settled.
    entries: u64,
    settled: u64,
}

impl Reader {
    pub fn new(rpc: HttpRpc, program: Address, vault: Address) -> Self {
        Reader { rpc, program, vault, last: None, works: HashMap::new(), entries: 0, settled: 0 }
    }

    /// Go on after what was read before.
    pub fn knows(&mut self, n: &News) {
        match n {
            News::Settlement(s, _) => {
                self.settled = s.seq + 1;
                self.works.extend(s.work.iter().map(|w| (w.clone(), s.signature.clone())));
            }
            News::Vault(t) => {
                self.last = Some(t.signature.clone());
                self.entries += t.acts.iter().filter(|a| matches!(a, Act::Deposit { .. } | Act::Entry { .. })).count() as u64;
            }
        }
    }

    /// The signatures of the transactions that named `account` after `until` and before `before`, the first of them first.
    fn signatures(&self, account: &str, until: Option<&String>, before: Option<&str>) -> Result<Vec<(String, u64)>, String> {
        let (mut all, mut before) = (Vec::new(), before.map(str::to_owned));
        loop {
            let mut config = json!({ "limit": LISTED, "commitment": "confirmed" });
            if let Some(u) = until {
                config["until"] = json!(u);
            }
            if let Some(b) = &before {
                config["before"] = json!(b);
            }
            let r = self.rpc.call("getSignaturesForAddress", json!([account, config]))?;
            let page = r.as_array().ok_or("getSignaturesForAddress: not a list")?;
            for s in page {
                all.push((s["signature"].as_str().ok_or("getSignaturesForAddress: not a signature")?.to_string(), s["slot"].as_u64().ok_or("getSignaturesForAddress: no slot")?));
            }
            if page.len() < LISTED {
                all.reverse();
                return Ok(all);
            }
            before = all.last().map(|s| s.0.clone());
        }
    }

    /// The transactions `wanted`, each of which named `account`.
    fn whole(&self, account: &str, wanted: &[(String, u64)]) -> Result<Vec<Tx>, String> {
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1 });
        // A provider that has a list of whole transactions answers for a hundred at once.
        if wanted.len() > AT_ONCE && self.rpc.lists_transactions() {
            return self.listed(account, wanted, config);
        }
        let (next, done) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()));
        let one = || -> Result<(), String> {
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some((signature, _)) = wanted.get(i) else { return Ok(()) };
                let v = self.rpc.call("getTransaction", json!([signature, config]))?;
                if v.is_null() {
                    return Err(format!("the cluster lists transaction {signature} and does not have it"));
                }
                let tx = read(&v, signature, &self.program)?;
                done.lock().map_err(|_| "a thread stopped here")?.insert(i, tx);
            }
        };
        std::thread::scope(|s| {
            let all: Vec<_> = (0..wanted.len().min(AT_ONCE)).map(|_| s.spawn(one)).collect();
            all.into_iter().try_for_each(|t| t.join().unwrap_or_else(|_| Err("a thread stopped here".into())))
        })?;
        Ok(done.into_inner().map_err(|_| "a thread stopped here")?.into_values().collect())
    }

    /// The same by `getTransactionsForAddress`.
    fn listed(&self, account: &str, wanted: &[(String, u64)], mut config: Value) -> Result<Vec<Tx>, String> {
        let slots = || wanted.iter().map(|w| w.1);
        config["transactionDetails"] = json!("full");
        config["sortOrder"] = json!("asc");
        config["limit"] = json!(WHOLE);
        config["filters"] = json!({ "slot": { "gte": slots().min(), "lte": slots().max() } });
        let mut left: BTreeSet<&str> = wanted.iter().map(|w| w.0.as_str()).collect();
        let mut all = Vec::with_capacity(wanted.len());
        loop {
            let mut r = self.rpc.call("getTransactionsForAddress", json!([account, config]))?;
            let more = r["paginationToken"].take();
            for v in r["data"].as_array().ok_or("getTransactionsForAddress: not a list")? {
                let bytes = v["transaction"][0].as_str().and_then(|t| BASE64.decode(t).ok()).ok_or("getTransactionsForAddress: not in base 64")?;
                let signature = decode_transaction(&bytes)?.signatures.first().ok_or("a transaction nobody signed")?.to_string();
                if left.remove(signature.as_str()) {
                    all.push(read(v, &signature, &self.program)?);
                }
            }
            if left.is_empty() {
                return Ok(all);
            }
            if more.is_null() {
                return Err(format!("the cluster lists {} transactions of {account} in one call and not in the other", left.len()));
            }
            config["paginationToken"] = more;
        }
    }

    /// Whether `accounts` have the record of the queue's entry `index`.
    fn is_entry(&self, accounts: &[Address], index: u64) -> bool {
        let at = Pubkey::find_program_address(&[vault::DEPOSIT_SEED, &self.vault, &index.to_le_bytes()], &Pubkey::new_from_array(self.program)).0.to_bytes();
        accounts.contains(&at)
    }

    fn act(&self, c: &Call, entries: &mut u64) -> Option<Act> {
        let (op, data) = c.data.split_first()?;
        let at = |i: usize| c.accounts.get(i).map(name);
        let hex_at = |i: usize| data.get(i..i + 32).map(hex::encode);
        let mut entry = |what: &str| {
            let index = *entries;
            self.is_entry(&c.accounts, index).then(|| {
                *entries += 1;
                Act::Entry { index, what: what.into() }
            })
        };
        let known = match *op {
            vault::OPEN => Some(Act::Opened),
            vault::DEPOSIT => entry("lamports").and_then(|e| {
                let Act::Entry { index, .. } = e else { return None };
                // One that names nobody goes back to who paid it in.
                let back = data.get(58..90).map(|b| bs58::encode(b).into_string()).or_else(|| at(0))?;
                Some(Act::Deposit { index, lamports: u64_in(data, 0)?.to_string(), to: hex_at(8)?, back })
            }),
            vault::POST => entry("message"),
            crossing::TAKE | crossing::SEAL => entry("account"),
            crossing::SEND_TOKEN => entry("token account"),
            vault::SETTLE => Some(Act::Settled { first: self.settled, seq: u64_in(data, 40)? }),
            vault::CLAIM | crossing::LAND | vault::INVOKE => {
                // Who is paid, the account that lands, or the program that is called.
                let to = at(if *op == crossing::LAND { 4 } else { 2 })?;
                Some(Act::Paid { seq: u64_in(data, 0)?, exit: u32::from_le_bytes(data.get(8..12)?.try_into().ok()?), lamports: u64_in(data, 12)?.to_string(), to })
            }
            vault::HANDOFF => {
                let h = vault::Handoff::from_body(self.vault, data.first_chunk::<HANDOFF_BODY>()?);
                let members = data.get(HANDOFF_BODY + 1..)?.as_chunks::<32>().0.iter().map(hex::encode).collect();
                Some(Act::HandedOver { epoch: h.epoch, members, quorum: h.quorum, fault_bound: h.fault_bound })
            }
            vault::STAKER_BOND => Some(Act::Staked { staker: at(0)?, amount: u64_in(data, 0)?.to_string() }),
            vault::STAKER_UNBOND => Some(Act::Unstaked { staker: at(0)?, amount: u64_in(data, 0)?.to_string() }),
            vault::STAKER_RELEASE => Some(Act::Released { staker: at(0)? }),
            vault::STAKER_SLASH => Some(Act::Slashed { staker: at(1)? }),
            vault::CERTIFY if !data.is_empty() => Some(Act::Certified),
            vault::WIND_OUT => Some(Act::Frozen),
            vault::RECLAIM => Some(Act::Reclaimed { to: at(2)? }),
            crossing::RECLAIM => Some(Act::Reclaimed { to: at(3)? }),
            vault::ESCAPE | vault::ESCAPE_BELOW | vault::ESCAPE_UNMADE => {
                // Accounts: payer, vault, one record or two, who is paid, the system program.
                let system = c.accounts.iter().rposition(|a| *a == [0; 32])?;
                Some(Act::Escaped { to: at(system.checked_sub(1)?)? })
            }
            _ => None,
        };
        Some(known.unwrap_or(Act::Other { op: *op }))
    }

    /// What there is after what this reader knows, in its order, handed to `tell` as soon as it is read: what was told is known then.
    pub fn news(&mut self, tell: &mut dyn FnMut(News) -> Result<(), String>) -> Result<(), String> {
        let vault = name(&self.vault);
        let all = self.signatures(&vault, self.last.as_ref(), None)?;
        for some in all.chunks(WHOLE) {
            for tx in self.whole(&vault, some)? {
                let (mut entries, mut settled) = (self.entries, None);
                let mut acts = Vec::new();
                for c in tx.calls.iter().filter(|_| !tx.failed) {
                    let Some(a) = self.act(c, &mut entries) else { continue };
                    if let Act::Settled { seq, .. } = a {
                        settled = Some(self.settlement(seq, c, &tx)?);
                    }
                    acts.push(a);
                }
                let told = VaultTx { signature: tx.signature, slot: tx.slot, at: tx.at, payer: name(&tx.payer), units: tx.units, fee: tx.fee, acts };
                for n in settled.map(|(s, rows)| News::Settlement(s, rows)).into_iter().chain([News::Vault(told)]) {
                    self.knows(&n);
                    tell(n)?;
                }
            }
        }
        Ok(())
    }

    /// How the batches up to `seq` settled by the call `c` of `tx`, with all that went before it.
    fn settlement(&self, seq: u64, c: &Call, tx: &Tx) -> Result<(Settlement, Vec<Row>), String> {
        let header = c.data.get(1..1 + HEADER_BYTES).ok_or("a settlement without its header")?;
        // Signer, vault, the batch's record, two of deposits, the instructions, the system program; and the work, where there is any.
        let work = c.accounts.get(7).map(name);
        let before = match &work {
            Some(w) => {
                let wanted = self.signatures(w, self.works.get(w), Some(&tx.signature))?;
                let mut all = self.whole(w, &wanted)?;
                // In an account that stays, calls of the last batch's check that found nothing to do may have landed after its settlement.
                let begins = |t: &Tx| t.calls.iter().any(|c| matches!(c.data.first(), Some(&(vault::CHECK_OPEN | vault::CHECK_AGAIN | vault::RUN_OPEN))));
                all.drain(..all.iter().position(begins).unwrap_or(0));
                all
            }
            None => vec![],
        };
        let mut s = Settlement {
            first: self.settled,
            seq,
            signature: tx.signature.clone(),
            slot: tx.slot,
            at: tx.at,
            settler: name(&tx.payer),
            by: if work.is_some() { By::Run } else { By::Word },
            work,
            key: None,
            key_digest: None,
            proof_bytes: 0,
            first_slot: tx.slot,
            first_at: tx.at,
            transactions: 0,
            units: 0,
            fees: 0,
            header_hex: hex::encode(header),
        };
        let (mut rows, mut pieces, mut named) = (Vec::with_capacity(before.len() + 1), HashMap::new(), None);
        for t in before.iter().chain([tx]) {
            let mut part = None;
            for c in &t.calls {
                let Some((op, data)) = c.data.split_first() else { continue };
                let is = match *op {
                    vault::CHECK_OPEN | vault::RUN_OPEN => {
                        // A check that is begun again has its pieces written again.
                        pieces.clear();
                        Part::Open
                    }
                    vault::CHECK_AGAIN => {
                        // The account goes on with a later proof.
                        if let (Some(n), false) = (u64_in(data, 0), t.failed) {
                            if named.replace(n) != Some(n) {
                                pieces.clear();
                            }
                        }
                        Part::Write
                    }
                    vault::CHECK_WRITE => {
                        if let (Some(n), false) = (data.get(8..12), t.failed) {
                            pieces.insert(n.to_vec(), data.len() - 12);
                        }
                        Part::Write
                    }
                    vault::CHECK_CRANK => {
                        s.key = c.accounts.get(1).map(name);
                        Part::Check
                    }
                    vault::RUN_ITEMS => Part::Check,
                    vault::CHECK_FLOWS => Part::Tell,
                    vault::CHECK_SETTLE => {
                        (s.by, s.key_digest) = (By::Proof, data.get(..32).map(hex::encode));
                        Part::Tell
                    }
                    vault::SETTLE => Part::Settle,
                    vault::CHECK_CLOSE | vault::RUN_CLOSE => Part::Close,
                    _ => continue,
                };
                // The transaction that settles tells the check and closes it as well.
                part = Some(if part == Some(Part::Settle) || (part.is_some() && is == Part::Close) { part.unwrap_or(is) } else { is });
            }
            rows.push(Row { signature: t.signature.clone(), slot: t.slot, part: part.unwrap_or(Part::Tell), units: t.units, fee: t.fee, failed: t.failed });
        }
        s.proof_bytes = pieces.values().sum::<usize>() as u64;
        if let Some(t) = before.first() {
            (s.first_slot, s.first_at) = (t.slot, t.at);
        }
        (s.transactions, s.units, s.fees) = (rows.len() as u64, rows.iter().map(|r| r.units).sum(), rows.iter().map(|r| r.fee).sum());
        Ok((s, rows))
    }
}

/// The slot of L1 in which the block of a batch with this header was due to be made; none of a batch without a block of its own.
pub fn made_in(header: &Header, genesis: u64, slot_len: u64) -> Option<u64> {
    if header.tip == samasika::Tip::GENESIS {
        return None;
    }
    genesis.checked_add(header.tip.slot.checked_mul(slot_len)?)
}

pub fn header_of(hex_bytes: &str) -> Option<Header> {
    Some(Header::from_bytes(&<[u8; HEADER_BYTES]>::try_from(hex::decode(hex_bytes).ok()?).ok()?))
}
