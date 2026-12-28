// SPDX-License-Identifier: AGPL-3.0-or-later
//! L1 in this process: `solana_squared_sbf.so` in LiteSVM behind a lock, for one process ([`InMemoryLiteSvmL1`]), or for several that
//! speak Solana's JSON-RPC to it ([`LiteSvmRpcServer`]).
//!
//! The program, its accounts, its compute limits and the sizes of transactions are a cluster's. The Ed25519 precompile is a builtin
//! that decides as Solana's does and costs one unit. The clock stands still until somebody moves it.

use std::collections::{HashMap, VecDeque};
use std::convert::Infallible;
use std::future::Future;
use std::net::SocketAddr;
use std::sync::MutexGuard;

use http_body_util::{BodyExt as _, Full, Limited};
use hyper::body::{Bytes, Incoming};
use hyper::service::service_fn;
use hyper::{Method, Request, Response, StatusCode};
use hyper_util::rt::TokioIo;
use litesvm::LiteSVM;
use panzk_zkvm::solana_squared::devnet::add_ed25519;
use solana_account::Account as SvmAccount;
use tokio::net::TcpListener;
use tokio::sync::oneshot;

use super::*;

/// Blockhashes a transaction may name, the last ones given out, as on a cluster.
const RECENT: usize = 300;
/// Transactions whose outcome is remembered.
const REMEMBERED: usize = 1 << 14;
/// What the faucet has.
const FAUCET: u64 = 1 << 62;
/// What the operator's token account holds, in least bonds.
/// Lamports the payer, the operator and the authority begin with.
const PURSE: u64 = 100_000_000_000_000;
const MOST_BODY: usize = 1 << 20;

/// What became of a transaction.
#[derive(Clone, Debug)]
struct Landed {
    slot: u64,
    err: Option<String>,
    units: u64,
    fee: u64,
    logs: Vec<String>,
    /// The transaction, who it names, what the programs it called called in turn, and when it landed.
    tx: Vec<u8>,
    named: Vec<Pubkey>,
    token_deltas: BTreeMap<usize, u64>,
    pre_balances: Vec<u64>,
    post_balances: Vec<u64>,
    inner: Value,
    at: i64,
}

/// What a transaction took ([`LiteSvmRpc::spent`]).
#[cfg(any(test, feature = "node-tests"))]
pub struct Spent {
    pub units: u64,
    pub fee: u64,
    pub bytes: usize,
    pub ops: Vec<(u8, u64)>,
}

struct Svm {
    svm: LiteSVM,
    recent: VecDeque<Hash>,
    landed: HashMap<Signature, Landed>,
    order: VecDeque<Signature>,
    last_units: u64,
    charged: u64,
    transactions: u64,
}

impl Svm {
    fn slot(&self) -> u64 {
        self.svm.get_sysvar::<solana_clock::Clock>().slot
    }

    /// The clock says the time it is, as a validator's does; LiteSVM's stands still.
    fn tell_time(&mut self) {
        let mut clock = self.svm.get_sysvar::<solana_clock::Clock>();
        if let Some(now) = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).ok().and_then(|d| i64::try_from(d.as_secs()).ok()) {
            clock.unix_timestamp = clock.unix_timestamp.max(now);
            self.svm.set_sysvar(&clock);
        }
    }

    /// A blockhash nobody was given before.
    fn fresh_blockhash(&mut self) -> Hash {
        self.svm.expire_blockhash();
        let hash = self.svm.latest_blockhash();
        self.recent.push_back(hash);
        if self.recent.len() > RECENT {
            self.recent.pop_front();
        }
        hash
    }

    fn remember(&mut self, signature: Signature, of: Landed) {
        self.last_units = of.units;
        // Count actual fees, including executions that failed, independently
        // of the bounded signature cache. Ignore synthetic faucet receipts.
        if !of.tx.is_empty() && !self.landed.contains_key(&signature) {
            self.charged = self.charged.saturating_add(of.fee);
            self.transactions += 1;
        }
        if self.landed.insert(signature, of).is_none() {
            self.order.push_back(signature);
        }
        if self.order.len() > REMEMBERED
            && let Some(old) = self.order.pop_front()
        {
            self.landed.remove(&old);
        }
    }

    fn submit(&mut self, tx: VersionedTransaction) -> Result<(Signature, u64), String> {
        encode_transaction(&tx)?;
        let signature = *tx.signatures.first().ok_or("SignatureFailure")?;
        if self.landed.contains_key(&signature) {
            return Err("AlreadyProcessed".into());
        }
        if !self.recent.contains(tx.message.recent_blockhash()) {
            return Err("BlockhashNotFound".into());
        }
        let slot = self.slot();
        let (bytes, named) = (encode_transaction(&tx)?, tx.message.static_account_keys().to_vec());
        const TOKEN_2022_ID: Pubkey = Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
        let token_amount = |svm: &LiteSVM, k: &Pubkey| -> Option<u64> {
            let a = svm.get_account(k)?;
            if (a.owner == TOKEN || a.owner == TOKEN_2022_ID) && a.data.len() >= 72 {
                Some(u64::from_le_bytes(a.data[64..72].try_into().ok()?))
            } else {
                None
            }
        };
        let pre_tokens: Vec<Option<u64>> = named.iter().map(|k| token_amount(&self.svm, k)).collect();
        let pre_balances: Vec<u64> = named.iter().map(|k| self.svm.get_account(k).map_or(0, |a| a.lamports)).collect();
        let (meta, err) = match self.svm.send_transaction(tx) {
            Ok(meta) => (meta, None),
            Err(e) => (e.meta, Some(format!("{:?}", e.err))),
        };
        let mut token_deltas = BTreeMap::new();
        if err.is_none() {
            for (idx, (k, pre)) in named.iter().zip(pre_tokens.into_iter()).enumerate() {
                if let Some(post) = token_amount(&self.svm, k) {
                    let before = pre.unwrap_or(0);
                    if post >= before {
                        token_deltas.insert(idx, post - before);
                    }
                }
            }
        }
        let post_balances: Vec<u64> = named.iter().map(|k| self.svm.get_account(k).map_or(0, |a| a.lamports)).collect();
        // One that was turned away before it ran took no fee and may be sent again.
        if meta.signature == signature {
            let one = |i: &solana_message::compiled_instruction::CompiledInstruction| json!({ "programIdIndex": i.program_id_index, "accounts": i.accounts, "data": bs58::encode(&i.data).into_string() });
            let inner = meta.inner_instructions.iter().enumerate().filter(|(_, l)| !l.is_empty()).map(|(n, l)| json!({ "index": n, "instructions": l.iter().map(|i| one(&i.instruction)).collect::<Vec<_>>() })).collect();
            let at = self.svm.get_sysvar::<solana_clock::Clock>().unix_timestamp;
            self.remember(signature, Landed { slot, err: err.clone(), units: meta.compute_units_consumed, fee: meta.fee, logs: meta.logs, tx: bytes, named, token_deltas, pre_balances, post_balances, inner, at });
        }
        err.map_or(Ok((signature, meta.compute_units_consumed)), Err)
    }

    /// What a transaction would do now. Nothing comes of it.
    fn simulate(&mut self, tx: VersionedTransaction, signed: bool) -> (litesvm::types::TransactionMetadata, Option<String>) {
        // LiteSVM takes its settings by value.
        self.svm = std::mem::take(&mut self.svm).with_sigverify(signed);
        let done = self.svm.simulate_transaction(tx);
        self.svm = std::mem::take(&mut self.svm).with_sigverify(true);
        done.map_or_else(|e| (e.meta, Some(format!("{:?}", e.err))), |s| (s.meta, None))
    }

    fn airdrop(&mut self, to: &Pubkey, lamports: u64) -> Result<Signature, String> {
        self.fresh_blockhash();
        let slot = self.slot();
        let meta = self.svm.airdrop(to, lamports).map_err(|e| format!("{:?}", e.err))?;
        let landed = Landed { slot, err: None, units: meta.compute_units_consumed, fee: meta.fee, logs: meta.logs, tx: vec![], named: vec![], token_deltas: BTreeMap::new(), pre_balances: vec![], post_balances: vec![], inner: Value::Null, at: 0 };
        self.remember(meta.signature, landed);
        Ok(meta.signature)
    }

    fn account(&self, key: &Pubkey) -> Option<L1Account> {
        let a = self.svm.get_account(key).filter(|a| a.lamports > 0)?;
        Some(L1Account { lamports: a.lamports, owner: a.owner.to_bytes(), executable: a.executable, data: a.data })
    }

    fn receipts(&self, program: &Pubkey, vault: &Address) -> Vec<(Pubkey, L1Account)> {
        self.svm.get_program_accounts(program).into_iter()
            .filter(|(_, a)| a.data.get(136..168) == Some(vault.as_slice()))
            .filter_map(|(k, _)| Some((k, self.account(&k)?))).collect()
    }

    /// The accounts of the slab verifier's program in which `payer` has proofs checked.
    fn stages(&self, program: &Pubkey, payer: &Pubkey) -> Vec<(Pubkey, L1Account)> {
        let mine = |d: &[u8]| d.starts_with(wire::STAGE_MAGIC) && d.get(wire::STAGE_WRITER..wire::STAGE_VK_KEY) == Some(payer.as_ref());
        let all = self.svm.get_program_accounts(program).into_iter().filter(|a| mine(&a.1.data));
        all.filter_map(|(k, _)| Some((k, self.account(&k)?))).collect()
    }

    fn owned(&self, program: &Pubkey, len: usize) -> Vec<(Pubkey, L1Account)> {
        let all = self.svm.get_program_accounts(program).into_iter().filter(|a| a.1.data.len() == len);
        all.filter_map(|(k, _)| Some((k, self.account(&k)?))).collect()
    }
}

/// A token account of `owner` with `amount`.
pub(super) fn holding(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0; 165];
    d[..32].copy_from_slice(mint);
    d[32..64].copy_from_slice(owner);
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

/// Where the embedded cluster has the slab verifier's program from.
pub const VERIFIER_SO: &str = "DSIG_SOLANA_SBF_SO";

/// The embedded cluster, with the vault program and those of the manifest.
pub struct LiteSvmRpc {
    svm: Mutex<Svm>,
}

impl LiteSvmRpc {
    /// A cluster with the program `so` at `program_id`.
    pub fn new(program_id: &Address, so: &[u8]) -> Result<Self, String> {
        // It is `Svm::submit` that knows which blockhashes are recent: LiteSVM knows only the last, and several clients each ask for one.
        // What mainnet has, too: a program with a syscall that is not active there does not load.
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins().with_lamports(FAUCET).with_blockhash_check(false);
        svm.add_program(Pubkey::new_from_array(*program_id), so).map_err(|e| format!("the vault program: {e:?}"))?;
        add_ed25519(&mut svm);
        Ok(LiteSvmRpc { svm: Mutex::new(Svm { svm, recent: VecDeque::new(), landed: HashMap::new(), order: VecDeque::new(), last_units: 0, charged: 0, transactions: 0 }) })
    }

    /// The cluster of a manifest: the vault program `so`, and each program that the ledger runs, fixed for good at its address.
    pub fn of_manifest(m: &NetworkManifest, so: &[u8]) -> Result<Self, String> {
        Self::with_verifier(m, so, None)
    }

    fn with_verifier(m: &NetworkManifest, so: &[u8], verifier: Option<&[u8]>) -> Result<Self, String> {
        let rpc = Self::new(&m.program_id()?, so)?;
        for p in &m.programs {
            rpc.add_program(&crate::config::decode_hex_exact("programs.address_hex", &p.address_hex)?, &p.elf()?)?;
        }
        if let Some(p) = &m.custody {
            for b in crate::vault_program::beside(m)? {
                match verifier.filter(|_| b.id == p.decider) {
                    Some(so) => rpc.add_program(&b.id, so)?,
                    None => rpc.add_program(&b.id, &b.load()?)?,
                }
            }
        } else if let Some(tramp_id) = m.trampoline_program_id()?
            && let Some(tramp_so) = crate::vault_program::trampoline_of(None)?
        {
            rpc.add_program(&tramp_id, &tramp_so)?;
        }
        let notes_so = std::env::var_os(VERIFIER_SO);
        let notes = match (&m.custody, &m.genesis_pool) {
            // A rehearsal supplies the private-note verifier even when one program verifies both named circuits.
            // Standalone custody can omit the file.
            (Some(_), Some(pool)) if notes_so.is_some() => Some(pool.way_out()?.verifier),
            (Some(_), _) => None,
            _ => crate::vault_program::notes_verifier(m)?,
        };
        if let Some(v) = notes {
            let so = notes_so.ok_or_else(|| format!("${VERIFIER_SO} names dsig_solana_sbf.so, the program that checks the proofs of private notes"))?;
            let so = std::fs::read(&so).map_err(|e| format!("{}: {e}", so.display()))?;
            rpc.add_program(&v, &so)?;
        }
        Ok(rpc)
    }

    /// Put the program `so` at `address`, fixed for good.
    pub fn add_program(&self, address: &Address, so: &[u8]) -> Result<(), String> {
        self.lock()?.svm.add_program(Pubkey::new_from_array(*address), so).map_err(|e| format!("the program {}: {e:?}", hex::encode(address)))
    }

    fn lock(&self) -> Result<MutexGuard<'_, Svm>, String> {
        self.svm.lock().map_err(|_| "the embedded L1 stopped in the middle of a transaction".into())
    }

    /// What each transaction that went through took, in the order they did, with the units of every call of `program` in it by its first byte.
    #[cfg(any(test, feature = "node-tests"))]
    pub fn spent(&self, program: &Address) -> Vec<Spent> {
        let (l, id) = (self.lock().unwrap(), Pubkey::new_from_array(*program));
        let (invoked, consumed) = (format!("Program {id} invoke [1]"), format!("Program {id} consumed "));
        let of = |t: &Landed| {
            let tx = decode_transaction(&t.tx).unwrap();
            let mut calls = tx.message.instructions().iter().filter(|i| t.named[i.program_id_index as usize] == id).map(|i| i.data[0]);
            let (mut ops, mut depth) = (vec![], 0);
            for line in &t.logs {
                // A program that this one calls and that calls it back is part of the call.
                if line.contains(" invoke [") {
                    depth = line.rsplit('[').next().unwrap().trim_end_matches(']').parse().unwrap();
                    if *line == invoked {
                        ops.push((calls.next().unwrap(), 0));
                    }
                } else if let Some(n) = line.strip_prefix(&consumed).filter(|_| depth == 1) {
                    ops.last_mut().unwrap().1 = n.split(' ').next().unwrap().parse().unwrap();
                } else if line.ends_with(" success") {
                    depth -= 1;
                }
            }
            assert!(calls.next().is_none(), "the log was cut");
            Spent { units: t.units, fee: t.fee, bytes: t.tx.len(), ops }
        };
        l.order.iter().map(|s| &l.landed[s]).filter(|t| t.err.is_none() && !t.tx.is_empty()).map(of).collect()
    }

    /// Include fees for instructions the runtime executed and rejected.
    #[cfg(any(test, feature = "node-tests"))]
    pub fn fees_paid(&self, payer: &Pubkey) -> u64 {
        self.lock().unwrap().landed.values().filter(|t| t.named.first() == Some(payer)).map(|t| t.fee).sum()
    }

    /// Move the clock on by `slots`: the slot it is at then.
    pub fn warp_slots(&self, slots: u64) -> Result<u64, String> {
        let mut l = self.lock()?;
        let to = l.slot().checked_add(slots).ok_or("a slot past the last")?;
        l.svm.warp_to_slot(to);
        Ok(to)
    }

    pub fn airdrop(&self, to: &Address, lamports: u64) -> Result<Signature, String> {
        self.lock()?.airdrop(&Pubkey::new_from_array(*to), lamports)
    }

    /// Give `owner` a token account with `amount` of `$DREGG`, as nobody can on a cluster.
    pub fn give_dregg(&self, m: &NetworkManifest, owner: &Address, amount: u64) -> Result<(), String> {
        let (mint, mut l) = (m.dregg_mint()?, self.lock()?);
        let data = holding(&mint, owner, amount);
        let account = SvmAccount { lamports: l.svm.minimum_balance_for_rent_exemption(data.len()), data, owner: TOKEN, executable: false, rent_epoch: u64::MAX };
        l.svm.set_account(Pubkey::new_from_array(associated_token_address(owner, &mint)), account).map_err(|e| format!("a $DREGG account: {e:?}"))
    }

    /// Install a test snapshot without changing the account's owner or balance.
    #[cfg(test)]
    pub(super) fn snapshot_data(&self, at: Pubkey, data: Vec<u8>) {
        let mut l = self.lock().unwrap();
        let mut account = l.svm.get_account(&at).unwrap();
        assert_eq!(account.data.len(), data.len());
        account.data = data;
        l.svm.set_account(at, account).unwrap();
    }

    /// Have the account at `key` be `data` of the program `owner`, as nobody can on a cluster.
    pub fn put(&self, key: &Address, owner: &Address, data: Vec<u8>) -> Result<(), String> {
        let mut l = self.lock()?;
        let account = SvmAccount { lamports: l.svm.minimum_balance_for_rent_exemption(data.len()), data, owner: Pubkey::new_from_array(*owner), executable: false, rent_epoch: u64::MAX };
        l.svm.set_account(Pubkey::new_from_array(*key), account).map_err(|e| format!("an account: {e:?}"))
    }

    /// Make the manifest's `$DREGG`: its mint, the vault's bond account, the tokens of the operator or of every producer, and the finder's account.
    fn make_dregg(&self, m: &NetworkManifest) -> Result<(), String> {
        let (mint, holders) = (m.dregg_mint()?, m.holders()?);
        let supply = holders.iter().try_fold(0u64, |s, h| s.checked_add(h.1)).ok_or("more $DREGG than there can be")?;
        let mut mint_data = vec![0; 82];
        mint_data[36..44].copy_from_slice(&supply.to_le_bytes());
        // Six decimals, and initialized.
        (mint_data[44], mint_data[45]) = (6, 1);
        let holds = |owner: Address, amount: u64| holding(&mint, &owner, amount);
        let vault = m.vault_address()?;
        let mut accounts = vec![(mint, mint_data), (m.finder_tokens()?, holds(m.finder_pubkey()?, 0))];
        if m.custody.is_none() {
            accounts.push((m.bond_account()?, holds(vault, 0)));
        }
        accounts.extend(holders.iter().map(|(k, n)| (associated_token_address(k, &mint), holds(*k, *n))));
        let mut l = self.lock()?;
        for (key, data) in accounts {
            let lamports = l.svm.minimum_balance_for_rent_exemption(data.len());
            let account = SvmAccount { lamports, data, owner: TOKEN, executable: false, rent_epoch: u64::MAX };
            l.svm.set_account(Pubkey::new_from_array(key), account).map_err(|e| format!("a $DREGG account: {e:?}"))?;
        }
        Ok(())
    }
}

impl L1Rpc for LiteSvmRpc {
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        let l = self.lock()?;
        Ok(keys.iter().map(|k| l.account(k)).collect())
    }

    // This single-bank simulator has no forks. Each committed transaction is final.
    fn finalized_accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.accounts(keys)
    }

    fn receipts(&self, program: &Pubkey, vault: &Address) -> Result<Vec<(Pubkey, L1Account)>, String> {
        Ok(self.lock()?.receipts(program, vault))
    }

    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        Ok(self.lock()?.owned(program, len))
    }

    fn stages(&self, program: &Pubkey, payer: &Pubkey) -> Result<Vec<Pubkey>, String> {
        Ok(self.lock()?.stages(program, payer).into_iter().map(|a| a.0).collect())
    }

    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        let mut read = self.accounts(keys)?;
        read.iter_mut().flatten().for_each(|a| a.data.truncate(len));
        Ok(read)
    }

    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        Ok(self.lock()?.svm.minimum_balance_for_rent_exemption(len))
    }

    fn latest_blockhash(&self) -> Result<Hash, String> {
        Ok(self.lock()?.fresh_blockhash())
    }

    fn naming(&self, key: &Pubkey, most: usize) -> Result<Vec<VersionedTransaction>, String> {
        let l = self.lock()?;
        l.order.iter().rev().filter_map(|s| l.landed.get(s)).filter(|t| t.named.contains(key) && !t.tx.is_empty()).take(most).map(|t| decode_transaction(&t.tx)).collect()
    }

    fn finalized_naming(&self, key: &Pubkey, most: usize) -> Result<Vec<FinalizedTx>, String> {
        let l = self.lock()?;
        l.order
            .iter()
            .rev()
            .filter_map(|s| l.landed.get(s))
            .filter(|t| t.err.is_none() && t.named.contains(key) && !t.tx.is_empty())
            .take(most)
            .map(|t| Ok(FinalizedTx { slot: t.slot, tx: decode_transaction(&t.tx)?, token_deltas: t.token_deltas.clone() }))
            .collect()
    }

    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        let sent = self.lock().map_err(Unlanded::Unanswered)?.submit(tx.clone());
        sent.map(|(_, units)| units).map_err(|e| if not_seen(&e) { Unlanded::Unanswered(e) } else { Unlanded::Refused(e) })
    }

    fn fate(&self, signature: &str, hash: &Hash) -> Result<Fate, String> {
        let (l, signature) = (self.lock()?, signature.parse::<Signature>().map_err(|_| "not a signature")?);
        Ok(match l.landed.get(&signature) {
            Some(t) if t.err.is_none() => Fate::Landed,
            None if l.recent.contains(hash) => Fate::Open,
            _ => Fate::Never,
        })
    }
}

/// L1 for one process.
pub type InMemoryLiteSvmL1 = VaultClient<LiteSvmRpc>;

#[cfg(feature = "node-tests")]
impl InMemoryLiteSvmL1 {
    /// Exercise the vault and the certificate with a completed check supplied
    /// directly to the simulator. The RPC adapter cannot install a check.
    pub fn simulate_action(&self, action: &L1Action) -> Result<u64, String> {
        use super::settling::words;
        let L1Action::SimulatedCheck { header: h, cert } = action else { return self.execute_action(action) };
        let payer = self.payer()?;
        let by = payer.pubkey();
        let four = |b: &[u8]| -> [u64; 4] { words(&b[..32]).try_into().expect("32 bytes") };
        let mut w = vec![0; machine::c::LEN + machine::STATEMENT_WORDS + settle::WORDS];
        (w[machine::c::MAGIC], w[machine::c::PHASE]) = (machine::CHECK_MAGIC, machine::SETTLED);
        w[machine::c::PAYER..machine::c::KEY].copy_from_slice(&words(by.as_ref()));
        // With a full frontier the last digest is the root.
        let told = machine::c::LEN + machine::STATEMENT_WORDS;
        w[told + 18] = vault::MAX_EXITS as u64;
        w[told + 20 + 4 * vault::EXIT_DEPTH..][..4].copy_from_slice(&words(&h.exits_root));
        let b = settle::batch(&mut w).ok_or("the words of a check")?;
        b.begin(&h.instance, h.seq, h.inbox, &h.inbox_chain);
        (b.pre, b.post, b.exits_total) = (four(&h.prev_state), four(&h.post_state), h.exits_total);
        if b.exits_root(&HostKeccak256) != h.exits_root {
            return Err("the words of a check are in other places than they were".into());
        }
        let at = Pubkey::new_from_array(HostKeccak256.keccak256(&[&b"laid"[..], by.as_ref(), &h.digest(&HostKeccak256)].concat()));
        self.rpc.put(at.as_array(), &self.program_id, machine::bytes(&w).to_vec())?;
        let mut instructions = vec![];
        let mut data = [&[vault::SETTLE][..], &h.to_bytes()].concat();
        match cert {
            Warrant::Committee(c) => {
                let quorum = self.observe_vault()?.roster.to_handoff()?.quorum;
                instructions.push(signatures_of(c, &cert_message(&h.digest(&HostKeccak256)), quorum as usize)?);
                data.push(0);
                data.extend(c.members.as_flattened());
            }
            Warrant::Stake { block } => data.extend(block),
        }
        let last = if h.inbox == 0 { SYSTEM } else { self.record(vault::DEPOSIT_SEED, h.inbox - 1) };
        let batch = self.record(vault::BATCH_SEED, h.seq);
        let next = self.record(vault::DEPOSIT_SEED, h.inbox);
        let accounts = vec![signer(payer), rw(self.vault()), rw(batch), ro(last), ro(next), ro(SYSVAR_INSTRUCTIONS), ro(SYSTEM), ro(at)];
        instructions.push(self.ix(accounts, data));
        self.send(&instructions, &[payer], CALL_UNITS)
    }
}

impl VaultClient<LiteSvmRpc> {
    /// The key that pays this client's transactions.
    pub fn payer_keypair(&self) -> Result<&Keypair, String> {
        self.payer()
    }

    /// Settle a batch that takes in the queue up to `inbox` and leaves the ledger at `state`, on a receipt laid where the verifier's program would write it.
    /// For tests and stages alone: no proof is made, and none is checked.
    pub fn settle_unproved(&self, m: &NetworkManifest, state: Address, inbox: u64) -> Result<u64, String> {
        let (h, p) = (self.head()?, m.custody.as_ref().ok_or("the network does not settle by proofs")?);
        let frame = self.frame_to_sign(&h, state, &[], inbox, None)?;
        let mut receipt = [0x90; 32];
        receipt[..8].copy_from_slice(&h.batch.to_le_bytes());
        let by = self.payer()?.pubkey().to_bytes();
        self.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &by).to_vec())?;
        self.settle_receipt(receipt, &frame)
    }

    /// A new L1 with the program `so_bytes`, the manifest's `$DREGG` and its vault, opened in the genesis state, the operator bonded.
    pub fn open_from_manifest(manifest: &NetworkManifest, so_bytes: &[u8], authority: Keypair, payer: Keypair, operator: Keypair) -> Result<Self, String> {
        Self::open_with_verifier(manifest, so_bytes, authority, payer, operator, None)
    }

    /// [`Self::open_from_manifest`] with the program that checks a batch's proof given: the vault is opened and the operator bonded, and whoever else stakes does it after this.
    pub fn open_with_verifier(manifest: &NetworkManifest, so_bytes: &[u8], authority: Keypair, payer: Keypair, operator: Keypair, verifier: Option<&[u8]>) -> Result<Self, String> {
        let rpc = LiteSvmRpc::with_verifier(manifest, so_bytes, verifier)?;
        for k in [&payer, &operator, &authority] {
            rpc.airdrop(&k.pubkey().to_bytes(), PURSE)?;
        }
        rpc.make_dregg(manifest)?;
        let l1 = Self::new(Arc::new(rpc), manifest, Some(Arc::new(payer)), Some(Arc::new(operator)))?;
        l1.open_and_bond(manifest, &authority)?;
        Ok(l1)
    }

    /// Move the clock on by `slots`: the slot it is at then.
    pub fn warp_slots(&self, slots: u64) -> Result<u64, String> {
        self.rpc.warp_slots(slots)
    }

    pub fn airdrop(&self, pubkey: &Address, lamports: u64) -> Result<(), String> {
        self.rpc.airdrop(pubkey, lamports).map(|_| ())
    }
}

// --- JSON-RPC ---

const PARAMS: i64 = -32602;
const FAILED: i64 = -32002;

type Reply = Result<Value, (i64, String)>;

fn bad(why: impl Into<String>) -> (i64, String) {
    (PARAMS, why.into())
}

fn broken(why: String) -> (i64, String) {
    (-32603, why)
}

fn key_of(v: &Value) -> Result<Pubkey, (i64, String)> {
    let bytes = v.as_str().and_then(|s| bs58::decode(s).into_vec().ok()).and_then(|b| <[u8; 32]>::try_from(b).ok());
    bytes.map(Pubkey::new_from_array).ok_or_else(|| bad("not an address"))
}

fn number(v: &Value) -> Result<u64, (i64, String)> {
    v.as_u64().ok_or_else(|| bad("not a number"))
}

fn account_json(a: Option<L1Account>, config: &Value) -> Reply {
    if !matches!(config["encoding"].as_str(), Some("base64" | "jsonParsed")) {
        return Err(bad("accounts are served in base64"));
    }
    let Some(a) = a else { return Ok(Value::Null) };
    let space = a.data.len();
    let data = match &config["dataSlice"] {
        Value::Null => &a.data[..],
        s => {
            let (from, len) = (number(&s["offset"])? as usize, number(&s["length"])? as usize);
            let from = from.min(space);
            &a.data[from..from.saturating_add(len).min(space)]
        }
    };
    Ok(json!({
        "data": [BASE64.encode(data), "base64"], "executable": a.executable, "lamports": a.lamports,
        "owner": bs58::encode(a.owner).into_string(), "rentEpoch": u64::MAX, "space": space,
    }))
}

impl LiteSvmRpc {
    fn method(&self, method: &str, p: &Value) -> Reply {
        let mut l = self.lock().map_err(broken)?;
        let slot = l.slot();
        let with = |value: Value| Ok(json!({ "context": { "slot": slot }, "value": value }));
        match method {
            "getHealth" => Ok(json!("ok")),
            "solanasquared_cost" => Ok(json!({ "transactions": l.transactions, "fees": l.charged })),
            "getVersion" => Ok(json!({ "solana-core": "2.1.0", "feature-set": 1 })),
            "getSlot" | "getBlockHeight" => Ok(json!(slot)),
            "getLatestBlockhash" => {
                let hash = l.fresh_blockhash().to_string();
                with(json!({ "blockhash": hash, "lastValidBlockHeight": slot + 150 }))
            }
            "isBlockhashValid" => {
                let hash = p[0].as_str().and_then(|s| s.parse::<Hash>().ok()).ok_or_else(|| bad("not a blockhash"))?;
                with(json!(l.recent.contains(&hash)))
            }
            "getBalance" => with(json!(l.account(&key_of(&p[0])?).map_or(0, |a| a.lamports))),
            "getMinimumBalanceForRentExemption" => Ok(json!(l.svm.minimum_balance_for_rent_exemption(number(&p[0])? as usize))),
            "getAccountInfo" => with(account_json(l.account(&key_of(&p[0])?), &p[1])?),
            "getProgramAccounts" => {
                let program = key_of(&p[0])?;
                let filter = &p[1]["filters"][0];
                let found = if filter["memcmp"]["offset"] == 136 {
                    l.receipts(&program, key_of(&filter["memcmp"]["bytes"])?.as_array())
                } else if p[1]["filters"][1]["memcmp"]["offset"] == wire::STAGE_WRITER {
                    l.stages(&program, &key_of(&p[1]["filters"][1]["memcmp"]["bytes"])?)
                } else {
                    l.owned(&program, number(&filter["dataSize"])? as usize)
                };
                let one = |(k, a): (Pubkey, L1Account)| Ok(json!({ "pubkey": k.to_string(), "account": account_json(Some(a), &p[1])? }));
                Ok(found.into_iter().map(one).collect::<Result<Vec<_>, (i64, String)>>()?.into())
            }
            "getMultipleAccounts" => {
                let keys = p[0].as_array().filter(|k| k.len() <= MOST_ACCOUNTS).ok_or_else(|| bad("a list of at most 100 addresses"))?;
                with(keys.iter().map(|k| account_json(l.account(&key_of(k)?), &p[1])).collect::<Result<Vec<_>, _>>()?.into())
            }
            "requestAirdrop" => {
                let signature = l.airdrop(&key_of(&p[0])?, number(&p[1])?).map_err(|e| (FAILED, e))?;
                Ok(json!(signature.to_string()))
            }
            "sendTransaction" => {
                let text = p[0].as_str().ok_or_else(|| bad("a transaction is a string"))?;
                let bytes = match p[1]["encoding"].as_str() {
                    Some("base64") => BASE64.decode(text).map_err(|e| bad(format!("not base64: {e}")))?,
                    None | Some("base58") => bs58::decode(text).into_vec().map_err(|e| bad(format!("not base58: {e}")))?,
                    Some(e) => return Err(bad(format!("no encoding {e}"))),
                };
                l.tell_time();
                let (signature, _) = l.submit(decode_transaction(&bytes).map_err(bad)?).map_err(|e| (FAILED, e))?;
                Ok(json!(signature.to_string()))
            }
            "simulateTransaction" => {
                let (text, of) = (p[0].as_str().ok_or_else(|| bad("a transaction is a string"))?, |k: &str| p[1][k].as_bool().unwrap_or(false));
                if p[1]["encoding"].as_str() != Some("base64") {
                    return Err(bad("a simulated transaction is in base64"));
                }
                if of("sigVerify") && of("replaceRecentBlockhash") {
                    return Err(bad("no signature is of a replaced blockhash"));
                }
                let bytes = BASE64.decode(text).map_err(|e| bad(format!("not base64: {e}")))?;
                let tx = decode_transaction(&bytes).map_err(bad)?;
                if !of("replaceRecentBlockhash") && !l.recent.contains(tx.message.recent_blockhash()) {
                    return with(json!({ "err": "BlockhashNotFound", "logs": [], "unitsConsumed": 0, "returnData": null }));
                }
                let (meta, err) = l.simulate(tx, of("sigVerify"));
                let said = (!meta.return_data.data.is_empty()).then(|| json!({ "programId": meta.return_data.program_id.to_string(), "data": [BASE64.encode(&meta.return_data.data), "base64"] }));
                with(json!({ "err": err, "logs": meta.logs, "unitsConsumed": meta.compute_units_consumed, "returnData": said }))
            }
            "getSignatureStatuses" => {
                let list = p[0].as_array().filter(|k| k.len() <= 256).ok_or_else(|| bad("a list of at most 256 signatures"))?;
                let status = |s: &Value| {
                    let signature = s.as_str().and_then(|s| s.parse::<Signature>().ok()).ok_or_else(|| bad("not a signature"))?;
                    Ok(l.landed.get(&signature).map_or(Value::Null, |t| {
                        let of = t.err.as_ref().map_or_else(|| json!({ "Ok": null }), |e| json!({ "Err": e }));
                        json!({ "slot": t.slot, "confirmations": null, "err": t.err, "status": of, "confirmationStatus": "finalized" })
                    }))
                };
                with(list.iter().map(status).collect::<Result<Vec<_>, (i64, String)>>()?.into())
            }
            // The newest first, as a cluster lists them.
            "getSignaturesForAddress" => {
                let (key, of) = (key_of(&p[0])?, |k: &str| p[1][k].as_str().and_then(|s| s.parse::<Signature>().ok()));
                let (before, until) = (of("before"), of("until"));
                let most = p[1]["limit"].as_u64().map_or(1000, |n| n.min(1000)) as usize;
                let newest = l.order.iter().rev().skip_while(|s| before.is_some_and(|b| **s != b)).skip(usize::from(before.is_some()));
                let list = newest.take_while(|s| until != Some(**s)).filter_map(|s| Some((s, l.landed.get(s).filter(|t| t.named.contains(&key))?))).take(most);
                Ok(list.map(|(s, t)| json!({ "signature": s.to_string(), "slot": t.slot, "err": t.err, "blockTime": t.at, "confirmationStatus": "finalized" })).collect())
            }
            "getTransaction" => {
                let signature = p[0].as_str().and_then(|s| s.parse::<Signature>().ok()).ok_or_else(|| bad("not a signature"))?;
                // As a cluster does, the message spelled out unless its bytes are asked for.
                let spelled = |t: &Landed| {
                    let tx = decode_transaction(&t.tx).ok().filter(|_| p[1]["encoding"].as_str() != Some("base64"))?;
                    let one = |i: &solana_message::compiled_instruction::CompiledInstruction| json!({ "programIdIndex": i.program_id_index, "accounts": i.accounts, "data": bs58::encode(&i.data).into_string() });
                    let h = tx.message.header();
                    Some(json!({ "signatures": tx.signatures.iter().map(|s| s.to_string()).collect::<Vec<_>>(), "message": {
                        "accountKeys": t.named.iter().map(|k| k.to_string()).collect::<Vec<_>>(), "recentBlockhash": tx.message.recent_blockhash().to_string(),
                        "header": { "numRequiredSignatures": h.num_required_signatures, "numReadonlySignedAccounts": h.num_readonly_signed_accounts, "numReadonlyUnsignedAccounts": h.num_readonly_unsigned_accounts },
                        "instructions": tx.message.instructions().iter().map(one).collect::<Vec<_>>(),
                    } }))
                };
                Ok(l.landed.get(&signature).map_or(Value::Null, |t| {
                    json!({ "slot": t.slot, "blockTime": t.at, "transaction": spelled(t).unwrap_or_else(|| json!([BASE64.encode(&t.tx), "base64"])), "meta": { "err": t.err, "fee": t.fee, "preBalances": t.pre_balances, "postBalances": t.post_balances, "computeUnitsConsumed": t.units, "logMessages": t.logs, "innerInstructions": t.inner } })
                }))
            }
            "solanasquared_warpSlots" => {
                drop(l);
                self.warp_slots(number(&p[0])?).map(|s| json!(s)).map_err(bad)
            }
            "solanasquared_getLastUnits" => Ok(json!(l.last_units)),
            _ => Err((-32601, format!("no method {method}"))),
        }
    }

    fn one(&self, call: &Value) -> Value {
        let id = call["id"].clone();
        let r = match call["method"].as_str() {
            Some(m) => self.method(m, &call["params"]),
            None => Err((-32600, "not a JSON-RPC request".into())),
        };
        match r {
            Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
            Err((code, message)) => json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } }),
        }
    }

    /// Answer the body of a JSON-RPC request, one call or a list of them.
    pub fn answer(&self, body: &[u8]) -> Value {
        match serde_json::from_slice::<Value>(body) {
            Ok(Value::Array(calls)) if !calls.is_empty() => calls.iter().map(|c| self.one(c)).collect::<Vec<_>>().into(),
            Ok(call) => self.one(&call),
            Err(e) => json!({ "jsonrpc": "2.0", "id": null, "error": { "code": -32700, "message": format!("not JSON: {e}") } }),
        }
    }
}

/// The embedded cluster behind HTTP, for processes that share one L1.
pub struct LiteSvmRpcServer {
    rpc: Arc<LiteSvmRpc>,
    listener: TcpListener,
}

impl LiteSvmRpcServer {
    /// Serve the cluster of `l1` at `addr`; port zero takes a free one.
    pub async fn bind(l1: &InMemoryLiteSvmL1, addr: &str) -> Result<Self, String> {
        Self::bind_rpc(l1.rpc.clone(), addr).await
    }

    pub async fn bind_rpc(rpc: Arc<LiteSvmRpc>, addr: &str) -> Result<Self, String> {
        let listener = TcpListener::bind(addr).await.map_err(|e| format!("{addr}: {e}"))?;
        Ok(LiteSvmRpcServer { rpc, listener })
    }

    pub fn local_addr(&self) -> Result<SocketAddr, String> {
        self.listener.local_addr().map_err(|e| e.to_string())
    }

    /// Serve until `stop` is done.
    pub async fn serve(self, stop: impl Future<Output = ()>) {
        let mut connections = tokio::task::JoinSet::new();
        tokio::pin!(stop);
        loop {
            tokio::select! {
                () = &mut stop => return,
                Some(_) = connections.join_next() => {}
                accepted = self.listener.accept() => match accepted {
                    Ok((stream, _)) => {
                        let rpc = self.rpc.clone();
                        connections.spawn(async move {
                            let service = service_fn(move |r| respond(rpc.clone(), r));
                            // A client that hangs up is no fault of the server's.
                            let _ = hyper::server::conn::http1::Builder::new().serve_connection(TokioIo::new(stream), service).await;
                        });
                    }
                    // No descriptor is free: one will be.
                    Err(e) => {
                        eprintln!("l1-server: accept: {e}");
                        tokio::time::sleep(Duration::from_millis(50)).await;
                    }
                },
            }
        }
    }

    /// Serve `l1` at `addr` from a thread of its own, until the handle is dropped.
    pub fn spawn(l1: &InMemoryLiteSvmL1, addr: &str) -> Result<RpcServerHandle, String> {
        let runtime = tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build().map_err(|e| e.to_string())?;
        let server = runtime.block_on(Self::bind(l1, addr))?;
        let url = format!("http://{}", server.local_addr()?);
        let (stop, stopped) = oneshot::channel::<()>();
        let thread = std::thread::spawn(move || {
            runtime.block_on(server.serve(async {
                let _ = stopped.await;
            }));
        });
        Ok(RpcServerHandle { url, stop: Some(stop), thread: Some(thread) })
    }
}

/// A running [`LiteSvmRpcServer`]. It stops when this is dropped.
pub struct RpcServerHandle {
    pub url: String,
    stop: Option<oneshot::Sender<()>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Drop for RpcServerHandle {
    fn drop(&mut self) {
        if let Some(stop) = self.stop.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

async fn respond(rpc: Arc<LiteSvmRpc>, request: Request<Incoming>) -> Result<Response<Full<Bytes>>, Infallible> {
    let reply = |status, kind, body: Vec<u8>| {
        let mut r = Response::new(Full::new(Bytes::from(body)));
        *r.status_mut() = status;
        let h = r.headers_mut();
        h.insert(hyper::header::CONTENT_TYPE, hyper::header::HeaderValue::from_static(kind));
        // As a validator answers: any web page may ask.
        h.insert(hyper::header::ACCESS_CONTROL_ALLOW_ORIGIN, hyper::header::HeaderValue::from_static("*"));
        h.insert(hyper::header::ACCESS_CONTROL_ALLOW_METHODS, hyper::header::HeaderValue::from_static("POST, GET, OPTIONS"));
        h.insert(hyper::header::ACCESS_CONTROL_ALLOW_HEADERS, hyper::header::HeaderValue::from_static("Content-Type"));
        r
    };
    let text = |status, s: &str| reply(status, "text/plain", s.into());
    Ok(match (request.method(), request.uri().path()) {
        (&Method::OPTIONS, _) => reply(StatusCode::NO_CONTENT, "text/plain", Vec::new()),
        (&Method::GET, "/health") => text(StatusCode::OK, "ok"),
        (&Method::POST, _) => match Limited::new(request.into_body(), MOST_BODY).collect().await {
            Ok(body) => {
                let body = body.to_bytes();
                match tokio::task::spawn_blocking(move || rpc.answer(&body)).await {
                    Ok(v) => reply(StatusCode::OK, "application/json", v.to_string().into_bytes()),
                    Err(e) => text(StatusCode::INTERNAL_SERVER_ERROR, &e.to_string()),
                }
            }
            Err(e) => text(StatusCode::PAYLOAD_TOO_LARGE, &e.to_string()),
        },
        _ => text(StatusCode::METHOD_NOT_ALLOWED, "POST a JSON-RPC request"),
    })
}/// The slot that a Solana in memory begins in, which is not zero.
pub fn first_slot() -> u64 {
    litesvm::LiteSVM::new().get_sysvar::<solana_clock::Clock>().slot
}


