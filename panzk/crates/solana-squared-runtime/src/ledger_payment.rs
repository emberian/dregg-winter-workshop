// SPDX-License-Identifier: AGPL-3.0-or-later
//! A request is already the payee's signed credit. The answer contains only
//! the matching debit signature. Neither file supplies an action or a URL.
//! Both users derive the same two-leg transaction from the terms.

use super::*;
use crate::l1::{self, HttpRpc, L1Rpc};
use crate::wire::BinReader;
use dsig_solana_wire::bridge_vault as vault;
use panzk_zkvm::solana_squared::step::{Signature, settle::Opening, sig_ok};

#[path = "ledger_payment_wire.rs"]
mod wire;
use wire::{Answer, Document, KIND, RequestFile, Terms, Transfer, amounts, participant, transfer};

pub(crate) fn read<T: serde::de::DeserializeOwned>(file: &Path) -> Result<T, String> {
    use std::io::Read as _;
    let mut b = Vec::new();
    std::fs::File::open(file).and_then(|f| f.take(65537).read_to_end(&mut b)).map_err(|e| format!("{}: {e}", file.display()))?;
    if b.len() > 65536 {
        return Err("a ledger payment file exceeds 64 KiB".into());
    }
    serde_json::from_slice(&b).map_err(|e| format!("{}: {e}", file.display()))
}

/// A payment needs the local verifier keys, even with a trusted manifest. With the digest of the tree comes what the vault on Solana has to name: its execution, or
/// where it is beside a verifier the pin of its batches' circuit.
pub(crate) fn proof_keys(m: &NetworkManifest) -> Result<([u8; 32], Root), String> {
    if let Some(p) = &m.custody {
        let tree = crate::core::tree_keys()?.digest();
        if !m.execution.custody_span() || m.execution.tree()? != Some(tree) || m.execution.keys()? != [p.batch_circuit] {
            return Err("a payment needs a network whose vault takes spans of closings, under this program's keys".into());
        }
        return Ok((p.pin(&m.vault_address()?, false)?, tree));
    }
    if !m.execution.program_calls() || !crate::core::has_roots(crate::config::profile_named(&m.profile)?) {
        return Err("a payment needs a recursive proof network with a root and tree".into());
    }
    let execution = l1::execution_name(m)?;
    let tree = crate::core::tree_keys()?.digest();
    let mut expected = vec![l1::sealed_key_digest(&crate::core::vault_key(m)?[0]), l1::sealed_key_digest(&crate::core::root_key()?[0])];
    if m.execution.takes_closings() {
        expected.push(l1::sealed_key_digest(&crate::core::closing_key()?[0]));
    }
    if m.execution.tree()? != Some(tree) || m.execution.keys()? != expected {
        return Err("the network uses different proof keys".into());
    }
    Ok((execution, tree))
}

/// The first 32 bytes of the state that the vault's account `b` has settled, and how many settlements it has had. `execution` is of [`proof_keys`].
pub(crate) fn settled_state(m: &NetworkManifest, b: &[u8], execution: &[u8; 32]) -> Result<([u8; 32], u64), String> {
    let other = || "the finalized vault is frozen or belongs to another proof network".to_string();
    if let Some(p) = &m.custody {
        let v = vault::VaultV3::from_bytes(b).filter(|v| !v.frozen && v.vk_hash == *execution && v.decider_program == p.decider).ok_or_else(other)?;
        return Ok((v.state_root, v.batch_seq));
    }
    if b.len() != vault::VAULT_SPACE
        || !b.starts_with(vault::VAULT_SEED)
        || b[vault::V_EXECUTION..vault::V_EXECUTION + 32] != execution[..]
        || b[vault::V_FROZEN] != 0
    {
        return Err(other());
    }
    let (state, rest) = b[vault::V_STATE..vault::V_LAST_BATCH].split_first_chunk().ok_or_else(other)?;
    // A root's 32 bytes are a digest of 50 with zeros after them ([`wide`]).
    if rest.iter().any(|b| *b != 0) {
        return Err(other());
    }
    Ok((*state, u64::from_le_bytes(b[vault::V_SEQ..vault::V_SEQ + 8].try_into().unwrap())))
}

/// The independent starting point is the finalized vault at the manifest's
/// Solana RPC. A current node opening may be ahead of it. Never treat a
/// certified but unsettled batch as a payment receipt. Return the account,
/// its authenticated ledger slot and the finalized number of settlements, which where a proof is of several batches is less than that of batches.
pub(crate) fn finalized(m: &NetworkManifest, node: &str, key: &Root, execution: &[u8; 32]) -> Result<(Account, u64, u64), String> {
    let v = ask(&format!("{node}/light/account/{}", hex_of(key)), None)?;
    let bytes = unhex("parent account", text(&v, "account_hex")?)?;
    let mut rest = &bytes[..];
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("invalid parent account")?;
    let opening = unhex("parent opening", text(&v, "opening_hex")?)?;
    let opening = Opening::from_bytes(&opening).ok_or("invalid parent opening")?;
    let root = opening.root(key, &account).ok_or("invalid parent opening")?;
    let vault = solana_address::Address::new_from_array(m.vault_address()?);
    if v["key_hex"] != hex_of(key) {
        return Err("the node opened a different ledger account".into());
    }
    let rpc = HttpRpc::new(l1::rpc_url(m));
    let start = Instant::now();
    loop {
        let a = rpc.finalized_accounts(&[vault])?.pop().flatten().ok_or("no finalized vault")?;
        if a.owner != m.program_id()? || a.executable {
            return Err("the finalized vault is frozen or belongs to another proof network".into());
        }
        let (state, next) = settled_state(m, &a.data, execution)?;
        if state == dsig_solana_wire::ledger_run::bytes(&root) {
            return Ok((account, opening.slot(), next));
        }
        // Immediately after open, the node may already have the next
        // batch. Its sequence is only a hint to wait, never evidence.
        if start.elapsed() >= TO_SETTLE || !num(&v, "seq").is_ok_and(|seq| seq >= next) {
            return Err("the parent opening does not match the finalized vault. Wait for settlement and retry".into());
        }
        std::thread::sleep(Duration::from_secs(1));
    }
}

/// Only decode the ledger at this level of Kept::write. Descendants in
/// the reply are untrusted and may be arbitrarily deep. Open each named
/// child against the preceding authenticated account instead.
fn child_state(net: &Network, path: &[Root], above: &Account) -> Result<Ledger, String> {
    let account = above.as_vk().filter(|a| a.vk == net.code.digest() && a.floor.is_none()).ok_or("the parent account is not a ledger of this code")?;
    let v = net.told(path)?;
    if v["address"] != hex_of(path.last().ok_or("missing child")?)
        || v["instance"] != hex_of(&net.chain(path).instance())
        || v["code"] != hex_of(&net.code.tree)
        || v["commitment"] != hex::encode(account.commitment)
    {
        return Err("the node returned another child, proof tree or commitment".into());
    }
    let bytes = unhex("child state", text(&v, "state_hex")?)?;
    let mut r = BinReader::new(&bytes);
    let _ = r.u64().ok_or("missing batch count")?;
    r.slice(bytes.len())
        .and_then(Ledger::from_snapshot_bytes)
        .filter(|l| wide(&l.root()) == account.commitment)
        .ok_or_else(|| "the child state does not open under its parent".into())
}

pub(super) struct View {
    execution: String,
    path: String,
    of: StepChain,
    code: Code,
    ledger: Ledger,
}

impl View {
    fn local(at: &At) -> Result<(NetworkManifest, Vec<Root>), String> {
        if at.network.to_str().is_some_and(|p| p.starts_with("http://") || p.starts_with("https://")) {
            return Err("use a trusted local network.toml for ledger payments".into());
        }
        let m = NetworkManifest::load(&at.network)?;
        let path = path_of(&at.ledger)?;
        if at.ledger.split('/').any(str::is_empty) {
            return Err("--in needs a named child ledger".into());
        }
        Ok((m, path))
    }

    pub(super) fn load(at: &At) -> Result<Self, String> {
        let (m, path) = Self::local(at)?;
        Self::open(&m, at.node.as_deref().unwrap_or(&m.light_client_url), &path)
    }

    /// Export public trust settings from the same local proof setup as
    /// signing. Never put RPC credentials, a key or a node URL in this file.
    pub(super) fn pin(at: &At) -> Result<(), String> {
        let (m, path) = Self::local(at)?;
        let v = Self::open(&m, at.node.as_deref().unwrap_or(&m.light_client_url), &path)?;
        println!(
            "{}",
            json!({
                "kind": "solana-squared-ledger-pin-v1", "ledger": v.path,
                "vault": hex::encode(m.vault_address()?), "bridge": hex::encode(m.program_id()?),
                "parent": hex_of(&m.step_chain()?.instance()), "execution": v.execution,
                "tree": hex_of(&v.code.tree), "program": hex_of(&Code::program())
            })
        );
        Ok(())
    }

    pub(super) fn open(m: &NetworkManifest, node: &str, path: &[Root]) -> Result<Self, String> {
        shallow(path)?;
        let first = path.first().ok_or("--in needs a named child ledger")?;
        let (execution, tree) = proof_keys(m)?;
        let net = Network { node: node.trim_end_matches('/').to_owned(), of: m.step_chain()?, code: Code { tree } };
        let (top, _, _) = finalized(m, &net.node, first, &execution)?;
        let mut ledger = child_state(&net, &path[..1], &top)?;
        for i in 1..path.len() {
            ledger = child_state(&net, &path[..=i], ledger.get(&path[i]).ok_or("no such ledger in its parent")?)?;
        }
        Ok(Self { execution: hex::encode(execution), path: path.iter().map(hex_of).collect::<Vec<_>>().join("/"), of: net.chain(path), code: net.code, ledger })
    }

    fn replay(&self, act: &Act) -> Result<(), String> {
        let kept = Kept { ledger: self.ledger.clone(), ..Kept::default() };
        let n = Next::of(&self.of, &self.code, &kept, &[], std::slice::from_ref(act))?;
        n.batch.run().map_err(crate::book::why)?;
        if !n.claims().is_empty() {
            return Err("a payment must leave no claims".into());
        }
        Ok(())
    }
}

impl Transfer {
    fn sign(&self, v: &View, holder: &Holder, side: usize) -> Result<String, String> {
        if holder.account != self.keys[side] {
            return Err("the request names a different holder".into());
        }
        let (now, _) = participant(&v.ledger, &holder.account)?;
        if holder.due(now)? {
            return Err("run ledger open to change this account's key first".into());
        }
        Ok(word(holder, &v.of.instance(), self.tx, now, self.slot, self.moves[side])?.auth_hex)
    }

    fn act(&self, debit: &str, credit: &str) -> Act {
        let legs = [debit, credit]
            .into_iter()
            .enumerate()
            .map(|(i, auth)| Word { account: self.keys[i], new_commitment: PLAIN, lamports: self.moves[i], auth_hex: auth.to_owned(), signer_pubkey_hex: None })
            .collect();
        Act::Move { salt: self.salt, legs, exits: vec![], fee: self.fee }
    }

    fn summary(&self, v: &View, reference: &str) -> String {
        format!(
            "{reference}\nPay {} lamports to {} from {}\nFee {} lamports, total debit {} lamports\nLedger {}\nTransaction {}",
            self.moves[1],
            hex_of(&self.keys[1]),
            hex_of(&self.keys[0]),
            self.fee,
            self.moves[0].unsigned_abs(),
            v.path,
            hex_of(&self.tx)
        )
    }
}

impl View {
    pub(super) fn request(&self, key: &Path, payer: Root, lamports: u64, fee: u64, reference: String) -> Result<(), String> {
        let holder = Holder::load(key, &self.of.instance())?;
        let terms = Terms {
            kind: KIND.into(),
            execution: self.execution.clone(),
            ledger: self.path.clone(),
            instance: hex_of(&self.of.instance()),
            payer: hex_of(&payer),
            payee: hex_of(&holder.account),
            lamports: lamports.to_string(),
            fee: fee.to_string(),
            reference,
            payer_before: participant(&self.ledger, &payer)?.1.to_string(),
            payee_before: participant(&self.ledger, &holder.account)?.1.to_string(),
            slot: self.ledger.slot.to_string(),
            nonce: hex_of(&salt()?),
        };
        let t = transfer(&self.execution, &self.path, &self.of.instance(), &terms)?;
        t.pending(&self.ledger)?;
        let credit_hex = t.sign(self, &holder, 1)?;
        eprintln!("Credit signed. The payer can submit once they sign.\n{}", t.summary(self, &terms.reference));
        println!("{}", serde_json::to_string_pretty(&RequestFile { terms, credit_hex }).map_err(|e| e.to_string())?);
        Ok(())
    }

    pub(super) fn envelope(&self, request: &Path, payment: Option<&Path>) -> Result<(), String> {
        let file = read::<Document>(request)?.open(payment.map(read).transpose()?)?;
        file.check(&self.execution, &self.path, &self.of.instance(), &self.ledger)?;
        println!("{}", file.encode()?);
        Ok(())
    }

    pub(super) fn review(&self, file: &Path) -> Result<(), String> {
        let file = read::<Document>(file)?.open(None)?;
        let (t, settled) = file.check(&self.execution, &self.path, &self.of.instance(), &self.ledger)?;
        let state = if settled {
            "Settled through the parent vault"
        } else if file.answer.is_some() {
            "Both parties signed. Awaiting settlement"
        } else {
            "Verified request"
        };
        println!("{state}\n{}", t.summary(self, &file.request.terms.reference));
        Ok(())
    }

    pub(super) fn pay(&self, file: &Path, key: &Path, payee: Root, lamports: u64, reference: &str, max_fee: u64) -> Result<(), String> {
        let input: Document = read(file)?;
        let portable = matches!(input, Document::Envelope(_));
        let mut payment = input.open(None)?;
        if payment.answer.is_some() {
            return Err("this payment already contains an answer. Check it without signing again".into());
        }
        let (t, _) = payment.check(&self.execution, &self.path, &self.of.instance(), &self.ledger)?;
        let req = &payment.request;
        if payee != t.keys[1] || lamports != t.moves[1] as u64 || reference != req.terms.reference {
            return Err("the requested payee, amount or reference differs from your approval".into());
        }
        if t.fee > max_fee {
            return Err(format!("the requested fee of {} lamports exceeds --max-fee {max_fee}", t.fee));
        }
        let holder = Holder::load(key, &self.of.instance())?;
        let debit_hex = t.sign(self, &holder, 0)?;
        self.replay(&t.act(&debit_hex, &req.credit_hex))?;
        eprintln!("Authorized payment\n{}", t.summary(self, reference));
        let answer = Answer { transaction: hex_of(&t.tx), debit_hex };
        if portable {
            payment.answer = Some(answer);
            println!("{}", payment.encode()?);
        } else {
            println!("{}", serde_json::to_string_pretty(&answer).map_err(|e| e.to_string())?);
        }
        Ok(())
    }

    /// Accept submits an already co-signed transaction. Receipt instead
    /// checks it in finalized state, without contacting the operator.
    pub(super) fn finish(&self, request: Option<&Path>, payment: &Path, to: Option<&str>) -> Result<(), String> {
        let payment: Document = read(payment)?;
        let file = match request {
            Some(original) => read::<Document>(original)?.open(Some(payment))?,
            None => payment.open(None)?,
        };
        let answer = file.answer.as_ref().ok_or("missing payer's answer")?;
        let (t, settled) = file.check(&self.execution, &self.path, &self.of.instance(), &self.ledger)?;
        let req = &file.request;
        let summary = t.summary(self, &req.terms.reference);
        if let Some(url) = to {
            if settled {
                return Err("this payment has already settled".into());
            }
            let act = t.act(&answer.debit_hex, &req.credit_hex);
            self.replay(&act)?;
            ask(&format!("{}/act", url.trim_end_matches('/')), Some(&serde_json::to_value(act).map_err(|e| e.to_string())?))?;
            println!("Submitted. Check settlement with ledger receipt.\n{summary}");
        } else if !settled {
            return Err("payment not found in the finalized ledger".into());
        } else {
            println!("Settled through the parent vault\n{summary}");
        }
        Ok(())
    }
}

// Direct offers from the original two-command flow carry a raw Act. Accept
// only the form pay produces, and verify its debit before using a fresh key.
impl View {
    fn direct(&self, keys: [Root; 2], n: u64, salt: Root) -> Result<Transfer, String> {
        let before = [participant(&self.ledger, &keys[0])?.1, participant(&self.ledger, &keys[1])?.1];
        let t = Transfer::new(keys, before, amounts(n, 0)?, self.ledger.slot, salt, 0)?;
        t.pending(&self.ledger)?;
        Ok(t)
    }

    pub(super) fn offer(&self, h: &Holder, payee: Root, n: u64) -> Result<Act, String> {
        let t = self.direct([h.account, payee], n, salt()?)?;
        Ok(t.act(&t.sign(self, h, 0)?, ""))
    }

    pub(super) fn cosign(&self, h: &Holder, a: &Act) -> Result<Act, String> {
        let Act::Move { salt, legs, .. } = a else { return Err("not a payment".into()) };
        let [from, to] = legs.as_slice() else { return Err("a payment needs exactly two accounts".into()) };
        if to.account != h.account || to.lamports <= 0 {
            return Err("a payment to somebody else".into());
        }
        let t = self.direct([from.account, h.account], to.lamports as u64, *salt)?;
        if *a != t.act(&from.auth_hex, "") {
            return Err("a direct payment needs one matching debit and credit, no fee or exits".into());
        }
        t.verify(&self.ledger, &self.of.instance(), 0, &from.auth_hex, false)?;
        let signed = t.act(&from.auth_hex, &t.sign(self, h, 1)?);
        self.replay(&signed)?;
        Ok(signed)
    }
}
