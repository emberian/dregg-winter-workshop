// SPDX-License-Identifier: AGPL-3.0-or-later
//! A request is already the payee's signed credit. The answer contains only
//! the matching debit signature. Neither file supplies an action or a URL.
//! Both users derive the same two-leg transaction from the terms.

use super::*;
use crate::l1::{self, HttpRpc, L1Rpc};
use crate::wire::BinReader;
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::{bridge_vault as vault, ledger_run::update_of};
use panzk_zkvm::solana_squared::step::{LIMIT, Signature, settle::Opening, sig_ok};

const KIND: &str = "solana-squared-ledger-request-v1";

// This order, compact JSON and decimal strings are the v1 salt preimage.
// Even though a step transaction names its participants and exits, it
// doesn't itself commit to the fee, reference or how much each side gets.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Terms {
    kind: String,
    execution: String,
    ledger: String,
    instance: String,
    payer: String,
    payee: String,
    lamports: String,
    fee: String,
    reference: String,
    payer_before: String,
    payee_before: String,
    slot: String,
    nonce: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RequestFile {
    terms: Terms,
    credit_hex: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Answer {
    transaction: String,
    debit_hex: String,
}

pub(super) fn read<T: serde::de::DeserializeOwned>(file: &Path) -> Result<T, String> {
    use std::io::Read as _;
    let mut b = Vec::new();
    std::fs::File::open(file).and_then(|f| f.take(65537).read_to_end(&mut b)).map_err(|e| format!("{}: {e}", file.display()))?;
    if b.len() > 65536 {
        return Err("a ledger payment file exceeds 64 KiB".into());
    }
    serde_json::from_slice(&b).map_err(|e| format!("{}: {e}", file.display()))
}

fn decimal(s: &str) -> Result<u64, String> {
    s.parse::<u64>().ok().filter(|n| n.to_string() == s).ok_or_else(|| "expected an unsigned decimal amount or slot".into())
}

fn address(s: &str) -> Result<Root, String> {
    let k = key_of(&decode_hex_exact("ledger payment address", s)?);
    if hex_of(&k) != s {
        return Err("expected a canonical hex address".into());
    }
    Ok(k)
}

fn reference(s: &str) -> Result<(), String> {
    if !(1..=80).contains(&s.len()) || s.trim() != s || !s.bytes().all(|b| (b' '..=b'~').contains(&b)) {
        return Err("use a reference of 1 to 80 printable ASCII characters without outer spaces".into());
    }
    Ok(())
}

fn amounts(lamports: u64, fee: u64) -> Result<[i64; 2], String> {
    let total = lamports
        .checked_add(fee)
        .filter(|n| *n < LIMIT && lamports != 0)
        .ok_or("the payment must be positive and the debit including the fee must fit the ledger")?;
    Ok([-(total as i64), lamports as i64])
}

/// The independent starting point is the finalized vault at the manifest's
/// Solana RPC. A current node opening may be ahead of it. Never treat a
/// certified but unsettled batch as a payment receipt.
fn parent(m: &NetworkManifest, node: &str, key: &Root, execution: &[u8; 32]) -> Result<Account, String> {
    let v = ask(&format!("{node}/light/account/{}", hex_of(key)), None)?;
    let bytes = unhex("parent account", text(&v, "account_hex")?)?;
    let mut rest = &bytes[..];
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("invalid parent account")?;
    let opening = unhex("parent opening", text(&v, "opening_hex")?)?;
    let root = Opening::from_bytes(&opening).and_then(|p| p.root(key, &account)).ok_or("invalid parent opening")?;
    let vault = solana_address::Address::new_from_array(m.vault_address()?);
    if v["key_hex"] != hex_of(key) {
        return Err("the node opened a different ledger account".into());
    }
    let rpc = HttpRpc::new(l1::rpc_url(m));
    let start = Instant::now();
    loop {
        let a = rpc.finalized_accounts(&[vault])?.pop().flatten().ok_or("no finalized vault")?;
        let b = &a.data;
        if a.owner != m.program_id()?
            || a.executable
            || b.len() != vault::VAULT_SPACE
            || !b.starts_with(vault::VAULT_SEED)
            || b[vault::V_EXECUTION..vault::V_EXECUTION + 32] != execution[..]
            || b[vault::V_FROZEN] != 0
        {
            return Err("the finalized vault is frozen or belongs to another proof network".into());
        }
        if b[vault::V_STATE..vault::V_LAST_BATCH] == wide(&root) {
            return Ok(account);
        }
        // Immediately after open, the node may already have the next
        // batch. Its sequence is only a hint to wait, never evidence.
        let next = u64::from_le_bytes(b[vault::V_SEQ..vault::V_SEQ + 8].try_into().unwrap());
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
    pub(super) fn load(at: &At) -> Result<Self, String> {
        if at.network.to_str().is_some_and(|p| p.starts_with("http://") || p.starts_with("https://")) {
            return Err("use a trusted local network.toml for ledger payments".into());
        }
        let m = NetworkManifest::load(&at.network)?;
        let path = path_of(&at.ledger)?;
        if at.ledger.split('/').any(str::is_empty) {
            return Err("--in needs a named child ledger".into());
        }
        Self::open(&m, at.node.as_deref().unwrap_or(&m.light_client_url), &path)
    }

    pub(super) fn open(m: &NetworkManifest, node: &str, path: &[Root]) -> Result<Self, String> {
        shallow(path)?;
        let first = path.first().ok_or("--in needs a named child ledger")?;
        if m.custody.is_some() || !m.execution.program_calls() || !crate::core::has_roots(crate::config::profile_named(&m.profile)?) {
            return Err("a child payment needs a recursive proof network with a root and tree".into());
        }
        let execution = l1::execution_name(m)?;
        let tree = crate::core::tree_keys()?.digest();
        let expected = [l1::sealed_key_digest(&crate::core::vault_key(m)?[0]), l1::sealed_key_digest(&crate::core::root_key()?[0])];
        if m.execution.tree()? != Some(tree) || m.execution.keys()? != expected {
            return Err("the network uses different child proof keys".into());
        }
        let net = Network { node: node.trim_end_matches('/').to_owned(), of: m.step_chain()?, code: Code { tree } };
        let top = parent(m, &net.node, first, &execution)?;
        let mut ledger = child_state(&net, &path[..1], &top)?;
        for i in 1..path.len() {
            ledger = child_state(&net, &path[..=i], ledger.get(&path[i]).ok_or("no such ledger in its parent")?)?;
        }
        Ok(Self { execution: hex::encode(execution), path: path.iter().map(hex_of).collect::<Vec<_>>().join("/"), of: net.chain(path), code: net.code, ledger })
    }

    fn participant(&self, k: &Root) -> Result<(&VkAccount, u64), String> {
        let a = self.ledger.get(k).ok_or("open both accounts in this child first")?;
        let v = a.as_vk().filter(|v| v.floor.is_none() && v.commitment == wide(&PLAIN)).ok_or("a payment needs two plain key accounts")?;
        Ok((v, u64::try_from(net(&a.holds(), NATIVE)).map_err(|_| "invalid balance")?))
    }

    fn transfer(&self, terms: &Terms) -> Result<Transfer, String> {
        if terms.kind != KIND || terms.execution != self.execution || terms.ledger != self.path || terms.instance != hex_of(&self.of.instance()) {
            return Err("request for another child ledger or proof network".into());
        }
        reference(&terms.reference)?;
        address(&terms.nonce)?;
        let keys = [address(&terms.payer)?, address(&terms.payee)?];
        let fee = decimal(&terms.fee)?;
        let moves = amounts(decimal(&terms.lamports)?, fee)?;
        let before = [decimal(&terms.payer_before)?, decimal(&terms.payee_before)?];
        let slot = decimal(&terms.slot)?;
        let encoded = serde_json::to_vec(terms).map_err(|e| e.to_string())?;
        let hash = digest50_framed(KIND.as_bytes(), &[&encoded]);
        let salt = key_of(hash.first_chunk().expect("32 bytes"));
        Transfer::new(keys, before, moves, slot, salt, fee)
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

struct Transfer {
    keys: [Root; 2],
    before: [u64; 2],
    moves: [i64; 2],
    slot: u64,
    salt: Root,
    tx: Root,
    fee: u64,
}

impl Transfer {
    fn new(keys: [Root; 2], before: [u64; 2], moves: [i64; 2], slot: u64, salt: Root, fee: u64) -> Result<Self, String> {
        if keys[0] == keys[1] || before[0] >= LIMIT || before[0] < moves[0].unsigned_abs() || before[1].checked_add_signed(moves[1]).is_none_or(|n| n >= LIMIT)
        {
            return Err("use distinct accounts with sufficient funds and room for the payment".into());
        }
        let tx = tx_of(&salt, &[], keys.into_iter());
        Ok(Self { keys, before, moves, slot, salt, tx, fee })
    }

    fn pending(&self, v: &View) -> Result<(), String> {
        if v.ledger.is_done(&self.tx) {
            return Err("this payment has already settled".into());
        }
        if v.ledger.slot != self.slot
            || v.ledger.fees.checked_add(self.fee).is_none_or(|n| n >= LIMIT)
            || [v.participant(&self.keys[0])?.1, v.participant(&self.keys[1])?.1] != self.before
        {
            return Err("the ledger moved since this request. Ask for a fresh request".into());
        }
        Ok(())
    }

    fn sign(&self, v: &View, holder: &Holder, side: usize) -> Result<String, String> {
        if holder.account != self.keys[side] {
            return Err("the request names a different holder".into());
        }
        let (now, _) = v.participant(&holder.account)?;
        if holder.due(now)? {
            return Err("run ledger open to change this account's key first".into());
        }
        Ok(word(holder, &v.of.instance(), self.tx, now, self.slot, self.moves[side])?.auth_hex)
    }

    fn verify(&self, v: &View, side: usize, auth: &str, settled: bool) -> Result<(), String> {
        let (now, balance) = v.participant(&self.keys[side])?;
        let signature = Signature::from_bytes(&unhex("payment signature", auth)?).ok_or("invalid payment signature")?;
        let nonce = signature.nonce;
        if settled {
            if nonce.checked_add(1) != Some(now.nonce) || self.before[side].checked_add_signed(self.moves[side]) != Some(balance) {
                return Err("cannot confirm the exact payment effects. An account has a different balance or nonce".into());
            }
        } else if nonce.checked_sub(now.nonce).and_then(|skip| update_of(now.nonce, skip)) != Some(nonce) {
            return Err("the signature is for a stale or unavailable nonce".into());
        }
        let vk = narrow(&now.vk).ok_or("invalid verification key")?;
        let leg = Claim::Leg {
            tx: self.tx,
            key: self.keys[side],
            commitment: PLAIN,
            moves: Moves::lamports(self.moves[side]),
            before: PLAIN,
            vk,
            nonce,
            slot: self.slot,
        };
        if !sig_ok(&vk, nonce, &leg.digest(&v.of.instance()).ok_or("invalid payment leg")?, &signature) {
            return Err("the signature does not authorize this payment".into());
        }
        Ok(())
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
            payer_before: self.participant(&payer)?.1.to_string(),
            payee_before: self.participant(&holder.account)?.1.to_string(),
            slot: self.ledger.slot.to_string(),
            nonce: hex_of(&salt()?),
        };
        let t = self.transfer(&terms)?;
        t.pending(self)?;
        let credit_hex = t.sign(self, &holder, 1)?;
        eprintln!("Credit signed. The payer can submit once they sign.\n{}", t.summary(self, &terms.reference));
        println!("{}", serde_json::to_string_pretty(&RequestFile { terms, credit_hex }).map_err(|e| e.to_string())?);
        Ok(())
    }

    fn checked(&self, file: &Path, settled: bool) -> Result<(RequestFile, Transfer), String> {
        let request: RequestFile = read(file)?;
        let t = self.transfer(&request.terms)?;
        if settled {
            if !self.ledger.is_done(&t.tx) {
                return Err("payment not found in the finalized ledger".into());
            }
        } else {
            t.pending(self)?;
        }
        t.verify(self, 1, &request.credit_hex, settled)?;
        Ok((request, t))
    }

    pub(super) fn review(&self, file: &Path) -> Result<(), String> {
        let (req, t) = self.checked(file, false)?;
        println!("Verified request\n{}", t.summary(self, &req.terms.reference));
        Ok(())
    }

    pub(super) fn pay(&self, file: &Path, key: &Path, payee: Root, lamports: u64, reference: &str, max_fee: u64) -> Result<(), String> {
        let (req, t) = self.checked(file, false)?;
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
        println!("{}", serde_json::to_string_pretty(&Answer { transaction: hex_of(&t.tx), debit_hex }).map_err(|e| e.to_string())?);
        Ok(())
    }

    /// Accept submits an already co-signed transaction. Receipt instead
    /// checks it in finalized state, without contacting the operator.
    pub(super) fn finish(&self, request: &Path, payment: &Path, to: Option<&str>) -> Result<(), String> {
        let (req, t) = self.checked(request, to.is_none())?;
        let answer: Answer = read(payment)?;
        if answer.transaction != hex_of(&t.tx) {
            return Err("this answer is for another request".into());
        }
        t.verify(self, 0, &answer.debit_hex, to.is_none())?;
        let summary = t.summary(self, &req.terms.reference);
        if let Some(url) = to {
            let act = t.act(&answer.debit_hex, &req.credit_hex);
            self.replay(&act)?;
            ask(&format!("{}/act", url.trim_end_matches('/')), Some(&serde_json::to_value(act).map_err(|e| e.to_string())?))?;
            println!("Submitted. Check settlement with ledger receipt.\n{summary}");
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
        let before = [self.participant(&keys[0])?.1, self.participant(&keys[1])?.1];
        let t = Transfer::new(keys, before, amounts(n, 0)?, self.ledger.slot, salt, 0)?;
        t.pending(self)?;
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
        t.verify(self, 0, &from.auth_hex, false)?;
        let signed = t.act(&from.auth_hex, &t.sign(self, h, 1)?);
        self.replay(&signed)?;
        Ok(signed)
    }
}
