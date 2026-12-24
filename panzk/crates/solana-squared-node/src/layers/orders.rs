// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders from an Ethereum chain (`dsig_solana_wire::vault_order`, Lean `PanZk.Zkvm.SolanaSquaredBook.OrderFill`, `SolanaLift.Vault.OrderFill`).
//!
//! The terms, the deposit that fills them and the record are the vault program's, on this network's L1. There is no Ethereum chain here: of the escrow there
//! (Lean `Dreggference.Evm.OrderEscrow`) this makes the two calls that a maker and a solver would send, and sends them to nobody. `evm-order-escrow` runs the escrow's
//! bytes on those very calls (`tests/layers.rs`), and it takes them.
//!
//! What an order asks for goes to an account that this process has the key of, and once a visitor could see it there the process has it back.

use std::time::{Duration, Instant};

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::DEPOSIT_SEED;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{Ask, EXPIRE, EXPIRED, FILL, INVOICE, Invoice, MAGIC, Order, Outcome, TERMS, escrow, scope};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::evidence::{self, message};
use panzk_zkvm::solana_squared::solana_key;
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction};

use super::{Desk, MOST, fresh, fresh_name, hex32, lock};
use crate::book::dec;
use crate::cli::fresh_secret;
use crate::l1::{L1Adapter as _, L1Rpc as _};
use crate::wire::MempoolAction;

/// What a visitor may ask for: lamports, and seconds to fill it in.
const ASKS: std::ops::RangeInclusive<u64> = 1_000_000..=100_000_000;
const WAITS: std::ops::RangeInclusive<u64> = 3..=86_400;
/// How long a filled order's lamports are left where the visitor can look at them, and how long the message that takes them back has.
const SHOWN: Duration = Duration::from_secs(30);
const AGAIN: Duration = Duration::from_secs(60);
const CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);

#[derive(Clone)]
pub(super) struct Kept {
    terms: [u8; TERMS],
    invoice: [u8; INVOICE],
    /// Whom the escrow pays on the other chain, and whose lamports these are here.
    payee: [u8; 20],
    to: [u8; 32],
    /// The maker, who alone can send the escrow this order and has the ether back if it expires.
    maker: [u8; 20],
    wei: u128,
    /// What arrived, from when it did.
    arrived: Option<u64>,
    log: Vec<Value>,
}

/// A filled order's account, until its lamports are back.
pub(super) struct Out {
    id: String,
    next: Instant,
    /// Whether the lamports were seen there: an account with none before that is one whose deposit is still on its way.
    had: bool,
}

impl Desk {
    /// The cluster's name in an order's terms: its genesis hash, and on a local one, which says none, the vault's own namespace.
    fn genesis(&self) -> Result<[u8; 32], String> {
        match self.l1.rpc.call("getGenesisHash", json!([])) {
            Ok(v) => Ok(v.as_str().and_then(|s| s.parse::<Pubkey>().ok()).ok_or("a genesis hash")?.to_bytes()),
            Err(_) => self.m.namespace(),
        }
    }

    fn l1_time(&self) -> Result<u64, String> {
        let a = self.l1.rpc.accounts(&[CLOCK])?.remove(0).ok_or("L1 has no clock")?;
        let t = a.data.get(32..40).and_then(|b| b.try_into().ok()).map(i64::from_le_bytes);
        t.and_then(|t| u64::try_from(t).ok()).ok_or("L1's clock".into())
    }

    /// Terms as a maker would lock ether under: lamports for a new account of the network, within `seconds`.
    pub(super) fn order(&self, asked: &Value) -> Result<Value, String> {
        let (lamports, seconds) = (asked["lamports"].as_u64().unwrap_or(50_000_000), asked["seconds"].as_u64().unwrap_or(600));
        if !ASKS.contains(&lamports) || !WAITS.contains(&seconds) {
            return Err("an order here asks for 0.001 to 0.1 SOL, within 3 seconds to a day".into());
        }
        let (id, h) = (fresh_name()?, HostKeccak256);
        let to = self.holder(&id).verifying_key().to_bytes();
        let here = scope(&h, &self.l1.program_id, &self.genesis()?, &self.l1.vault_address);
        let invoice = Invoice { scope: here, amount: lamports, to: solana_key(&to), back: self.me };
        let pin = invoice.pin(&h);
        let wei = u128::from(lamports) * 50_000_000;
        let address = || Ok::<[u8; 20], String>(fresh_secret()?[..20].try_into().expect("20 bytes"));
        let (maker, payee) = (address()?, address()?);
        let mut bus = [0; 48];
        bus[..32].copy_from_slice(&fresh_secret()?);
        // Of the escrow on the other chain, which these terms are the only ones to name.
        let origin = h.keccak256(b"solana-squared.layers/no-ethereum-chain");
        let terms = Ask { origin, nullifier: fresh_secret()?, wei, maker, expiry: self.l1_time()? + seconds, bus, nonce: fresh_secret()? }.terms(&h, &invoice);
        Order::parse(&h, &terms, &here).ok_or("terms that the vault does not read")?;
        let mut all = lock(&self.orders);
        while all.len() >= MOST {
            all.pop_first();
        }
        all.insert(id.clone(), Kept { terms, invoice: invoice.encode(), payee, to, maker, wei, arrived: None, log: vec![] });
        drop(all);
        self.seen(&id)
    }

    /// The key of the account that an order's lamports go to.
    fn holder(&self, id: &str) -> SigningKey {
        SigningKey::from_bytes(digest50_framed(b"solana-squared.order/v1", &[&self.key.to_bytes(), id.as_bytes()])[..32].try_into().expect("32 bytes"))
    }

    /// Take back what filled orders deposited, for as long as the process runs.
    pub(super) fn take_back(&self) {
        loop {
            std::thread::sleep(Duration::from_secs(1));
            let due: Vec<String> = lock(&self.out).iter().filter(|o| o.next <= Instant::now()).map(|o| o.id.clone()).collect();
            for id in due {
                let has = self.back(&id);
                let mut out = lock(&self.out);
                let Some(o) = out.iter_mut().find(|o| o.id == id) else { continue };
                o.next = Instant::now() + AGAIN;
                match has {
                    Ok(0) if o.had => out.retain(|o| o.id != id),
                    Ok(n) => o.had |= n > 0,
                    Err(e) => eprintln!("the lamports of order {id}: {e}"),
                }
            }
        }
    }

    /// What the account of an order has, for which the message that takes it back is sent. The key here pays the fee, so the account is left with nothing.
    fn back(&self, id: &str) -> Result<u64, String> {
        let holder = self.holder(id);
        let from = holder.verifying_key().to_bytes();
        let has = self.lamports(&from)?;
        if has == 0 {
            return Ok(0);
        }
        if let Some(k) = lock(&self.orders).get_mut(id) {
            k.arrived = Some(has);
        }
        let data = [&2u32.to_le_bytes()[..], &has.to_le_bytes()].concat();
        let all = evidence::Instruction { program: SYSTEM.to_bytes(), accounts: vec![(from, true, true), (self.me, true, true)], data };
        let m = message(&self.chain, fresh()?, &self.me, &[all]);
        let signatures_hex = [&self.key, &holder].map(|k| hex::encode(k.sign(&m).to_bytes())).to_vec();
        self.submit(&MempoolAction::Message { message_hex: hex::encode(m), signatures_hex })?;
        Ok(has)
    }

    fn kept(&self, id: &str) -> Result<Kept, String> {
        lock(&self.orders).get(id).cloned().ok_or("no such order: make another".into())
    }

    fn parsed<'a>(&self, k: &'a Kept) -> Result<Order<'a>, String> {
        let here: [u8; 32] = k.terms[32..64].try_into().expect("32 bytes");
        Order::parse(&HostKeccak256, &k.terms, &here).ok_or("not an order".into())
    }

    fn record_of(&self, order: &Order<'_>) -> Pubkey {
        Pubkey::find_program_address(&[MAGIC, &order.intent_id], &Pubkey::new_from_array(self.l1.program_id)).0
    }

    /// The order, its one record on L1 as the program left it, and what the escrow's calls would be.
    pub(super) fn seen(&self, id: &str) -> Result<Value, String> {
        let k = self.kept(id)?;
        let order = self.parsed(&k)?;
        let at = self.record_of(&order);
        let there = self.l1.rpc.accounts(&[at])?.remove(0).filter(|a| a.owner == self.l1.program_id);
        let outcome = there.as_ref().and_then(|a| Outcome::decode(&order, &a.data));
        let has = self.lamports(&k.to)?;
        let arrived = if has > 0 { Some(has) } else { k.arrived };
        let settle = match outcome {
            Some(o) => Some(escrow::settle(&k.terms, &self.l1.program_id, &self.genesis()?, &at.to_bytes(), &o)),
            None => None,
        };
        Ok(json!({
            "id": id, "intent": hex32(order.intent_id), "lamports": dec(u64::from_be_bytes(k.terms[184..192].try_into().expect("8 bytes"))), "wei": k.wei.to_string(),
            "to": hex32(k.to), "payee": hex::encode(k.payee), "maker": hex::encode(k.maker), "expiry": dec(order.expiry), "now": dec(self.l1_time()?), "record_at": hex32(at.to_bytes()),
            "record": outcome.map(|o| json!({
                "kind": if o.kind == EXPIRED { "expired" } else { "filled" }, "at": dec(o.timestamp), "payer": hex32(o.payer), "payee": hex::encode(o.payee), "bytes": hex::encode(o.encode()),
            })),
            "arrived": arrived.map(dec),
            "fund_call": hex::encode(escrow::fund(&k.terms)),
            "settle_call": settle.map(hex::encode),
            "log": k.log,
        }))
    }

    /// Have the vault program fill the order, or record that it expired. What it refuses is told as it says it.
    pub(super) fn close(&self, id: &str, what: &str) -> Result<Value, String> {
        self.provided()?;
        let (k, begun) = (self.kept(id)?, Instant::now());
        let order = self.parsed(&k)?;
        let (program, me, vault, record) = (Pubkey::new_from_array(self.l1.program_id), Pubkey::new_from_array(self.me), Pubkey::new_from_array(self.l1.vault_address), self.record_of(&order));
        let genesis = self.genesis()?;
        let said = {
            let _one = lock(&self.sends);
            let ix = match what {
                "fill" => {
                    let entry = self.l1.observe_vault()?.deposits_total_count;
                    let deposit = Pubkey::find_program_address(&[DEPOSIT_SEED, &self.l1.vault_address, &entry.to_le_bytes()], &program).0;
                    Instruction {
                        program_id: program,
                        accounts: vec![AccountMeta::new(me, true), AccountMeta::new(vault, false), AccountMeta::new(deposit, false), AccountMeta::new_readonly(SYSTEM, false), AccountMeta::new(record, false)],
                        data: [&[FILL], &genesis[..], &k.terms, &k.invoice, &k.payee].concat(),
                    }
                }
                "expire" => Instruction {
                    program_id: program,
                    accounts: vec![AccountMeta::new(me, true), AccountMeta::new_readonly(vault, false), AccountMeta::new_readonly(SYSTEM, false), AccountMeta::new(record, false)],
                    data: [&[EXPIRE], &genesis[..], &k.terms].concat(),
                },
                _ => return Err("no such thing here".into()),
            };
            self.on_l1(&[ix], &[])
        };
        let note = match said {
            Ok(units) => json!({ "what": what, "units": dec(units), "ms": dec(begun.elapsed().as_millis() as u64) }),
            Err(e) => json!({ "what": what, "refused": e, "ms": dec(begun.elapsed().as_millis() as u64) }),
        };
        if what == "fill" && note["refused"].is_null() {
            lock(&self.out).push(Out { id: id.into(), next: Instant::now() + SHOWN, had: false });
        }
        if let Some(k) = lock(&self.orders).get_mut(id) {
            k.log.push(note);
        }
        self.seen(id)
    }
}
