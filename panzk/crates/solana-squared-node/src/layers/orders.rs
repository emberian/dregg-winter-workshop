// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders from an Ethereum chain (`dsig_solana_wire::vault_order`, Lean `PanZk.Zkvm.SolanaSquaredBook.OrderFill`, `SolanaLift.Vault.OrderFill`).
//!
//! The terms, the deposit that fills them and the record are the vault program's, on this network's L1. There is no Ethereum chain here: of the escrow there
//! (Lean `Dreggference.Evm.OrderEscrow`) this makes the two calls that a maker and a solver would send, and sends them to nobody.

use std::time::Instant;

use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use dsig_solana_wire::bridge_vault::DEPOSIT_SEED;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{EXPIRE, EXPIRED, FILL, INVOICE, Invoice, MAGIC, Order, Outcome, TERMS, scope};
use panzk_zkvm::solana_squared::solana_key;
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction};

use super::{Desk, MOST, fresh_name, hex32, lock};
use crate::book::dec;
use crate::cli::fresh_secret;
use crate::l1::{L1Adapter as _, L1Rpc as _};

/// The selectors of the escrow's `fund()` and `settle()` (Lean `OrderEscrow.Sel`).
const FUND: [u8; 4] = [0xb6, 0x0d, 0x42, 0x88];
const SETTLE: [u8; 4] = [0x11, 0xda, 0x60, 0xb4];
const CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);

#[derive(Clone)]
pub(super) struct Kept {
    terms: [u8; TERMS],
    invoice: [u8; INVOICE],
    /// Whom the escrow pays on the other chain, and whose lamports these are here.
    payee: [u8; 20],
    to: [u8; 32],
    wei: u128,
    log: Vec<Value>,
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
        let (lamports, seconds) = (asked["lamports"].as_u64().unwrap_or(50_000_000).clamp(1_000_000, 1_000_000_000), asked["seconds"].as_u64().unwrap_or(600).clamp(3, 86_400));
        let (id, to, h) = (fresh_name()?, fresh_secret()?, HostKeccak256);
        let here = scope(&h, &self.l1.program_id, &self.genesis()?, &self.l1.vault_address);
        let invoice = Invoice { scope: here, amount: lamports, to: solana_key(&to), back: self.me };
        let pin = invoice.pin(&h);
        let wei = u128::from(lamports) * 50_000_000;
        let mut bus = [0; 48];
        bus[..32].copy_from_slice(&fresh_secret()?);
        let terms = Terms {
            // Of the escrow on the other chain, which these terms are the only ones to name.
            origin_chain_scope: h.keccak256(b"solana-squared.layers/no-ethereum-chain"),
            target_chain_scope: here, origin_nullifier: fresh_secret()?, sell_asset: [0; 32], sell_amount: wei, buy_asset: [0; 32], min_buy_amount: u128::from(lamports),
            receive_precommit: pin, owner_root: fresh_secret()?, target_proceeds_cm: pin, expiry_timestamp: self.l1_time()? + seconds, drglink_bus_commit48: bus, nonce: fresh_secret()?,
        }
        .encode();
        Order::parse(&h, &terms, &here).ok_or("terms that the vault does not read")?;
        let payee = fresh_secret()?[..20].try_into().expect("20 bytes");
        let mut all = lock(&self.orders);
        while all.len() >= MOST {
            all.pop_first();
        }
        all.insert(id.clone(), Kept { terms, invoice: invoice.encode(), payee, to, wei, log: vec![] });
        drop(all);
        self.seen(&id)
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
        let arrived = self.ask(&format!("/light/account/{}", hex32(k.to)), None)?;
        let settle = outcome.map(|o| [&SETTLE[..], b"DRGXC/TERMS/v1", &k.terms, b"JSP2REV1/ACCOUNT/v1", &self.l1.program_id, &self.genesis().unwrap_or_default(), &at.to_bytes(), &o.encode()].concat());
        Ok(json!({
            "id": id, "intent": hex32(order.intent_id), "lamports": dec(u64::from_be_bytes(k.terms[184..192].try_into().expect("8 bytes"))), "wei": k.wei.to_string(),
            "to": hex32(k.to), "payee": hex::encode(k.payee), "expiry": dec(order.expiry), "now": dec(self.l1_time()?), "record_at": hex32(at.to_bytes()),
            "record": outcome.map(|o| json!({
                "kind": if o.kind == EXPIRED { "expired" } else { "filled" }, "at": dec(o.timestamp), "payer": hex32(o.payer), "payee": hex::encode(o.payee), "bytes": hex::encode(o.encode()),
            })),
            "arrived": arrived["lamports"],
            "fund_call": hex::encode([&FUND[..], b"DRGXC/TERMS/v1", &k.terms].concat()),
            "settle_call": settle.map(hex::encode),
            "log": k.log,
        }))
    }

    /// Have the vault program fill the order, or record that it expired. What it refuses is told as it says it.
    pub(super) fn close(&self, id: &str, what: &str) -> Result<Value, String> {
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
        if let Some(k) = lock(&self.orders).get_mut(id) {
            k.log.push(note);
        }
        self.seen(id)
    }
}
