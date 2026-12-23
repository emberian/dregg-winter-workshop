//! Loopback-only signed settlement capture on a freshly launched Agave. The
//! orders are of a SolanaSquared vault that the genesis has open and empty.
//! NDJSON messages connect to an independent origin controller. --fixture
//! replaces that controller with unfunded terms for validator-only checks.
use base64::{engine::general_purpose::STANDARD, Engine};
use checkpoint_relay::{bank, delta::pda};
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use dsig_solana_wire::{
    bridge_vault::{DEPOSIT_SEED, VAULT_SEED, VAULT_SPACE},
    keccak::{HostKeccak256 as H, Keccak256Oracle},
    vault_order::{self as order, Order, Outcome},
};
use ed25519_dalek::SigningKey;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, File},
    io::{self, BufRead, Read, Write},
    os::unix::fs::DirBuilderExt,
    path::Path,
    thread::sleep,
    time::{Duration, SystemTime, UNIX_EPOCH},
};
#[path = "bank_capture/rpc.rs"]
mod local;
#[path = "bank_capture/transaction.rs"]
mod transaction;
use bank::local::rpc;
use transaction::{submit, transfer, Call};

type Key = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SYSTEM: Key = [0; 32];
const AMOUNT: u64 = 13_000_000;

fn enc(k: Key) -> String {
    bs58::encode(k).into_string()
}
fn dec(s: &str) -> Result<Key> {
    Ok(bs58::decode(s)
        .into_vec()?
        .try_into()
        .map_err(|_| "bad key")?)
}
fn hash(s: &[u8]) -> Key {
    Sha256::digest(s).into()
}
fn buffer_key() -> Key {
    hash(b"local upgrade buffer")
}
/// The vault in the validator's genesis: open, with no deposit yet.
fn vault_key() -> Result<Key> {
    Ok(pda(bank::program(), &[VAULT_SEED, &[0; 32], &[0; 32]])?)
}
fn require(ok: bool, msg: &'static str) -> Result<()> {
    if !ok {
        return Err(msg.into());
    }
    Ok(())
}
fn read_hex<const N: usize>(v: &Value) -> Result<[u8; N]> {
    let mut out = [0; N];
    hex::decode_to_slice(v.as_str().ok_or("missing hex")?, &mut out)?;
    Ok(out)
}
fn write_json(path: &Path, data: &Value) -> Result<()> {
    fs::write(path, serde_json::to_vec_pretty(data)?)?;
    Ok(())
}
fn emit(data: Value) -> Result<()> {
    println!("{data}");
    io::stdout().flush()?;
    Ok(())
}
fn exchange(data: Value) -> Result<Value> {
    emit(data)?;
    let mut line = String::new();
    io::stdin().lock().take(4096).read_line(&mut line)?;
    require(line.ends_with('\n'), "expected complete reply")?;
    Ok(serde_json::from_str(&line)?)
}

struct Invoice {
    payer: Key,
    genesis: Key,
    vault: Key,
    scope: Key,
    pin: Key,
    wire: [u8; order::INVOICE],
}
impl Invoice {
    fn new(payer: Key, genesis: Key, vault: Key) -> Self {
        let scope = order::scope(&H, &bank::program(), &genesis, &vault);
        let mut to = [0; 50];
        to[..32].copy_from_slice(&hash(b"account"));
        let invoice = order::Invoice {
            scope,
            amount: AMOUNT,
            to,
            back: hash(b"holder"),
        };
        Self {
            payer,
            genesis,
            vault,
            scope,
            pin: invoice.pin(&H),
            wire: invoice.encode(),
        }
    }

    fn request(
        &self,
        name: &str,
        expiry: u64,
        fixture: bool,
        mut accounts: Vec<Key>,
    ) -> Result<(Value, Key, Call)> {
        let program = bank::program();
        let fill = name == "fill";
        let mut bus = [0; 48];
        bus[..32].copy_from_slice(&H.keccak256_slices(&[&program, &self.genesis, &self.scope]));
        bus[32..].copy_from_slice(&self.pin[..16]);
        let (terms, payee) = if fixture {
            (
                Terms {
                    origin_chain_scope: hash(b"unfunded"),
                    target_chain_scope: self.scope,
                    origin_nullifier: hash(name.as_bytes()),
                    sell_asset: [0; 32],
                    sell_amount: 1,
                    buy_asset: [0; 32],
                    min_buy_amount: AMOUNT.into(),
                    receive_precommit: self.pin,
                    owner_root: hash(b"test maker"),
                    target_proceeds_cm: self.pin,
                    expiry_timestamp: expiry,
                    drglink_bus_commit48: bus,
                    nonce: hash(name.as_bytes()),
                }
                .encode(),
                if fill { [1; 20] } else { [0; 20] },
            )
        } else {
            let reply = exchange(
                json!({"op":"prepare","name":name,"scope":hex::encode(self.scope),
                "pin":hex::encode(self.pin),"amount":AMOUNT,
                "expiry":expiry,"program":hex::encode(program),"genesis":hex::encode(self.genesis),
                "payer":hex::encode(self.payer)}),
            )?;
            (read_hex(&reply["terms"])?, read_hex(&reply["payee"])?)
        };
        let order = Order::parse(&H, &terms, &self.scope).ok_or("bad order")?;
        require(
            order.expiry == expiry && (payee != [0; 20]) == fill && terms[296..344] == bus,
            "wrong payment terms",
        )?;
        order
            .deposit(&H, &self.wire)
            .ok_or("wrong invoice")?;
        let marker = pda(program, &[order::MAGIC, &order.intent_id])?;
        let pin = H.keccak256_slices(&[&program, &self.genesis, &marker]);
        if !fixture {
            let confirmed = exchange(
                json!({"op":"marker","name":name,"marker":hex::encode(marker),
                "pin":hex::encode(pin),"intent":hex::encode(order.intent_id)}),
            )?;
            require(read_hex::<32>(&confirmed["pin"])? == pin, "funding pin")?;
        }
        let mut data = vec![if fill { order::FILL } else { order::EXPIRE }];
        data.extend(self.genesis);
        data.extend(terms);
        if fill {
            data.extend(&self.wire);
            data.extend(payee);
        }
        accounts.extend([SYSTEM, marker]);
        let policy = json!({"terms":hex::encode(terms),"pin":hex::encode(pin),"vault":hex::encode(self.vault),
            "genesis":hex::encode(self.genesis),"payer":hex::encode(self.payer),
            "payee":hex::encode(payee)});
        Ok((policy, marker, Call(program, accounts, data)))
    }

    fn record(&self, p: &Value, marker: Key, fill: bool) -> Result<String> {
        let reply = rpc(
            "getAccountInfo",
            json!([enc(marker),{"commitment":"finalized","encoding":"base64"}]),
        )?;
        let account = &reply["value"];
        require(
            account["owner"] == enc(bank::program())
                && account["executable"] == false
                && account["data"][1] == "base64",
            "wrong marker account",
        )?;
        let data = STANDARD.decode(account["data"][0].as_str().ok_or("missing marker")?)?;
        let terms = read_hex::<376>(&p["terms"])?;
        let order = Order::parse(&H, &terms, &self.scope).ok_or("bad terms")?;
        let outcome = Outcome::decode(&order, &data).ok_or("invalid marker")?;
        require(
            outcome.payer == self.payer
                && outcome.payee == read_hex::<20>(&p["payee"])?
                && (outcome.kind == order::FILLED) == fill,
            "unexpected outcome",
        )?;
        Ok(hex::encode(
            [bank::program().as_slice(), &self.genesis, &marker, &data].concat(),
        ))
    }
}

fn exercise(
    dir: &Path,
    sk: &SigningKey,
    fixture: bool,
    upgrade: bool,
    code: bool,
) -> Result<Value> {
    let payer = sk.verifying_key().to_bytes();
    let program = bank::program();
    let genesis = dec(rpc("getGenesisHash", json!([]))?
        .as_str()
        .ok_or("genesis")?)?;
    let vault = vault_key()?;
    let record = pda(program, &[DEPOSIT_SEED, &vault, &[0; 8]])?;
    let invoice = Invoice::new(payer, genesis, vault);
    let ranks = rpc("getVatActiveSetRankMap", json!([0]))?;
    write_json(&dir.join("ranks.json"), &ranks["value"])?;
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    let (mut fill, marker, call) =
        invoice.request("fill", now + 600, fixture, vec![payer, vault, record])?;
    let programs = [SYSTEM, program];
    submit(
        sk,
        &[marker],
        &[SYSTEM],
        &[&transfer(payer, marker, 1_500_000)],
        false,
    )?;
    let rollback = submit(
        sk,
        &[vault, record, marker],
        &programs,
        &[&call, &transfer(payer, marker, u64::MAX)],
        true,
    )?;
    let paid = submit(sk, &[vault, record, marker], &programs, &[&call], false)?;
    sleep(Duration::from_millis(1300));
    let credit = |markers: &[Key], bind_code: bool| -> Result<u64> {
        let mut accounts = markers.to_vec();
        if bind_code {
            accounts.extend([program, bank::program_data()?]);
        }
        let transfers: Vec<_> = accounts.iter().map(|&to| transfer(payer, to, 1)).collect();
        submit(
            sk,
            &accounts,
            &[SYSTEM],
            &transfers.iter().collect::<Vec<_>>(),
            false,
        )
    };
    let touched = credit(&[marker], code)?;
    let (mut expire, m1, first) = invoice.request("expire", now - 60, fixture, vec![payer, vault])?;
    let (mut second, m2, next) = invoice.request("second", now - 60, fixture, vec![payer, vault])?;
    let mut slot = submit(
        sk,
        &[m1, m2],
        &[SYSTEM, program, vault],
        &[&first, &next],
        false,
    )?;
    if code {
        slot = credit(&[m1, m2], true)?;
        expire["reobserved"] = json!(true);
        second["reobserved"] = json!(true);
    }
    let mut cases = json!({"rollback":rollback});
    if upgrade {
        let pd = bank::program_data()?;
        let rent = dec("SysvarRent111111111111111111111111111111111")?;
        let loader = bank::loader();
        let ix = Call(
            loader,
            vec![pd, program, buffer_key(), payer, rent, bank::clock(), payer],
            vec![3, 0, 0, 0, 1],
        );
        let changed = submit(
            sk,
            &[pd, program, buffer_key()],
            &[loader, rent, bank::clock()],
            &[&ix],
            false,
        )?;
        cases["upgrade"] = json!(changed);
    }
    let last = if upgrade {
        credit(&[marker], false)?
    } else {
        slot
    };
    for _ in 0..180 {
        if rpc("getSlot", json!([{"commitment":"finalized"}]))?
            .as_u64()
            .ok_or("slot")?
            >= last + 2
        {
            fill["record"] = json!(invoice.record(&fill, marker, true)?);
            expire["record"] = json!(invoice.record(&expire, m1, false)?);
            second["record"] = json!(invoice.record(&second, m2, false)?);
            fill["slot"] = json!(paid);
            expire["slot"] = json!(slot);
            second["slot"] = json!(slot);
            cases["fill"] = fill.clone();
            fill["slot"] = json!(touched);
            cases["credit"] = fill.clone();
            cases["expire"] = expire;
            cases["second"] = second;
            if upgrade {
                fill["slot"] = json!(last);
                cases["after"] = fill;
            }
            write_json(&dir.join("policy.json"), &cases)?;
            return Ok(
                json!({"op":"captured","fill":paid,"credit":touched,"expire":slot,"last":last}),
            );
        }
        sleep(Duration::from_millis(200));
    }
    Err("root timeout".into())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let dir = Path::new(
        args.first()
            .ok_or("bank-capture DIR [--open-code|--upgrade] [--fixture]")?,
    );
    let has = |s: &str| args[1..].iter().any(|arg| arg == s);
    let (code, upgrade, fixture) = (has("--open-code"), has("--upgrade"), has("--fixture"));
    require(
        !(code && upgrade) && args.len() == 1 + usize::from(code || upgrade) + usize::from(fixture),
        "bad options",
    )?;
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    let mut seed = [0; 32];
    File::open("/dev/urandom")?.read_exact(&mut seed)?;
    let sk = SigningKey::from_bytes(&seed);
    let guard = local::launch(dir, sk.verifying_key().to_bytes(), upgrade)?;
    let mut result = exercise(dir, &sk, fixture, upgrade, code)?;
    drop(guard);
    result["funding"] = json!(if fixture { "fixture" } else { "interactive" });
    write_json(&dir.join("origin.json"), &result)?;
    emit(result)
}
