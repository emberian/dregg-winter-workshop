// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared journey`: what a user does, done on a network that runs, with what a user has: a key with lamports on L1, and the address that the network shows strangers. It asks nobody inside,
//! so it fails where a visitor would, and other people may use the network meanwhile. Two accounts are opened, one is paid from L1, pays the other, and that one takes
//! lamports out to L1. After each step the account is asked of the light client and checked against the committee's certificate, and at the end L1's own
//! numbers are.

mod flow_outcome;
use crate::net::swap::{Observation, Packet};
use flow_outcome::{Report as FlowReport, Returned, WalletCheck};

use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_nullifier, pool5_pk_prf};
use dsig_binfield::{TensorZodaPlan, ZodaSampleProof, ZodaSecurityTarget};
use dsig_realcrypto::mlkem_diversified::{Address as Payee, Wallet};
use dsig_solana_wire::bridge_vault::{HANDOFF_BYTES, HEADER_BYTES, Handoff, Header, V_LAST_BATCH, V_SEQ, V_STATE, cert_message};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::Crossing;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::evidence::Exit;
use panzk_zkvm::solana_squared::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::operator::{Step, certified, follow};
use panzk_zkvm::solana_squared::global_nullifiers::GlobalSync;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Owned, Spending};
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, flow_order_binding_with};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::settle::{LightProof, Opening, light_verify};
use panzk_zkvm::solana_squared::step::{Moves, Root, narrow, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;

use crate::book::{PLAIN as COMMITMENT, PoolEnv, address_of, flows_of};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact, load_secret_32, write_secret_0600};
use crate::holder::Holder;
use crate::l1::{L1Action, L1Adapter as _, SolanaRpcL1Client};
use crate::note_history::{History, Told};
use crate::tickets::given;
use crate::wire::{BinReader, MempoolAction, decode_availability, read_op_cert};

/// Lamports paid in, paid on, and taken out.
const IN: u64 = 20_000_000;
const ON: u64 = 5_000_000;
const OUT: u64 = 3_000_000;
/// Fee for shielding lamports into a `DRGPOOL5` note, and payment inside a single-use GGM envelope.
const SHIELD_FEE: u64 = 5_000;
const DEFAULT_SHIELD_LAMPORTS: u64 = 2_000_000;
const SHIELD_CHANGE_LAMPORTS: u64 = 1_000_000;
const GGM_PAY: u64 = 500_000;

/// The steps that a journey may leave out, as its last line names them.
pub(crate) const NOTE: &str = "shielded note";
pub(crate) const ENVELOPE: &str = "envelope";
pub const ORDERS: &str = "private orders";

struct Journey {
    m: NetworkManifest,
    l1: SolanaRpcL1Client,
    patience: Duration,
    begun: Instant,
    /// The next batch when it last looked, and the least that this may be from now on: past what it was answered of.
    next: AtomicU64,
    least: AtomicU64,
}

/// How long a node may be gone that starts again.
const GONE: Duration = Duration::from_secs(30);
/// How long the half of a pair of orders whose other half a stranger's met is offered by itself. Where nobody else trades nothing meets it, and its owner takes the note back.
const ALONE: Duration = Duration::from_secs(120);
/// An order that went out: its change and its nullifier, what opens it, and the record of what it is paid.
type Offered = ([u8; 32], [u8; 32], KeeperFillCap, Value);

/// One proof, one replacement note. Take the original POST bytes before
/// I/O. Only a direct admission refusal can put them back. A missing
/// response cannot tell us whether the old input has already been spent.
struct Renewal {
    side: usize,
    note: Returned,
    last: bool,
    unsent: Option<String>,
    next: Instant,
}

impl Renewal {
    fn new(side: usize, note: Returned, last: bool, body: Value) -> Self {
        Self { side, note, last, unsent: Some(body.to_string()), next: Instant::now() }
    }

    fn send(&mut self, journey: &Journey) -> Result<(), String> {
        if Instant::now() < self.next { return Ok(()); }
        let Some(body) = self.unsent.take() else { return Ok(()) };
        let (status, v) = journey.request("/renew", Some(&body))?;
        // Only the front's explicit refusal before dispatch can restore
        // these bytes. A forwarded status or a familiar error alone cannot.
        if status == 429 && v.as_object().is_some_and(|o| o.len() == 3)
            && v["renewal"] == "notForwarded"
            && v["error"].as_str().is_some_and(|why| !why.is_empty() && !why.starts_with(crate::core::MAY_HAVE_RUN))
            && let Some(seconds @ 1..=3600) = v["retryAfter"].as_u64()
        {
            self.unsent = Some(body);
            self.next = Instant::now() + Duration::from_secs(seconds);
            return Err("renewal refused before admission, waiting to send the same proof".into());
        }
        if !(200..300).contains(&status) || v.get("error").is_some() {
            return Err(v["error"].as_str().unwrap_or("unconfirmed renewal").to_owned());
        }
        journey.answer("/renew", true, v).map(|_| ())
    }
}

/// The exact last offer of one input. An HTTP reply can help identify a
/// result, but the wallet must still find its change and verify both outputs.
struct FollowSwap {
    packet: Packet,
    refusal: Option<String>,
    reply: Value,
    until: u64,
}

impl FollowSwap {
    fn observe(&mut self, answer: Observation) {
        match answer {
            Observation::Included { seq, mut result }
                if result["pendingSelfSettle"] == true || result["money"].is_string() && result["goods"].is_string() => {
                    result["seq"] = json!(seq);
                    self.reply = result;
                }
            Observation::Rejected(e) => self.refusal = Some(e),
            // This includes resting and unmatched orders. Neither is a
            // reason to build another spend of the same input.
            _ => {}
        }
    }
}

#[cfg(test)]
#[test]
fn swap_only_an_exact_fill_attaches_a_reported_sequence_to_the_offer() {
    let mut f = FollowSwap { packet: Packet::new(&[0; 32], &json!({})), refusal: None, reply: Value::Null, until: 1 };
    for obs in [Observation::Received, Observation::Unknown, Observation::Busy,
        Observation::Included { seq: 8, result: json!({"waits":true}) },
        Observation::Included { seq: 9, result: json!({"waits":false,"met":false}) }] {
        f.observe(obs);
        assert!(f.reply.is_null());
    }
    f.observe(Observation::Rejected("bad order".into()));
    assert_eq!(f.refusal.as_deref(), Some("bad order"));
    assert!(f.reply.is_null());
    f.observe(Observation::Included { seq: 10, result: json!({"pendingSelfSettle":true}) });
    assert_eq!(f.reply, json!({"seq":10,"pendingSelfSettle":true}));
}

/// For how many slots after the next one a payment's signature is good. A batch is a slot, and batches follow one another where somebody always waits: what took a while to sign, or
/// waited at the door, is still taken, and with the one-time key that signed it.
const GOOD_FOR: u64 = 64;

/// `f`, tried again for as long as that when it fails: a node is killed and starts again while people use the network.
fn patiently<T>(f: impl Fn() -> Result<T, String>) -> Result<T, String> {
    let begun = Instant::now();
    loop {
        match f() {
            Err(_) if begun.elapsed() < GONE => std::thread::sleep(Duration::from_millis(500)),
            r => return r,
        }
    }
}

/// Size the shielded note and build the orders from the same local terms.
/// A server can advertise a deal but cannot select a different price or key.
pub(crate) fn pinned_flow_terms<'a>(pool: &'a PoolEnv, network: &Value) -> Result<(&'a FlowEpochKey, FlowLadder), String> {
    let flow = network.get("flow").filter(|v| !v.is_null()).ok_or("/network has no flow key")?;
    let key = pool.flow_key.as_ref().ok_or("no installed Flow key")?;
    let offered = FlowEpochKey::from_bytes(&unhex(&flow["epochKey"])?).map_err(|e| format!("flow epochKey: {e:?}"))?;
    if key != &offered {
        return Err("/network flow.epochKey does not match the installed Flow key".into());
    }
    let ladder = FlowLadder { base: num(&flow["base"])?, step: num(&flow["step"])?, size: num(&flow["size"])? };
    if ladder != pool.ladder {
        return Err("/network prices or lot size differ from the installed Flow ladder".into());
    }
    Ok((key, pool.ladder))
}

/// Check the same logical sequence as admission, before constructing a
/// new order. A slot number or a count of L1 settlements is not that index.
pub(crate) fn fresh_flow_offer(pool: &PoolEnv, next: u64) -> Result<(), String> {
    if crate::inputs::pool_opens_sums_at(pool, next) {
        return Ok(());
    }
    let range = pool.flow_checks.as_ref().map(|k| {
        let end = u128::from(k.first) + u128::from(k.slots);
        format!(", installed proof window [{}, {end})", k.first)
    }).unwrap_or_default();
    Err(format!("{} (next batch {next}{range})", crate::inputs::NO_PAD))
}

/// Whether the network says by `e` that what was signed is no signature for the account as it is: then another one-time key signs. Anything else is said of the door or of the batch, and what
/// was signed is still good.
fn void(e: &str) -> bool {
    e.contains("signature") || e.contains("nonce")
}

fn num(v: &Value) -> Result<u64, String> {
    v.as_u64().or_else(|| v.as_str()?.parse().ok()).ok_or_else(|| format!("not a number: {v}"))
}

fn unhex(v: &Value) -> Result<Vec<u8>, String> {
    hex::decode(v.as_str().ok_or("not a text")?).map_err(|e| e.to_string())
}

fn account_opening(v: &Value) -> Result<(Account, Opening), String> {
    let bytes = unhex(&v["account_hex"])?;
    let mut rest = &bytes[..];
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("not an account")?;
    let opening = Opening::from_bytes(&unhex(&v["opening_hex"])?).ok_or("not an opening")?;
    Ok((account, opening))
}

/// A user: an address of L1, and an account here under one-time keys, at the address those make. Those a vault of any kind takes, and an Ed25519 key only one that takes its committee's word.
struct User {
    address: [u8; 32],
    keys: Holder,
}

impl User {
    fn account(&self) -> Root {
        self.keys.account
    }
}

impl Journey {
    fn open(manifest: &Path, payer_key: &Path, patience: Duration) -> Result<Self, String> {
        let m = patiently(|| NetworkManifest::load(manifest))?;
        let l1 = SolanaRpcL1Client::from_manifest(&m, Some(payer_key), None)?;
        Ok(Journey { m, l1, patience, begun: Instant::now(), next: AtomicU64::new(0), least: AtomicU64::new(0) })
    }

    /// The user whose key is kept in `dir` under `name`, with an account.
    fn user(&self, dir: &Path, name: &str) -> Result<User, String> {
        let path = dir.join("keys").join(format!("user-{name}.key"));
        if !path.exists() {
            write_secret_0600(&path, &fresh_secret()?)?;
        }
        let seed = load_secret_32(&path)?;
        let k = User { address: SigningKey::from_bytes(&seed).verifying_key().to_bytes(), keys: Holder::load(&path, &self.m.step_chain()?.instance())? };
        let make = MempoolAction::CreateAccount { vk: k.keys.first, commitment: COMMITMENT, number: 0, signer_pubkey_hex: None };
        if self.made(&make, || Ok(self.shown(&k)?.is_some()))? {
            k.keys.opened()?;
            self.say(format_args!("{name} has an account"));
        }
        Ok(k)
    }

    /// Have what `make` makes, unless it is `there`: whether it had to be made. An answer can be lost though the network took the action, and then asking again is refused; so it is
    /// looked for each time.
    fn made(&self, make: &MempoolAction, there: impl Fn() -> Result<bool, String>) -> Result<bool, String> {
        let body = serde_json::to_value(make).map_err(|e| e.to_string())?;
        let mut asked = false;
        self.until("it to be made", || {
            self.certified()?;
            if there()? {
                return Ok(Some(asked));
            }
            asked = true;
            self.ask("/submit", Some(&body)).map(|_| None)
        })
    }

    /// Pay `lamports` into the vault for `k`, and wait until they are here.
    fn pay_in(&self, k: &User, lamports: u64) -> Result<u64, String> {
        self.certified()?;
        let had = self.holds(k)?;
        let units = self.l1.deposit(lamports, &wide(&k.account()), None)?;
        self.until("the deposit to be taken in", || Ok((self.holds(k)? == had + lamports).then_some(())))?;
        Ok(units)
    }

    fn ask(&self, path: &str, body: Option<&Value>) -> Result<Value, String> {
        let encoded = body.map(Value::to_string);
        let (_, v) = self.request(path, encoded.as_deref())?;
        self.answer(path, body.is_some(), v)
    }

    fn request(&self, path: &str, body: Option<&str>) -> Result<(u16, Value), String> {
        let url = format!("{}{path}", self.m.light_client_url.trim_end_matches('/'));
        let once = || {
            let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, &url).timeout(Duration::from_secs(300));
            let sent = match body {
                Some(b) => r.set("Content-Type", "application/json").send_string(b),
                None => r.call(),
            };
            match sent {
                // What a front says when the node behind it does not answer.
                Err(ureq::Error::Status(s @ (502 | 504), _)) => Err(format!("{url}: status code {s}")),
                Ok(r) | Err(ureq::Error::Status(_, r)) => {
                    let status = r.status();
                    let v = r.into_json::<Value>().map_err(|e| format!("{url}: {e}"))?;
                    // One that began with nothing says so until it has the ledger.
                    if v["error"].as_str().is_some_and(|e| e.starts_with(crate::health::LACKS)) {
                        return Err(format!("{url}: {}", v["error"]));
                    }
                    Ok((status, v))
                }
                Err(e) => Err(e.to_string()),
            }
        };
        // A question that moves nothing is asked again. Of any other its asker has to look first whether it was heard.
        if body.is_none() { patiently(once) } else { once() }
    }

    fn answer(&self, path: &str, posted: bool, mut v: Value) -> Result<Value, String> {
        let url = format!("{}{path}", self.m.light_client_url.trim_end_matches('/'));
        let ok = v.get_mut("ok").map(Value::take).ok_or_else(|| v["error"].as_str().map_or_else(|| format!("{url}: no answer"), str::to_owned))?;
        if posted && ok["waits"] != true {
            // It is in the batch that was the next one, or in a later one that the answer names.
            let of = num(&ok["seq"]).unwrap_or(0).max(self.next.load(Ordering::Relaxed));
            self.least.fetch_max(of + 1, Ordering::Relaxed);
        }
        Ok(ok)
    }

    fn until<T>(&self, what: &str, mut f: impl FnMut() -> Result<Option<T>, String>) -> Result<T, String> {
        let begun = Instant::now();
        let mut last = String::new();
        loop {
            match f() {
                Ok(Some(x)) => return Ok(x),
                Ok(None) => {}
                Err(e) if e == last => {}
                Err(e) => {
                    self.say(format_args!("{what}: {e}"));
                    last = e;
                }
            }
            if begun.elapsed() > self.patience {
                return Err(format!("{what}: not in {:?}. {last}", self.patience));
            }
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    fn say(&self, what: std::fmt::Arguments<'_>) {
        println!("{:>5}s {what}", self.begun.elapsed().as_secs());
    }

    /// Wait until the gateway has every batch there is: the number of the next, and its slot.
    ///
    /// Everything that it was told is done is in the state then. A sequencer that starts again makes the batch anew that it was answering for, and says until then that this is the next one.
    fn certified(&self) -> Result<(u64, u64), String> {
        self.until("the batches to be certified", || {
            let s = self.ask("/next", None)?;
            let seen = num(&self.ask("/status", None)?["batches"])?;
            let next = num(&s["seq"])?;
            if seen != next || next < self.least.load(Ordering::Relaxed) {
                return Ok(None);
            }
            self.next.store(next, Ordering::Relaxed);
            Ok(Some((next, num(&s["slot"])?)))
        })
    }

    /// Submit what `make` signs, good in every batch up to the slot that it is given: the number of its batch. It takes `spends` lamports from `who`, and nothing else does meanwhile.
    ///
    /// What was signed is sent again as it is while its slots last, whether the door was busy or the batch went without it: it is signed once, with one one-time key. It is signed anew when the
    /// network says that this signature is none, or when its last slot is over.
    ///
    /// An answer can be lost though the network took the action, and whoever sends it again then pays twice or is refused. So what `who` has is looked at first, and `is_in` says of a batch whether
    /// it has the action.
    fn act(&self, who: &User, spends: u64, is_in: impl Fn(u64) -> Result<bool, String>, make: impl Fn(u64) -> Result<MempoolAction, String>) -> Result<u64, String> {
        let ((first, _), had, mut asked) = (self.certified()?, self.holds(who)?, false);
        let mut signed: Option<(Value, u64)> = None;
        self.until("the action to be taken", || {
            let (next, slot) = self.certified()?;
            if asked && self.holds(who)? + spends == had {
                for n in (first..next).rev() {
                    if is_in(n)? {
                        return Ok(Some(n));
                    }
                }
                return Err("the account has paid, and no batch says for what".into());
            }
            let body = match signed.take().filter(|s| slot <= s.1) {
                Some(s) => s,
                None => {
                    let made = make(slot + GOOD_FOR)?;
                    // One that was sent before may have run since it was looked at, and then this one is signed for the nonce after it: both would be paid. What is certified only grows, so what is not here now
                    // was not here when this was signed.
                    if asked && self.holds(who)? + spends == had {
                        return Ok(None);
                    }
                    (serde_json::to_value(made).map_err(|e| e.to_string())?, slot + GOOD_FOR)
                }
            };
            asked = true;
            let answer = self.ask("/submit", Some(&body.0));
            if !answer.as_ref().is_err_and(|e| void(e)) {
                signed = Some(body);
            }
            Ok(Some(num(&answer?["seq"])?))
        })
    }

    /// The header of batch `n`, and what it pays on L1.
    fn paid(&self, n: u64) -> Result<(Header, Vec<Exit>), String> {
        let (header, _, data) = self.served(n)?;
        Ok((header, flows_of(&data).ok_or("published data that is no batch's")?.1))
    }

    /// A batch as it is served to everybody.
    fn served(&self, seq: u64) -> Result<(Header, LightProofParts, Vec<u8>), String> {
        let v = self.until("the batch to be served", || self.ask(&format!("/light/batch/{seq}"), None).map(Some))?;
        let header = crate::wire::read_header(&unhex(&v["header_hex"])?)?;
        let cert = read_op_cert(&mut BinReader::new(&unhex(&v["cert_hex"])?)).ok_or("not a certificate")?;
        let availability = decode_availability(&unhex(&v["availability_hex"])?).ok_or("not a sample")?;
        Ok((header, (cert, availability), unhex(&v["data_hex"])?))
    }

    /// The account of `k` by the light client, checked under the manifest's committee; `None` when there is none.
    fn shown(&self, k: &User) -> Result<Option<(Account, u64)>, String> {
        let key = k.account();
        // By a state that is no older than the last one it showed: it may have begun again since.
        let v = patiently(|| {
            let v = self.ask(&format!("/light/account/{}", hex::encode(address_of(&key))), None)?;
            let (batches, seen) = (if v.is_null() { num(&self.ask("/status", None)?["batches"])? } else { num(&v["seq"])? + 1 }, self.next.load(Ordering::Relaxed));
            if batches >= seen { Ok(v) } else { Err(format!("the light client shows the state after {batches} batches, and had shown the one after {seen}")) }
        })?;
        // It says so when nothing is at the address.
        if v.is_null() {
            return Ok(None);
        }
        let account = self.checked_account(&v, key)?;
        let lamports = net(&account.holds(), NATIVE) as u64;
        Ok(Some((account, lamports)))
    }

    fn checked_account(&self, v: &Value, key: Root) -> Result<Account, String> {
        let handoff = self.m.handoff()?;
        let (account, opening) = account_opening(v)?;
        let seq = num(&v["seq"])?;
        let (header, (cert, availability), _) = self.served(seq)?;
        if header.seq != seq { return Err("the opening and its header name different batches".into()); }
        let walk = crate::terms::read_steps(&unhex(&v["walk_hex"])?).ok_or("not hand-overs")?;
        light_verify(&handoff, &LightProof { walk, header, cert, availability, opening }, &key, &account).map_err(|e| format!("the light proof: {e:?}"))?;
        Ok(account)
    }

    fn holds(&self, k: &User) -> Result<u64, String> {
        Ok(self.shown(k)?.map_or(0, |a| a.1))
    }

    /// `from` pays `to` here, whose key signs too, or its own address on L1. Their signatures are good in every batch up to the slot `slot`.
    fn pays(&self, salt: Root, from: &User, to: Option<&User>, lamports: u64, slot: u64) -> Result<MempoolAction, String> {
        let above = from.address;
        let exits: Vec<Crossing> = if to.is_none() { vec![Crossing::value(key_of(&above), lamports)] } else { vec![] };
        let tx = tx_of(&salt, &exits, std::iter::once(from.account()).chain(to.map(User::account)));
        let (inst, n) = (self.m.step_chain()?.instance(), lamports as i64);
        let mut turns = vec![];
        let mut sign = |k: &User, n: i64| -> Result<String, String> {
            let (account, _) = self.shown(k)?.ok_or("no account")?;
            let a = account.as_vk().ok_or("not an account of a key")?;
            let before = narrow(&a.commitment).ok_or("a commitment")?;
            let turn = k.keys.turn(a, 0)?;
            let leg = Claim::Leg { tx, key: k.account(), commitment: COMMITMENT, moves: Moves::lamports(n), before, vk: turn.vk(), nonce: turn.nonce, slot };
            let auth = turn.sign_until(&leg.digest(&inst).ok_or("a leg")?, slot)?;
            turns.push(turn);
            Ok(auth)
        };
        let mut auth = vec![sign(from, -n)?];
        if let Some(t) = to {
            auth.push(sign(t, n)?);
        }
        let pays = MempoolAction::TransferOrExit {
            salt,
            from: from.account(),
            from_new_commitment: COMMITMENT,
            to: to.map(User::account),
            to_new_commitment: to.map(|_| COMMITMENT),
            to_new_vk: None,
            exit_recipient_hex: to.is_none().then(|| hex::encode(above)),
            lamports,
            asset: NATIVE,
            token_amount: 0,
            fee: 0,
            auth_hex: auth.join(","),
            signer_pubkey_hex: None,
        };
        Ok(turns.into_iter().fold(pays, |a, t| t.then(a)))
    }
}

/// A user's `DRGPOOL5` shielded note keys, persisted beside the plaintext user keys under `dir/keys/`.
struct ShieldedWallet {
    sk: [u8; 32],
    wallet: Wallet,
    drawn: u8,
}

impl ShieldedWallet {
    fn open(dir: &Path, name: &str) -> Result<Self, String> {
        let path = dir.join("keys").join(format!("user-{name}.key"));
        if !path.exists() {
            write_secret_0600(&path, &fresh_secret()?)?;
        }
        let sk = load_secret_32(&path)?;
        let view_seed = blake3::derive_key("solana-squared journey shielded view v1", &sk);
        Ok(ShieldedWallet { sk, wallet: Wallet::from_seed(&view_seed, &pool5_pk_prf(&sk)), drawn: 0 })
    }

    fn next_payee(&mut self) -> Payee {
        self.drawn = self.drawn.wrapping_add(1).max(1);
        self.wallet.address(&self.wallet.index(&[self.drawn; 8]))
    }

    /// Reconstruct the `SparsePool5Tree` from `/state` and scan every note belonging to this wallet (including 2-output `Op::Flow` payouts).
    fn scan(&self, state: &Value, usd_asset: u64) -> Result<(Vec<(u32, Owned)>, SparsePool5Tree), String> {
        let of = state.get("of").filter(|v| !v.is_null()).ok_or("state has no shielded account (`of`)")?;
        let leaves = of["leaves"].as_array().ok_or("state.of.leaves is not an array")?;
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).ok_or("pool5 tree: invalid depth")?;
        let mut positions = std::collections::BTreeMap::new();
        for (idx, h) in leaves.iter().enumerate() {
            let cm: [u8; 32] = unhex(h)?.try_into().map_err(|_| "leaf commitment is not 32 bytes".to_string())?;
            tree.insert(cm).ok_or("pool5 tree insert failed")?;
            positions.insert(cm, idx as u32);
        }
        let records = of["records"].as_array().ok_or("state.of.records is not an array")?;
        let mut found = Vec::new();
        for r in records {
            let kem: [u8; dsig_realcrypto::mlkem_diversified::CT_BYTES] = match unhex(&r["ciphertext"]).ok().and_then(|b| b.try_into().ok()) {
                Some(k) => k,
                None => continue,
            };
            let body: [u8; 40] = match unhex(&r["body"]).ok().and_then(|b| b.try_into().ok()) {
                Some(b) => b,
                None => continue,
            };
            let cm: [u8; 32] = match unhex(&r["commitment"]).ok().and_then(|b| b.try_into().ok()) {
                Some(c) => c,
                None => continue,
            };
            let nr = NoteRecord { kem: Box::new(kem), body, cm };
            let opened: Vec<Owned> = match r.get("sealed").and_then(Value::as_str) {
                None => nr.open(&self.wallet, &self.sk).into_iter().collect(),
                Some(hex_memo) => hex::decode(hex_memo).map_or_else(|_| Vec::new(), |memo| nr.open_payout(&self.wallet, &self.sk, &memo, [NATIVE, usd_asset])),
            };
            for o in opened {
                if let Some(&pos) = positions.get(&o.note.commitment()) {
                    if found.iter().all(|(_, prev): &(u32, Owned)| prev.note.commitment() != o.note.commitment()) {
                        found.push((pos, o));
                    }
                }
            }
        }
        Ok((found, tree))
    }
}

fn wallet_record_json(r: &NoteRecord) -> Value {
    json!({
        "commitment": hex::encode(r.cm),
        "leafIndex": "0",
        "ciphertext": hex::encode(&r.kem[..]),
        "body": hex::encode(r.body),
    })
}

/// Cryptographically verify a light-client package (`Headed::package`) against the pinned `handoff` anchor:
/// hand-off walk, committee quorum certificate on the header, and ZODA DA sample.
fn verify_light_package(handoff: &Handoff, package: &[u8]) -> Result<Header, String> {
    let mut r = BinReader::new(package);
    let steps = r.u8().ok_or("light package: truncated walk")?;
    let read_cert = crate::core::unpacked;
    let mut walk = Vec::with_capacity(steps as usize);
    for _ in 0..steps {
        let next = crate::handover::entry(&r.fixed::<HANDOFF_BYTES>().ok_or("light package: step handoff")?)
            .ok_or("light package: invalid handoff entry")?;
        let closing = r.fixed::<32>().ok_or("light package: step closing")?;
        let cert = read_cert(&mut r).ok_or("light package: step cert")?;
        walk.push(Step { next, closing, cert });
    }
    let roster = follow(handoff, &walk).ok_or("light package walk: handoff verification failed")?;
    let header = Header::from_bytes(&r.fixed::<HEADER_BYTES>().ok_or("light package: header")?);
    let cert = read_cert(&mut r).ok_or("light package: header cert")?;
    if header.instance != roster.instance || header.epoch != roster.epoch {
        return Err("light package: header does not match active roster".into());
    }
    if !certified(&roster, &cert_message(&header.digest(&HostKeccak256)), &cert) {
        return Err("light package: committee header certificate invalid".into());
    }
    let word_vars = r.u8().ok_or("light package: availability word_vars")?;
    let published = r.fixed::<50>().ok_or("light package: availability published")?;
    let plan = TensorZodaPlan::for_word_table(word_vars as usize, 2, ZodaSecurityTarget::Das128)
        .map_err(|e| format!("light package: ZODA plan: {e:?}"))?;
    let sample = ZodaSampleProof::from_bytes(&plan, r.0).ok_or("light package: ZODA sample malformed")?;
    let availability = Availability { word_vars, published, sample };
    if !availability.sample_ok(&header) {
        return Err("light package: ZODA availability sample failed".into());
    }
    Ok(header)
}

/// The wallet must have seen this shield and at least the certified
/// batch count observed after the payment. Its records are checked below
/// by opening the expected note and locating it in the replayed account.
fn check_shield_scan(state: &Value, pool: &PoolEnv, scanned: &Header, seq: u64, next: u64) -> Result<(), String> {
    let batches = num(&state["batches"])?;
    if scanned.seq < seq || batches < next || scanned.seq.checked_add(1) != Some(batches) {
        return Err(format!("wallet scan at header {} ({batches} batches) does not cover shield {seq} and {next} certified batches", scanned.seq));
    }
    if unhex(&state["commitment"])? != scanned.post_state || unhex(&state["of"]["account"])? != pool.notes_address {
        return Err("wallet scan names another ledger or notes account".into());
    }
    if state["of"]["recordsWhole"] != true {
        return Err("the wallet scan has incomplete payment records".into());
    }
    Ok(())
}

/// The account response already includes the certified header and its sample.
/// Check the opening against that exact header, without fetching a batch body.
fn checked_notes_account(handoff: &Handoff, pool: &PoolEnv, v: &Value) -> Result<(Header, Root), String> {
    let header = verify_light_package(handoff, &unhex(&v["package_hex"])?)?;
    if num(&v["seq"])? != header.seq || unhex(&v["key_hex"])? != pool.notes_address {
        return Err("the notes opening names another batch or account".into());
    }
    let (account, opening) = account_opening(v)?;
    if opening.root(&pool.notes, &account).as_ref().map(wide) != Some(header.post_state) {
        return Err("the notes account does not open under the certified header".into());
    }
    let commitment = account.as_vk().and_then(|a| narrow(&a.commitment)).ok_or("not a notes account commitment")?;
    let claimed = decode_hex_exact::<32>("notes commitment", v["commitment_hex"].as_str().ok_or("no notes commitment")?)?;
    if claimed != address_of(&commitment) {
        return Err("the notes commitment differs from the account opening".into());
    }
    Ok((header, commitment))
}

/// The two GETs can straddle a batch. Only different heights warrant another
/// read. Never repeat the shield, or retry a failed proof or matching-head replay.
const SHIELD_READ_ATTEMPTS: usize = 3;

fn check_shield_history(
    handoff: &Handoff, pool: &PoolEnv, inst: Root, mut newest: Header, (at, cm): (u32, [u8; 32]),
    mut get: impl FnMut(&str) -> Result<Value, String>,
) -> Result<(), String> {
    let path = format!("/light/account/{}", hex::encode(pool.notes_address));
    let mut attempt = 0;
    loop {
        attempt += 1;
        let notes = get("/light/notes")?;
        let proof = get(&path)?;
        let told: Told = serde_json::from_value(notes).map_err(|e| format!("/light/notes: {e}"))?;
        let history = History::of(&told)?;
        let (header, commitment) = checked_notes_account(handoff, pool, &proof)?;
        if header.seq == newest.seq && header != newest {
            return Err("conflicting certified headers at the same batch".into());
        }
        // Told counts batches. Header numbers start at zero.
        let batches = header.seq.checked_add(1).ok_or("notes account batch count overflow")?;
        if history.seq != batches {
            if attempt == SHIELD_READ_ATTEMPTS {
                return Err(format!("shield read still disagrees after {attempt} attempts (batch counts: history {}, certified account {batches})", history.seq));
            }
            if header.seq > newest.seq { newest = header; }
            continue;
        }
        if header.seq < newest.seq {
            return Err(format!("notes account at batch {} precedes certified batch {}", header.seq, newest.seq));
        }
        let verified = history.account(pool, inst, &commitment)?;
        if verified.find(&cm) != Some(at) {
            return Err("the shielded note is absent at its scanned position in certified history".into());
        }
        return Ok(());
    }
}

/// Bind an oblivious `/v1/oblivious/l1-snapshot` response to the pinned committee handoff:
/// checks `light_hex` signature + ZODA sample and asserts `vault_hex` (`V_SEQ`, `V_STATE`, `V_LAST_BATCH`) matches that certified header.
fn verify_oblivious_l1_snapshot_payload(handoff: &Handoff, v: &Value, min_settled_gt: u64) -> Result<(u64, usize, usize), String> {
    let settled = num(&v["settled"])?;
    if settled <= min_settled_gt {
        return Err(format!("l1-snapshot settled={settled} is not past batch {min_settled_gt}"));
    }
    verify_snapshot(handoff, v)
}

/// Check the exact record window before any consumer interprets an absent
/// record as a completed claim. The caller supplies an independently pinned roster.
pub fn verify_snapshot(handoff: &Handoff, v: &Value) -> Result<(u64, usize, usize), String> {
    use crate::l1_snapshot::{now, proof};
    let rows = |name: &str| -> Result<proof::Records, String> {
        let records = v[name].as_array().filter(|rs| rs.len() <= 99).ok_or("invalid snapshot window")?;
        records.iter().map(|r| Ok((num(&r["seq"])?, unhex(&r["data_hex"])?))).collect()
    };
    let (vault, inbox, records) = (unhex(&v["vault_hex"])?, rows("inbox")?, rows("records")?);
    let head = proof::verify(handoff, now(), &vault, &inbox, &records, &unhex(&v["witness_hex"])?)?;
    let settled = head.settled;
    if num(&v["settled"])? != settled || num(&v["from"])? != head.first {
        return Err("wrong snapshot range".into());
    }
    let package = unhex(&v["light_hex"])?;
    if head.clean || settled == 0 {
        if !package.is_empty() { return Err("unexpected batch evidence".into()) }
        return Ok((settled, vault.len(), records.len()));
    }
    let header = verify_light_package(handoff, &package)?;
    if header.seq.checked_add(1) != Some(settled) {
        return Err(format!("l1-snapshot light header seq={} does not match settled={settled}", header.seq));
    }
    if header.post_state[..] != vault[V_STATE..V_LAST_BATCH] {
        return Err("l1-snapshot vault V_STATE does not match certified header post_state".into());
    }
    if header.leaves(&HostKeccak256) != vault[V_LAST_BATCH..V_SEQ] {
        return Err("l1-snapshot vault V_LAST_BATCH does not match certified header trail".into());
    }
    if !proof::matches_header(&vault, &header) {
        return Err("the certified inbox differs from the vault".into());
    }
    Ok((settled, vault.len(), records.len()))
}

impl Journey {
    /// Fetch and cryptographically verify `GET /v1/oblivious/l1-snapshot` once L1 has settled past `min_seq`.
    fn verify_oblivious_l1_snapshot(&self, min_seq: u64) -> Result<(u64, usize, usize), String> {
        let handoff = self.m.handoff()?;
        self.until("oblivious L1 snapshot to reflect settlement", || {
            let v = self.ask("/v1/oblivious/l1-snapshot", None)?;
            if num(&v["settled"])? <= min_seq {
                return Ok(None);
            }
            verify_oblivious_l1_snapshot_payload(&handoff, &v, min_seq).map(Some)
        })
    }

    /// Fetch and verify `GET /pool/buckets?from=0&to=MAX` via `GlobalSync` against the certified shielded account commitment.
    fn verify_pool_buckets(&self, pool: &PoolEnv, after: Option<(u64, [u8; 32])>) -> Result<(GlobalSync, u64, usize, u64), String> {
        let all = self.until("the pool history to reach the wallet scan", || {
            let all = self.ask(&format!("/pool/buckets?from=0&to={}", u64::MAX), None)?;
            let seq = num(&all["account"]["seq"])?;
            Ok((!after.is_some_and(|(min, _)| seq < min)).then_some(all))
        })?;
        let seq = num(&all["account"]["seq"])?;
        let account = self.checked_account(&all["account"], pool.notes)?;
        let commitment: [u8; 32] = unhex(&all["account"]["commitment_hex"])?
            .try_into()
            .map_err(|_| "pool/buckets account commitment_hex is not 32 bytes".to_string())?;
        let vk = account.as_vk().ok_or("the shielded account has no verifier")?;
        if vk.commitment[..32] != commitment { return Err("pool/buckets commitment differs from the account opening".into()); }
        let shown = unhex(&all["notes_hex"])?;
        let state = amm::View::nullifiers_of(&shown, &key_of(&commitment))
            .ok_or("pool/buckets notes_hex does not open to certified shielded account commitment")?;
        if after.is_some_and(|(_, root)| !flow_outcome::has_anchor(&shown, &root)) {
            return Err("the wallet's note tree is not a retained root of the checked account".into());
        }
        let raw_buckets = all["buckets"].as_array().ok_or("pool/buckets missing buckets array")?;
        let mut epochs = Vec::with_capacity(raw_buckets.len());
        for b in raw_buckets {
            let list = b.as_array().ok_or("pool/buckets epoch entry is not an array")?;
            let mut epoch = Vec::with_capacity(list.len());
            for x in list {
                let h: [u8; 32] = unhex(x)?.try_into().map_err(|_| "nullifier entry is not 32 bytes".to_string())?;
                epoch.push(h);
            }
            epochs.push(epoch);
        }
        let mut sync = GlobalSync::starting(num(&all["first_epoch"])?);
        sync.absorb(&epochs, &state).map_err(|e| format!("oblivious pool buckets verification failed: {e:?}"))?;
        Ok((sync, num(&all["epoch"])?, epochs.len(), seq))
    }

    /// Shield `amount` lamports from `from`'s one-time-key account into a `DRGPOOL5` note for `to`, returning `(seq, note_cm)`.
    fn shield_lamports(&self, from: &User, to: &mut ShieldedWallet, pool_env: &PoolEnv, amount: u64) -> Result<(u64, [u8; 32]), String> {
        let needed = amount.checked_add(SHIELD_FEE).ok_or("shield amount overflow")?;
        let have = self.holds(from)?;
        if have < needed {
            self.pay_in(from, needed - have)?;
        }
        let payee = to.next_payee();
        let seed = fresh_secret()?;
        let (note, rec) = amm::pay_to(&payee, NATIVE, amount, &seed).map_err(|e| format!("shield note: {e:?}"))?;
        let inst = self.m.step_chain()?.instance();
        let before_bal = self.holds(from)?;
        let seq = self.act(from, needed, |_| Ok(true), |slot| {
            let (account, _) = self.shown(from)?.ok_or("no account")?;
            let a = account.as_vk().ok_or("not an account of a key")?;
            from.keys.turn(a, 0)?.shields(&inst, pool_env.notes, (&note, &rec), SHIELD_FEE, slot)
        })?;
        let (next, _) = self.certified()?;
        is("alice after shield", self.holds(from)?, before_bal - needed)?;

        // Verify the shielded note appears in certified `/state` and `/light/notes` matches the certified account commitment.
        // A node that has just started again says for some seconds that its list of payments is not whole yet.
        let state = self.until("the node to have every payment", || {
            let s = self.ask("/state", None)?;
            Ok((s["of"]["recordsWhole"] != false).then_some(s))
        })?;
        let handoff = self.m.handoff()?;
        let scanned = verify_light_package(&handoff, &crate::net::state_light::decode(&state, |p| self.ask(p, None))?)?;
        check_shield_scan(&state, pool_env, &scanned, seq, next)?;
        let (mine, _) = to.scan(&state, pool_env.amm.asset)?;
        let (at, _) = mine.iter().find(|(_, o)| o.note.commitment() == note.commitment() && o.note.amount == amount)
            .ok_or("shielded DRGPOOL5 note was not found in certified /state records")?;
        check_shield_history(&handoff, pool_env, inst, scanned, (*at, note.commitment()), |path| self.ask(path, None))?;
        Ok((seq, note.commitment()))
    }

    /// Acquire a single-use GGM ticket via `GET /ggm/ticket`, verify every member's Merkle column against the slab of its epoch,
    /// seal a genuine `TransferOrExit` inside `SealedGgEnvelope`, verify it opens & executes, and verify ticket reuse is refused.
    /// The ticket, and the last batch in which its envelope can have been opened: the answer to it names one, and whoever lost that answer knows the batches there were when it looked.
    fn exercise_ggm_envelope(&self, alice: &User, bob: &User, network: &Value) -> Result<(u32, u64), String> {
        let pinned_slab = self.m.ticket_slab.as_ref().ok_or("manifest has no ticket_slab")?.slab()?;
        let net_tickets = network["tickets"].as_str().ok_or("/network has no tickets digest")?;
        if hex::encode(pinned_slab.digest()) != net_tickets {
            return Err(format!("/network tickets digest {net_tickets} does not match manifest ticket_slab"));
        }
        if self.holds(alice)? < GGM_PAY {
            self.pay_in(alice, GGM_PAY)?;
        }
        let bob_before = self.holds(bob)?;
        let mut asked: Option<(u32, Value)> = None;
        let mut named = None;
        let (ticket, envelope_body) = self.until("single-use GGM envelope to open and execute", || {
            let (_, slot) = self.certified()?;
            // The ticket is asked for under a key that is made for it alone, and is that key's by the word of as many members as open an envelope: the manifest pins the first slab, and
            // a later one is that of the committee which the hand-overs lead to. Without that word nothing is sealed, since whoever gave the ticket could have given it to another too.
            let owner = SigningKey::from_bytes(&fresh_secret()?);
            let key = owner.verifying_key().to_bytes();
            let v = self.ask(&format!("/ggm/ticket?owner={}", hex::encode(key)), None)?;
            let given = given(&pinned_slab, &self.m.handoff()?, &v, &key)?;
            let ticket = given.ticket;
            let salt = [0x6767, u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes")), 0, 0];
            // The envelope is opened in a batch after the one that takes it: the payment inside is good until then and past it.
            let inner = self.pays(salt, alice, Some(bob), GGM_PAY, slot + GOOD_FOR)?;
            // The answer to the last one was lost, and it was opened. It is asked after the signing, and what is certified only grows: where bob had nothing of it by then, this one is signed at
            // the nonce of the last, and at the most one of the two runs. Asked before, both could: the last was opened while the ticket came.
            if asked.is_some() && self.holds(bob)? == bob_before + GGM_PAY {
                return Ok(asked.take());
            }
            let plain = serde_json::to_vec(&inner).map_err(|e| e.to_string())?;
            let env = given.seal(None, &plain, &fresh_secret()?, |word| owner.sign(word).to_bytes())?;
            let action = MempoolAction::SealedGgEnvelope {
                envelope_wire_hex: hex::encode(env.to_bytes()),
                payer_pubkey_hex: None,
                fee: 0,
                fee_signature_hex: None,
            };
            let body = serde_json::to_value(&action).map_err(|e| e.to_string())?;
            asked = Some((ticket, body.clone()));
            let resp = self.ask("/submit", Some(&body))?;
            if resp["opened"] != Value::Bool(true) || num(&resp["ticket_j"])? != u64::from(ticket) {
                return Err(format!("unexpected GGM envelope response: {resp}"));
            }
            named = num(&resp["seq"]).ok();
            Ok(Some((ticket, body)))
        })?;
        let (next, _) = self.certified()?;
        is("bob after GGM sealed payment", self.holds(bob)?, bob_before + GGM_PAY)?;
        // Verify single-use GGM puncture: re-submitting the exact same ticket envelope must be refused.
        // Who was not heard, or was turned away at the door, has not been refused: that is asked again.
        let taken = self.until("the used ticket to be refused", || match self.ask("/submit", Some(&envelope_body)) {
            Ok(v) => Ok(Some(Some(v))),
            Err(e) if e.contains("was used") || e.contains("which is over") => Ok(Some(None)),
            Err(e) => Err(e),
        })?;
        if let Some(v) = taken {
            return Err(format!("used GGM ticket {ticket} was accepted a second time: {v}"));
        }
        Ok((ticket, named.unwrap_or(next.saturating_sub(1))))
    }

    /// Build a confidential `FlowCurveOrder` (`Pool5Spend` + `FlowOrderCiphertext` + `KeeperFillCap`) and return `(swap_body, change_cm, spent_nullifier, cap)`.
    /// What opens the order goes with it only where Solana follows every leg of the account, and a keeper pays it.
    #[allow(clippy::too_many_arguments)]
    fn build_flow_order(
        &self,
        pool_env: &PoolEnv,
        flow_key: &FlowEpochKey,
        ladder: &FlowLadder,
        w: &mut ShieldedWallet,
        (at, owned): &(u32, Owned),
        tree: &SparsePool5Tree,
        side: FlowSide,
        give: u64,
        limit_tick: u8,
        slot: u64,
    ) -> Result<(Value, [u8; 32], [u8; 32], KeeperFillCap), String> {
        let inst = self.m.step_chain()?.instance();
        let (scope, venue) = (amm::scope(&inst, &pool_env.notes), amm::flow_venue(&pool_env.shielded));
        let gives = if side == FlowSide::Sell { pool_env.amm.asset } else { NATIVE };
        let collateral_per_lot = ladder.collateral(side, limit_tick).ok_or("flow ladder collateral")?;
        let lot_qty = lots_for(ladder, side, limit_tick, owned.note.amount, give)?;
        let actual_give = lot_qty.checked_mul(collateral_per_lot).ok_or("flow give overflow")?;
        let spec = FlowOrderSpec { side, lot_qty, limit_tick };
        let (to_payee, back_payee) = (w.next_payee(), w.next_payee());
        let (paid, mut payout) = amm::pay_to(&to_payee, gives, actual_give, &fresh_secret()?).map_err(|e| format!("flow payout note: {e:?}"))?;
        let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
        let cap_salt: [u8; 24] = fresh_secret()?[..24].try_into().expect("24 bytes");
        let cap = KeeperFillCap { venue_id: venue, spec, collateral_per_lot, amount: actual_give, owner: paid.owner_root, salt: cap_salt, to: payee };
        let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(pool_env.amm.asset));
        payout.cm = escrow.commitment();
        let third = cap.third_output(&escrow, pool_env.shielded.on_l1()).ok_or("flow fee overflow")?;
        let (left, change) = amm::pay_to(&back_payee, gives, owned.note.amount.checked_sub(actual_give).and_then(|n| n.checked_sub(third.amount)).ok_or("flow budget including fee")?, &fresh_secret()?)
            .map_err(|e| format!("flow change note: {e:?}"))?;
        let (ct, flow_admit_hex) = crate::demo_seed::admitted_order(pool_env, flow_key, &cap, self.m.bin_profile())?;
        let until = slot + 40;
        let spend = Spending::new(scope, flow_order_binding_with(&scope, &venue, until, &ct, FlowOrderCrowd::TradeNow), owned, *at, tree, [escrow, left, third], 0)
            .ok_or("flow spend: note not in tree")?
            .prove_for(self.m.bin_profile(), fresh_secret()?, pool_env.shielded.on_l1())
            .map_err(|e| format!("flow spend proof: {e:?}"))?;
        let nf = spend.nullifiers[0];
        let mut body = json!({
            "venueId": hex::encode(venue),
            "until": until.to_string(),
            "spend": hex::encode(spend.to_bytes()),
            "flowCiphertext": hex::encode(ct),
            "flowAdmit": flow_admit_hex,
            "payout": wallet_record_json(&payout),
            "change": wallet_record_json(&change),
            "crowd": FlowOrderCrowd::TradeNow.as_str(),
        });
        if pool_env.shielded.on_l1() {
            body["keeperCap"] = json!(hex::encode(cap.to_bytes()));
        }
        Ok((body, left.commitment(), nf, cap))
    }

    /// The owner of the order with the nullifier `nf` among `went`, which a batch cleared by the state `clearing`, settles it: what it sent.
    fn settle_own_order(&self, pool_env: &PoolEnv, scope: &[u8; 32], went: &[Offered], nf: &[u8; 32], clearing: &Value) -> Result<Value, String> {
        let (_, _, cap, payout) = went.iter().find(|x| x.1 == *nf).ok_or("an order that was met and never went out")?;
        let escrow = crate::flow_claim::escrow_of(pool_env, cap);
        let clear = crate::flow_claim::cleared_at(clearing, &escrow).ok_or("a cleared order whose escrow does not wait")?;
        let body = crate::flow_claim::settlement(pool_env, scope, cap, payout, &clear, self.m.bin_profile())?;
        self.until("an owner's settlement of its order", || match self.ask("/flow-settle", Some(&body)) {
            Ok(_) => Ok(Some(())),
            Err(e) => Ok(crate::flow_claim::cleared_at(&self.ask("/state", None)?, &escrow).is_none().then_some(())).and_then(|done| if done.is_some() { Ok(done) } else { Err(e) }),
        })?;
        Ok(body)
    }

    /// Submit two crossing confidential `FlowCurveOrder`s (`buyer` using the note shielded from L1 + `seller` using USD),
    /// then check the wallet outputs of each processed order or the full renewed note of a side that never traded.
    /// A pool batch may also contain strangers' orders. Its aggregate count is not evidence for these two wallets.
    fn exercise_flow_curve_clearing(
        &self,
        dir: &Path,
        buyer: &mut ShieldedWallet,
        mut buyer_note_cm: [u8; 32],
        pool_env: &PoolEnv,
        network: &Value,
    ) -> Result<FlowReport, String> {
        let scope = amm::scope(&self.m.step_chain()?.instance(), &pool_env.notes);
        let (flow_key, ladder) = pinned_flow_terms(pool_env, network)?;
        let [buyer_gives, seller_gives] = least_offers(&ladder).ok_or("flow ladder collateral")?;

        // Do not request funds for an order this deal can never open.
        fresh_flow_offer(pool_env, self.certified()?.0)?;
        let mut seller = ShieldedWallet::open(dir, "shielded-seller")?;
        let seller_payee = seller.next_payee();
        let mut asked = false;
        self.until("the faucet to pay", || {
            // Whoever did not hear its answer looks whether it has paid.
            if asked {
                self.certified()?;
                if !seller.scan(&self.ask("/state", None)?, pool_env.amm.asset)?.0.is_empty() {
                    return Ok(Some(()));
                }
            }
            asked = true;
            self.ask("/faucet", Some(&json!({ "address": hex::encode(seller_payee.0) }))).map(|_| Some(()))
        })?;
        self.certified()?;

        // Others trade here too, and the sum of a batch's orders is opened and never one of them. So an order may wait for another, be summed with some that it meets no price with, or be met by a
        // stranger's. Whichever is not met is offered anew. Its note is not spent, and as no note is in two sums it is made a new one first.
        let (mut bought, mut sold) = (None, None);
        // The change and the nullifier of each order that went out, bought and sold: the node may have met one and been gone before it said so. Then the change is among the notes, and the order is not offered
        // again.
        let mut offered: [Vec<Offered>; 2] = [vec![], vec![]];
        let mut following: [Option<FollowSwap>; 2] = [None, None];
        // A renewal also spends a note. Remember its exact output before
        // I/O, so loss of its answer cannot trigger another proof.
        let mut renewing: Option<Renewal> = None;
        let vault = self.m.vault_address()?;
        let url = self.m.light_client_url.as_str();
        // Since when one of the two is met and the other is not, and the note that its owner took back then.
        let (mut alone, mut back): (_, Option<Returned>) = (None, None);
        // An exhausted deal is a terminal result of the wait. Transport
        // errors still go through until's normal retry and reconciliation.
        self.until("both flow orders to be met", || {
            let (next, _) = self.certified()?;
            let state = self.ask("/state", None)?;
            let seen = num(&state["batches"])?;
            if seen < next { return Ok(None); }
            let leaves = state["of"]["leaves"].as_array().ok_or("state.of.leaves is not an array")?;
            for ((went, active), done) in offered.iter().zip(&mut following).zip([&mut bought, &mut sold]) {
                if done.is_some() { continue; }
                if let Some(f) = active.as_mut().filter(|f| f.packet.sent() && f.reply.is_null() && f.refusal.is_none()) {
                    let observation = f.packet.advance(url);
                    f.observe(observation);
                }
                if let Some(x) = went.iter().find(|x| leaves.iter().any(|l| l.as_str() == Some(&hex::encode(x.0)))) {
                    // An older change may arrive out of order. Never give it
                    // a batch number or payout from the most recent packet.
                    let v = active.take().filter(|_| went.last().is_some_and(|last| last.0 == x.0 && last.1 == x.1))
                        .map_or(Value::Null, |f| f.reply);
                    *done = Some((v, x.0, x.1));
                }
            }
            if bought.is_some() && sold.is_some() { return Ok(Some(Ok(()))); }
            if let Some(pending) = &mut renewing {
                if !leaves.iter().any(|l| l.as_str() == Some(&hex::encode(pending.note.cm))) {
                    pending.send(self)?;
                    return Ok(None);
                }
                let Renewal { side: i, note, last, .. } = renewing.take().unwrap();
                following[i] = None;
                if last {
                    back = Some(note);
                    return Ok(Some(Ok(())));
                }
                if i == 0 { buyer_note_cm = note.cm; }
            }
            let slot = num(&state["slot"])?;
            let refused = following.iter().flatten().find_map(|f| f.refusal.as_deref());
            if let Some(e) = refused && bought.is_none() && sold.is_none() {
                // One refusal cannot abandon another leg that may have run.
                if following.iter().flatten().any(|f| f.refusal.is_none() && f.packet.sent() && slot <= f.until) {
                    return Ok(None);
                }
                return Ok(Some(Err(format!("local order refusal: {e}. Check both wallets before signing again"))));
            }
            let gives_up = bought.is_some() != sold.is_some()
                && (refused.is_some() || alone.get_or_insert_with(Instant::now).elapsed() >= ALONE);
            // A late reply can still leave change to find or a payout to
            // collect. One leg already met may take back the other as usual.
            if let Err(why) = fresh_flow_offer(pool_env, seen) {
                if following.iter().flatten().any(|f| f.packet.sent() && slot <= f.until) && !gives_up {
                    // A prior submission can still be answered. Never turn a
                    // busy front into a new POST outside the proof window.
                    return Ok(None);
                }
                if bought.is_none() && sold.is_none() {
                    let earlier = if offered.iter().all(Vec::is_empty) { "" } else {
                        ". A previous submission may have run. Check its notes before signing again"
                    };
                    return Ok(Some(Err(format!("{why}{earlier}"))));
                }
                if !gives_up { return Ok(None); }
            }
            let (buyer_notes, tree) = buyer.scan(&state, pool_env.amm.asset)?;
            let (seller_notes, _) = seller.scan(&state, pool_env.amm.asset)?;
            // A matched side already spent its input. Only an outstanding
            // side needs an unspent note for renewal or another offer.
            let buy_owned = bought.is_none().then(|| buyer_notes.iter()
                .find(|(_, o)| o.note.commitment() == buyer_note_cm)
                .ok_or("shielded buyer note not found in /state")).transpose()?;
            let sell_owned = sold.is_none().then(|| seller_notes.iter()
                .rfind(|(_, o)| o.note.asset_id == amm::note_asset(pool_env.amm.asset) && o.note.amount >= seller_gives)
                .ok_or("seller USD note from /faucet not found or too small for 1 lot")).transpose()?;
            for (i, (who, input, asset)) in [(&mut *buyer, buy_owned, NATIVE), (&mut seller, sell_owned, pool_env.amm.asset)].into_iter().enumerate() {
                let active = &following[i];
                let Some((at, owned)) = input else { continue };
                if gives_up || crate::flow_claim::was_in_a_sum(&state, &scope, owned, *at)
                    || active.as_ref().is_some_and(|f| slot > f.until) {
                    // A late spend can outrun a gateway's state. Check this
                    // exact input against certified history before renewal.
                    let nf = pool5_nullifier(&owned.key, &owned.note.commitment(), u64::from(*at), &scope);
                    let (sync, _, _, _) = self.verify_pool_buckets(pool_env, Some((seen.saturating_sub(1), tree.root())))?;
                    if !sync.has_history_for_key(&nf) { return Ok(None); }
                    let (spending, [record, rest]) = crate::flow_claim::renewal(&scope, (owned, *at), asset, &tree, &who.next_payee())?;
                    let spend = spending.prove_for(self.m.bin_profile(), fresh_secret()?, pool_env.shielded.on_l1()).map_err(|e| format!("a renewal: {e:?}"))?;
                    let note = Returned { cm: record.cm, nf: spend.nullifiers[0], amount: owned.note.amount };
                    let body = json!({ "spend": hex::encode(spend.to_bytes()), "kept": wallet_record_json(&record), "rest": wallet_record_json(&rest) });
                    renewing.insert(Renewal::new(i, note, gives_up, body)).send(self)?;
                    return Ok(None);
                }
            }
            let buy = buy_owned.filter(|_| following[0].is_none()).map(|input| self.build_flow_order(pool_env, flow_key, &ladder, buyer, input, &tree, FlowSide::Buy, buyer_gives, BUY_TICK, slot)).transpose()?;
            let sell = sell_owned.filter(|_| following[1].is_none()).map(|input| self.build_flow_order(pool_env, flow_key, &ladder, &mut seller, input, &tree, FlowSide::Sell, seller_gives, SELL_TICK, slot)).transpose()?;
            for ((went, active), order) in offered.iter_mut().zip(&mut following).zip([buy, sell]) {
                if let Some((body, change, nf, cap)) = order {
                    *active = Some(FollowSwap { packet: Packet::new(&vault, &body), refusal: None, reply: Value::Null, until: num(&body["until"])? });
                    went.push((change, nf, cap, body["payout"].clone()));
                }
            }
            // Together, so that one batch may have both. After 429 use
            // exactly these bytes. After uncertainty only poll and scan.
            let [buy, sell] = &mut following;
            std::thread::scope(|s| {
                let threads = [buy, sell].map(|side| side.as_mut().filter(|f| !f.packet.sent()).map(|f| s.spawn(move || {
                    let answer = f.packet.advance(url);
                    let note = match &answer {
                        Observation::Busy => None,
                        Observation::Received => Some("reached the producer queue. Inclusion is unconfirmed."),
                        Observation::Unknown => Some("may have reached a producer. Checking the original order."),
                        Observation::Rejected(_) => Some("was refused here. Checking for an earlier spend."),
                        Observation::Included { result, .. } if result["waits"] == true =>
                            Some("was reported resting. Waiting for clearing."),
                        Observation::Included { .. } => Some("has a batch response. Checking the wallet notes."),
                    };
                    f.observe(answer);
                    note
                })));
                for (side, worker) in ["Buy", "Sell"].into_iter().zip(threads) {
                    if let Some(worker) = worker && let Some(note) = worker.join().map_err(|_| "order worker stopped")? {
                        self.say(format_args!("{side} order {note}"));
                    }
                }
                Ok::<_, String>(())
            })?;
            Ok(None)
        })??;
        self.certified()?;
        let clearing = self.ask("/state", None)?;
        let settle = |done: &Option<(Value, [u8; 32], [u8; 32])>, went: &[Offered]| {
            match done {
                Some((_, _, nf)) if !pool_env.shielded.on_l1() => self.settle_own_order(pool_env, &scope, went, nf, &clearing).map(Some),
                _ => Ok(None),
            }
        };
        let buy_reply = settle(&bought, &offered[0])?;
        let sell_reply = settle(&sold, &offered[1])?;

        // A private settlement can take another batch after clearing. Pin a
        // receipt to a scan after the last owner action, even for one leg.
        let (next, _) = self.certified()?;
        let after = self.until("the wallet state after owner collection", || {
            let state = self.ask("/state", None)?;
            Ok((num(&state["batches"])? >= next).then_some(state))
        })?;
        let seen = num(&after["batches"])?.checked_sub(1).ok_or("no batch")?;
        let (buyer_after, tree) = buyer.scan(&after, pool_env.amm.asset)?;
        let (seller_after, _) = seller.scan(&after, pool_env.amm.asset)?;
        let (sync, _, _, through) = self.verify_pool_buckets(pool_env, Some((seen, tree.root())))?;
        let check = |notes: &[(u32, Owned)], done: &Option<(Value, [u8; 32], [u8; 32])>, went: &[Offered], body: Option<&Value>, asset| {
            let wallet = WalletCheck { notes, scope: &scope, sync: &sync, goods_asset: pool_env.amm.asset };
            if let Some((reply, change, nf)) = done {
                let cap = &went.iter().find(|w| w.0 == *change && w.1 == *nf).ok_or("no matching local order")?.2;
                wallet.processed(cap, change, nf, reply, body)
            } else {
                wallet.renewed(back.as_ref().ok_or("no renewal of the outstanding note")?, asset)
            }
        };
        if bought.is_none() && sold.is_none() { return Err("neither order was processed".into()); }
        let buy = check(&buyer_after, &bought, &offered[0], buy_reply.as_ref(), NATIVE).map_err(|e| format!("buy: {e}"))?;
        let sell = check(&seller_after, &sold, &offered[1], sell_reply.as_ref(), pool_env.amm.asset).map_err(|e| format!("sell: {e}"))?;
        self.until("L1 to cover the order outcomes", || {
            Ok((self.l1.observe_vault()?.seq > through || self.ask(&format!("/light/batch/{through}"), None)?["settled"] == true).then_some(()))
        })?;
        self.verify_oblivious_l1_snapshot(through)?;
        Ok(FlowReport { buy, sell, through })
    }
}

type LightProofParts = (panzk_zkvm::solana_squared::operator::Certificate, panzk_zkvm::solana_squared::batch::Availability);

fn is(what: &str, got: u64, want: u64) -> Result<(), String> {
    if got == want { Ok(()) } else { Err(format!("{what}: {got}, and it should be {want}")) }
}

/// Take it on the network of `manifest`. The users' keys are kept in `dir`, so that nothing they hold is lost.
/// When `manifest.genesis_pool` is present, this also verifies the confidential DeFi path end-to-end:
/// `/v1/oblivious/l1-snapshot`, `/pool/buckets`, `MempoolAction::Shield` into `DRGPOOL5`, single-use GGM `/ggm/ticket` + `SealedGgEnvelope`,
/// and crossing `FlowCurveOrder`s that clear by their sum, are settled by their owners into 2-output `DRGPOOL5` notes, and settle on L1.
///
/// The last line it prints says in which batch each step was, and names the steps that were left out ([`ENVELOPE`], [`ORDERS`], [`NOTE`]): a network may lack what they need. `private_orders` is
/// whether to bring any.
pub fn journey(manifest: &Path, dir: &Path, payer_key: &Path, patience: Duration, private_orders: bool) -> Result<(), String> {
    let j = Journey::open(manifest, payer_key, patience)?;
    let (alice, bob) = (j.user(dir, "alice")?, j.user(dir, "bob")?);
    let salt = |n: u64| Ok::<Root, String>([n, u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes")), 0, 0]);

    j.certified()?;
    let (a, b) = (j.holds(&alice)?, j.holds(&bob)?);

    let units = j.pay_in(&alice, IN)?;
    j.say(format_args!("{IN} lamports are paid into the vault for alice, for {units} units, and she has them"));

    let s = salt(1)?;
    let seq = j.act(&alice, ON, |_| Ok(true), |slot| j.pays(s, &alice, Some(&bob), ON, slot))?;
    j.certified()?;
    is("alice", j.holds(&alice)?, a + IN - ON)?;
    is("bob", j.holds(&bob)?, b + ON)?;
    j.say(format_args!("alice paid bob {ON}, in batch {seq}"));

    let to = bob.address;
    let was = j.l1.balance(&to)?;
    let s = salt(2)?;
    let is_his = |e: &Exit| e.recipient == to && e.amount == OUT;
    let last = j.act(&bob, OUT, |n| Ok(j.paid(n)?.1.iter().any(is_his)), |slot| j.pays(s, &bob, None, OUT, slot))?;
    j.certified()?;
    is("bob", j.holds(&bob)?, b + ON - OUT)?;
    j.say(format_args!("bob takes {OUT} out to L1, in batch {last}"));

    j.until("L1 to settle the batch", || Ok((j.l1.observe_vault()?.seq > last || j.ask(&format!("/light/batch/{last}"), None)?["settled"] == true).then_some(())))?;
    if !j.paid(last)?.1.iter().any(is_his) {
        return Err("the batch pays bob nothing".into());
    }
    j.say(format_args!("L1 settled batch {last}"));
    // Anybody may have L1 pay an exit, and on many networks the faucet does it for everybody.
    j.until("L1 to pay bob", || {
        let Some(all) = j.l1.settled_with(last, |n| j.paid(n))? else { return Ok(Some(())) };
        let index = all.own.clone().find(|i| is_his(&all.exits[*i])).ok_or("the settlement pays bob nothing")?;
        if !j.l1.unclaimed(all.outbox, all.exits.len())?.contains(&index) {
            return Ok(Some(()));
        }
        j.l1.execute_action(&L1Action::ClaimExit { first: all.outbox, exits: all.exits, index }).map(|_| None)
    })?;
    let now = j.l1.balance(&to)?;
    if now < was + OUT {
        return Err(format!("L1 paid bob {} lamports of {OUT}", now.saturating_sub(was)));
    }
    j.say(format_args!("L1 paid bob at {}", Pubkey::new_from_array(to)));

    // Verify oblivious L1 snapshot (vault bytes + certified light header + settlement records).
    let (snap_settled, snap_vault_bytes, snap_records) = j.verify_oblivious_l1_snapshot(last)?;
    j.say(format_args!("verified /v1/oblivious/l1-snapshot at settled={snap_settled} ({snap_vault_bytes} B vault, {snap_records} records)"));

    // Confidential DeFi path when the network has a shielded pool (DRGPOOL5 + oblivious buckets + GGM + FlowCurve).
    let mut shielded_note_cm: Option<String> = None;
    let mut shielded_seq: Option<u64> = None;
    let mut envelope: Option<(u32, u64)> = None;
    let mut flow = None;
    let mut bucket_count: Option<usize> = None;
    if let Some(pool_env) = PoolEnv::of(&j.m)? {
        let network = j.ask("/network", None)?;
        let (_, bucket_epoch, buckets, _) = j.verify_pool_buckets(&pool_env, None)?;
        bucket_count = Some(buckets);
        j.say(format_args!("verified /pool/buckets ({buckets} oblivious epoch buckets, epoch {bucket_epoch})"));

        // Size the shielded note so it covers 1 Buy lot + change when FlowCurve is active.
        let flow_active = !network["flow"].is_null() && pool_env.flow_key.is_some();
        let shield_amt = if flow_active {
            let (_, ladder) = pinned_flow_terms(&pool_env, &network)?;
            least_offers(&ladder).ok_or("flow ladder collateral")?[0].saturating_add(SHIELD_CHANGE_LAMPORTS)
        } else {
            DEFAULT_SHIELD_LAMPORTS
        };
        let mut buyer = ShieldedWallet::open(dir, "shielded-buyer")?;
        let (shield_seq, cm) = j.shield_lamports(&alice, &mut buyer, &pool_env, shield_amt)?;
        shielded_note_cm = Some(hex::encode(cm));
        shielded_seq = Some(shield_seq);
        j.say(format_args!("shielded {shield_amt} lamports into DRGPOOL5 note {} in batch {shield_seq}", hex::encode(cm)));

        if j.m.ticket_slab.is_some() && !network["tickets"].is_null() {
            let (ticket, seq) = j.exercise_ggm_envelope(&alice, &bob, &network)?;
            envelope = Some((ticket, seq));
            j.say(format_args!("single-use GGM ticket {ticket} opened SealedGgEnvelope ({GGM_PAY} lamports to bob) in batch {seq} and refused reuse"));
        }

        if flow_active && private_orders {
            let report = j.exercise_flow_curve_clearing(dir, &mut buyer, cm, &pool_env, &network)?;
            j.say(format_args!("{}", report.summary()));
            flow = Some(report);
        }
    }

    let left_out: Vec<&str> = [(NOTE, shielded_seq.is_none()), (ENVELOPE, envelope.is_none()), (ORDERS, flow.is_none())].into_iter().filter(|s| s.1).map(|s| s.0).collect();
    let end = j.l1.observe_vault()?;
    println!("{}", json!({
        "left_out": left_out,
        "paid_seq": seq,
        "exit_seq": last,
        "shielded_seq": shielded_seq,
        "envelope_seq": envelope.map(|e| e.1),
        "batches_settled": end.seq,
        "vault": Pubkey::new_from_array(j.m.vault_address()?).to_string(),
        "vault_lamports": end.vault_lamports,
        "oblivious_snapshot_settled": snap_settled,
        "oblivious_pool_buckets": bucket_count,
        "shielded_note_cm": shielded_note_cm,
        "ggm_ticket": envelope.map(|e| e.0),
        "flow_outcome": flow.as_ref().map(FlowReport::outcome),
        "flow_orders": flow.as_ref().map(FlowReport::details),
        "flow_cleared_seq": flow.as_ref().and_then(FlowReport::common_batch),
        "flow_clearing_tick": flow.as_ref().and_then(FlowReport::common_tick),
        "seconds": j.begun.elapsed().as_secs(),
    }));
    Ok(())
}

/// Give the network an agent that nobody has the key of, with lamports of its own: its address. Somebody has to pay them in, and that is a user who is made for it. The agent's mind is
/// the network that reads letters.
pub fn seed_agent(dir: &Path, payer_key: &Path, lamports: u64, patience: Duration) -> Result<String, String> {
    crate::demo_seed::seed_agent_idempotent(&dir.join("network.toml"), dir, payer_key, lamports, patience)
}

/// The limits of the journey's two private orders, which meet.
const BUY_TICK: u8 = 80;
const SELL_TICK: u8 = 50;

/// What one lot takes of a note: a buyer pays the clearing's fee beside it.
fn lot_cost(ladder: &FlowLadder, side: FlowSide, limit_tick: u8) -> Option<u64> {
    ladder.collateral(side, limit_tick)?.checked_add(if side == FlowSide::Buy { crate::book::CLEARING_FEE } else { 0 })
}

/// The smallest offers of the journey's buyer and its seller, a lot each.
fn least_offers(ladder: &FlowLadder) -> Option<[u64; 2]> {
    Some([lot_cost(ladder, FlowSide::Buy, BUY_TICK)?, lot_cost(ladder, FlowSide::Sell, SELL_TICK)?])
}

/// The lots that `give` pays for out of a note of `has`.
fn lots_for(ladder: &FlowLadder, side: FlowSide, limit_tick: u8, has: u64, give: u64) -> Result<u64, String> {
    let unit = lot_cost(ladder, side, limit_tick).ok_or("flow ladder collateral")?;
    if give < unit || has < give {
        return Err(format!("note amount {has} insufficient for flow order give={give} (a lot with its fee costs {unit})"));
    }
    Ok(give / unit)
}

#[cfg(test)]
mod tests {
    mod renewal;
    use super::*;

    use dsig_solana_wire::bridge_vault::{BATCH_LEN, BATCH_SEED, VAULT_SEED, VAULT_SPACE, members_root};
    use dsig_solana_wire::samasika::{TIP_BYTES, Tip};
    use panzk_zkvm::solana_squared::batch::publish;
    use panzk_zkvm::solana_squared::operator::Certificate;
    use panzk_zkvm::solana_squared::step::Ledger;

    mod shield_read;

    /// The fee is that of the note which the order's admission proves.
    #[test]
    fn the_smallest_offers_pay_for_a_lot_and_its_fee() {
        let ladder = FlowLadder { base: 15_004, step: 100, size: 1_000 };
        let offers = least_offers(&ladder).unwrap();
        for (side, limit_tick, give) in [(FlowSide::Buy, BUY_TICK, offers[0]), (FlowSide::Sell, SELL_TICK, offers[1])] {
            let lot = ladder.collateral(side, limit_tick).unwrap();
            let to = FlowPayee { money_owner: [1; 32], goods_owner: [1; 32], salt: [2; 24] };
            let cap = KeeperFillCap { venue_id: [3; 32], spec: FlowOrderSpec { side, lot_qty: 1, limit_tick }, collateral_per_lot: lot, amount: lot, owner: [1; 32], salt: [4; 24], to };
            assert_eq!(give, lot + cap.fee_note(&cap.escrow(&[5; 32], &[6; 32])).unwrap().amount);
            assert_eq!(lots_for(&ladder, side, limit_tick, give, give), Ok(1));
            assert!(lots_for(&ladder, side, limit_tick, give, give - 1).is_err());
        }
    }

    /// Last covered batch, first uncovered batch and a later arrival,
    /// using the same uneven stakes as the multi-producer rehearsal.
    #[test]
    fn expired_flow_window_stops_before_funding_or_proving() {
        use std::io::{BufRead as _, Write as _};
        let dir = tempfile::tempdir().unwrap();
        let made = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
            producers: vec![30, 25, 20, 15, 10], seats: 20, tickets: 256,
            max_seqs: 2, first_epoch: Some(2), max_rounds: 1, ticket_bits: 1,
            ..crate::cli::KeygenOptions::new(dir.path().join("weighted"))
        }).unwrap();
        let mut manifest = made.manifest;
        let pool = PoolEnv::of(&manifest).unwrap().unwrap();
        fresh_flow_offer(&pool, 1).unwrap();
        assert!(fresh_flow_offer(&pool, 2).unwrap_err().contains("[0, 2)"));

        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        manifest.light_client_url = format!("http://{}", listener.local_addr().unwrap());
        manifest.save(&made.network).unwrap();
        let mut network = manifest.as_named().unwrap();
        let (key, prices) = pinned_flow_terms(&pool, &network).unwrap();
        assert_eq!(Some(key), pool.flow_key.as_ref());
        assert_eq!(prices, pool.ladder);
        for field in ["base", "step", "size"] {
            let mut changed = network.clone();
            let old = num(&changed["flow"][field]).unwrap();
            changed["flow"][field] = json!((old ^ 1).to_string());
            assert!(matches!(pinned_flow_terms(&pool, &changed), Err(e) if e.contains("ladder")));
        }
        let mut wrong = pool.clone();
        wrong.flow_key.as_mut().unwrap().matrix_seed[0] ^= 1;
        assert!(matches!(pinned_flow_terms(&wrong, &network), Err(e) if e.contains("epochKey")));
        // An advertised longer interval cannot extend the pinned keys.
        network["flow"]["proofWindow"]["endExclusive"] = json!("512");
        let client = Journey::open(&made.network, &made.keys_dir.join("payer.key"), Duration::from_secs(3)).unwrap();
        let mut buyer = ShieldedWallet::open(dir.path(), "shielded-buyer").unwrap();
        let server = std::thread::spawn(move || {
            for (path, body) in [("/next", json!({"seq":"79","slot":"1"})), ("/status", json!({"batches":79}))] {
                let (mut stream, _) = listener.accept().unwrap();
                let mut reader = std::io::BufReader::new(stream.try_clone().unwrap());
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                assert_eq!(line.split_whitespace().take(2).collect::<Vec<_>>(), ["GET", path]);
                loop {
                    line.clear();
                    if reader.read_line(&mut line).unwrap() <= 2 { break; }
                }
                let reply = json!({"ok":body}).to_string();
                write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reply}", reply.len()).unwrap();
            }
        });
        let err = client.exercise_flow_curve_clearing(dir.path(), &mut buyer, [0; 32], &pool, &network).unwrap_err();
        assert!(err.contains(crate::inputs::NO_PAD) && err.contains("next batch 79"), "{err}");
        server.join().unwrap();
        assert!(!dir.path().join("keys/user-shielded-seller.key").exists());
    }

    /// Whoever waits for a batch asks for a number, and never for the history of the notes.
    #[test]
    fn waiting_for_a_batch_reads_no_notes() {
        use std::io::{BufRead as _, Write as _};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let (asked, all) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            // The third batch is certified at the third look.
            let mut looks = 0_usize;
            for s in listener.incoming() {
                let mut s = s.unwrap();
                let mut r = std::io::BufReader::new(s.try_clone().unwrap());
                let (mut first, mut line) = (String::new(), String::new());
                r.read_line(&mut first).unwrap();
                while r.read_line(&mut line).unwrap() > 2 {
                    line.clear();
                }
                let path = first.split(' ').nth(1).unwrap().to_string();
                let said = match &*path {
                    "/next" => json!({ "ok": { "seq": "3", "slot": "9" } }),
                    "/status" => {
                        looks += 1;
                        let batches = [Value::Null, json!(2), json!(3)][looks.min(3) - 1].clone();
                        json!({ "ok": { "batches": batches } })
                    }
                    _ => json!({ "error": "not a small question" }),
                };
                asked.send(path).unwrap();
                let said = said.to_string();
                write!(s, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{said}", said.len()).unwrap();
            }
        });
        let dir = tempfile::tempdir().unwrap();
        let made = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, tickets: 0, ..crate::cli::KeygenOptions::new(dir.path().join("net")) }).unwrap();
        NetworkManifest { light_client_url: url, ..made.manifest }.save(&made.network).unwrap();
        let j = Journey::open(&made.network, &made.keys_dir.join("payer.key"), Duration::from_secs(60)).unwrap();
        assert_eq!(j.certified(), Ok((3, 9)));
        assert_eq!(all.try_iter().collect::<Vec<_>>(), ["/next", "/status"].repeat(3));
    }

    #[test]
    fn oblivious_l1_snapshot_payload_verifies_and_rejects_tampering() {
        let keys: Vec<SigningKey> = (1u8..=4).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let pubkeys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let instance = [0x42; 32];
        let handoff = Handoff {
            instance,
            epoch: 0,
            prev_entry: [0; 32],
            prev_closing_batch: [0; 32],
            members_root: members_root(&HostKeccak256, pubkeys.as_flattened()),
            committee_size: 4,
            fault_bound: 1,
            quorum: 3,
        };
        let data = b"journey snapshot da bytes";
        let (zoda, coded) = publish(data).unwrap();
        let header = Header {
            instance,
            epoch: 0,
            seq: 2,
            prev_state: Ledger::default().commitment(),
            post_state: [0x19; 50],
            zoda,
            inbox: 0,
            inbox_chain: [0; 32],
            exits_root: [0; 32],
            exits_total: 0,
            tip: Tip::from_bytes(&[0; TIP_BYTES]),
            trail: [0; 32],
        };
        let availability = Availability::open(&header, data, &coded).unwrap();
        let msg = cert_message(&header.digest(&HostKeccak256));
        let cert = Certificate {
            members: pubkeys.clone(),
            stakes: vec![],
            signatures: (0..3u32).map(|i| (i, keys[i as usize].sign(&msg).to_bytes())).collect(),
        };
        let mut package = vec![0u8]; // 0 walk steps
        package.extend(header.to_bytes());
        package.extend([cert.members.len() as u8, cert.signatures.len() as u8]);
        package.extend(cert.members.as_flattened());
        package.push(0); // a vote each
        for (i, s) in &cert.signatures {
            package.push(*i as u8);
            package.extend(s);
        }
        package.push(availability.word_vars);
        package.extend(availability.published);
        package.extend(availability.sample.to_bytes());

        let mut vault = vec![0u8; VAULT_SPACE];
        vault[..8].copy_from_slice(VAULT_SEED);
        vault[V_SEQ..V_SEQ + 8].copy_from_slice(&3u64.to_le_bytes());
        vault[V_STATE..V_LAST_BATCH].copy_from_slice(&header.post_state);
        vault[V_LAST_BATCH..V_SEQ].copy_from_slice(&header.leaves(&HostKeccak256));

        let mut record = vec![0u8; BATCH_LEN];
        record[..8].copy_from_slice(BATCH_SEED);
        let minute = crate::l1_snapshot::now() / 60;
        let msg = crate::l1_snapshot::proof::message(&handoff, minute, &vault, &vec![], &vec![(2, record.clone())]).unwrap();
        let mut witness = minute.to_le_bytes().to_vec();
        witness.extend([4, 3]);
        witness.extend(pubkeys.as_flattened());
        witness.push(0); // a vote each
        for (i, key) in keys.iter().take(3).enumerate() {
            witness.push(i as u8);
            witness.extend(key.sign(&msg).to_bytes());
        }
        let payload = json!({
            "inbox": [], "witness_hex": hex::encode(&witness),
            "settled": "3",
            "from": "0",
            "vault_hex": hex::encode(&vault),
            "records": [{ "seq": "2", "data_hex": hex::encode(&record) }],
            "light_hex": hex::encode(&package),
        });
        assert_eq!(verify_oblivious_l1_snapshot_payload(&handoff, &payload, 2).unwrap(), (3, vault.len(), 1));
        assert!(verify_oblivious_l1_snapshot_payload(&handoff, &payload, 3).is_err());

        for (key, value) in [("records", json!([])), ("from", json!("1")), ("light_hex", json!("")), ("witness_hex", json!(""))] {
            let mut bad = payload.clone();
            bad[key] = value;
            assert!(verify_snapshot(&handoff, &bad).is_err(), "{key}");
        }
        for offset in [V_SEQ, V_STATE, V_LAST_BATCH] {
            let mut bad_vault = vault.clone();
            bad_vault[offset] ^= 1;
            let mut bad = payload.clone();
            bad["vault_hex"] = json!(hex::encode(&bad_vault));
            assert!(verify_oblivious_l1_snapshot_payload(&handoff, &bad, 2).is_err(), "tampered offset {offset}");
        }
    }
}
