// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recipient signs a credit that can only be taken beside the payer
//! and the network's credential door, in that order. The payer verifies
//! the credit and the pass before using a one-time key. The exchange is
//! an ordinary AcrossLeg and the result an ordinary /submit action.

use std::path::{Path, PathBuf};

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::ledger_run::{leg_how, update_of};
use panzk_zkvm::solana_squared::credentials::{Admission, Presentation, UNLINKABLE_TRADE_SCOPE, pass_subject, present_machine};
use panzk_zkvm::solana_squared::shielded_note::{bytes, words};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::closing::{Place, credential_door::pass_binding};
use panzk_zkvm::solana_squared::step::{Auth, Moves, Root, narrow, sig_ok, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net};
use panzk_zkvm::uniform_blind_vc::vc_hold;
use serde_json::{Value, json};

use crate::book::{PLAIN, names_of, unhex, why};
use crate::bounty::text;
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact, load_secret_32};
use crate::doors::{Attributes, Doors, DoorsEnv};
use crate::holder::Holder;
use crate::ledger::payment::{finalized, proof_keys, read};
use crate::wire::{AcrossLeg, AcrossProof, MempoolAction};

// Identical fictional attributes for every enrollment. Only the person
// bit and the age range are requested by the pinned policy.
pub(crate) const DEMO: Attributes = [30, 0, 1, 0, 0, 0];

#[derive(Debug, clap::Subcommand)]
pub enum Operation {
    /// Enroll a synthetic credential on a proof localnet. Keep the blind key for pay.
    Enroll {
        #[arg(long)]
        network: PathBuf,
        /// A separate local file containing 32 random bytes in hex.
        #[arg(long)]
        blind: PathBuf,
    },
    /// Check a finalized account and its ledger slot against the local proof vault.
    Account {
        #[arg(long)]
        network: PathBuf,
        /// Hex account address. Defaults to the credential door.
        #[arg(long)]
        address: Option<String>,
    },
    /// Print a signed credit requiring a pass from a holder for this payment.
    Request {
        #[command(flatten)]
        terms: Terms,
        /// Hex address of the account that will pay.
        #[arg(long)]
        payer: String,
    },
    /// Check the requested credit and print the signed payment with its pass for submit.
    Pay {
        #[command(flatten)]
        terms: Terms,
        /// Hex address of the recipient you approve.
        #[arg(long)]
        payee: String,
        /// The signed credit from credentials request.
        #[arg(long)]
        request: PathBuf,
        /// The file used for credentials enroll. Never send this file.
        #[arg(long)]
        blind: PathBuf,
    },
}

#[derive(Debug, clap::Args)]
pub struct Terms {
    /// A trusted localnet network.toml.
    #[arg(long)]
    network: PathBuf,
    /// The signer's ledger key, as for ledger open.
    #[arg(long)]
    key: PathBuf,
    /// Exact credit and debit. The fee is zero.
    #[arg(long)]
    lamports: u64,
    /// Last ledger slot for the payment and pass, inclusive.
    #[arg(long)]
    until: u64,
}

struct Local {
    m: NetworkManifest,
    inst: Root,
    env: DoorsEnv,
    execution: [u8; 32],
}

fn address(s: &str) -> Result<Root, String> {
    Ok(words(&decode_hex_exact("account", s)?))
}

impl Local {
    fn open(path: &Path) -> Result<Self, String> {
        if !path.is_file() {
            return Err("supply a local network.toml".into());
        }
        let m = NetworkManifest::load(path)?;
        for url in [&m.light_client_url, &crate::l1::rpc_url(&m)] {
            if !url.trim_end_matches('/').strip_prefix("http://127.0.0.1:").is_some_and(|p| p.parse::<u16>().is_ok()) {
                return Err("test credential payments require loopback localnet URLs".into());
            }
        }
        let inst = m.step_chain()?.instance();
        let env = DoorsEnv::of(m.genesis_credentials.as_ref().ok_or("no credential door")?, &inst)?;
        let (execution, _) = proof_keys(&m)?;
        Ok(Self { m, inst, env, execution })
    }

    fn blind(&self, path: &Path) -> Result<[u64; 3], String> {
        let seed = load_secret_32(path)?;
        let h = digest50_framed(b"solana-squared.demo-blind/v1", &[&seed, &bytes(&self.inst)]);
        Ok(std::array::from_fn(|i| u64::from_le_bytes(h[8*i..8*i+8].try_into().unwrap())))
    }

    fn account(&self, key: &Root) -> Result<(Account, u64, u64), String> {
        finalized(&self.m, self.m.light_client_url.trim_end_matches('/'), key, &self.execution)
    }

    fn ask(&self, path: &str, body: Option<Value>) -> Result<Value, String> {
        let url = format!("{}{path}", self.m.light_client_url.trim_end_matches('/'));
        let agent = ureq::AgentBuilder::new().redirects(0).timeout(std::time::Duration::from_secs(300)).build();
        let response = match body {
            Some(b) => agent.post(&url).set("Content-Type", "application/json").send_string(&b.to_string()),
            None => agent.get(&url).call(),
        };
        let mut v: Value = match response {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().map_err(why)?,
            Err(e) => return Err(e.to_string()),
        };
        v.get_mut("ok").map(Value::take).ok_or_else(|| v["error"].as_str().unwrap_or("no answer").to_owned())
    }

    // The issuer can sign more than one list in a day. Reconstruct its
    // entries and require the resulting commitment in the finalized vault.
    fn replay(&self, batches: u64, door: &VkAccount) -> Result<Doors, String> {
        let mut d = Doors::new(&self.env)?;
        for seq in 0..batches {
            let v = self.ask(&format!("/light/batch/{seq}"), None)?;
            let data = unhex("batch data", text(&v, "data_hex")?)?;
            for e in names_of(&data).ok_or("invalid batch data")?.doors {
                d.apply(&self.env, &e)?;
            }
        }
        if wide(&d.leg_commitment(&self.env.bound)) != door.commitment {
            return Err("issuer history does not open the settled credential door".into());
        }
        Ok(d)
    }
}

impl Operation {
    pub fn run(self) -> Result<(), String> {
        let (terms, other, pay) = match self {
            Self::Enroll { network, blind } => {
                let l = Local::open(&network)?;
                let hold = vc_hold(&l.blind(&blind)?);
                l.ask("/credentials/enroll", Some(json!({ "attrs": DEMO.map(|v| v.to_string()), "hold": hex::encode(hold) })))?;
                eprintln!("Enrollment submitted. Pay checks membership against the settled issuer list.");
                return Ok(());
            }
            Self::Account { network, address: key } => {
                let l = Local::open(&network)?;
                let key = key.as_deref().map(address).transpose()?.unwrap_or(l.env.bound.account);
                let (a, slot, batches) = l.account(&key)?;
                let v = a.as_vk().ok_or("not a key account")?;
                println!("{}", json!({
                    "address": hex::encode(bytes(&key)), "slot": slot, "batches": batches, "nonce": v.nonce,
                    "commitment": hex::encode(v.commitment), "lamports": net(&a.holds(), NATIVE).to_string(),
                }));
                return Ok(());
            }
            Self::Request { terms, payer } => (terms, address(&payer)?, None),
            Self::Pay { terms, payee, request, blind } => (terms, address(&payee)?, Some((request, blind))),
        };
        let l = Local::open(&terms.network)?;
        let me = Holder::load(&terms.key, &l.inst)?;
        let keys = if pay.is_some() { [me.account, other] } else { [other, me.account] };
        let (door, slot, batches) = l.account(&l.env.bound.account)?;
        let (from, s1, n1) = l.account(&keys[0])?;
        let (to, s2, n2) = l.account(&keys[1])?;
        if (s1, n1) != (slot, batches) || (s2, n2) != (slot, batches) {
            return Err("ledger advanced while reading the accounts. Try again".into());
        }
        let p = Payment::new(l.inst, &l.env, keys, [&from, &to, &door], slot, terms.lamports, terms.until)?;
        let result = if let Some((request, blind)) = pay {
            let credit = read(&request)?;
            let d = l.replay(batches, p.door)?;
            let action = p.pay(&me, credit, &d, l.blind(&blind)?)?;
            serde_json::to_string(&action).map_err(why)?
        } else {
            serde_json::to_string(&p.request(&me)?).map_err(why)?
        };
        eprintln!("{} lamports from {} to {} with a pass through ledger slot {}, fee 0",
            terms.lamports, hex::encode(bytes(&keys[0])), hex::encode(bytes(&keys[1])), terms.until);
        println!("{result}");
        Ok(())
    }
}

pub(crate) struct Payment<'a> {
    inst: Root,
    env: &'a DoorsEnv,
    keys: [Root; 2],
    accounts: [&'a VkAccount; 2],
    door: &'a VkAccount,
    slot: u64,
    amount: i64,
    until: u64,
}

impl<'a> Payment<'a> {
    pub(crate) fn new(inst: Root, env: &'a DoorsEnv, keys: [Root; 2], [from, to, door]: [&'a Account; 3], slot: u64, amount: u64, until: u64) -> Result<Self, String> {
        if keys[0] == keys[1] || keys.contains(&env.bound.account) || amount == 0 || amount >= 1 << 62
            || net(&from.holds(), NATIVE) < i128::from(amount) || net(&to.holds(), NATIVE) + i128::from(amount) >= 1 << 62
        {
            return Err("use distinct accounts with room for the exact payment".into());
        }
        if slot >= until {
            return Err("the last payment slot has passed".into());
        }
        if leg_how(0, until - (slot + 1)).is_none() {
            return Err("the payment deadline is too far ahead for a signed leg".into());
        }
        let plain = |a: &'a Account| a.as_vk().filter(|v| v.floor.is_none() && v.commitment == wide(&PLAIN)).ok_or("expected a plain ledger account");
        let door = door.as_vk().filter(|v| v.vk == wide(&env.bound.key.bound_vk())).ok_or("wrong credential door key")?;
        Ok(Self { inst, env, keys, accounts: [plain(from)?, plain(to)?], door, slot, amount: amount as i64, until })
    }

    // tx_of commits to the ordered accounts, but not their amounts.
    // Give each request a salt with the exact price, deadline and the
    // unique one-time nonce of the credit. No other fees or assets.
    pub(crate) fn transaction(&self, credit_nonce: u64) -> (Root, Root) {
        let salt = [u64::from_le_bytes(*b"passpay1"), credit_nonce, self.amount as u64, self.until];
        let tx = tx_of(&salt, &[], [self.keys[0], self.keys[1], self.env.bound.account].into_iter());
        (salt, tx)
    }

    fn digest(&self, side: usize, nonce: u64, tx: Root) -> Result<Root, String> {
        let vk = narrow(&self.accounts[side].vk).ok_or("not a ledger key")?;
        let moves = Moves::lamports(if side == 0 { -self.amount } else { self.amount });
        Claim::Leg { tx, key: self.keys[side], commitment: PLAIN, moves, before: PLAIN, vk, nonce, slot: self.until }
            .digest(&self.inst).ok_or_else(|| "invalid payment leg".into())
    }

    fn leg(&self, side: usize, shown: AcrossProof) -> AcrossLeg {
        let lamports = if side == 0 { -self.amount } else { self.amount };
        AcrossLeg { account: self.keys[side], commitment: PLAIN, lamports, asset: NATIVE, amount: 0, shown }
    }

    fn sign(&self, who: &Holder, side: usize, tx: Option<Root>) -> Result<AcrossLeg, String> {
        let v = self.accounts[side];
        if who.account != self.keys[side] || who.due(v)? {
            return Err("run ledger open with the correct key to renew it first".into());
        }
        let turn = who.turn(v, 0)?;
        if turn.change().is_some() {
            return Err("renew the key with ledger open first".into());
        }
        let tx = tx.unwrap_or_else(|| self.transaction(turn.nonce).1);
        let auth = turn.sign_until(&self.digest(side, turn.nonce, tx)?, self.until)?;
        Ok(self.leg(side, AcrossProof::OneTime(auth)))
    }

    pub(crate) fn request(&self, payee: &Holder) -> Result<AcrossLeg, String> {
        self.sign(payee, 1, None)
    }

    pub(crate) fn check(&self, credit: &AcrossLeg) -> Result<(Root, Root), String> {
        let AcrossProof::OneTime(auth) = &credit.shown else { return Err("expected a signed credit".into()) };
        let Some(Auth::SignedUntil(sig, until)) = Auth::signed_from(&unhex("credit", auth)?) else { return Err("expected a credit with a deadline".into()) };
        let now = self.accounts[1].nonce;
        let (salt, tx) = self.transaction(sig.nonce);
        let vk = narrow(&self.accounts[1].vk).ok_or("not a ledger key")?;
        if credit != &self.leg(1, credit.shown.clone()) || until != self.until
            || sig.nonce.checked_sub(now).and_then(|skip| update_of(now, skip)) != Some(sig.nonce)
            || !sig_ok(&vk, sig.nonce, &self.digest(1, sig.nonce, tx)?, &sig)
        {
            return Err("credit does not authorize this exact payment with a pass".into());
        }
        Ok((salt, tx))
    }

    pub(crate) fn pay(&self, payer: &Holder, credit: AcrossLeg, doors: &Doors, blind: [u64; 3]) -> Result<MempoolAction, String> {
        let (salt, tx) = self.check(&credit)?;
        let c = doors.held(self.env, DEMO, blind)?;
        let account = self.env.bound.account;
        let until = self.until;
        let binding = pass_binding(self.inst, account, tx, until);
        let subject = pass_subject(&bytes(&tx), until);
        let shown = present_machine(&self.env.polls.policy, &c, &UNLINKABLE_TRADE_SCOPE, &subject, &bytes(&binding), None, fresh_secret()?)?;
        let a = Admission { presentation: Presentation::UniformBlindMachine(shown), innocence: None };
        let admission_hex = hex::encode(a.to_bytes()?);
        let place = Place { tx, nonce: self.door.nonce, slot: self.slot + 1, key: account, inst: self.inst };
        doors.pass(self.env, place, until, &admission_hex, &*crate::core::credential_descriptor()?)?;
        let pass = AcrossLeg { account, commitment: [0; 4], lamports: 0, asset: NATIVE, amount: 0, shown: AcrossProof::Pass { until, admission_hex } };
        let debit = self.sign(payer, 0, Some(tx))?;
        Ok(MempoolAction::AcrossInstances { salt, fee: 0, legs: vec![debit, credit, pass] })
    }
}
