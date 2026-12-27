// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared escape` out of a vault that settled by proofs, which pays on a receipt ([`crate::l1::way_out`]). There a Solana address signs for what is its own: so nothing that waits for another key can be sent to an address where
//! nobody signs.
//!
//! * An account leaves whole by its holder's word: a Solana address's own key, an Ed25519 key, the last one-time key.
//! * **A treasury** leaves by updates of its circuit ([`Treasury`]), and **an account under a book's key** by proofs that its holder has made and L1 has checked ([`Legs`]). One receipt is for all of the steps, and the vault pays an account once.
//!   So what a last step leaves in the account stays in the vault for good: the command says how much that is, and asks ([`agreed`]).
//! * The same out of a ledger inside the network's ([`Inside`]), where what the holder signs or proves names that ledger.

use std::io::{BufRead as _, IsTerminal as _, Write as _};

use dsig_solana_wire::escape_item::{self as item, Down};
use dsig_solana_wire::ledger_run::bytes;
use panzk_zkvm::solana_squared::step::Ledger;
use panzk_zkvm::solana_squared::step::child::Code;
use panzk_zkvm::solana_squared::step::l1_claims::LastUpdate;
use panzk_zkvm::solana_squared::{Account, vault};
use panzk_zkvm::vk_refine::CircuitDesc;
use serde::Deserialize;

use super::*;
use crate::l1::way_out::{Below, Holder as WayOutBy, Leg, Update, WayOut};

/// The committee program records a paid address, a keyed balance's running count,
/// or the amount paid from a particular path. Read only this vault's own records.
fn record<R: L1Rpc>(l1: &VaultClient<R>, tag: &[u8; 8], name: &[u8; 32]) -> Result<(Pubkey, Option<Vec<u8>>), String> {
    let at = Pubkey::find_program_address(&[tag, &l1.vault_address, name], &Pubkey::new_from_array(l1.program_id)).0;
    let Some(a) = l1.account(&at)?.filter(|a| a.owner == l1.program_id) else { return Ok((at, None)) };
    let payload = a.data.strip_prefix(&tag[..]).ok_or_else(|| format!("unexpected payment record at {at}"))?;
    Ok((at, Some(payload.to_vec())))
}

fn went<R: L1Rpc>(l1: &VaultClient<R>, key: &[u8; 32]) -> Result<(Pubkey, wind_out::Went), String> {
    let (at, data) = record(l1, dsig_solana_wire::bridge_vault::WENT_SEED, key)?;
    let paid = match data {
        Some(b) => wind_out::Went::read(b.as_slice().try_into().map_err(|_| format!("invalid payment count at {at}"))?),
        None => wind_out::Went::default(),
    };
    Ok((at, paid))
}

fn remaining(at: Pubkey, held: u64, paid: u64) -> Result<u64, String> {
    match held.checked_sub(paid) {
        None => Err(format!("payment record {at} exceeds the frozen balance")),
        Some(0) => Err(format!("already paid by this vault (record {at}). No further payment is due.")),
        Some(n) => Ok(n),
    }
}

pub(super) fn committee_due<R: L1Rpc>(l1: &VaultClient<R>, key: &[u8; 32], plain: bool, held: u64) -> Result<u64, String> {
    if plain {
        let (at, mark) = record(l1, dsig_solana_wire::bridge_vault::ESCAPE_SEED, key)?;
        if mark.is_some() {
            // An unmade treasury can have marked this address on a partial payment.
            let (_, before) = went(l1, key)?;
            if before.paid != 0 && before.paid < held {
                return Err(format!("already paid {} of {held} lamports. This command cannot continue a treasury on a committee vault", before.paid));
            }
            return remaining(at, held, held);
        }
        return Ok(held);
    }
    let (at, before) = went(l1, key)?;
    remaining(at, held, before.paid)
}

fn below_balance(vault: &[u8; 32], state: &[u8], inbox: u64, way: &[[u8; 32]], at: &[u8; 32], before: wind_out::Went, data: &[u8]) -> Result<u64, String> {
    const BAD: &str = "the child path, account or amount does not match the frozen ledger";
    let (&depth, rest) = data.split_first().ok_or(BAD)?;
    if !(1..=wind_out::MAX_WAY).contains(&way.len()) || depth as usize != way.len() { return Err(BAD.into()); }
    let mut r = dsig_solana_wire::claim_run::Reader(rest);
    let mut here = wind_out::Way::of(vault, state, inbox).map_err(|_| BAD)?;
    for (i, address) in way.iter().enumerate() {
        let inst = here.instance(&mut r).map_err(|_| BAD)?;
        if inst.key != key_of(address) { return Err(BAD.into()); }
        let moved = if i == 0 { before } else { wind_out::Went::default() };
        here = here.down(&inst, &moved, &mut r).map_err(|_| BAD)?;
    }
    let account = here.account(&mut r).map_err(|_| BAD)?;
    if account.key != key_of(at) || !r.0.is_empty() { return Err(BAD.into()); }
    Ok(account.lamports)
}

pub(super) fn committee_below_due<R: L1Rpc>(l1: &VaultClient<R>, vault: &L1VaultSnapshot, way: &[[u8; 32]], key: &[u8; 32], data: &[u8]) -> Result<u64, String> {
    let (_, before) = went(l1, way.first().ok_or("empty child path")?)?;
    let held = below_balance(&l1.vault_address, &vault.state, vault.inbox, way, key, before, data)?;
    let name = name_along(&l1.vault_address, &[way, &[*key]].concat());
    let (at, paid) = record(l1, dsig_solana_wire::crossing::PORT_SEED, &name)?;
    let n = match paid {
        Some(b) => u64::from_le_bytes(b.try_into().map_err(|_| format!("invalid payment count at {at}"))?),
        None => 0,
    };
    remaining(at, held, n)
}

/// What the options say of how the account leaves.
#[derive(Clone, Copy, Default)]
pub struct By<'a> {
    pub signer_key: Option<&'a Path>,
    pub one_time_key: Option<&'a Path>,
    pub recovery_code: Option<&'a Path>,
    /// Where the account was not made, the number that its address is of.
    pub number: u64,
    /// Optional explicit bridged mint when withdrawing a dynamically registered L1 token.
    pub mint: Option<Pubkey>,
    /// Optional frozen outer ledger (from ZODA recovery) for resolving dynamic `--mint` bridge openings.
    pub bridge_ledger: Option<&'a Ledger>,
    pub program_key: Option<&'a Path>,
    pub spl_account: Option<&'a Path>,
    pub home_below: Option<&'a Path>,
    pub treasury: Option<&'a Path>,
    pub legs: Option<&'a Path>,
    pub lamports: Option<u64>,
    pub step: Option<u64>,
    pub leaves: Option<u64>,
}

/// The existing OWNER and RUNS encodings. The latter runs the program on the committed state.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProgramKey {
    circuit: String,
    program: Option<String>,
    code: Option<String>,
    state: Option<u64>,
}

impl ProgramKey {
    fn opening(&self, tag: u64) -> Result<(u8, Vec<u8>), String> {
        let circuit = decode_hex_exact::<50>("circuit", &self.circuit)?;
        match (tag, &self.program, &self.code, self.state) {
            (5, Some(p), None, None) => Ok((wind_out::OWNER, [decode_hex_exact::<50>("program", p)?, circuit].concat())),
            (6, None, Some(c), Some(n)) => {
                let code = hex::decode(c).map_err(|e| e.to_string())?;
                Ok((wind_out::RUNS, [&circuit[..], &n.to_le_bytes(), &code].concat()))
            }
            (5, ..) => Err("supply program and circuit digests for a key without a floor".into()),
            (6, ..) => Err("supply circuit digest, program code and state for a key with a floor".into()),
            _ => Err("a program key needs an existing keyed account".into()),
        }
    }
}

/// The records that a program saved when its account went down. Each departure
/// is the child address, prior owner and prior digest, in path order.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Home {
    number: u64,
    owner_hex: String,
    data_hex: String,
    gone_hex: Vec<String>,
}

/// What the owner of a treasury has of it, in a file.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Treasury {
    /// The digest of its floor, 50 bytes in hex.
    floor: String,
    /// The code of its circuit, in hex, as `treasury_create` has it.
    circuit: String,
    /// The lamports that it had released in the settled state.
    released: u64,
}

/// One leg of an account under a book's key, in a file with all of them, in order.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegOf {
    /// The account's commitment after it, 32 bytes in hex.
    after: String,
    lamports: u64,
    /// Solana's slot that the proof is for: at most 9,000 ago when it is shown.
    slot: Option<u64>,
    /// The account in which the program of last proofs has the finished check of it. Without one the command says what the proof has to be of.
    checked: Option<String>,
}

/// An account of a settled ledger.
struct Settled {
    opening: Vec<u8>,
    lamports: u64,
    account: Option<Account>,
    /// Bridged L1 token metadata and registry opening when the account holds a registered L1 token.
    bridged: Option<escape_door::OwnedBridgedToken>,
    /// Of a program that came down: the number that it left L1 under, whose it is, and its bytes.
    program: Option<(u64, [u8; 32], Vec<u8>)>,
}

impl Settled {
    /// As a light client shows it.
    fn shown(v: &Value) -> Result<Self, String> {
        let raw = |v: &Value| hex::decode(v.as_str().unwrap_or("")).map_err(|e| e.to_string());
        let encoded = raw(["self", "one_time"].iter().map(|k| &v["escape"][k]).find(|o| o.is_string()).ok_or("the settled ledger has no such account")?)?;
        let opening = encoded.get(1..).ok_or("empty account opening")?.to_vec();
        let program = match v["owner_hex"].as_str() {
            Some(owner) => {
                let number = v["number"].as_str().and_then(|n| n.parse().ok()).ok_or("the light client does not say under which number the account left L1")?;
                Some((number, decode_hex_exact("owner_hex", owner)?, raw(&v["data_hex"])?))
            }
            None => None,
        };
        let held = raw(&v["account_hex"])?;
        Ok(Settled {
            opening,
            lamports: v["lamports"].as_str().and_then(|n| n.parse().ok()).ok_or("the light client says of no lamports there")?,
            account: Some(Account::read(&mut &held[..]).ok_or("invalid settled account")?),
            bridged: escape_door::OwnedBridgedToken::from_json(v)?,
            program,
        })
    }

    /// Out of a ledger that is at hand.
    fn of(l: &Ledger, key: &Root) -> Result<Self, String> {
        const NONE: &str = "that ledger has no such account";
        let account = l.get(key).ok_or(NONE)?.clone();
        let opening = l.escape(key, wind_out::SELF).ok_or(NONE)?.split_off(1);
        Ok(Settled { opening, lamports: u64::try_from(net(&account.holds(), NATIVE)).unwrap_or(0), account: Some(account), bridged: None, program: None })
    }

    /// The account of a key, or none where lamports wait for one.
    fn keyed(&self) -> Option<&panzk_zkvm::solana_squared::VkAccount> {
        self.account.as_ref().and_then(Account::as_vk)
    }

    /// The slot of the settled ledger, which is in every opening of it.
    fn slot(&self) -> Result<u64, String> {
        const AT: usize = 2 * 32 + 2 * 8;
        Ok(u64::from_le_bytes(self.opening.get(AT..AT + 8).and_then(|b| b.try_into().ok()).ok_or("an opening cut short")?))
    }
}

/// The ledgers that lead from the network's own to where the account is, each with what opens its record in the one before.
pub struct Inside {
    keys: Vec<[u8; 32]>,
    ledgers: Vec<Ledger>,
    openings: Vec<Vec<u8>>,
    code: Code,
}

impl Inside {
    /// `first` is the state of the first of `way` with all that is inside it, and `opening` what opens its account in the settled ledger.
    pub fn of(m: &NetworkManifest, way: &[[u8; 32]], first: &crate::below::Kept, opening: Vec<u8>) -> Result<Self, String> {
        let code = Code { tree: m.execution.tree()?.ok_or("this network has no ledgers inside it")? };
        let (mut kept, mut ledgers, mut openings) = (first, vec![first.ledger.clone()], vec![opening]);
        for k in &way[1..] {
            let at = key_of(k);
            openings.push(Settled::of(&kept.ledger, &at)?.opening);
            kept = kept.below.get(&at).ok_or_else(|| format!("no ledger that settled is at {}", Pubkey::new_from_array(*k)))?;
            ledgers.push(kept.ledger.clone());
        }
        Ok(Inside { keys: way.to_vec(), ledgers, openings, code })
    }

    fn last(&self) -> &Ledger {
        self.ledgers.last().expect("a ledger")
    }

    fn below(&self) -> Below<'_> {
        let down = |(l, opening): (&Ledger, _)| Down { opening, program: Code::program(), tree: self.code.tree, inbox: l.inbox };
        Below { keys: self.keys.clone(), way: self.ledgers.iter().zip(self.openings.iter().map(Vec::as_slice)).map(down).collect() }
    }
}

/// A last step that leaves `rest` of the `held` lamports in the account leaves them in the vault for good, so it is agreed to by their number: by `--leaves`, or by whoever is asked.
fn agreed(rest: u64, held: u64, leaves: Option<u64>, ask: impl FnOnce(&str) -> Result<Option<String>, String>) -> Result<(), String> {
    if rest == 0 {
        return if leaves.unwrap_or(0) == 0 { Ok(()) } else { Err("nothing stays in the account, and --leaves says that something does".into()) };
    }
    let told = format!("{rest} of the account's {held} lamports stay in the vault FOR GOOD: it pays an account once, and nobody can take them out after these steps");
    match leaves {
        Some(n) if n == rest => Ok(()),
        Some(n) => Err(format!("{told}. --leaves says {n}")),
        None => match ask(&format!("{told}. Type {rest} to leave them there: "))? {
            Some(said) if said.trim() == rest.to_string() => Ok(()),
            Some(_) => Err("nothing was sent".into()),
            None => Err(format!("{told}. If that is meant, say so with --leaves {rest}")),
        },
    }
}

/// What somebody at the terminal answers, or none where nobody is.
fn asked(what: &str) -> Result<Option<String>, String> {
    let stdin = std::io::stdin();
    if !stdin.is_terminal() {
        return Ok(None);
    }
    eprint!("{what}");
    std::io::stderr().flush().map_err(|e| e.to_string())?;
    let mut line = String::new();
    stdin.lock().read_line(&mut line).map_err(|e| e.to_string())?;
    Ok(Some(line))
}

fn read<T: for<'a> Deserialize<'a>>(f: &Path) -> Result<T, String> {
    std::fs::read(f).map_err(|e| e.to_string()).and_then(|b| serde_json::from_slice(&b).map_err(|e| e.to_string())).map_err(|e| format!("{}: {e}", f.display()))
}

/// The updates that release `total` lamports in steps of at most `each`, signed by `owner` for `to` out of the ledger `name`.
fn updates(t: &Treasury, name: &[u8; 32], key: &Root, to: &[u8; 32], owner: &SigningKey, total: u64, each: u64) -> Result<Vec<Update>, String> {
    let floor = decode_hex_exact("floor", &t.floor)?;
    let circuit = hex::decode(&t.circuit).ok().and_then(|b| CircuitDesc::from_code(&b)).ok_or("circuit: not the code of a circuit")?;
    if each == 0 {
        return Err("a step of nothing".into());
    }
    let (mut all, mut paid) = (vec![], 0);
    while paid < total {
        let (lamports, from) = (each.min(total - paid), t.released.checked_add(paid).ok_or("a count too large")?);
        let after = from.checked_add(lamports).ok_or("a count too large")?;
        let wires = circuit.solve(from, after).map_err(|e| format!("the treasury's circuit has no update that releases {lamports} lamports from the count {from} ({e:?}): name --lamports, or --step for how many at a time"))?;
        let shows = LastUpdate { floor: &floor, circuit: &circuit, settled: t.released, paid, lamports }.data(&wires).map_err(|e| format!("the update: {e:?}"))?;
        paid += lamports;
        let message = wide(&item::release(name, key, to, from, after, paid == total)).to_vec();
        all.push(Update { signature: owner.sign(&message).to_bytes(), by: owner.verifying_key().to_bytes(), message, shows, lamports });
    }
    Ok(all)
}

/// The account at `address` leaves for `to`, out of the network's own ledger or the one that `inside` leads to.
#[allow(clippy::too_many_arguments)]
pub fn leave<R: L1Rpc>(m: &NetworkManifest, l1: &VaultClient<R>, address: Pubkey, to: Option<Pubkey>, by: By<'_>, inside: Option<&Inside>, v: Option<&Value>) -> Result<(), String> {
    let (at, key) = (address.to_bytes(), key_of(&address.to_bytes()));
    let mut a = match (inside, v) {
        (Some(i), _) => Settled::of(i.last(), &key)?,
        (None, Some(v)) => Settled::shown(v)?,
        (None, None) => return Err("nobody shows the account".into()),
    };
    let below = inside.map(Inside::below);
    let vault = m.vault_address()?;
    let name = inside.map_or(vault, |i| name_along(&vault, &i.keys));
    let head = l1.head()?;
    if !head.can_wind_out() { return Err("the vault still settles: leave by an exit".into()); }
    let rec = crate::l1::way_out::opened(&head.state, head.consumed, below.as_ref(), &key, &a.opening)?;
    let tok_bal = crate::l1::way_out::bridged::token_balance(&rec);
    // Match bridged opening strictly to THIS account's own token asset (never blindly attach a parent holding account's token to a SOL-only child account!).
    if let Some((asset, _)) = tok_bal {
        let matches_asset = |bt: &escape_door::OwnedBridgedToken| {
            panzk_zkvm::solana_squared::step::l1_asset(&dsig_solana_wire::claim_run::dg(&bt.mint), bt.decimals) == asset
        };
        if a.bridged.as_ref().is_none_or(|bt| !matches_asset(bt)) {
            a.bridged = None;
            if let Some(v_parent) = v
                && let Some(bt) = escape_door::OwnedBridgedToken::from_json(v_parent)?
                && matches_asset(&bt)
            {
                a.bridged = Some(bt);
            }
        }
        if a.bridged.is_none()
            && let Some(ledger) = by.bridge_ledger
            && let Some(acc) = a.account.as_ref()
        {
            let dec = by.mint.and_then(|pm| l1.token_decimals(&pm.to_bytes()).ok());
            a.bridged = escape_door::OwnedBridgedToken::from_ledger(ledger, acc, &m.bridged_mints, by.mint, dec);
        }
    } else {
        a.bridged = None;
    }
    if crate::l1::way_out::amount(&rec)? != a.lamports || (a.lamports == 0 && tok_bal.is_none()) {
        return Err("the amount is zero or differs from the frozen opening".into());
    }
    if let Some(v) = a.keyed() {
        if !matches!(rec[2][0], 5 | 6) || wide(&rec[1]) != v.vk || rec[2][1] != v.nonce || wide(&rec[4]) != v.commitment {
            return Err("the key, nonce or commitment differs from the frozen opening".into());
        }
    } else if matches!(rec[2][0], 5 | 6) { return Err("missing settled key".into()); }
    let out = |to: [u8; 32], unmade: Option<&wind_out::Unmade>, holder: WayOutBy<'_>| l1.way_out_along(
        m, &WayOut { key, to, opening: &a.opening, unmade, holder },
        below.as_ref().map_or(&[], |b| b.keys.as_slice()), below.as_ref().map_or(&[], |b| b.way.as_slice()),
    );
    let went = |n: u64, to: &[u8; 32], units: u64| println!("{n} lamports of {address} went to {} ({units} units)", Pubkey::new_from_array(*to));
    if let Some(f) = by.spl_account {
        let raw: [u8; 165] = std::fs::read(f).map_err(|e| e.to_string())?.try_into().map_err(|_| "expected a 165-byte classic SPL account")?;
        let owner = load_ed25519_signing_key(by.signer_key.ok_or("the SPL owner signs with --signer-key")?)?;
        let pair = solana_keypair::Keypair::new_from_array(owner.to_bytes());
        let dest = owner.verifying_key().to_bytes();
        if to.is_some_and(|t| t.to_bytes() != dest) || raw[32..64] != dest {
            return Err("only the signing SPL owner may receive these lamports".into());
        }
        has_room(l1, &dest, a.lamports)?;
        went(a.lamports, &dest, out(dest, None, WayOutBy::Token(&pair, &raw))?);
        return Ok(());
    }
    if rec[2][0] == 2 && rec[1] != dsig_solana_wire::ledger_run::EMPTY_DATA {
        return Err("for a live classic SPL account use --spl-account and its owner's --signer-key".into());
    }
    if rec[2][0] == 3 { return Err("there is no receipt for a mint".into()); }
    if let Some(f) = by.home_below {
        if to.is_some_and(|t| t != address) { return Err("a program account goes only to its own address".into()); }
        let i = inside.ok_or("--home-below requires a child path")?;
        let home: Home = read(f)?;
        let owner = decode_hex_exact("owner_hex", &home.owner_hex)?;
        let data = hex::decode(&home.data_hex).map_err(|e| e.to_string())?;
        let gone = home.gone_hex.iter().map(|h| decode_hex_exact::<96>("gone_hex", h)).collect::<Result<Vec<_>, _>>()?;
        let parent = match v {
            Some(recovered) => Settled::shown(recovered)?,
            None => Settled::shown(&account(m, &at)?)?,
        };
        let openings = i.ledgers.iter().map(|l| Settled::of(l, &key).map(|a| a.opening)).collect::<Result<Vec<_>, _>>()?;
        let units = out(at, None, WayOutBy::Home { number: home.number, owner, data: &data, parent: &parent.opening, gone: &gone, openings: &openings })?;
        println!("the account {address} is on L1 again with {} lamports, for its program to fetch ({units} units)", a.lamports);
        return Ok(());
    }
    if let Some((number, owner, data)) = &a.program {
        if to.is_some_and(|t| t != address) || by.program_key.is_some() || by.treasury.is_some() || by.legs.is_some() {
            return Err("a program account returns only to its own address, without steps".into());
        }
        let units = out(at, None, WayOutBy::Guest { number: *number, owner: *owner, data })?;
        println!("the account {address} is on L1 again with {} lamports, for its program to fetch ({units} units)", a.lamports);
        return Ok(());
    }

    if rec[2][0] == 1 && rec[1] != dsig_solana_wire::ledger_run::EMPTY_DATA {
        return Err("a program account needs its original L1 crossing record. For a child use --home-below. Other program data has no receipt".into());
    }

    // By steps.
    let steps_to = || to.filter(|t| *t != address).map(|t| t.to_bytes()).ok_or("name --to: the address of an account of a key is one where nobody signs on L1");
    if let Some(f) = by.program_key {
        let to = steps_to()?;
        let (kind, shows) = read::<ProgramKey>(f)?.opening(rec[2][0])?;
        let owner = load_ed25519_signing_key(by.signer_key.ok_or("the program's owner signs with --signer-key")?)?;
        let pk = owner.verifying_key().to_bytes();
        let opening = wind_out::Escape { by: kind, key, vk: rec[1], commitment: rec[4], lamports: a.lamports, nonce: rec[2][1], slot: a.slot()?, bare: false };
        let consent = opening.asks(&name, &to, 0, &shows).map_err(|e| format!("the settled program or state does not match ({e:?})"))?;
        if !consent.of(&rec[1], &pk) { return Err("the program, circuit or signer differs from the settled key".into()); }
        if a.lamports > 0 {
            has_room(l1, &to, a.lamports)?;
        }
        let signature = owner.sign(&consent.message).to_bytes();
        let sol_id = if below.is_some() {
            dsig_solana_wire::escape_item::below_id(&dsig_solana_wire::keccak::HostKeccak256, &name, &key)
        } else {
            dsig_solana_wire::escape_item::account_id(&dsig_solana_wire::keccak::HostKeccak256, &key)
        };
        let sol_paid = l1.paid_record(&sol_id)?;
        let tok_ref = a.bridged.as_ref().map(escape_door::OwnedBridgedToken::as_ref);
        if (a.lamports > 0 && sol_paid.is_none()) || tok_ref.is_some() {
            let rep = l1.way_out_all(
                m,
                &WayOut { key, to, opening: &a.opening, unmade: None, holder: WayOutBy::Program { kind, signature, pk, shows: &shows } },
                tok_ref.as_ref(),
                below.as_ref().map_or(&[], |b| b.keys.as_slice()),
                below.as_ref().map_or(&[], |b| b.way.as_slice()),
            )?;
            if rep.token_paid > 0 {
                println!("{} lamports and {} bridged token units of {address} went to {} ({} units)", rep.sol_paid, rep.token_paid, Pubkey::new_from_array(to), rep.units);
            } else {
                went(rep.sol_paid, &to, rep.units);
            }
        } else if tok_bal.is_none() {
            if let Some(used) = sol_paid {
                return Err(format!("already paid by this vault (record {used}). Nothing unpaid remains for this account."));
            }
            return Err("nothing unpaid remains for this account".into());
        }
        if let Some((asset, bal)) = tok_bal && tok_ref.is_none() {
            return Err(format!("account {address} still holds {bal} units of bridged asset {asset:#018x}, but no registry opening was supplied (pass --mint <PUBKEY> with ZODA recovery or a light client listing it)"));
        }
        return Ok(());
    }
    if let Some(f) = by.treasury {
        let t: Treasury = read(f)?;
        let kept = a.keyed().ok_or("not an account of a key")?;
        if kept.commitment != wide(&panzk_zkvm::solana_squared::step::short(&vault::commitment(t.released))) {
            return Err(format!("the settled state has the treasury at another count than {}", t.released));
        }
        let (to, total) = (steps_to()?, by.lamports.unwrap_or(a.lamports));
        if total == 0 || total > a.lamports {
            return Err(format!("the treasury has {} lamports", a.lamports));
        }
        let owner = load_ed25519_signing_key(by.signer_key.ok_or("the treasury's owner signs: name --signer-key")?)?;
        let all = updates(&t, &name, &key, &to, &owner, total, by.step.unwrap_or(total))?;
        has_room(l1, &to, total)?;
        agreed(a.lamports - total, a.lamports, by.leaves, asked)?;
        went(total, &to, out(to, None, WayOutBy::Updates(&all))?);
        return Ok(());
    }
    if let Some(f) = by.legs {
        let to = steps_to()?;
        let Some((legs, total)) = proved(l1, read(f)?, &a, &name, &key, &to)? else { return Ok(()) };
        has_room(l1, &to, total)?;
        agreed(a.lamports.checked_sub(total).ok_or_else(|| format!("the account has {} lamports, and the legs release {total}", a.lamports))?, a.lamports, by.leaves, asked)?;
        went(total, &to, out(to, None, WayOutBy::Legs(&legs))?);
        return Ok(());
    }

    // Whole.
    let of = inside.into_iter().flat_map(|i| &i.keys).fold(m.step_chain()?, |of, k| panzk_zkvm::solana_squared::step::child::below(&of, &key_of(k)));
    let holder = holder_of(m, &of.instance(), &key, by.signer_key, by.one_time_key, by.recovery_code)?.ok_or(HOLDER_SIGNS)?;
    // A Solana key's own address, which is of nothing else.
    let own = own_key(&holder, &at);
    let recipient = to.or(own.is_some().then_some(address)).filter(|t| own.is_some() || *t != address).ok_or("name --to: the address of an account of a key is one where nobody signs on L1")?.to_bytes();
    if a.lamports > 0 {
        has_room(l1, &recipient, a.lamports)?;
    }
    let unmade = if own.is_none() && a.keyed().is_none() { Some(holder.unmade(&address, by.number)?) } else { None };
    let keys;
    let shown = match (&own, holder) {
        (Some(k), _) => WayOutBy::Itself(k),
        (None, HolderKey::Signer(k)) => WayOutBy::Signer(k.sign(&escape_message(&name, &key, &recipient)).to_bytes(), k.verifying_key().to_bytes()),
        (None, HolderKey::OneTime(seed)) => {
            keys = keys_of(seed, a.keyed())?;
            WayOutBy::OneTime(&keys)
        }
    };
    let sol_id = if below.is_some() {
        dsig_solana_wire::escape_item::below_id(&dsig_solana_wire::keccak::HostKeccak256, &name, &key)
    } else {
        dsig_solana_wire::escape_item::account_id(&dsig_solana_wire::keccak::HostKeccak256, &key)
    };
    let sol_paid = l1.paid_record(&sol_id)?;
    let tok_ref = a.bridged.as_ref().map(escape_door::OwnedBridgedToken::as_ref);
    if (a.lamports > 0 && sol_paid.is_none()) || tok_ref.is_some() {
        let rep = l1.way_out_all(
            m,
            &WayOut { key, to: recipient, opening: &a.opening, unmade: unmade.as_ref(), holder: shown },
            tok_ref.as_ref(),
            below.as_ref().map_or(&[], |b| b.keys.as_slice()),
            below.as_ref().map_or(&[], |b| b.way.as_slice()),
        )?;
        if rep.token_paid > 0 {
            println!(
                "{} lamports and {} bridged token units of {address} went to {} ({} units)",
                rep.sol_paid, rep.token_paid, Pubkey::new_from_array(recipient), rep.units
            );
        } else {
            went(rep.sol_paid, &recipient, rep.units);
        }
    } else if tok_bal.is_none() {
        if let Some(used) = sol_paid {
            return Err(format!("already paid by this vault (record {used}). Nothing unpaid remains for this account."));
        }
        return Err("nothing unpaid remains for this account".into());
    }
    if let Some((asset, bal)) = tok_bal && tok_ref.is_none() {
        return Err(format!(
            "account {address} still holds {bal} units of bridged asset {asset:#018x}, but no registry opening was supplied (pass --mint <PUBKEY> with ZODA recovery or a light client listing it)"
        ));
    }
    Ok(())
}

/// The legs of the file, and what they release together; or, where one has no finished check yet, what each of those has to be a proof of is printed and nothing else is done.
fn proved<R: L1Rpc>(l1: &VaultClient<R>, all: Vec<LegOf>, a: &Settled, name: &[u8; 32], key: &Root, to: &[u8; 32]) -> Result<Option<(Vec<Leg>, u64)>, String> {
    let kept = a.keyed().ok_or("not an account of a key")?;
    let of = |d: &[u8; 50]| narrow(d).ok_or("not a digest of the step ledger's");
    let (vk, mut before) = (of(&kept.vk)?, of(&kept.commitment)?);
    let (head, slot) = (l1.head()?, a.slot()?);
    let (mut legs, mut total, mut to_prove, n) = (vec![], 0u64, vec![], all.len());
    for (i, l) in all.into_iter().enumerate() {
        let after = dg(&decode_hex_exact::<32>("after", &l.after)?);
        if l.checked.is_some() && l.slot.is_none() { return Err(format!("leg {} needs its checked slot", i + 1)); }
        let on = l.slot.unwrap_or(head.slot);
        if on > head.slot || head.slot - on > wind_out::PROOF_AGE { return Err(format!("leg {} has a future or expired slot", i + 1)); }
        let since = on.checked_sub(head.last_settle).ok_or_else(|| format!("leg {}: slot {on} is before the last settlement's, {}", i + 1, head.last_settle))?;
        total = total.checked_add(l.lamports).ok_or("too many lamports")?;
        let last = i + 1 == n;
        let statement = wind_out::leg_named(&item::exit_tx(name, key, to, last), name, key, &vk, &before, &after, l.lamports, kept.nonce.checked_add(i as u64).ok_or("leg nonce overflow")?, slot.checked_add(since).ok_or("leg slot overflow")?);
        match l.checked {
            Some(at) => legs.push(Leg { checked: super::address(&at)?.to_bytes(), after, lamports: l.lamports, slot: on }),
            None => to_prove.push(json!({ "leg": i + 1, "last": last, "statement": hex::encode(bytes(&statement)), "slot": on })),
        }
        before = after;
    }
    if total == 0 || total > a.lamports { return Err(format!("legs release {total} lamports from a balance of {}", a.lamports)); }
    if to_prove.is_empty() {
        return Ok(Some((legs, total)));
    }
    print_json(&json!({ "to_prove": to_prove }))?;
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn committee_child_checks_the_frozen_path_and_reports_what_is_left() {
        use panzk_zkvm::solana_squared::step::{Batch, account};
        let key = [7, 1, 2, 3];
        let child = [10, 1, 2, 3];
        let vault = [21; 32];
        let mut b = Batch::new([9; 4], &Ledger::genesis(vec![], &[]).unwrap());
        b.deposit(key, 123).unwrap();
        let inside = b.ledger().clone();
        let code = Code { tree: [52, 5, 5, 5] };
        let mut b = Batch::new([12; 4], &Ledger::genesis(vec![(child, account(&code.vk(), &inside.root()))], &[]).unwrap());
        b.deposit(child, 123).unwrap();
        let top = b.ledger();
        let data = top.escape_below(&[(child, &inside)], &key, wind_out::SELF).unwrap();
        let read = |path, at, state: &[u8], data: &[u8]| below_balance(&vault, state, top.inbox, &[path], &at, wind_out::Went::default(), data);
        let (path, at, state) = (bytes(&child), bytes(&key), top.commitment());
        assert_eq!(read(path, at, &state, &data).unwrap(), 123);
        assert!(read(at, at, &state, &data).is_err());
        assert!(read(path, path, &state, &data).is_err());
        assert!(read(path, at, &[0; 50], &data).is_err());
        assert!(read(path, at, &state, &data[..data.len() - 1]).is_err());
        let p = Pubkey::new_from_array(at);
        assert_eq!(remaining(p, 123, 20).unwrap(), 103);
        assert!(remaining(p, 123, 123).unwrap_err().contains("already paid"));
        assert!(remaining(p, 123, 124).is_err());
    }

    #[test]
    fn command_selects_one_holder_and_preserves_the_child_path() {
        use crate::cli::{Cli, Commands};
        use clap::Parser;
        let key = hex::encode([7; 32]);
        let path = format!("{key}/{key}");
        let args = ["solana-squared", "escape", "--manifest", "network.toml", "--payer-key", "payer", "--address", &key, "--to", &key];
        let parse = |opts: &[&str]| Cli::try_parse_from(args.iter().copied().chain(opts.iter().copied()));
        let cli = parse(&["--below", &path, "--below-state", "first.json", "--treasury", "t.json", "--signer-key", "k", "--step", "7", "--lamports", "14", "--leaves", "6"]).unwrap();
        assert!(matches!(cli.command, Commands::Ops(Ops::Escape { below, treasury: Some(_), step: Some(7), lamports: Some(14), leaves: Some(6), .. }) if below == path));
        assert!(parse(&["--below", &path, "--legs", "legs.json"]).is_ok());
        assert!(parse(&["--below", &path, "--home-below", "away.json"]).is_ok());
        assert!(parse(&["--stripe-peer", "http://127.0.0.1:1234", "--below", &path, "--legs", "legs.json"]).is_ok());
        assert!(parse(&["--stripe-peer", "http://127.0.0.1:1234", "--kept", "page.json"]).is_err());
        assert!(parse(&["--program-key", "prog.json", "--signer-key", "k"]).is_ok());
        assert!(parse(&["--spl-account", "token.raw", "--signer-key", "k"]).is_ok());
        assert!(parse(&["--spl-account", "token.raw"]).is_err());
        assert!(parse(&["--treasury", "t.json"]).is_err());
        assert!(parse(&["--legs", "legs.json", "--signer-key", "k"]).is_err());
        assert!(parse(&["--legs", "legs.json", "--share", "maker:0"]).is_err());
        assert!(parse(&["--right", "rights", "--spl-account", "token.raw", "--signer-key", "k"]).is_err());
    }

    #[test]
    fn what_stays_for_good_is_agreed_to_by_its_number() {
        let nobody = |_: &str| Ok(None);
        let says = |s: &'static str| move |what: &str| { assert!(what.contains("700 of the account's 1000 lamports stay in the vault FOR GOOD")); Ok(Some(s.to_string())) };
        let unasked = |_: &str| -> Result<Option<String>, String> { panic!("nothing stays, or it was said") };
        agreed(0, 1_000, None, unasked).unwrap();
        agreed(700, 1_000, Some(700), unasked).unwrap();
        agreed(700, 1_000, None, says("700\n")).unwrap();
        for said in ["y\n", "yes\n", "1000\n", "\n"] {
            assert!(agreed(700, 1_000, None, says(said)).is_err(), "{said}");
        }
        assert!(agreed(700, 1_000, Some(699), unasked).unwrap_err().contains("FOR GOOD"));
        assert!(agreed(0, 1_000, Some(5), unasked).is_err());
        assert!(agreed(700, 1_000, None, nobody).unwrap_err().contains("--leaves 700"));
    }

    /// `3 a = w`, `inp + w = out`: an update releases what three divides.
    #[test]
    fn a_treasurys_updates_go_on_and_the_last_is_signed_as_the_last() {
        use panzk_zkvm::vk_refine::{Gate, Wire};
        let c = CircuitDesc { rows: 1, gates: vec![Gate::Mul(Wire::Wit(0), Wire::Lit(3), Wire::Wit(1)), Gate::Add(Wire::Inp, Wire::Wit(1), Wire::Out)] };
        let t = Treasury { floor: "33".repeat(50), circuit: hex::encode(c.code()), released: 100 };
        let (owner, name, key, to) = (SigningKey::from_bytes(&[7; 32]), [1; 32], [2; 4], [3; 32]);
        let of = |total, each| updates(&t, &name, &key, &to, &owner, total, each);
        let all = of(21, 9).unwrap();
        let says = |from, after, last| wide(&item::release(&name, &key, &to, from, after, last)).to_vec();
        assert_eq!(all.iter().map(|u| u.message.clone()).collect::<Vec<_>>(), [says(100, 109, false), says(109, 118, false), says(118, 121, true)]);
        assert!(of(20, 20).err().unwrap().contains("--step"));
        assert!(of(21, 0).is_err());
    }
}
