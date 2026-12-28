// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared bootstrap`: the vault of a network that `keygen` made, opened on a real cluster.
//!
//! `l1-server` puts the token's accounts into an L1 of its own as it likes. A cluster takes them by transactions, and any of those may be the last before the
//! machine stops. So each step first looks at whether L1 has what it makes, and running the command again finishes it.

use std::path::Path;
use std::sync::Arc;

use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use serde_json::json;
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_system_interface::instruction::{create_account, transfer};

use crate::bill::{Bill, Purse, begins, words};
use crate::cli::{ALL_KEY_FILES, CLOSING_FILES, ROOT_FILES};
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::l1::{associated_token_address, HttpRpc, L1Adapter as _, L1Rpc, SolanaRpcL1Client, VaultClient, execution_name, rpc_url, sealed_key_digest};

const TOKEN: Pubkey = Pubkey::new_from_array(SPL_TOKEN_PROGRAM_ID);
const ASSOCIATED_TOKEN: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const MAINNET: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
/// A test token's supply, in least bonds, all of it the operator's.
const DECIMALS: u8 = 6;
const MINT_LEN: usize = 82;
const UNITS: u32 = 200_000;

fn token(accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction { program_id: TOKEN, accounts, data }
}

/// Bring `to` up to `lamports`: what it lacked.
fn fund<R: L1Rpc>(l1: &VaultClient<R>, funder: &Keypair, to: &Pubkey, lamports: u64) -> Result<u64, String> {
    let lacks = lamports.saturating_sub(l1.balance(&to.to_bytes())?);
    if lacks > 0 {
        l1.send(&[transfer(&funder.pubkey(), to, lacks)], &[funder], UNITS)?;
    }
    Ok(lacks)
}

/// Bring `to` up to `lamports` from the key in `funder`, on the L1 of a network.
pub fn pay(network: &Path, funder: &Path, to: &[u8; 32], lamports: u64) -> Result<u64, String> {
    let l1 = SolanaRpcL1Client::from_manifest(&NetworkManifest::load(network)?, Some(funder), None)?;
    fund(&l1, &load_solana_keypair(funder)?, &Pubkey::new_from_array(*to), lamports)
}

/// Wait until whoever sealed has all that was lent to it. The rent of the last key's source comes back in a transaction of its own, and a look right after that one can be of the block before it.
fn come_home(lent: u64, every: std::time::Duration, mut has: impl FnMut() -> Result<u64, String>) -> Result<(), String> {
    let mut now = has()?;
    for _ in 0..60 {
        if now >= lent {
            return Ok(());
        }
        std::thread::sleep(every);
        now = has()?;
    }
    if now >= lent { Ok(()) } else { Err(format!("{lent} lamports were lent to it and it has {now}. Nothing is lost: `bootstrap` again takes back what it has, and goes on")) }
}

/// Make the manifest's test token, unless it is there: its supply the operator's, and nobody can make more.
fn make_token<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, keys: &Path, authority: &Keypair) -> Result<(), String> {
    let mint = Pubkey::new_from_array(m.dregg_mint()?);
    let me = authority.pubkey();
    if l1.account(&mint)?.is_none() {
        let key = load_solana_keypair(keys.join("dregg-mint.key"))?;
        let make = create_account(&me, &mint, l1.rpc.rent_exempt_minimum(MINT_LEN)?, MINT_LEN as u64, &TOKEN);
        let begin = token(vec![AccountMeta::new(mint, false)], [&[20, DECIMALS][..], me.as_ref(), &[0]].concat());
        l1.send(&[make, begin], &[authority, &key], UNITS).map_err(|e| format!("the token's mint: {e}"))?;
    }
    let holders = m.holders()?;
    let tokens = |k: &[u8; 32]| associated_token_address(k, &mint.to_bytes());
    let mut accounts = vec![(m.finder_pubkey()?, m.finder_tokens()?)];
    if m.custody.is_none() {
        accounts.push((m.vault_address()?, m.bond_account()?));
    }
    accounts.extend(holders.iter().map(|(k, _)| (*k, tokens(k))));
    for (owner, at) in accounts {
        let at = Pubkey::new_from_array(at);
        if l1.account(&at)?.is_none() {
            let ro = |k| AccountMeta::new_readonly(k, false);
            let accounts = vec![AccountMeta::new(me, true), AccountMeta::new(at, false), ro(Pubkey::new_from_array(owner)), ro(mint), ro(SYSTEM), ro(TOKEN)];
            l1.send(&[Instruction { program_id: ASSOCIATED_TOKEN, accounts, data: vec![1] }], &[authority], UNITS).map_err(|e| format!("the token account {at}: {e}"))?;
        }
    }
    // Made and closed to more in one transaction, so a mint that still has an authority has no supply yet.
    let data = l1.account(&mint)?.filter(|a| a.owner == TOKEN.to_bytes() && a.data.len() == MINT_LEN).ok_or("the mint is no token's")?.data;
    if data[..4] != [0; 4] {
        let by = AccountMeta::new_readonly(me, true);
        let give = |(k, n): &([u8; 32], u64)| {
            token(vec![AccountMeta::new(mint, false), AccountMeta::new(Pubkey::new_from_array(tokens(k)), false), by.clone()], [&[7][..], &n.to_le_bytes()].concat())
        };
        let mut all: Vec<Instruction> = holders.iter().map(give).collect();
        all.push(token(vec![AccountMeta::new(mint, false), by.clone()], vec![6, 0, 0]));
        l1.send(&all, &[authority], UNITS).map_err(|e| format!("the token's supply: {e}"))?;
    }
    Ok(())
}

/// What the network in `dir` costs, line by line: what is there and what is not, what each key gets and for what, and what of it comes back. Nobody is paid. With a `funder` it says whether that one can.
pub fn dry_run(dir: &Path, funder: Option<&Path>, sealer: Option<&Path>, payer_lamports: u64, faucet_lamports: u64) -> Result<(), String> {
    dry_run_for(dir, funder, sealer, payer_lamports, faucet_lamports, crate::bill::PRODUCER_HOURS)
}

pub(crate) fn dry_run_for(dir: &Path, funder: Option<&Path>, sealer: Option<&Path>, payer_lamports: u64, faucet_lamports: u64, hours: u32) -> Result<(), String> {
    let m = NetworkManifest::load(dir.join("network.toml"))?;
    crate::vault_program::circuits_named(&m)?;
    let payer = Arc::new(load_solana_keypair(dir.join("keys/payer.key"))?);
    let l1: SolanaRpcL1Client = VaultClient::new(Arc::new(HttpRpc::new(rpc_url(&m))), &m, Some(payer), None)?;
    let sealer = sealer.map(load_solana_keypair).transpose()?;
    let bill = Bill::for_hours(&l1, &m, dir, sealer.as_ref(), payer_lamports, faucet_lamports, hours)?;
    println!("{bill}");
    if let Some(k) = funder.map(load_solana_keypair).transpose()? {
        let has = l1.balance(&k.pubkey().to_bytes())?;
        println!("the funder {} has {has} lamports", k.pubkey());
        bill.is_paid_by(&k, has)?;
        // The programs go up before `bootstrap` looks at the funder, so whoever cannot pay for the rest hears of it here and not when they are paid for.
        let all = bill.with_programs()?;
        if has < all {
            return Err(format!("the funder {} has {has} lamports, and this network takes {all} with the programs that are not there yet", k.pubkey()));
        }
    }
    Ok(())
}

/// `sealer` is the key of the manifest's sealer, which seals what no network before this one had sealed, and with `keep` gives up closing any of it.
pub fn bootstrap(dir: &Path, funder: &Path, sealer: Option<&Path>, keep: bool, payer_lamports: u64, faucet_lamports: u64) -> Result<(), String> {
    bootstrap_for(dir, funder, sealer, keep, payer_lamports, faucet_lamports, crate::bill::PRODUCER_HOURS)
}

pub(crate) fn bootstrap_for(dir: &Path, funder: &Path, sealer: Option<&Path>, keep: bool, payer_lamports: u64, faucet_lamports: u64, hours: u32) -> Result<(), String> {
    let m = NetworkManifest::load(dir.join("network.toml"))?;
    // Before anybody is paid: a vault that no circuit is named for is refused when it is opened, which is after the purses and the token.
    crate::vault_program::circuits_named(&m)?;
    let key = |name: &str| load_solana_keypair(dir.join("keys").join(name)).map(Arc::new);
    let (funder, payer, operator) = (load_solana_keypair(funder)?, key("payer.key")?, key("operator.key")?);
    let l1: SolanaRpcL1Client = VaultClient::new(Arc::new(HttpRpc::new(rpc_url(&m))), &m, Some(payer), Some(operator))?;

    if l1.rpc.call("getGenesisHash", json!([]))?.as_str().ok_or("getGenesisHash: no hash")? == MAINNET {
        return Err("this is mainnet, and the network's token is one for tests".into());
    }
    let sealer = sealer.map(load_solana_keypair).transpose()?.map(Arc::new);
    open(&l1, &m, dir, &funder, sealer, keep, payer_lamports, faucet_lamports, hours)
}

/// The same for a client of the network's payer and operator, on whichever L1 it is of.
#[allow(clippy::too_many_arguments)]
fn open<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, dir: &Path, funder: &Keypair, sealer: Option<Arc<Keypair>>, keep: bool, payer_lamports: u64, faucet_lamports: u64, hours: u32) -> Result<(), String> {
    let circuits = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1 && m.custody.is_none());
    let keys = dir.join("keys");
    let key = |name: &str| load_solana_keypair(keys.join(name)).map(Arc::new);
    let authority = key("authority.key")?;
    let program = Pubkey::new_from_array(m.program_id()?);
    if !l1.account(&program)?.is_some_and(|a| a.executable) {
        return Err(format!("there is no program at {program}: deploy Lean's vault_node.so (or solana_squared_sbf.so) there first"));
    }
    if let Some(p) = &m.custody {
        for b in crate::vault_program::beside(m)? {
            let key = Pubkey::new_from_array(b.id);
            if !l1.account(&key)?.is_some_and(|a| a.executable) {
                return Err(format!("deploy {} at {key} before opening the vault", b.so));
            }
        }
        // The vault takes the receipts of each of these for as long as it is there.
        for id in std::iter::once(p.decider).chain(p.batch_verifiers.iter().map(|k| k.0)).chain(p.escape_verifier) {
            let so = l1.program_bytes(&id.into()).map_err(|e| {
                let more = p.batch_verifiers.iter().any(|k| k.0 == id);
                let named = if more { " (SOLANA_SQUARED_BATCH_VERIFIERS names it: whoever has the key of an empty address would choose what the vault trusts)" } else { "" };
                format!("deploy the verifier before opening the vault: {e}{named}")
            })?;
            crate::vault_program::check_network_verifier(&so)?;
        }
    } else if let Some(tramp) = m.trampoline_program_id()? {
        let tramp_pk = Pubkey::new_from_array(tramp);
        if !l1.account(&tramp_pk)?.is_some_and(|a| a.executable) {
            eprintln!("note      no stateless trampoline.so deployed at {tramp_pk} yet (external kCall exits require solift/vault-trampoline)");
        }
    }
    if let Some(verifier) = crate::vault_program::notes_verifier(m)?.map(Pubkey::new_from_array) {
        if !l1.account(&verifier)?.is_some_and(|a| a.executable) {
            return Err(format!("there is no program at {verifier}, which checks the proofs of private notes: deploy dsig_solana_sbf.so there (keys/verifier.key is that address's), or name one that is there with keygen's --exit-verifier"));
        }
    }
    // All of it is counted before the first is paid.
    let bill = Bill::for_hours(l1, m, dir, sealer.as_deref(), payer_lamports, faucet_lamports, hours)?;
    // An attempt that stopped when the circuits were sealed left what it had lent for them with the authority, whose key is this network's alone.
    if let Some(p) = bill.purses.iter().find(|p| p.to == authority.pubkey() && p.lent == 0) {
        let over = p.has.saturating_sub(p.lamports()?);
        if over > 0 {
            l1.send(&[transfer(&p.to, &funder.pubkey(), over)], &[&authority], UNITS).map_err(|e| format!("what the {} was lent: {e}", p.whose))?;
            println!("purse     {} {} -{over} lamports", p.whose, p.to);
        }
    }
    bill.is_paid_by(funder, l1.balance(&funder.pubkey().to_bytes())?)?;
    let pay = |p: &Purse| {
        let paid = fund(l1, funder, &p.to, p.lamports()?).map_err(|e| format!("paying the {} {}: {e}", p.whose, p.to))?;
        println!("purse     {} {} +{paid} lamports", p.whose, p.to);
        Ok::<_, String>(())
    };
    // Those who seal the circuits first, and all others by what comes back from them too.
    bill.purses.iter().filter(|p| p.lent > 0).try_for_each(pay)?;
    if circuits.is_some() {
        let by = sealer.clone().unwrap_or_else(|| authority.clone());
        VaultClient::new(l1.rpc.clone(), m, Some(by.clone()), None)?.seal_circuits(m, keep).map_err(|e| format!("sealing the circuits of private notes: {e}"))?;
        println!("notes     the circuits of a spend and of a clearing are sealed");
        for p in bill.purses.iter().filter(|p| p.lent > 0) {
            // All of what was lent: the fees of the sealing are out of what it has for fees.
            let back = p.lent;
            come_home(back, std::time::Duration::from_secs(1), || l1.balance(&p.to.to_bytes())).map_err(|e| format!("the {} {}: {e}", p.whose, p.to))?;
            l1.send(&[transfer(&p.to, &funder.pubkey(), back)], &[&by], UNITS).map_err(|e| format!("what the {} was lent: {e}", p.whose))?;
            println!("purse     {} {} -{back} lamports", p.whose, p.to);
        }
    }
    bill.purses.iter().filter(|p| p.lent == 0).try_for_each(pay)?;
    let producers: Vec<Keypair> = (1..m.producers.as_ref().map_or(0, |p| p.list.len())).map(|i| load_solana_keypair(keys.join(format!("producer-{i}.key")))).collect::<Result<_, _>>()?;
    // What a faucet gives away, which `solana-squared faucet` pays under this key.
    let faucet = key("faucet.key")?.pubkey();
    println!("faucet    {faucet} has {} lamports", l1.balance(&faucet.to_bytes())?);
    make_token(l1, m, &keys, &authority)?;
    println!("token     {}", Pubkey::new_from_array(m.dregg_mint()?));

    // Who seals, on this L1: a sealer that several networks go by, or this network's payer and authority.
    let of = |k: Arc<Keypair>| VaultClient::new(l1.rpc.clone(), m, Some(k), None);
    let sealing = of(sealer.clone().map_or_else(|| key("payer.key"), Ok)?)?;
    for (digest, files) in m.execution.keys()?.into_iter().filter(|_| m.custody.is_none()).zip(ALL_KEY_FILES) {
        let [k, book] = files.map(|f| words(&dir.join(f)));
        let (k, book) = (k?, book?);
        if digest != sealed_key_digest(&k) {
            return Err(format!("{} is not the key that the manifest names", files[0]));
        }
        let [key, circuits] = match files { ROOT_FILES => ["roots", "of roots"], CLOSING_FILES => ["closings", "of theirs"], _ => ["key", "circuits"] };
        for (what, w) in [(key, &k), (circuits, &book)] {
            let at = sealing.seal_key(w).map_err(|e| format!("sealing the {what}: {e}"))?;
            if keep {
                sealing.keep_sealed(&m.program_id()?, &at).map_err(|e| format!("keeping the {what}: {e}"))?;
            }
            println!("{what:<9} {at} ({} bytes)", 8 * w.len());
        }
    }
    if m.custody.is_none() && !m.programs.is_empty() {
        let progs = sealing.seal_programs_cached(keep).map_err(|e| format!("sealing deployed programs: {e}"))?;
        println!("programs  {} deployed program(s) sealed and hashed", progs.len());
    }

    l1.open_and_bond(m, &authority)?;
    // The vault is new, so these are the first entries of its queue: the ledger's pool has its lamports before anybody trades with it.
    for (to, lamports) in begins(m)?.iter().skip(l1.observe_vault()?.deposits_total_count as usize) {
        l1.deposit(*lamports, to, None)?;
        println!("deposit   {lamports} lamports that the network begins with");
    }
    l1.stake_producers(m, producers)?;
    let s = l1.observe_vault()?;
    let as_made = !s.convicted && s.slot_len == m.slot_len && s.execution == execution_name(m)? && m.is_with(&s.roster.to_handoff()?);
    if !as_made || s.bonded < m.min_bond {
        return Err("the vault there is not as the manifest has it".into());
    }
    println!("vault     {} at batch {}, slot {}", Pubkey::new_from_array(m.vault_address()?), s.seq, s.slot);
    Ok(())
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "bootstrap_tests.rs"]
mod tests;
