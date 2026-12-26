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

use crate::cli::{KEY_FILES, ROOT_FILES};
use crate::config::{NetworkManifest, decode_hex_exact, load_solana_keypair};
use crate::l1::{associated_token_address, HttpRpc, L1Adapter as _, L1Rpc as _, SolanaRpcL1Client, VaultClient, execution_name, rpc_url, sealed_key_digest};

const TOKEN: Pubkey = Pubkey::new_from_array(SPL_TOKEN_PROGRAM_ID);
const ASSOCIATED_TOKEN: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const MAINNET: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
/// A test token's supply, in least bonds, all of it the operator's.
const DECIMALS: u8 = 6;
const MINT_LEN: usize = 82;
const UNITS: u32 = 200_000;
/// What the operator, the authority and the watchtower are brought up to: fees, and the rent of a batch's record or an answer to a lapsed lease. Whoever may have to settle a batch gets what that takes beside it.
const PURSE: u64 = 200_000_000;
/// What the funder pays Solana for the transactions that fill the purses, and more.
const FEES: u64 = 5_000_000;

fn token(accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction { program_id: TOKEN, accounts, data }
}

/// Bring `to` up to `lamports`: what it lacked.
fn fund(l1: &SolanaRpcL1Client, funder: &Keypair, to: &Pubkey, lamports: u64) -> Result<u64, String> {
    let lacks = lamports.saturating_sub(l1.balance(&to.to_bytes())?);
    if lacks > 0 {
        l1.send(&[transfer(&funder.pubkey(), to, lacks)], &[funder], UNITS)?;
    }
    Ok(lacks)
}

/// Bring `to` up to `lamports` from the key in `funder`, on the L1 of a network.
pub(crate) fn pay(network: &Path, funder: &Path, to: &[u8; 32], lamports: u64) -> Result<u64, String> {
    let l1 = SolanaRpcL1Client::from_manifest(&NetworkManifest::load(network)?, Some(funder), None)?;
    fund(&l1, &load_solana_keypair(funder)?, &Pubkey::new_from_array(*to), lamports)
}

/// Make the manifest's test token, unless it is there: its supply the operator's, and nobody can make more.
fn make_token(l1: &SolanaRpcL1Client, m: &NetworkManifest, keys: &Path, authority: &Keypair) -> Result<(), String> {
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

fn words(path: &Path) -> Result<Vec<u64>, String> {
    let b = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let (w, rest) = b.as_chunks::<8>();
    if rest.is_empty() { Ok(w.iter().map(|w| u64::from_le_bytes(*w)).collect()) } else { Err(format!("{}: not whole words", path.display())) }
}

pub fn bootstrap(dir: &Path, funder: &Path, payer_lamports: u64, faucet_lamports: u64) -> Result<(), String> {
    let m = NetworkManifest::load(dir.join("network.toml"))?;
    // Before anybody is paid: a vault that no circuit is named for is refused when it is opened, which is after the purses and the token.
    crate::vault_program::circuits_named(&m)?;
    // What the pool, the faucet, and any genesis markets begin with is deposited here, by the payer.
    let mut begins = m.genesis_pool.as_ref().map(|p| p.deposits()).transpose()?.unwrap_or_default();
    for (to, lamports) in m.genesis_markets.as_ref().map(crate::markets::MarketsConfig::deposits).transpose()?.into_iter().flatten() {
        begins.push((panzk_zkvm::solana_squared::solana_key(&to), lamports));
    }
    if let Some((to, lamports)) = m.genesis_agent.as_ref().map(|a| a.deposit()).transpose()? {
        begins.push((panzk_zkvm::solana_squared::solana_key(&to), lamports));
    }
    let circuits = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1 && m.custody.is_none());
    let keys = dir.join("keys");
    let key = |name: &str| load_solana_keypair(keys.join(name)).map(Arc::new);
    let (funder, payer, operator, authority) = (load_solana_keypair(funder)?, key("payer.key")?, key("operator.key")?, key("authority.key")?);
    let l1: SolanaRpcL1Client = VaultClient::new(Arc::new(HttpRpc::new(rpc_url(&m))), &m, Some(payer.clone()), Some(operator.clone()))?;

    if l1.rpc.call("getGenesisHash", json!([]))?.as_str().ok_or("getGenesisHash: no hash")? == MAINNET {
        return Err("this is mainnet, and the network's token is one for tests".into());
    }
    let program = Pubkey::new_from_array(m.program_id()?);
    if !l1.account(&program)?.is_some_and(|a| a.executable) {
        return Err(format!("there is no program at {program}: deploy Lean's vault_node.so (or solana_squared_sbf.so) there first"));
    }
    if let Some(p) = &m.custody {
        for b in crate::vault_program::beside(&m)? {
            let key = Pubkey::new_from_array(b.id);
            if !l1.account(&key)?.is_some_and(|a| a.executable) {
                return Err(format!("deploy {} at {key} before opening the vault", b.so));
            }
        }
        for id in [Some(p.decider), p.escape_verifier].into_iter().flatten() {
            crate::vault_program::check_network_verifier(&l1.program_bytes(&id.into())?)?;
        }
    } else if let Some(tramp) = m.trampoline_program_id()? {
        let tramp_pk = Pubkey::new_from_array(tramp);
        if !l1.account(&tramp_pk)?.is_some_and(|a| a.executable) {
            eprintln!("note      no stateless trampoline.so deployed at {tramp_pk} yet (external kCall exits require solift/vault-trampoline)");
        }
    }
    if let Some(p) = circuits {
        let verifier = Pubkey::new_from_array(decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)?);
        if !l1.account(&verifier)?.is_some_and(|a| a.executable) {
            return Err(format!("there is no program at {verifier}, which checks the proofs of private notes: deploy dsig_solana_sbf.so there and name it with keygen's --exit-verifier"));
        }
    }
    let opened = l1.observe_vault().ok().map_or(0, |s| s.deposits_total_count);
    let first: u64 = begins.iter().skip(opened as usize).map(|d| d.1).sum();

    // A prover settles when the sequencer is gone, and a producer its own batches.
    let settles = PURSE + l1.needs_to_settle(&m.execution)?;
    let mut purses = vec![(payer.pubkey(), payer_lamports.max(settles).checked_add(first).ok_or("more lamports than there are")?), (operator.pubkey(), PURSE), (authority.pubkey(), PURSE + if m.custody.is_none() { l1.circuits_cost(&m)? } else { 0 }), (Pubkey::new_from_array(m.finder_pubkey()?), PURSE)];
    for j in 0.. {
        let name = format!("prover-{j}.key");
        if !keys.join(&name).exists() {
            break;
        }
        purses.push((key(&name)?.pubkey(), settles));
    }
    let producers: Vec<Keypair> = (1..m.producers.as_ref().map_or(0, |p| p.list.len())).map(|i| load_solana_keypair(keys.join(format!("producer-{i}.key")))).collect::<Result<_, _>>()?;
    purses.extend(producers.iter().map(|k| (k.pubkey(), settles)));
    // What a faucet gives away, which `solana-squared faucet` pays under this key.
    let faucet = key("faucet.key")?.pubkey();
    purses.push((faucet, faucet_lamports));
    // All of it is counted before the first is paid. A funder that runs dry in between leaves some purses full and no vault.
    let mut lacks = FEES;
    for (to, lamports) in &purses {
        lacks = lacks.checked_add(lamports.saturating_sub(l1.balance(&to.to_bytes())?)).ok_or("more lamports than there are")?;
    }
    let has = l1.balance(&funder.pubkey().to_bytes())?;
    if has < lacks {
        return Err(format!("the funder {} has {has} lamports and this network's purses lack {lacks}: nobody was paid", funder.pubkey()));
    }
    for (to, lamports) in purses {
        let paid = fund(&l1, &funder, &to, lamports).map_err(|e| format!("paying {to}: {e}"))?;
        println!("purse     {to} +{paid} lamports");
    }
    println!("faucet    {faucet} has {} lamports", l1.balance(&faucet.to_bytes())?);
    make_token(&l1, &m, &keys, &authority)?;
    println!("token     {}", Pubkey::new_from_array(m.dregg_mint()?));

    for (digest, files) in m.execution.keys()?.into_iter().filter(|_| m.custody.is_none()).zip([KEY_FILES, ROOT_FILES]) {
        let [k, book] = files.map(|f| words(&dir.join(f)));
        let (k, book) = (k?, book?);
        if digest != sealed_key_digest(&k) {
            return Err(format!("{} is not the key that the manifest names", files[0]));
        }
        let [key, circuits] = if files == ROOT_FILES { ["roots", "of roots"] } else { ["key", "circuits"] };
        for (what, w) in [(key, &k), (circuits, &book)] {
            println!("{what:<9} {} ({} bytes)", l1.seal_key(w).map_err(|e| format!("sealing the {what}: {e}"))?, 8 * w.len());
        }
    }

    if circuits.is_some() {
        VaultClient::new(l1.rpc.clone(), &m, Some(authority.clone()), None)?.seal_circuits(&m).map_err(|e| format!("sealing the circuits of private notes: {e}"))?;
        println!("notes     the circuits of a spend and of a clearing are sealed");
    }

    l1.open_and_bond(&m, &authority)?;
    // The vault is new, so these are the first entries of its queue: the ledger's pool has its lamports before anybody trades with it.
    for (to, lamports) in begins.iter().skip(l1.observe_vault()?.deposits_total_count as usize) {
        l1.deposit(*lamports, to, None)?;
        println!("deposit   {lamports} lamports that the network begins with");
    }
    l1.stake_producers(&m, producers)?;
    let s = l1.observe_vault()?;
    let as_made = !s.convicted && s.slot_len == m.slot_len && s.execution == execution_name(&m)? && m.is_with(&s.roster.to_handoff()?);
    if !as_made || s.bonded < m.min_bond {
        return Err("the vault there is not as the manifest has it".into());
    }
    println!("vault     {} at batch {}, slot {}", Pubkey::new_from_array(m.vault_address()?), s.seq, s.slot);
    Ok(())
}
