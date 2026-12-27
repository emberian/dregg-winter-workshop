// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared sweep`: what the keys of a network that is over still have on Solana, and all of it to one address.
//!
//! `bootstrap` fills the purses of the payer, the producers, the provers, the operator, the authority, the watchtower and the faucet, and nothing empties them again. Without `--execute` this prints what each
//! has and what would go. Before that it closes what these keys have standing on Solana, whose rent comes back to them: the accounts of their settlements, some 1.9 SOL for each that settles, and the
//! sealed keys and circuits. With `--execute` each key signs one transfer of all that it has less that transfer's fee, which it pays itself, so its account is gone and nothing stays behind.
//!
//! It does nothing while the vault holds anybody's lamports or a node of the network answers. Whoever settles, winds out or pays people out of the vault does it from these purses.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_system_interface::instruction::transfer;

use crate::bill::words;
use crate::cli::{KEY_FILES, ROOT_FILES};
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::keys::Kind;
use crate::l1::{HttpRpc, L1Adapter as _, L1Rpc, Rent, Unlanded, VaultClient, rpc_url, signed_tx};

/// What a transaction with one signature costs, where it gives nobody a tip.
const FEE: u64 = 5_000;
/// A transfer and the limit itself are 150 each.
const UNITS: u32 = 1_000;
/// Closing an account overwrites what is in it, and the largest has some megabytes.
const CLOSING_UNITS: u32 = 400_000;
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
/// How often a transfer is made anew when what its key has changed under it.
const TRIES: usize = 4;

#[derive(Debug, clap::Args)]
pub struct Options {
    /// The directory `keygen` wrote: `network.toml`, the nodes' configurations and `keys/`.
    #[arg(long)]
    pub dir: PathBuf,
    /// Where all of it goes: an address on Solana that is none of the network's.
    #[arg(long, value_parser = crate::ops::address)]
    pub to: Pubkey,
    /// Send it. Without this nothing is sent.
    #[arg(long)]
    pub execute: bool,
    /// Go on although the vault holds lamports beyond its own rent. They are somebody's, or the pool's, and are not touched; but whoever settles, winds out or pays people out then needs another purse,
    /// and has to seal the circuits again before a private note leaves the vault.
    #[arg(long)]
    pub although_the_vault_owes: bool,
    /// Go on although nodes of the network answer. They stop settling when their purses are empty.
    #[arg(long)]
    pub although_nodes_answer: bool,
    /// Solana's RPC (default: that of the environment, or the manifest's).
    #[arg(long)]
    pub rpc_url: Option<String>,
}

/// A key, under every name that it has in the directory, and what it has.
struct Purse {
    names: Vec<String>,
    key: Keypair,
    has: u64,
    /// Why it stays as it is.
    stays: Option<String>,
}

impl Purse {
    fn goes(&self) -> u64 {
        if self.stays.is_some() { 0 } else { self.has.saturating_sub(FEE) }
    }
}

/// The key files of `keys` whose public key is an address on Solana, each key once, and the names of the files that are none of `keygen`'s.
fn keys_in(keys: &Path) -> Result<(Vec<(Vec<String>, Keypair)>, Vec<String>), String> {
    let mut names: Vec<String> = std::fs::read_dir(keys)
        .and_then(|d| d.map(|e| Ok(e?.file_name().to_string_lossy().into_owned())).collect())
        .map_err(|e| format!("{}: {e}", keys.display()))?;
    names.sort();
    let mut all: BTreeMap<[u8; 32], (Vec<String>, Keypair)> = BTreeMap::new();
    let mut unknown = vec![];
    for name in names.into_iter().filter(|n| n.ends_with(".key")) {
        match Kind::of(&name) {
            Some(k) if k.on_solana() => {
                let key = load_solana_keypair(keys.join(&name))?;
                all.entry(key.pubkey().to_bytes()).or_insert_with(|| (vec![], key)).0.push(name);
            }
            Some(_) => {}
            None => unknown.push(name),
        }
    }
    Ok((all.into_values().collect(), unknown))
}

/// What each key has, the fullest first.
fn purses<R: L1Rpc>(rpc: &R, keys: Vec<(Vec<String>, Keypair)>) -> Result<Vec<Purse>, String> {
    let mut all = vec![];
    let mut keys = keys.into_iter().peekable();
    while keys.peek().is_some() {
        let some: Vec<_> = keys.by_ref().take(100).collect();
        let at: Vec<Pubkey> = some.iter().map(|k| k.1.pubkey()).collect();
        for ((names, key), account) in some.into_iter().zip(rpc.accounts(&at)?) {
            let (has, stays) = match account {
                None => (0, Some("nothing is there".to_string())),
                Some(a) if a.executable => (a.lamports, Some("a program is there, whose rent comes back when its upgrade authority closes it".into())),
                Some(a) if a.owner != SYSTEM.to_bytes() || !a.data.is_empty() => (a.lamports, Some(format!("the account is the program {}'s, and the key does not move it", Pubkey::new_from_array(a.owner)))),
                Some(a) if a.lamports <= FEE => (a.lamports, Some("it is less than the fee of its own transfer".into())),
                Some(a) => (a.lamports, None),
            };
            all.push(Purse { names, key, has, stays });
        }
    }
    all.sort_by(|a, b| b.goes().cmp(&a.goes()).then_with(|| a.names.cmp(&b.names)));
    Ok(all)
}

/// The accounts on Solana whose rent these keys have back when they close them, each with the number of its key in `purses`.
fn rents<R: L1Rpc>(l1: &VaultClient<R>, dir: &Path, purses: &[Purse]) -> Result<Vec<(usize, Rent)>, String> {
    let m = NetworkManifest::load(dir.join("network.toml"))?;
    // A network from before there were roots has no files of them.
    let words = KEY_FILES.iter().chain(&ROOT_FILES).map(|f| dir.join(f)).filter(|f| f.exists()).map(|f| words(&f)).collect::<Result<Vec<_>, _>>()?;
    let mut all = vec![];
    for (i, p) in purses.iter().enumerate() {
        let of = VaultClient::new(l1.rpc.clone(), &m, Some(Arc::new(p.key.insecure_clone())), None)?;
        all.extend(of.rents(&m, &words)?.into_iter().map(|r| (i, r)));
    }
    Ok(all)
}

/// Whether lamports that are sent to `to` are anybody's who has its key.
fn takes<R: L1Rpc>(rpc: &R, to: &Pubkey, purses: &[Purse]) -> Result<(), String> {
    if let Some(p) = purses.iter().find(|p| p.key.pubkey() == *to) {
        return Err(format!("{to} is the network's own key {}", p.names.join(", ")));
    }
    let there = rpc.accounts(std::slice::from_ref(to))?.pop().flatten();
    if there.as_ref().is_some_and(|a| a.owner != SYSTEM.to_bytes() || a.executable || !a.data.is_empty()) {
        return Err(format!("{to} is a program or a program's account, and what goes there may be nobody's: name an address that a wallet has the key of"));
    }
    let (least, has) = (rpc.rent_exempt_minimum(0)?, there.map_or(0, |a| a.lamports));
    match purses.first().map_or(0, Purse::goes) {
        0 => Ok(()),
        first if has + first < least => Err(format!("{to} has {has} lamports, and Solana keeps no account with less than {least}. The fullest purse brings {first}: pay it something first")),
        _ => Ok(()),
    }
}

/// Send all that `key` has to `to`: how much went, and the signature. What it has is read right before, and again when it was something else by then.
fn empty<R: L1Rpc>(rpc: &R, key: &Keypair, to: &Pubkey) -> Result<Option<(u64, String)>, String> {
    let me = key.pubkey();
    let has = || Ok::<u64, String>(rpc.accounts(&[me])?.pop().flatten().map_or(0, |a| a.lamports));
    let mut why = String::new();
    for _ in 0..TRIES {
        let was = has()?;
        if was <= FEE {
            return Ok(None);
        }
        let tx = signed_tx(&[transfer(&me, to, was - FEE)], &[key], UNITS, rpc.latest_blockhash()?)?;
        let signature = tx.signatures.first().ok_or("a transaction without a signature")?.to_string();
        match rpc.submit(&tx) {
            Ok(_) => return Ok(Some((was - FEE, signature))),
            // Another transfer beside it could take what came meanwhile and no more, but whoever runs this is to know what became of this one first.
            Err(Unlanded::Unanswered(e)) if has()? != 0 => return Err(format!("{signature} may have landed or may yet: {e}. Look at it, and run this again")),
            Err(Unlanded::Unanswered(_)) => return Ok(Some((was - FEE, signature))),
            Err(Unlanded::Refused(e) | Unlanded::Expired(e)) => why = e,
        }
    }
    Err(format!("Solana refused it {TRIES} times: {why}"))
}

/// Why the vault's purses are still needed, if they are.
fn owes<R: L1Rpc>(l1: &VaultClient<R>) -> Result<Option<String>, String> {
    if l1.account(&l1.vault())?.is_none() {
        return Ok(None);
    }
    let s = l1.observe_vault()?;
    let holds = s.vault_lamports.saturating_sub(s.rent_exempt_minimum);
    let waiting = s.pending_deposits.len();
    Ok((holds > 0 || waiting > 0).then(|| {
        format!("the vault {} holds {holds} lamports beyond its rent and has {waiting} entries in its queue{}. See `solana-squared vault`, and the guide on the end of a vault", l1.vault(), if s.frozen { "; it is frozen" } else { "" })
    }))
}

/// Where the network's nodes are, by its manifest and by the nodes' own files, which name the provers too.
fn nodes(dir: &Path, m: &NetworkManifest) -> Result<Vec<String>, String> {
    let mut all: Vec<String> = [&m.sequencer_url, &m.light_client_url].into_iter().chain(&m.watchtower_urls).chain(m.members.iter().map(|e| &e.endpoint)).cloned().collect();
    all.extend(m.producers.iter().flat_map(|p| p.list.iter().map(|p| p.endpoint.clone())));
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = e.map_err(|e| e.to_string())?.path();
        if path.extension().is_none_or(|x| x != "toml") {
            continue;
        }
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let t: toml::Table = text.parse().map_err(|e| format!("{}: {e}", path.display()))?;
        // Others of the files, a front's, have an address too, at which another network may be served.
        if t.contains_key("role")
            && let Some(at) = t.get("bind_addr").and_then(|a| a.as_str())
        {
            all.push(format!("http://{at}"));
        }
    }
    all.iter_mut().for_each(|u| *u = u.trim_end_matches('/').to_owned());
    all.retain(|u| !u.is_empty());
    all.sort();
    all.dedup();
    Ok(all)
}

fn answers(url: &str) -> bool {
    let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(5)).build();
    // Whatever it says, something is there.
    matches!(agent.get(&format!("{url}/health")).call(), Ok(_) | Err(ureq::Error::Status(..)))
}

pub fn run(o: &Options) -> Result<(), String> {
    let m = NetworkManifest::load(o.dir.join("network.toml"))?;
    let rpc = Arc::new(HttpRpc::new(o.rpc_url.clone().unwrap_or_else(|| rpc_url(&m))));
    let l1 = VaultClient::new(rpc.clone(), &m, None, None)?;
    let nodes = nodes(&o.dir, &m)?;
    let up: Vec<&String> = std::thread::scope(|s| {
        let all: Vec<_> = nodes.iter().map(|u| (u, s.spawn(move || answers(u)))).collect();
        // A look that broke off says nothing, and is taken for an answer.
        all.into_iter().filter_map(|(u, t)| t.join().unwrap_or(true).then_some(u)).collect()
    });
    sweep(&l1, o, &up, &mut |line| println!("{line}"))
}

/// The whole of it, on the L1 of `l1`. `up`: the nodes that answer.
pub(crate) fn sweep<R: L1Rpc>(l1: &VaultClient<R>, o: &Options, up: &[&String], say: &mut dyn FnMut(String)) -> Result<(), String> {
    let rpc = &*l1.rpc;
    let (keys, unknown) = keys_in(&o.dir.join("keys"))?;
    let mut all = purses(rpc, keys)?;
    let rents = rents(l1, &o.dir, &all)?;
    let mut goes = 0u64;
    for (i, r) in &rents {
        goes = goes.checked_add(r.lamports).ok_or("more lamports than there are")?;
        say(format!("{:<44} {:>13} lamports  come back when it is closed: {} ({})", r.at.to_string(), r.lamports, r.what, all[*i].names.join(", ")));
    }
    for p in &all {
        goes = goes.checked_add(p.goes()).ok_or("more lamports than there are")?;
        let what = p.stays.as_ref().map_or_else(|| format!("{} would go", p.goes()), |why| format!("stays: {why}"));
        say(format!("{:<44} {:>13} lamports  {what}  ({})", p.key.pubkey().to_string(), p.has, p.names.join(", ")));
    }
    if !unknown.is_empty() {
        say(format!("not looked at, for keygen made none of these: {}", unknown.join(", ")));
    }
    let count = all.iter().filter(|p| p.stays.is_none()).count();
    say(format!("together {goes} lamports of {count} keys and {} accounts would go to {}, after {} of fees", rents.len(), o.to, FEE * (count + 2 * rents.len()) as u64));
    takes(rpc, &o.to, &all)?;
    // Both are looked at whatever the first says, and whoever only looks is told of them too.
    let vault = match owes(l1) {
        Ok(w) => w,
        Err(e) => Some(format!("it is not known what the vault owes: {e}")),
    };
    let nodes = (!up.is_empty()).then(|| format!("the network is not over: something answers at {}", up.iter().map(|u| u.as_str()).collect::<Vec<_>>().join(", ")));
    let mut no = vec![];
    for (why, although, flag) in [(vault, o.although_the_vault_owes, "--although-the-vault-owes"), (nodes, o.although_nodes_answer, "--although-nodes-answer")] {
        match why {
            Some(w) if although => say(format!("{w}. {flag} was given")),
            Some(w) => no.push(format!("{w}. {flag} goes on all the same")),
            None => {}
        }
    }
    if !o.execute {
        no.into_iter().for_each(|w| say(format!("--execute would refuse: {w}")));
        say("nothing was sent. --execute sends it".into());
        return Ok(());
    }
    if !no.is_empty() {
        return Err(format!("nothing was sent. {}", no.join("\n")));
    }
    let (mut went, mut failed) = (0u64, vec![]);
    for (i, r) in &rents {
        // A key that has nothing for the fee has another one pay it: the fullest.
        let (own, first) = (&all[*i], &all[0]);
        let by = if own.goes() > FEE || *i == 0 { vec![&own.key] } else { vec![&first.key, &own.key] };
        match l1.send(std::slice::from_ref(&r.close), &by, CLOSING_UNITS) {
            Ok(_) => say(format!("closed {}, {}: {} lamports are back with {}", r.at, r.what, r.lamports, own.names.join(", "))),
            Err(e) => failed.push(format!("{}, {}: {e}", r.at, r.what)),
        }
    }
    if !rents.is_empty() {
        all = purses(rpc, all.into_iter().map(|p| (p.names, p.key)).collect())?;
    }
    for p in all.iter().filter(|p| p.stays.is_none()) {
        match empty(rpc, &p.key, &o.to) {
            Ok(Some((n, signature))) => {
                went = went.saturating_add(n);
                say(format!("sent {n} lamports of {}: {signature}", p.names.join(", ")));
            }
            Ok(None) => say(format!("{} has nothing any more", p.names.join(", "))),
            Err(e) => failed.push(format!("{}: {e}", p.names.join(", "))),
        }
    }
    say(format!("{went} lamports went to {}", o.to));
    if failed.is_empty() { Ok(()) } else { Err(failed.join("\n")) }
}

#[cfg(test)]
#[path = "sweep_tests.rs"]
mod tests;
