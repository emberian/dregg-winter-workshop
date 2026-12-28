// SPDX-License-Identifier: AGPL-3.0-or-later
//! The keys of a deployment: what each can do, what has to be with it, and whether its file is as it has to be. `solana-squared keys inspect` only looks, and writes no secret anywhere.
//!
//! What costs an operator money is less often a key that is gone than a key that is there twice, or there without the record of what it signed. A member signs one thing a number, and a
//! one-time key one message: both are kept by a file beside the key, and a machine that has the key and an older copy of the file signs again. So the inventory names for each key that file
//! ([`Kind::beside`]), and [`of_node`] finds a key that has come without it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use clap::Subcommand;
use ed25519_dalek::SigningKey;
use serde_json::{Value, json};
use solana_address::Address as Pubkey;

use crate::config::{NetworkManifest, RoleConfig, RoleKind, load_secret_32};
use crate::handover::{is_closed, needs_seed};
use crate::ops::Found;
use crate::terms::secret_file;
use crate::wal::WAL_FILENAME;

#[derive(Debug, Subcommand)]
pub enum KeysCmd {
    /// Every key file of a node, or of the directory that `keygen` wrote: what it can do, where it belongs, and what has to be with it. Fails where a file is not as it has to be. It prints
    /// public keys and no secret, and changes nothing, so the node may be running.
    Inspect {
        /// A node's configuration: its keys, and what it keeps of them in its own directory.
        #[arg(long, required_unless_present = "dir", conflicts_with = "dir")]
        config: Option<PathBuf>,
        /// The directory that `keygen` wrote: everything in `keys`, and every node's configuration beside it.
        #[arg(long)]
        dir: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },
}

/// Where a key belongs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tier {
    /// Used once, when the network is made, and then on no machine that runs.
    Cold,
    /// On the one machine whose process signs with it.
    Hot,
    /// The same, and it has to be gone when its time is over: no backup and no snapshot of it.
    Erased,
}

impl Tier {
    fn word(self) -> &'static str {
        match self {
            Tier::Cold => "cold",
            Tier::Hot => "hot",
            Tier::Erased => "erased",
        }
    }
}

/// What a file under `keys` is, by the name that `keygen` gives it.
#[derive(Clone, Copy, Debug)]
pub struct Kind {
    /// The name, with `*` for a number.
    pub name: &'static str,
    pub tier: Tier,
    /// What whoever has it can do.
    pub can: &'static str,
    /// What goes wherever the key goes, and is never an older copy.
    pub beside: Option<&'static str>,
    /// Its public key is an address on Solana or a voter's.
    ed25519: bool,
}

const LOG: Option<&str> = Some("the node's whole wal directory");
const SIGNED: Option<&str> = Some("<file>.signed");

const fn kind(name: &'static str, tier: Tier, ed25519: bool, beside: Option<&'static str>, can: &'static str) -> Kind {
    Kind { name, tier, can, beside, ed25519 }
}

/// Every file that `keygen` and the commands beside it write under `keys`.
pub const KINDS: &[Kind] = &[
    kind("authority.key", Tier::Cold, true, None, "opens the vault and its stake pool. The vault asks it for nothing afterwards"),
    kind("program.key", Tier::Cold, true, None, "the address that the vault's program is first deployed at. Who may replace the program is its upgrade authority on Solana, which is no file here"),
    kind("stake.key", Tier::Cold, true, None, "the address of the stake program, for its first deployment"),
    kind("trampoline.key", Tier::Cold, true, None, "the address of the program that makes the calls out, for its first deployment"),
    kind("decider.key", Tier::Cold, true, None, "the address of the verifier of batches, for its first deployment"),
    kind("escape.key", Tier::Cold, true, None, "the address of the verifier of the way out, for its first deployment"),
    kind("crossing.key", Tier::Cold, true, None, "the address of the crossing program, for its first deployment"),
    kind("verifier.key", Tier::Cold, true, None, "the address of the verifier of private notes, for its first deployment"),
    kind("dregg-mint.key", Tier::Cold, true, None, "the address of the bond's token, when it is made"),
    kind("operator.key", Tier::Hot, true, LOG, "signs the first producer's blocks and promises, and puts its stake in and takes it out"),
    kind("producer-*.key", Tier::Hot, true, LOG, "signs a producer's blocks, votes and statements, pays for its transactions, and puts its stake in and takes it out"),
    kind("committee-*.ed25519.key", Tier::Hot, true, LOG, "a member's word: the headers that Solana takes, its seals, and who has the seat next"),
    kind("committee-*.master.key", Tier::Erased, false, LOG, "makes a member's votes and opens what was sealed to it, for the whole first epoch"),
    kind("committee-*.master.key.slots", Tier::Erased, false, LOG, "opens this member's first window of slot orders, erased when pair 255 is spent"),
    kind("committee-*.master.key.windows", Tier::Erased, false, LOG, "opens this member's part of the sealed entries of Solana's queue in the first epoch, erased when none of them can come or waits"),
    kind("committee-*.master.key.rounds", Tier::Erased, false, Some("the .master.key of the same member"), "with that key, opens what the member's precommits of the first epoch carried"),
    kind("committee-*.master.key.beacon", Tier::Hot, false, Some("the .master.key of the same member"), "opens this member's trees of agents' episode beacon when a slot settles"),
    kind("committee-*.step.key", Tier::Hot, false, SIGNED, "a member's one-time keys, which sign settlements for a vault beside a verifier"),
    kind("committee-*.flow.key", Tier::Hot, false, LOG, "a member's share of the key that private orders are encrypted to, in every epoch"),
    kind("committee-*.flow-zl.key", Tier::Hot, false, LOG, "a member's single-use preprocessing stock for zero-leak flow clearing"),
    kind("tibe-seat-*.key", Tier::Hot, false, LOG, "a member's threshold lattice IBE secret shares, which open sealed batch orders after lock"),
    kind("payer.key", Tier::Hot, true, None, "pays for settlements and lends Solana their rent"),
    kind("prover-*.key", Tier::Hot, true, None, "pays when a prover settles what the operator does not"),
    kind("finder.key", Tier::Hot, true, None, "the watchtower's: shows faults to Solana and is paid for them"),
    kind("faucet.key", Tier::Hot, true, None, "what the faucets give away, on Solana and in the ledger"),
    kind("house.key", Tier::Hot, true, None, "what the network's first markets begin with"),
    kind("credential-faucet.key", Tier::Hot, true, None, "what is paid for a credential's claim"),
    kind("layers.key", Tier::Hot, true, None, "what the page on layers moves"),
    kind("issuer.key", Tier::Hot, false, None, "issues the network's test credentials"),
    kind("relay-first.key", Tier::Hot, false, None, "takes wallets' streams: with the second relay's key, who asks what"),
    kind("relay-second.key", Tier::Hot, false, None, "passes streams on to the node: with the first relay's key, who asks what"),
    kind("onion.key", Tier::Hot, false, None, "opens at the light client what came through the relays"),
    kind("directory-treasury.key", Tier::Cold, true, None, "what the leases of global names are paid to"),
    kind("directory-setup.json", Tier::Cold, false, None, "no secret: the setup of the directory of names with the authority's signature, which the first producer puts on the ledger"),
    kind("directory/*/names-v2/seat.bin", Tier::Hot, false, Some("the spent.bin of the same seat"), "a member's share of the key that global names are looked up under"),
    kind("directory/rate.key", Tier::Hot, false, None, "signs the tickets that a lookup of a global name costs"),
    kind("directory/gateway/names-v2/rate.key", Tier::Hot, false, None, "the same key, for the light client, which passes lookups on"),
];
/// What is beside the shares and is no secret.
const DIRECTORY_PUBLIC: &[&str] = &["setup.json", "params.bin", "committee.pin", "rate.json", "seats.json"];

impl Kind {
    /// Whether its public key may have lamports on Solana.
    pub fn on_solana(&self) -> bool {
        self.ed25519
    }

    pub fn of(file: &str) -> Option<&'static Kind> {
        KINDS.iter().find(|k| match k.name.split_once('*') {
            None => k.name == file,
            Some((a, b)) => file.strip_prefix(a).and_then(|f| f.strip_suffix(b)).is_some_and(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit())),
        })
    }
}

/// A key file and what was found of it.
#[derive(Debug)]
pub struct Row {
    pub path: PathBuf,
    pub kind: Option<&'static Kind>,
    pub public: Option<String>,
    pub found: Vec<(Found, String)>,
}

impl Row {
    fn worst(&self) -> Found {
        let is = |w| self.found.iter().any(|f| f.0 == w);
        if is(Found::Bad) { Found::Bad } else if is(Found::Odd) { Found::Odd } else { Found::Good }
    }

    fn to_json(&self) -> Value {
        json!({
            "file": self.path.display().to_string(), "kind": self.kind.map(|k| k.name), "tier": self.kind.map(|k| k.tier.word()), "can": self.kind.map(|k| k.can), "goes_with": self.kind.and_then(|k| k.beside),
            "public": self.public, "is": self.worst().word(), "found": self.found.iter().map(|f| f.1.as_str()).collect::<Vec<_>>(),
        })
    }
}

fn beside(path: &Path) -> PathBuf {
    let mut p = path.as_os_str().to_owned();
    p.push(".signed");
    p.into()
}

/// That nobody but its owner reads `f`.
pub fn is_private(f: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = std::fs::metadata(f).map_err(|e| format!("{}: {e}", f.display()))?.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(format!("{} can be read by others (mode {mode:o}): chmod 600", f.display()));
        }
    }
    Ok(())
}

fn name(path: &Path) -> String {
    path.file_name().map_or(String::new(), |f| f.to_string_lossy().into_owned())
}

/// The file at `path`, with what it is by its name.
fn file(path: &Path, kind: Option<&'static Kind>) -> Row {
    let mut found = vec![];
    if let Err(e) = is_private(path) {
        found.push((Found::Bad, e));
    }
    let mut public = None;
    match load_secret_32(path) {
        Ok(s) if kind.is_some_and(|k| k.ed25519) => public = Some(Pubkey::new_from_array(SigningKey::from_bytes(&s).verifying_key().to_bytes()).to_string()),
        Ok(_) => {}
        // A member's share of the flow key, zero-leak stock, and round grants are longer, and its node reads them when it starts.
        Err(_) if kind.is_some_and(|k| ["committee-*.flow.key", "committee-*.flow-zl.key", "committee-*.master.key.rounds", "committee-*.master.key.beacon"].contains(&k.name)) => {}
        Err(_) if kind.is_some_and(|k| k.name == "directory-setup.json") => {}
        Err(_) if kind.is_some_and(|k| k.name == "directory/*/names-v2/seat.bin") => {
            let beside = |f: &str| std::fs::read(path.with_file_name(f)).ok();
            let params = beside("params.bin").zip(beside("committee.pin")).and_then(|(b, pin)| oblivious_naming::toprf::ToprfPublicParams::from_pinned_bytes(&b, &pin.try_into().ok()?));
            if params.zip(std::fs::read(path).ok()).and_then(|(p, b)| oblivious_naming::toprf::ToprfSeat::from_private(&p, &b)).is_none() {
                found.push((Found::Bad, format!("{}: no share under the params.bin beside it", path.display())));
            }
        }
        Err(_) if kind.is_some_and(|k| k.name == "tibe-seat-*.key") => {
            if std::fs::read(path).ok().and_then(|b| crate::tibe::TibeMemberSecret::from_bytes(&b)).is_none() {
                found.push((Found::Bad, format!("{}: malformed TIBE seat secret", path.display())));
            }
        }
        Err(e) if kind.is_some() => found.push((Found::Bad, e)),
        Err(_) => {}
    }
    Row { path: path.to_path_buf(), kind, public, found }
}

/// The keys of the node of `c`, and what it keeps of them.
pub fn of_node(c: &RoleConfig, m: &NetworkManifest) -> Result<Vec<Row>, String> {
    let (first, member) = (m.handoff()?, c.role == RoleKind::Committee);
    let ran = c.wal_dir.join(WAL_FILENAME).exists();
    let mut rows = vec![];
    let mut take = |f: &Option<PathBuf>, by: &'static str| -> Option<usize> {
        let f = f.as_ref()?;
        let kind = Kind::of(&name(f)).or_else(|| Kind::of(by));
        rows.push(if f.exists() { file(f, kind) } else { Row { path: f.clone(), kind, public: None, found: vec![] } });
        Some(rows.len() - 1)
    };
    let own = match c.role {
        RoleKind::Committee => "committee-0.ed25519.key",
        RoleKind::Prover => "prover-0.key",
        RoleKind::Watchtower => "finder.key",
        _ => "operator.key",
    };
    let (secret, payer) = (take(&c.secret_key_file, own), take(&c.payer_key_file.clone().filter(|p| Some(p) != c.secret_key_file.as_ref()), "payer.key"));
    let master = take(&c.member_master_seed_file, "committee-0.master.key");
    let (step, flow) = (take(&c.step_key_file, "committee-0.step.key"), take(&c.flow_secret_file, "committee-0.flow.key"));
    let onion = take(&c.onion_key_file, "onion.key");
    for i in [secret, payer, step, flow, onion].into_iter().flatten() {
        let r = &mut rows[i];
        if !r.path.exists() {
            r.found.push((Found::Bad, format!("{} is not there, and the configuration names it", r.path.display())));
        }
    }
    if let Some(i) = master {
        let r = &mut rows[i];
        r.found.push(match (needs_seed(&c.wal_dir, &first), r.path.exists()) {
            (true, true) if m.producers.is_some() => (Found::Good, "a network of many producers does not hand over yet: it stays for the network's life, and whoever has it has this member's votes".into()),
            (true, true) => (Found::Good, "the first epoch runs: it is erased when that ends. Delete every other copy".into()),
            (true, false) if ran => (Found::Bad, "it is gone, and the first epoch is not over: this member votes on nothing more until the next".into()),
            (true, false) => (Found::Bad, "it is not there, and this member has not begun its first epoch".into()),
            (false, true) => (Found::Bad, "the first epoch is over and its seed is still here: whoever takes it can sign that epoch's votes. Start the node, which erases it, and look for copies".into()),
            (false, false) => (Found::Good, "the first epoch is over, and it is erased".into()),
        });
    }
    // What the one-time keys signed. Without it nobody knows, and a number that signs twice gives the key away.
    let record = step.map(|i| beside(&rows[i].path));
    let mut signed = false;
    if let (Some(i), Some(f)) = (step, &record) {
        let says = match std::fs::read_to_string(f) {
            Err(e) => (Found::Bad, format!("{}: {e}: without the record of what these keys signed the member signs no settlement. It goes with the key, from the same moment", f.display())),
            Ok(t) => {
                let n = t.lines().count().saturating_sub(1);
                signed = n > 0;
                (Found::Good, format!("{n} signatures are on record beside it"))
            }
        };
        rows[i].found.push(says);
    }
    // Its later epochs' secrets, which it made itself.
    let instance = first.instance;
    let mut later: Vec<u64> = match std::fs::read_dir(c.wal_dir.join("epoch-secrets")) {
        Ok(d) => d.filter_map(|e| e.ok()?.file_name().to_str()?.parse().ok()).collect(),
        Err(_) => vec![],
    };
    later.sort_unstable();
    for &epoch in &later {
        let path = secret_file(&c.wal_dir, epoch);
        let mut r = file(&path, Kind::of("committee-0.master.key"));
        r.found.push(if is_closed(&c.wal_dir, &instance, epoch) {
            (Found::Bad, format!("epoch {epoch} is over and its secret is still here: start the node, which erases it, and look for copies"))
        } else {
            (Found::Good, format!("the secret of epoch {epoch}, made on this machine and nowhere else"))
        });
        rows.push(r);
    }
    // A key that has signed and has come without its log.
    let spoke = signed || member && (!needs_seed(&c.wal_dir, &first) || !later.is_empty());
    if let (Some(i), false) = (secret, ran) {
        rows[i].found.push(if spoke {
            (Found::Bad, format!("this node has signed and {} has no {WAL_FILENAME}: do not start it. It could sign again what it has signed differently", c.wal_dir.display()))
        } else if Kind::of(own).is_some_and(|k| k.beside.is_some()) {
            (Found::Odd, format!("{} has no {WAL_FILENAME}: this node has not run here. If it has run anywhere else, bring that directory first", c.wal_dir.display()))
        } else {
            (Found::Good, "it keeps no log of what it signs".into())
        });
    }
    Ok(rows)
}

/// Everything in `<dir>/keys`, and what the nodes beside it keep. A key that is there under two names is said once for each.
pub fn of_dir(dir: &Path) -> Result<Vec<Row>, String> {
    let keys = dir.join("keys");
    let list = |d: &Path| -> Result<Vec<PathBuf>, String> {
        let mut l: Vec<PathBuf> = std::fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display()))?.filter_map(|e| Some(e.ok()?.path())).collect();
        l.sort();
        Ok(l)
    };
    let mut rows = vec![];
    // The directory's shares have directories of their own.
    let mut within = vec![keys.join("directory")];
    while let Some(d) = within.pop().filter(|d| d.is_dir()) {
        for path in list(&d)? {
            let at = path.strip_prefix(&keys).map_or(String::new(), |p| p.to_string_lossy().into_owned());
            if path.is_dir() {
                within.push(path);
            } else if name(&path) == "spent.bin" {
                let found = vec![(Found::Good, "the tickets that the seat beside it took: it goes with the share, never an older copy".into())];
                rows.push(Row { path, kind: None, public: None, found });
            } else if !DIRECTORY_PUBLIC.contains(&name(&path).as_str()) {
                let mut r = file(&path, Kind::of(&at));
                if r.kind.is_none() {
                    r.found.push((Found::Odd, "no file that `keygen` makes".into()));
                }
                rows.push(r);
            }
        }
    }
    for path in list(&keys)? {
        let kind = Kind::of(&name(&path));
        if path == keys.join("directory") {
            continue;
        }
        if path.is_dir() {
            rows.push(Row { path, kind: None, public: None, found: vec![(Found::Odd, "a directory: what is in it was not looked at".into())] });
        } else if name(&path).ends_with(".signed") {
            let found = vec![(Found::Good, "what the key beside it signed: no secret, and it goes with that key, never an older copy".into())];
            rows.push(Row { path, kind: None, public: None, found });
        } else {
            let mut r = file(&path, kind);
            if kind.is_none() {
                r.found.push((Found::Odd, "no file that `keygen` makes".into()));
            }
            rows.push(r);
        }
    }
    let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
    rows.iter().for_each(|r| if let Some(p) = &r.public { by.entry(p.clone()).or_default().push(name(&r.path)) });
    for r in &mut rows {
        let me = name(&r.path);
        let same: Vec<String> = r.public.as_ref().and_then(|p| by.get(p)).into_iter().flatten().filter(|n| **n != me).cloned().collect();
        if !same.is_empty() {
            r.found.push((Found::Good, format!("the same key as {}", same.join(", "))));
        }
    }
    // What each node says of its own files is added to the file's row, and a file that is elsewhere has one of its own.
    for f in list(dir)?.into_iter().filter(|f| f.extension().is_some_and(|e| e == "toml")) {
        // The manifest and a front's file are beside them, and are no node's.
        let Ok(c) = RoleConfig::load(&f) else { continue };
        let node = f.file_stem().map_or(String::new(), |s| s.to_string_lossy().into_owned());
        for r in of_node(&c, &NetworkManifest::load(&c.network_manifest)?)? {
            let says = r.found.into_iter().map(|(w, s)| (w, format!("{node}: {s}")));
            match rows.iter_mut().find(|x| x.path == r.path) {
                Some(x) => x.found.extend(says.filter(|s| !s.1.contains("chmod 600"))),
                None => rows.push(Row { found: says.collect(), ..r }),
            }
        }
    }
    Ok(rows)
}

pub fn run(cmd: &KeysCmd) -> Result<(), String> {
    let KeysCmd::Inspect { config, dir, json: whole } = cmd;
    let rows = match (config, dir) {
        (Some(f), _) => {
            let c = RoleConfig::load(f)?;
            of_node(&c, &NetworkManifest::load(&c.network_manifest)?)?
        }
        (None, Some(d)) => of_dir(d)?,
        (None, None) => return Err("--config or --dir".into()),
    };
    if *whole {
        println!("{}", serde_json::to_string_pretty(&rows.iter().map(Row::to_json).collect::<Vec<_>>()).map_err(|e| e.to_string())?);
    } else {
        for r in &rows {
            println!("{:<5} {:<6} {}{}", r.worst().word(), r.kind.map_or("", |k| k.tier.word()), r.path.display(), r.public.as_ref().map_or(String::new(), |p| format!("  {p}")));
            if let Some(k) = r.kind {
                println!("             {}{}", k.can, k.beside.map_or(String::new(), |b| format!(". Never on two machines, and it moves with {b}")));
            }
            r.found.iter().for_each(|f| println!("             {}{}", if f.0 == Found::Good { String::new() } else { format!("{}: ", f.0.word()) }, f.1));
        }
    }
    match rows.iter().filter(|r| r.worst() == Found::Bad).count() {
        0 => Ok(()),
        n => Err(format!("{n} of {} files are not as they have to be", rows.len())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::L1ExecutionKind;

    fn bad(rows: &[Row]) -> Vec<String> {
        rows.iter().flat_map(|r| &r.found).filter(|f| f.0 == Found::Bad).map(|f| f.1.clone()).collect()
    }

    /// Of a network of each shape every file that `keygen` writes is in the inventory, and each is as it has to be.
    #[test]
    fn the_inventory_has_every_key_that_keygen_makes() {
        let dir = tempfile::tempdir().unwrap();
        let one = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("one")) };
        let many = KeygenOptions {
            producers: vec![3, 2, 2, 1], seats: 8, pool: false, tickets: 0, max_seqs: 4, custody: true,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))), ..KeygenOptions::new(dir.path().join("many"))
        };
        for o in [one, many] {
            generate_cluster_configs(&o).unwrap();
            let rows = of_dir(&o.out_dir).unwrap();
            assert_eq!(bad(&rows), [""; 0]);
            let unknown: Vec<_> = rows.iter().filter(|r| r.kind.is_none() && ![".signed", "/spent.bin"].iter().any(|s| r.path.to_string_lossy().ends_with(s))).map(|r| &r.path).collect();
            assert!(unknown.is_empty(), "{unknown:?}");
            assert!(rows.iter().any(|r| r.kind.is_some_and(|k| k.name == "tibe-seat-*.key")), "{rows:?}");
            let seats = std::fs::read_dir(o.out_dir.join("keys/directory")).unwrap().filter(|e| e.as_ref().unwrap().path().join("names-v2/seat.bin").exists()).count();
            assert!(seats > 1);
            let of = |rows: &[Row], n: &str| rows.iter().filter(|r| r.kind.is_some_and(|k| k.name == n)).count();
            assert_eq!([of(&rows, "directory/*/names-v2/seat.bin"), of(&rows, "directory/rate.key"), of(&rows, "directory/gateway/names-v2/rate.key")], [seats, 1, 1]);
            // Nothing of a secret is in what is printed.
            let said = serde_json::to_string(&rows.iter().map(Row::to_json).collect::<Vec<_>>()).unwrap();
            for f in std::fs::read_dir(o.out_dir.join("keys")).unwrap().map(|e| e.unwrap().path()).filter(|f| f.extension().is_some_and(|e| e == "key")) {
                if let Ok(s) = load_secret_32(&f) {
                    assert!(!said.contains(&hex::encode(s)), "{}", f.display());
                } else if name(&f).starts_with("tibe-seat-") {
                    let raw = std::fs::read(&f).unwrap();
                    let secret = crate::tibe::TibeMemberSecret::from_bytes(&raw).unwrap();
                    assert!(!said.contains(&hex::encode(secret.prep_seed)), "{}", f.display());
                    for pw in &secret.pairwise_out {
                        assert!(!said.contains(&hex::encode(pw)), "{}", f.display());
                    }
                }
            }
            if !o.producers.is_empty() {
                let vote = rows.iter().find(|r| r.path.ends_with("committee-1.ed25519.key")).unwrap();
                assert!(vote.found.iter().any(|f| f.1 == "the same key as producer-1.key"), "{vote:?}");
            }
        }
    }

    /// A key that has come without what it signed, and a secret that has outlived its epoch.
    #[test]
    fn a_key_without_its_record_is_found_before_it_signs() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: false, tickets: 0, ticket_bits: 0, max_rounds: 1, max_seqs: 4, custody: true, relays: Some(0),
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))), ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap();
        let (c, m) = (RoleConfig::load(&made.committee[1]).unwrap(), &made.manifest);
        let finds = || bad(&of_node(&c, m).unwrap()).join("; ");
        assert_eq!(finds(), "");
        let record = beside(c.step_key_file.as_ref().unwrap());
        let was = std::fs::read_to_string(&record).unwrap();
        // It signed, and is started where its log is not.
        std::fs::write(&record, format!("{was}{} 7 {}\n", "0".repeat(64), "1".repeat(64))).unwrap();
        assert!(finds().contains("do not start it"));
        std::fs::create_dir_all(&c.wal_dir).unwrap();
        std::fs::write(c.wal_dir.join(WAL_FILENAME), []).unwrap();
        assert_eq!(finds(), "");
        std::fs::remove_file(&record).unwrap();
        assert!(finds().contains("without the record of what these keys signed"));
        std::fs::write(&record, was).unwrap();
        // The epochs that the member closed. The first one's seed is where the configuration says, and the others' are in its own directory.
        let h = m.handoff().unwrap();
        let close = |epoch: u64| {
            let at = c.wal_dir.join("closed");
            std::fs::create_dir_all(&at).unwrap();
            std::fs::write(at.join(format!("{}-{epoch}", hex::encode(h.instance))), []).unwrap();
        };
        close(0);
        assert!(finds().contains("the first epoch is over and its seed is still here"));
        std::fs::remove_file(c.member_master_seed_file.as_ref().unwrap()).unwrap();
        assert_eq!(finds(), "");
        let second = secret_file(&c.wal_dir, 1);
        crate::config::write_secret_0600(&second, &[5; 32]).unwrap();
        assert_eq!(finds(), "");
        close(1);
        assert!(finds().contains("epoch 1 is over and its secret is still here"));
        std::fs::remove_file(second).unwrap();
        std::fs::remove_file(c.secret_key_file.as_ref().unwrap()).unwrap();
        assert!(finds().contains("is not there, and the configuration names it"));
    }
}
