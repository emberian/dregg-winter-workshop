// SPDX-License-Identifier: AGPL-3.0-or-later
//! The end of a network whose operator is gone. Every process of the operator's stops for good, Solana's slots pass, a stranger freezes the vault, and everybody leaves by the commands that anybody has
//! ([`crate::ops`]), with what a stranger's follower kept.

use super::*;
use crate::config::NetworkManifest;

/// What the last person pays in that no batch takes.
const LATE: u64 = 2_000_000;
/// Slots past the last one at which the vault may not be frozen yet.
const PAST: u64 = 100;
/// How many leave at a time, each lot with a payer of its own: what a call has no room for goes through an account of the payer's.
const LEAVE_AT_ONCE: usize = 8;
/// How long whoever is refused asks again. A follower has batches that Solana never settled, and answers by the last of them until it has seen that the vault is frozen, for which it looks every fifteen
/// seconds. A refusal costs nothing.
const ASKS_FOR: Duration = Duration::from_secs(60);

/// This program, as a stranger gives it a command: what it says.
fn tool(args: &[&str]) -> Result<String, String> {
    let o = Command::new(std::env::current_exe().map_err(|e| e.to_string())?).args(args).stdin(Stdio::null()).output().map_err(|e| e.to_string())?;
    let said = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)).trim().to_string();
    if o.status.success() { Ok(said) } else { Err(format!("{}: {said}", args[0])) }
}

fn number(v: &Value) -> Result<u64, String> {
    v.as_u64().or_else(|| v.as_str()?.parse().ok()).ok_or_else(|| format!("not a number: {v}"))
}

impl Running<'_> {
    /// Solana goes on `slots` later, with all that it had: the validator stops, and starts again in a later slot.
    pub(super) fn pass(&self, slots: u64) -> Result<(), String> {
        let (p, m) = (self.p, self.p.machine(&self.p.solana.machine)?);
        let Some(tools) = &p.solana.tools else {
            return crate::l1::SolanaRpcL1Client::from_manifest(&NetworkManifest::load(&self.net.manifest)?, None, None)?.warp_slots_rpc(slots).map(drop);
        };
        let root = p.root(m);
        let ask = |what: &str| m.sh(&format!("'{}/solana' -u http://127.0.0.1:{} {what}", tools.display(), p.port(SOLANA)));
        let slot = |c: &str| ask(&format!("slot --commitment {c}")).and_then(|s| s.parse::<u64>().map_err(|_| format!("a slot: {s}")));
        let was = slot("processed")?;
        // A validator that starts again has what was final and forgets the rest, and it starts from a snapshot, which it makes every hundred slots.
        until("the last slots final, and a snapshot of them", Duration::from_secs(180), || {
            let newest = m.sh(&format!("ls '{root}/solana/ledger' | sed -n 's/^snapshot-\\([0-9]*\\)-.*/\\1/p' | sort -n | tail -n 1"))?;
            if slot("finalized")? > was && newest.parse::<u64>().is_ok_and(|n| n > was) { Ok(()) } else { Err(format!("snapshot {newest}")) }
        })?;
        m.sh(&format!("'{root}/solana/run' stop"))?;
        let to = was + slots;
        let mint = Pubkey::new_from_array(crate::config::load_ed25519_signing_key(p.out().join("solana-keys/deployer.json"))?.verifying_key().to_bytes());
        let binary = std::env::current_exe().map_err(|e| e.to_string())?;
        start_solana(p, m, binary.file_name().and_then(|n| n.to_str()).ok_or("this program has no name")?, &mint, Some(to))?;
        until(&format!("slot {to}"), Duration::from_secs(120), || if slot("processed")? >= to { Ok(()) } else { Err("not yet".into()) })
    }

    /// Everything of the operator's ends, and everybody leaves: what there is to say of it.
    pub fn ends(&self, people: &Path) -> Result<Value, String> {
        let p = self.p;
        let follower = p.machines.iter().find_map(|m| m.runs.iter().find_map(|r| p.follower(m, r).map(|a| format!("http://{a}")))).ok_or("nobody outside keeps the ledger: the plan has no follower-0")?;
        // Strangers have the public manifest and a key with lamports for fees.
        let (kept, payer) = (people.join("network.toml"), people.join("last.json"));
        let (kept_, payer_) = (kept.to_string_lossy().into_owned(), payer.to_string_lossy().into_owned());
        tool(&["manifest", "--manifest", &p.front_url()?, "--out", &kept_])?;
        let stranger = solana_key(&payer)?;
        let deployer = p.out().join("solana-keys/deployer.json");
        crate::bootstrap::pay(&self.net.manifest, &deployer, &stranger, PURSE)?;
        let calls = |command: &str, more: &[&str]| tool(&[&[command, "--manifest", &kept_, "--payer-key", &payer_], more].concat());
        let vault = || -> Result<Value, String> { serde_json::from_str(&tool(&["vault", "--manifest", &kept_])?).map_err(|e| format!("vault: {e}")) };
        let settled = self.settled()?;
        until("the follower to have all that is settled", Duration::from_secs(120), || {
            let s = get(&format!("{follower}/status"))?;
            if s["agreed_seq"].as_u64() >= Some(settled) && s["behind"].is_null() { Ok(()) } else { Err(format!("{} of {settled}, {}", s["agreed_seq"], s["behind"])) }
        })?;

        self.tell("ended")?;
        for r in p.machines.iter().flat_map(|m| &m.runs).filter(|r| !r.starts_with(FOLLOWER)) {
            if self.net.urls.contains_key(r) {
                self.tell(&format!("down {r}"))?;
            }
            self.control(r, "stop")?;
        }
        let late = Pubkey::new_from_array(solana_key(&people.join("late.json"))?);
        calls("deposit", &["--to", &late.to_string(), "--lamports", &LATE.to_string()])?;
        if calls("wind-out", &[]).is_ok() {
            return Err("the vault was frozen before its time".into());
        }
        let v = vault()?;
        let from = number(&v["may_be_frozen_after"])?;
        self.pass((from + PAST).saturating_sub(number(&v["slot"])?))?;
        calls("wind-out", &[])?;
        // Until the follower has seen the freeze it answers by batches that Solana never settled, and by those somebody may have nothing who has something here.
        let (ends, since) = (number(&vault()?["next_batch"])?, Instant::now());
        until("the follower to show the state that the vault is frozen in", ASKS_FOR, || {
            let s = get(&format!("{follower}/status"))?;
            if s["vault"]["frozen"] == true && s["agreed_seq"].as_u64() == Some(ends) && s["behind"].is_null() { Ok(()) } else { Err(format!("{} of {ends}, {}", s["agreed_seq"], s["behind"])) }
        })?;
        let saw = since.elapsed().as_secs();

        // Who leaves goes to an address of Solana's that is there already.
        let home = solana_key(&people.join("home.json"))?;
        crate::bootstrap::pay(&self.net.manifest, &deployer, &home, 1_000_000_000)?;
        let l1 = crate::l1::SolanaRpcL1Client::from_manifest(&NetworkManifest::load(&kept)?, None, None)?;
        use crate::l1::L1Adapter as _;
        let (had, stranger_had, before) = (l1.balance(&home)?, l1.balance(&stranger)?, vault()?);
        // Whoever had just paid in when the network ended waits in the queue beside the late one, and gets it back too.
        let waited_in = number(&before["lamports_waiting"])?;
        if waited_in < LATE {
            return Err(format!("{waited_in} lamports wait in the vault's queue, and {LATE} were paid in that no batch took"));
        }
        calls("reclaim", &[])?;
        // Who paid has it back, and the rent of the record, which is more than the calls cost.
        if l1.balance(&stranger)? < stranger_had + LATE {
            return Err(format!("{} paid {LATE} lamports in for {late} that no batch took, and has not got them back", Pubkey::new_from_array(stranger)));
        }
        let instance = NetworkManifest::load(&kept)?.step_chain()?.instance();
        let went: Mutex<(u32, u64)> = Mutex::default();
        // Of those who were refused at first and left: how many, and how long the longest had to ask.
        let again: Mutex<(u32, Duration)> = Mutex::default();
        // Whether whoever has `key` had anything, and has left with it.
        let payers = (0..LEAVE_AT_ONCE).map(|i| {
            let path = people.join(format!("leaves-{i}.json"));
            crate::bootstrap::pay(&self.net.manifest, &deployer, &solana_key(&path)?, PURSE)?;
            Ok(path.to_string_lossy().into_owned())
        }).collect::<Result<Vec<_>, String>>()?;
        let leaves = |key: &PathBuf, payer: &str| -> Result<(), String> {
            let account = crate::holder::Holder::load(key, &instance)?.account;
            let shown = get(&format!("{follower}/light/account/{}", hex::encode(crate::book::address_of(&account))))?;
            let lamports = shown.get("lamports").filter(|l| !l.is_null()).map(number).transpose()?.unwrap_or(0);
            if lamports == 0 {
                return Ok(());
            }
            let address = Pubkey::new_from_array(crate::book::address_of(&account)).to_string();
            let (since, mut refused) = (Instant::now(), false);
            let left = loop {
                match tool(&["escape", "--manifest", &kept_, "--payer-key", payer, "--address", &address, "--one-time-key", &key.to_string_lossy(), "--to", &Pubkey::new_from_array(home).to_string(), "--from", &follower]) {
                    Err(_) if since.elapsed() < ASKS_FOR => {
                        refused = true;
                        std::thread::sleep(Duration::from_secs(2));
                    }
                    done => break done,
                }
            };
            match left {
                Ok(_) => {
                    let mut w = went.lock().unwrap_or_else(|e| e.into_inner());
                    *w = (w.0 + 1, w.1 + lamports);
                    if refused {
                        let mut a = again.lock().unwrap_or_else(|e| e.into_inner());
                        *a = (a.0 + 1, a.1.max(since.elapsed()));
                    }
                }
                Err(e) => self.fails(format!("{address} has {lamports} lamports and cannot leave, asked for {} s: {e}", since.elapsed().as_secs())),
            }
            Ok(())
        };
        // Nobody waits for another to have left.
        let (keys, next) = (keys_of(people)?, std::sync::atomic::AtomicUsize::new(0));
        std::thread::scope(|s| {
            let (keys, next, leaves) = (&keys, &next, &leaves);
            let one = |payer: &str| {
                while let Some(key) = keys.get(next.fetch_add(1, Ordering::Relaxed)) {
                    leaves(key, payer)?;
                }
                Ok(())
            };
            let all: Vec<_> = payers.iter().map(|p| s.spawn(move || one(p))).collect();
            all.into_iter().map(|t| t.join().unwrap_or_else(|_| Err("a thread in which somebody left panicked".into()))).collect::<Result<(), String>>()
        })?;
        let (left, owed) = went.into_inner().unwrap_or_else(|e| e.into_inner());
        let waited = again.into_inner().unwrap_or_else(|e| e.into_inner());
        let (got, after) = (l1.balance(&home)? - had, vault()?);
        if got != owed {
            self.fails(format!("those who left had {owed} lamports, and {got} came"));
        }
        let out = number(&before["lamports"])? - number(&after["lamports"])?;
        if out != owed + waited_in {
            self.fails(format!("{out} lamports went out of the vault, and {} were somebody's", owed + waited_in));
        }
        Ok(json!({ "people_who_left": left, "follower_saw_the_freeze_after_s": saw, "refused_at_first": waited.0, "longest_asked_s": waited.1.as_secs(), "lamports": owed, "reclaimed": waited_in, "still_in_the_vault": number(&after["lamports"])? - number(&after["rent"])? }))
    }
}


/// The keys of everybody who had an account.
fn keys_of(people: &Path) -> Result<Vec<PathBuf>, String> {
    let read = |d: &Path| fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display())).map(|l| l.flatten().map(|f| f.path()).collect::<Vec<_>>());
    let mut all = vec![];
    for d in read(people)?.into_iter().map(|d| d.join("keys")).filter(|d| d.is_dir()) {
        all.extend(read(&d)?.into_iter().filter(|f| ["user-alice.key", "user-bob.key"].iter().any(|n| f.ends_with(n))));
    }
    all.sort();
    Ok(all)
}
