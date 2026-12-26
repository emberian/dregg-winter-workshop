// SPDX-License-Identifier: AGPL-3.0-or-later
//! A disposable rehearsal has one operator and three independent TOPRF shares.
//! Persist all three before publishing their commitment. After an interruption
//! the same operator can resume without another funding or setup transaction.
use super::*;
use crate::config::{L1ExecutionKind, load_ed25519_signing_key, write_private};
use crate::names::{Names, v2::{Op, Pins, Setup, bytes}};
use ed25519_dalek::Signer;
use oblivious_naming::{DirectoryRoot, ledger, toprf::{RateIssuer, ToprfCommitteeSetup, ToprfSeat}};
use panzk_zkvm::solana_squared::{autopoietic_venue::AutopoieticLeg, step::settle::Opening};
use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;

#[derive(Debug, Clone, Args)]
pub struct CohortSeedArgs {
    /// The output directory of a running rehearsal with rich = true.
    #[arg(long)]
    pub dir: PathBuf,
    /// How long to wait for each settlement, in seconds.
    #[arg(long, default_value_t = 600)]
    pub timeout_secs: u64,
}

fn error(e: impl std::fmt::Display) -> String { e.to_string() }

fn setup(keys: &Path, authority: [u8; 32]) -> Result<Setup, String> {
    let dir = keys.join("directory");
    if !dir.exists() {
        let tmp = tempfile::Builder::new().prefix(".directory-").tempdir_in(keys).map_err(error)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).map_err(error)?;
        }
        let committee = ToprfCommitteeSetup::deal_deterministic(1, 2, 3, &fresh_secret()?).map_err(|e| format!("TOPRF: {e:?}"))?;
        let rate = fresh_secret()?;
        let notary = fresh_secret()?;
        write_secret_0600(tmp.path().join("notary.key"), &notary)?;
        write_secret_0600(tmp.path().join("rate.key"), &rate)?;
        let config = json!({"issuer":RateIssuer::new(rate).issuer_pin(), "quorum":[0,1,2]}).to_string();
        let params = committee.public.to_bytes();
        let pin = *committee.public.key_commit();
        for (i, seat) in committee.seats.iter().enumerate() {
            let at = tmp.path().join(i.to_string()).join("names-v2");
            write_private(&at.join("seat.bin"), seat.export_private().as_slice())?;
            write_private(&at.join("params.bin"), &params)?;
            write_private(&at.join("committee.pin"), &pin)?;
            write_private(&at.join("rate.json"), config.as_bytes())?;
            write_private(&at.join("spent.bin"), &[])?;
        }
        let setup = Setup {
            authority, notary: SigningKey::from_bytes(&notary).verifying_key().to_bytes(),
            params: hex::encode(params), toprf_key_commit: hex::encode(pin),
            web_notaries: None, fact_notary: String::new(), threshold: 0, schedules: vec![],
        };
        write_private(&tmp.path().join("setup.json"), &serde_json::to_vec(&setup).map_err(error)?)?;
        fs::rename(tmp.path(), &dir).map_err(error)?;
    }
    let s: Setup = serde_json::from_slice(&fs::read(dir.join("setup.json")).map_err(error)?).map_err(error)?;
    let params = s.committee()?.ok_or("no TOPRF pins")?;
    if s.authority != authority || load_ed25519_signing_key(dir.join("notary.key"))?.verifying_key().to_bytes() != s.notary {
        return Err("directory belongs to another authority or notary".into());
    }
    let issuer = RateIssuer::new(load_secret_32(dir.join("rate.key"))?).issuer_pin();
    for i in 0..3 {
        let at = dir.join(i.to_string()).join("names-v2");
        let mut secret = fs::read(at.join("seat.bin")).map_err(error)?;
        let seat = ToprfSeat::from_private(&params, &secret);
        secret.fill(0);
        let rate: Value = serde_json::from_slice(&fs::read(at.join("rate.json")).map_err(error)?).map_err(error)?;
        if seat.is_none_or(|seat| seat.seat_id() != i) || rate["issuer"] != json!(issuer) || rate["quorum"] != json!([0,1,2])
            || fs::read(at.join("committee.pin")).map_err(error)? != *params.key_commit()
            || fs::read(at.join("params.bin")).map_err(error)? != params.to_bytes()
            || !at.join("spent.bin").is_file() {
            return Err(format!("incomplete directory responder {i}"));
        }
    }
    Ok(s)
}

fn field<'a>(v: &'a Value, k: &str) -> Result<&'a str, String> {
    v[k].as_str().ok_or_else(|| format!("missing {k}"))
}

/// Verify the opening at the settled root, independently of the HTTP server.
fn opened(v: &Value, key: &Root, state: &[u8; 50]) -> Result<Account, String> {
    let b = unhex("account", field(v, "account_hex")?)?;
    let mut rest = b.as_slice();
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("bad account")?;
    let opening = Opening::from_bytes(&unhex("opening", field(v, "opening_hex")?)?).ok_or("bad account opening")?;
    if opening.root(key, &account).as_ref().map(wide).as_ref() != Some(state) {
        return Err(format!("account {} does not open under the settled L1 root", hex::encode(address_of(key))));
    }
    Ok(account)
}

fn directory(v: &Value, scope: &[u8; 32], pin: &[u8; 50], state: &[u8; 50]) -> Result<(), String> {
    let root = DirectoryRoot::from_bytes(&unhex("root", field(v, "root_hex")?)?).ok_or("bad directory root")?;
    let chain = bytes(field(v, "letters_chain_hex")?)?;
    let digest = ledger::names(&root, &chain, json_u64(&v["letters"])?);
    let expected = ledger::state(&digest, &bytes(field(v, "studio_hex")?)?, &bytes(field(v, "doors_hex")?)?);
    let a = opened(&v["account"], &key_of(&ledger::ACCOUNT), state)?;
    if root.directory_scope != *scope || a.as_vk().ok_or("no directory account")?.commitment[..32] != expected
        || Pins::read(&v["v2"], scope, &chain)?.committee != *pin {
        return Err("the settled directory differs from the published committee".into());
    }
    Ok(())
}

fn backing(s: &Seeder) -> Result<u64, String> {
    let (owner, n) = crate::markets::cohort::reserve(&s.m)?.ok_or("no DREGG reserve")?;
    let mint = s.m.dregg_mint()?;
    let ata = crate::l1::associated_token_address(&owner, &mint);
    let a = s.l1.account(&Pubkey::new_from_array(ata))?.ok_or("no DREGG token account")?;
    if a.owner != SPL_TOKEN_PROGRAM_ID || a.data.len() < 165 || a.data[..32] != mint || a.data[32..64] != owner
        || a.data[108] != 1 || u64::from_le_bytes(a.data[64..72].try_into().unwrap()) < n {
        return Err("wrong DREGG reserve on L1".into());
    }
    Ok(n)
}

/// Check the installed PQTR16 prover and verifier against this instance.
/// This disposable charter is never published or funded. The operator must
/// not keep recovery powers over a user's wallet.
fn recovery(keys: &Path, scope: [u8; 32]) -> Result<usize, String> {
    use wallet_authority::{Charter, Gate, Keys, OneTimeSigner, Party};
    use wallet_authority::anonymous_recovery::{Enrollment, GuardianBook, Pqtr16Proof};
    use panzk_zkvm::solana_squared::guarded_wallet::{Formula, Policy};
    use pqtr_sched::Master;
    let tmp = tempfile::Builder::new().prefix(".recovery-").tempdir_in(keys).map_err(error)?;
    let device = OneTimeSigner::create(tmp.path().join("device"), fresh_secret()?.into(), 2).map_err(error)?;
    let next = Keys::thresholds(vec![device.authority()], [1; 3]).map_err(error)?;
    let witness = OneTimeSigner::create(tmp.path().join("witness"), fresh_secret()?.into(), 2).map_err(error)?;
    let clock = Master::from_secret(fresh_secret()?.into());
    let epoch = pqtr_sched::Commitment { member: 1, chain_id: 7, epoch: 12, count: 0, root: [0; 32] };
    let tags: Vec<_> = (0..4).map(|i| wallet_authority::recovery::clock_event(&epoch, i)).collect();
    let authority = clock.commit(epoch.member, &tags).map_err(|e| format!("recovery clock: {e:?}"))?;
    let mut charter = Charter {
        name: scope, solana: Some(scope), evm: None, window: 3, freeze_for: 2, vetoes: 1,
        witnesses: vec![witness.authority()], need_witnesses: 1,
        clocks: vec![authority.commitment()], need_clocks: 1, tick: 1,
        recovery: Policy {
            guardians: vec![], posters: vec![digest50_framed(b"cohort/recovery-poster", &[&scope])],
            recovery: Formula::Threshold(1, vec![]), delay: 2,
        },
        anonymous_guardians: None, haven: vec![Party::Solana(scope)],
    };
    let enrollment = Enrollment::new(&charter, &Gate::threshold(2, 8).map_err(error)?).map_err(error)?;
    let invitation = enrollment.invitation();
    let mut commitments = Vec::new();
    let mut releases = Vec::new();
    for id in 0..8 {
        let mut guardian = GuardianBook::new(Master::from_secret(fresh_secret()?.into()), id + 10);
        commitments.push(guardian.enroll(&invitation).map_err(error)?);
        if id == 0 || id == 3 {
            releases.push((id as u8, guardian.release(&invitation.home, 0).map_err(error)?));
        }
    }
    let tree = enrollment.finish(&mut charter, commitments.try_into().map_err(|_| "guardian count")?).map_err(error)?;
    let proof = Pqtr16Proof::prove(&charter, 0, 0, &next, &tree, &releases).map_err(error)?;
    proof.verify(&charter, 0, 0, &next).map_err(error)?;
    if proof.verify(&charter, 0, 1, &next).is_ok() { return Err("guardian proof accepted for another request".into()); }
    Ok(proof.proof.len())
}

fn check_agent(agent: &crate::agent::GenesisAgentConfig, account: &Account, shown: &Value) -> Result<(), String> {
    let funds = account.holds();
    let tokens = &shown["asset_treasury"][0];
    let cash = json_u64(&shown["treasury"])?;
    let amount = json_u64(&tokens["treasury"])?;
    let asset = json_u64(&tokens["asset"])?;
    if agent.assets.first().map(|a| a.0) != Some(asset) || cash == 0 || amount == 0
        || net(&funds, NATIVE) != i128::from(cash) || net(&funds, asset) != i128::from(amount) {
        return Err("agent treasuries differ from the settled account or are empty".into());
    }
    Ok(())
}

pub fn seed(dir: &Path, seconds: u64) -> Result<Value, String> {
    let keys = dir.join("net/keys");
    let mut s = Seeder::open(&dir.join("rollout/network.toml"), &keys.join("payer.key"), Duration::from_secs(seconds))?;
    let cfg = s.m.genesis_markets.as_ref().ok_or("a rehearsal needs rich = true")?;
    let g = cfg.cohort()?.ok_or("a rehearsal needs rich = true")?;
    let e = crate::markets::MarketsEnv::of(cfg)?;
    let dealers = crate::claims::genesis(&e.inst, e.clmm, &e.chains, &cfg.claims)?;
    let dealers: Vec<_> = dealers.values().filter(|h| h.of.rule_hex.is_some()).collect();
    let names: Vec<_> = dealers.iter().map(|h| &h.of.name).collect();
    let agent = s.m.genesis_agent.as_ref().ok_or("no founding agent")?;
    let (agent_key, _) = agent.account()?;
    let expected = cfg.deposits()?.len() + s.m.genesis_pool.as_ref().ok_or("no pool")?.deposits()?.len() + 1;
    let scope = Names::scope(&s.m.step_chain()?.instance());
    let authority = load_ed25519_signing_key(keys.join("authority.key"))?;
    if authority.verifying_key().to_bytes() != s.m.authority_pubkey()? {
        return Err("wrong rehearsal authority".into());
    }
    let locked = backing(&s)?;
    let proof_bytes = recovery(&keys, scope)?;
    let setup = setup(&keys, s.m.authority_pubkey()?)?;
    let pin = bytes(&setup.toprf_key_commit)?;
    let ready = || -> Result<bool, String> {
        let v = s.ask("/names", None)?;
        if v["v2"].is_null() { return Ok(false); }
        if v["v2"]["toprfKeyCommit"] != setup.toprf_key_commit {
            return Err("refusing to replace another directory".into());
        }
        Ok(true)
    };
    s.certified()?;
    if !ready()? {
        let signature = hex::encode(authority.sign(&setup.message(&scope)).to_bytes());
        let op = Op::Configure { setup: setup.clone(), signature };
        s.ask("/submit", Some(&serde_json::to_value(MempoolAction::Name { tx_hex: hex::encode(op.encode()) }).map_err(error)?))?;
        s.until("directory configuration", || Ok(ready()?.then_some(())))?;
    }
    s.node = s.m.public_url.clone().ok_or("missing public front")?;
    let home = short(&g.venue.key.home());
    let venue = hex::encode(address_of(&home));
    let contract = hex::encode(address_of(&g.contract.0));
    let proof = matches!(s.m.execution, L1ExecutionKind::L1ZkProof { .. });
    s.until("cohort settlement and public gateway", || {
        let l1 = s.l1.observe_vault()?;
        if l1.seq == 0 || l1.inbox < expected as u64 { return Ok(None); }
        let root = l1.state_digest()?;
        let state = s.ask("/state", None)?;
        if json_u64(&state["batches"])? != l1.seq || state["commitment"] != hex::encode(root) {
            return Ok(None);
        }
        let account = |k: &Root| opened(&s.ask(&format!("/light/account/{}", hex::encode(address_of(k))), None)?, k, &root);
        let markets = s.ask("/markets", None)?;
        let quote = s.ask("/markets/quote", Some(&json!({"venue":"autopoietic_venue","address":venue,"opening":true})))?;
        let leg = AutopoieticLeg::from_bytes(&unhex("venue", field(&quote, "opening")?)?).ok_or("bad venue")?;
        let vault = account(&home)?;
        if leg.key != g.venue.key || wide(&short(&leg.before.commitment())) != vault.as_vk().ok_or("no LP vault")?.commitment
            || net(&vault.holds(), leg.key.reward) != i128::from(locked) || net(&vault.holds(), NATIVE) <= 0
            || leg.before.vault.depth() == 0 {
            return Err("unfunded LP position or mismatched quote".into());
        }
        let ladder = &markets["darkLadder"];
        let channels = json_u64(&markets["rootBook"]["channels"])?;
        if ladder["backed"] != true || json_u64(&ladder["totalLots"])? == 0 || channels == 0 {
            return Err("missing ladder depth or root book".into());
        }
        let claims = markets["claims"].as_array().ok_or("missing claims")?;
        let mut densities = 0;
        for h in &dealers {
            let name = &h.of.name;
            let at = h.dealer.as_ref().ok_or("missing genesis dealer")?.address;
            let d = &claims.iter().find(|c| c["name"] == *name).ok_or_else(|| format!("missing {name}"))?["dealer"];
            let cash = json_u64(&d["cash"])?;
            if d["address"] != hex::encode(address_of(&at)) || d["keyless"] != true || cash == 0
                || net(&account(&at)?.holds(), NATIVE) != i128::from(cash)
                || d["pricesQ62"].as_array().is_none_or(Vec::is_empty) || d["dutchBookFree"] != true {
                return Err(format!("no funded Q62 quotes for {name}"));
            }
            if d["nurbsDensity"].as_array().is_some_and(|rows| !rows.is_empty()) { densities += 1; }
        }
        if densities == 0 { return Err("no NURBS density".into()); }
        let bounties = s.ask("/bounties", None)?;
        let b = bounties.as_array().and_then(|a| a.iter().find(|b| b["address"] == contract)).ok_or("missing kernel bounty")?;
        let a = state["agents"].as_array().and_then(|a| a.iter().find(|a| a["address"] == hex::encode(address_of(&agent_key)))).ok_or("no founding agent")?;
        check_agent(agent, &account(&agent_key)?, a)?;
        let bounty = account(&g.contract.0)?;
        let (terms, opening) = &g.contract.1;
        if b["kind"] != "kernel" || json_u64(&b["bounty"])? == 0 || b["slbc"] != hex::encode(&g.contract.1.1.slbc)
            || b["slrn"] != hex::encode(&g.contract.1.1.slrn)
            || bounty.as_vk().ok_or("no kernel contract")?.commitment != wide(&short(&opening.commitment(terms)?))
            || net(&bounty.holds(), NATIVE) != i128::from(opening.principal) + i128::from(opening.bounty)
            || json_u64(&b["bounty"])? != opening.bounty {
            return Err("unfunded or changed kernel bounty".into());
        }
        directory(&s.ask("/names", None)?, &scope, &pin, &root)?;
        Ok(Some(json!({
            "vault":s.m.vault_address_hex, "batches":l1.seq, "inbox":l1.inbox, "proof_settled":proof,
            "commitment":hex::encode(root), "dealers":names, "venue":venue, "locked_dregg":locked,
            "ladder_lots":ladder["totalLots"], "root_channels":channels, "kernel":contract,
            "directory":hex::encode(pin), "pqtr16_proof_bytes":proof_bytes, "agent":a["address"], "densities":densities,
            "indicative_orders":markets["rootBook"]["queuedOrders"],
        })))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guardian_proof_is_bound_to_one_request() {
        let tmp = tempfile::tempdir().unwrap();
        assert!(recovery(tmp.path(), [7; 32]).unwrap() > 0);
    }

    #[test]
    fn a_report_of_cash_is_not_a_deposit() {
        use panzk_zkvm::solana_squared::step::Ledger;
        let agent = crate::agent::GenesisAgentConfig::desk(crate::agent::DESK_LAMPORTS, (17, 1_000_000));
        let (key, a) = agent.account().unwrap();
        let ledger = Ledger::genesis(vec![(key, a.clone())], &[]).unwrap();
        let v = json!({"account_hex":hex::encode(a.to_bytes()), "opening_hex":hex::encode(ledger.open(&key).to_bytes())});
        let shown = json!({"treasury":agent.lamports,"asset_treasury":[{"asset":17,"treasury":1_000_000}]});
        let actual = opened(&v, &key, &ledger.commitment()).unwrap();
        assert!(check_agent(&agent, &actual, &shown).is_err());
        assert!(opened(&v, &key, &[0; 50]).is_err());
    }

    #[test]
    fn repeat_keeps_the_committee_and_its_spent_tickets() {
        let tmp = tempfile::tempdir().unwrap();
        let keys = tmp.path();
        let a = setup(keys, [9; 32]).unwrap();
        let spent = keys.join("directory/0/names-v2/spent.bin");
        fs::write(&spent, [23; 32]).unwrap();
        let b = setup(keys, [9; 32]).unwrap();
        assert_eq!(a.message(&[7; 32]), b.message(&[7; 32]));
        assert_eq!(fs::read(spent).unwrap(), [23; 32]);
        assert!(setup(keys, [8; 32]).is_err());
        fs::remove_file(keys.join("directory/2/names-v2/seat.bin")).unwrap();
        assert!(setup(keys, [9; 32]).is_err());
    }
}
