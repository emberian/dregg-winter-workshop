//! Private integration runner. The live DPW buyer, encrypted worker,
//! execution of the generated lease program, and contract are unmodified.
//! Each case has a fresh Anvil instance and disposable payer and worker.
mod deployment;
mod fixture;
mod local_chain;
mod private_return;
mod stream;

use crate::{
    authority::{self, Observation},
    capture::Reply,
    eth::{self, Bank, Word},
};
use anyhow::{bail, ensure, Context as _, Result};
use fixture::{directory, now, put_json, ChildGuard};
use local_chain::{Chain, Order};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::Write,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Full,
    Fault,
    Reorg,
    NoAck,
    WrongAck,
    Before,
    After,
    Relay,
}
impl Case {
    fn conditional(self) -> bool {
        matches!(
            self,
            Self::Full | Self::Fault | Self::Reorg | Self::NoAck | Self::WrongAck
        )
    }
}

struct Paths {
    buyer: PathBuf,
    worker: PathBuf,
    model: PathBuf,
    verifier: PathBuf,
    tick: u64,
    dir: PathBuf,
    operator: PathBuf,
    custody: PathBuf,
    capture: PathBuf,
    faest: Option<PathBuf>,
}
impl Paths {
    fn lease(&self) -> PathBuf {
        self.operator
            .join("leases")
            .join(self.custody.file_name().unwrap())
    }
    fn select(&self) -> Result<Output> {
        Ok(Command::new(env::current_exe()?)
            .arg("select")
            .arg(&self.operator)
            .arg(&self.custody)
            .env_clear()
            .output()?)
    }
    fn resume(&self, capture: &Path, verifier: &Path) -> Result<Output> {
        self.check_model(capture, &self.model, verifier)
    }
    fn check_model(&self, capture: &Path, model: &Path, verifier: &Path) -> Result<Output> {
        Ok(Command::new(env::current_exe()?)
            .arg("resume")
            .arg(&self.operator)
            .arg(&self.custody)
            .arg(capture)
            .arg(model)
            .arg(verifier)
            .env_clear()
            .output()?)
    }
    fn refused(&self, out: Output, why: &str) -> Result<()> {
        ensure!(
            out.status.code() == Some(1) && out.stdout.is_empty(),
            "expected clean refusal for {why} (status {})",
            out.status
        );
        ensure!(
            !self.lease().join("claim.json").try_exists()?,
            "claim despite refusal: {why}"
        );
        ensure!(
            !self.custody.join("released.json").try_exists()?,
            "voucher despite refusal: {why}"
        );
        ensure!(
            !self.lease().join("decision.json").try_exists()?,
            "decision despite refusal: {why}"
        );
        let credit = fs::read(self.lease().join("credit"))?;
        ensure!(
            credit.len() == 33 && u64::from(credit[32]) + 1 == self.tick,
            "credit changed: {why}"
        );
        Ok(())
    }

    fn recover(&self) -> Result<Output> {
        self.recover_from(&self.custody)
    }
    fn local(&self, operation: &str) -> Result<Value> {
        success(
            &Command::new(env::current_exe()?)
                .env_clear()
                .arg(operation)
                .arg(&self.operator)
                .arg(&self.custody)
                .output()?,
        )
    }
    fn statement(&self, bank: &Bank, order: &Order, hash: &Word) -> Result<Value> {
        let public = self.dir.join("public");
        success(
            &Command::new(env::current_exe()?)
                .env_clear()
                .current_dir(public)
                .args([
                    "statement",
                    ".",
                    &eth::encode(&order.channel),
                    &eth::encode(hash),
                    &self.tick.to_string(),
                    &bank.price.to_string(),
                ])
                .output()?,
        )
    }
    fn recover_from(&self, custody: &Path) -> Result<Output> {
        Ok(Command::new(env::current_exe()?)
            .arg("recover")
            .arg(&self.operator)
            .arg(custody)
            .env_clear()
            .output()?)
    }
    fn accepted(&self) -> Result<Word> {
        let run = self.recover()?;
        let report = success(&run)?;
        ensure!(report["paid"] == self.tick, "wrong claim tick");
        receipt(&report)
    }
}

fn success(out: &Output) -> Result<Value> {
    ensure!(
        out.status.success(),
        "native command failed ({}) {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(serde_json::from_slice(&out.stdout)?)
}

fn receipt(report: &Value) -> Result<Word> {
    let mut hash = [0; 32];
    let pin = report["receipt"].as_str().context("missing claim hash")?;
    hex::decode_to_slice(
        pin.strip_prefix("0x").context("unprefixed claim hash")?,
        &mut hash,
    )?;
    Ok(hash)
}

fn controls(p: &Paths, order: &Order, bank: &Bank, obs: &Word) -> Result<()> {
    let alt = p.dir.join("alternate");
    directory(&alt)?;
    for name in ["request.json", "receipt.json"] {
        fs::copy(p.capture.join(format!("prior-{name}")), alt.join(name))?;
    }
    let original = p.capture.join("observation.json");
    fs::copy(&original, alt.join("observation.json"))?;
    let prior = p.resume(&alt, &p.verifier)?;
    ensure!(
        String::from_utf8_lossy(&prior.stderr).contains("request differs from mandate"),
        "expected a different genuine request, not malformed evidence"
    );
    p.refused(prior, "signed predecessor request")?;
    for name in ["request.json", "receipt.json"] {
        fs::copy(p.capture.join(name), alt.join(name))?;
    }
    let lease = bank.lease(&order.channel)?;
    let m = authority::load(&p.custody, &p.lease(), bank, &lease, &order.channel)?;
    let answer: Reply = serde_json::from_slice(&fs::read(p.capture.join("receipt.json"))?)?;
    let observed = Observation::read(&p.capture)?.observed;
    for (seed, at, why) in [
        (*obs, observed - 1000, "stale time"),
        (rand::random(), observed, "unselected observer"),
    ] {
        put_json(
            &alt.join("observation.json"),
            &Observation::sign(&m, &answer, &seed, at)?,
        )?;
        p.refused(p.resume(&alt, &p.verifier)?, why)?;
    }
    p.refused(
        p.resume(&p.capture, Path::new("/bin/true"))?,
        "unapproved verifier",
    )?;
    let other_model = alt.join("other.gguf");
    fs::File::create_new(&other_model)?.set_len(p.model.metadata()?.len())?;
    let wrong_model = p.check_model(&p.capture, &other_model, &p.verifier)?;
    ensure!(
        String::from_utf8_lossy(&wrong_model.stderr).contains("SHA-256"),
        "expected model digest refusal"
    );
    p.refused(wrong_model, "different model of the same size")?;
    // A complete archive left by a crash before deciding confers no
    // authority to skip the arithmetic check.
    // Keep this negative control separate. The actual custody branch must
    // be populated from scratch by the successful commit below.
    let staged = alt.join(hex::encode(order.channel));
    directory(&staged)?;
    fs::copy(p.custody.join("mandate.json"), staged.join("mandate.json"))?;
    for name in ["request.json", "receipt.json", "observation.json"] {
        fs::copy(p.capture.join(name), staged.join(name))?;
        ensure!(!p.custody.join(name).try_exists()?);
    }
    let uncommitted = p.recover_from(&staged)?;
    ensure!(!staged.join("released.json").try_exists()?);
    ensure!(String::from_utf8_lossy(&uncommitted.stderr).contains("no checked decision"));
    p.refused(uncommitted, "archive without verified decision")?;
    println!("refused: valid prior request, stale observation, wrong observer, unapproved verifier, wrong model, archive before commit");
    Ok(())
}

fn conditional(
    p: &Paths,
    order: &Order,
    chain: &Chain,
    bank: &Bank,
    case: Case,
    obs: &Word,
) -> Result<()> {
    ensure!(chain.count(order.signer)? == 0);
    let pending = p.select()?;
    ensure!(
        String::from_utf8_lossy(&pending.stderr).contains("outstanding decision"),
        "selection did not reach the pending decision: {}",
        String::from_utf8_lossy(&pending.stderr)
    );
    p.refused(pending, "pending lower claim")?;
    match case {
        Case::NoAck | Case::WrongAck => {
            ensure!(
                !p.capture.join("receipt.json").try_exists()?,
                "unexpected reply"
            );
            if p.tick == 2 {
                // The earlier worker can recover even after losing the deputy.
                fs::rename(&p.custody, p.dir.join("offline-deputy"))?;
                p.refused(p.select()?, "missing deputy before cutoff")?;
                bank.rpc(
                    "evm_setNextBlockTimestamp",
                    serde_json::json!([order.expiry - 600]),
                )?;
                bank.rpc("evm_mine", serde_json::json!([]))?;
                let lower = success(&p.select()?)?;
                ensure!(lower["paid"] == 1);
                order.check_paid(chain, bank, &receipt(&lower)?, 1)?;
                ensure!(
                    success(&p.select()?)? == lower
                        && success(&p.recover()?)? == lower
                        && chain.count(order.signer)? == 1,
                    "lost prior receipt after lapse"
                );
                println!("no query 48 before ACK; earned tick one collected only after deadline");
            }
            return Ok(());
        }
        Case::Fault => {
            let attempt = p.resume(&p.capture, &p.verifier)?;
            ensure!(
                String::from_utf8_lossy(&attempt.stderr)
                    .contains("signed answer fails independent model replay"),
                "fault must reach arithmetic verification: {}",
                String::from_utf8_lossy(&attempt.stderr)
            );
            p.refused(attempt, "worker-signed wrong answer")?;
            ensure!(chain.count(order.signer)? == 0 && bank.lease(&order.channel)?.paid == 0);
            println!("worker-signed wrong arithmetic refused before any claim");
            return Ok(());
        }
        Case::Reorg => {
            order.reorg(chain, bank)?;
            let replacement = p.resume(&p.capture, &p.verifier)?;
            ensure!(
                String::from_utf8_lossy(&replacement.stderr).contains("lease terms changed"),
                "expected re-included lease mismatch"
            );
            p.refused(replacement, "reopened lease with changed expiry")?;
            ensure!(chain.count(order.signer)? == 0);
            println!("valid replacement opening at the same channel refused");
            return Ok(());
        }
        Case::Full => controls(p, order, bank, obs)?,
        _ => bail!("not a conditional session"),
    }
    // Stop precisely between the durable decision and voucher publication.
    // Repeat the decision without ever releasing a second authority.
    for _ in 0..2 {
        let committed = Command::new(env::current_exe()?)
            .arg("decide")
            .args([&p.operator, &p.custody, &p.capture, &p.model, &p.verifier])
            .env_clear()
            .output()?;
        ensure!(success(&committed)?["recorded"] == true);
        ensure!(
            p.lease().join("decision.json").is_file()
                && !p.custody.join("released.json").try_exists()?
                && chain.count(order.signer)? == 0
        );
    }
    let mut bytes = 0;
    for name in ["request.json", "receipt.json", "observation.json"] {
        let retained = fs::read(p.custody.join(name))?;
        bytes += retained.len();
        ensure!(
            serde_json::from_slice::<Value>(&retained)?
                == serde_json::from_slice::<Value>(&fs::read(p.capture.join(name))?)?,
            "retained {name} changed"
        );
    }
    // This directory belongs solely to this disposable fixture.
    fs::remove_dir_all(&p.capture)?;
    // Move past the decision deadline. Already committed work must not
    // be displaced by the lower claim even when its ACK was lost.
    bank.rpc(
        "evm_setNextBlockTimestamp",
        serde_json::json!([order.expiry - 599]),
    )?;
    bank.rpc("evm_mine", serde_json::json!([]))?;
    let decision = p.lease().join("decision.json");
    let original = fs::read(&decision)?;
    let lower = p.select()?;
    ensure!(
        lower.status.code() == Some(1)
            && lower.stdout.is_empty()
            && String::from_utf8_lossy(&lower.stderr).contains("ineligible")
            && fs::read(&decision)? == original
            && !p.lease().join("claim.json").try_exists()?
            && !p.custody.join("released.json").try_exists()?
            && chain.count(order.signer)? == 0,
        "lower collection displaced the committed answer"
    );
    let policy = p.operator.join("checker.json");
    let checked = fs::read(&policy)?;
    let mut changed: Value = serde_json::from_slice(&checked)?;
    changed["verifier"] = serde_json::to_value([0u8; 32])?;
    put_json(&policy, &changed)?;
    let refused = p.recover()?;
    ensure!(
        refused.status.code() == Some(1)
            && String::from_utf8_lossy(&refused.stderr).contains("archive or checker")
            && !p.custody.join("released.json").try_exists()?
            && !p.lease().join("claim.json").try_exists()?
            && chain.count(order.signer)? == 0,
        "policy drift was accepted"
    );
    eth::atomic_write(&policy, &checked)?;
    let answer_path = p.custody.join("receipt.json");
    let answer = fs::read(&answer_path)?;
    let mut altered: Reply = serde_json::from_slice(&answer)?;
    let suffix = altered.receipt_wire_hex.pop().context("empty receipt")?;
    altered
        .receipt_wire_hex
        .push(if suffix == '0' { '1' } else { '0' });
    put_json(&answer_path, &altered)?;
    let refused = p.recover()?;
    ensure!(
        refused.status.code() == Some(1)
            && refused.stdout.is_empty()
            && !p.custody.join("released.json").try_exists()?
            && chain.count(order.signer)? == 0,
        "damaged receipt was accepted"
    );
    eth::atomic_write(&answer_path, &answer)?;
    println!("changed verifier policy and damaged archive refused before release");
    let pending = p.local("inspect")?;
    let form = &pending["bushel"]["form"];
    ensure!(
        pending["choice"] == "fulfilled"
            && pending["bushel"]["phase"] == "suspended"
            && pending["bushel"]["spent"] == 0
            && pending["paid_ticks"] == 0
    );
    ensure!(p.local("advance")?["recorded"] == true);
    let parked = p.local("inspect")?;
    ensure!(
        parked["bushel"]["phase"] == "parked"
            && parked["bushel"]["form"] == *form
            && parked["bushel"]["spent"] == 0
            && parked["bushel"]["checkpoint"] != pending["bushel"]["checkpoint"]
            && parked["paid_ticks"] == 0
    );
    // Remove the disposable checker secret. All later processes receive
    // only the authenticated head and the evidence it selected.
    fs::remove_file(p.lease().join("bushel-head/checker.seed"))?;
    ensure!(p.local("advance")?["recorded"] == true);
    let booked = p.local("inspect")?;
    let account = &booked["bushel"];
    ensure!(
        account["phase"] == "charged"
            && account["form"] == *form
            && account["spent"] == p.tick
            && account["receipt_digest"] == parked["bushel"]["receipt_digest"]
            && account["result"] == parked["bushel"]["result"]
            && account["checkpoint"] != parked["bushel"]["checkpoint"]
            && booked["paid_ticks"] == 0
            && booked["worker_credit"] == p.tick - 1
            && chain.count(order.signer)? == 0
            && !p.custody.join("released.json").try_exists()?
    );
    println!(
        "form {}: suspended → parked → charged {} units before release, paid 0",
        form, p.tick
    );
    let public = p.dir.join("public");
    directory(&public)?;
    fs::copy(
        p.operator.join("native-deployment.json"),
        public.join("native-deployment.json"),
    )?;
    // Save the checked Bushel result before the external transfer exists.
    // Only the trust channel supplies the head to the returning holder.
    let archive = p.dir.join("detached");
    let trust = p.dir.join("trusted");
    directory(&trust)?;
    let bushel =
        fs::canonicalize(env::var_os("DWW_PERSONAL_CHARGE").context("missing Bushel host")?)?;
    let head = p.lease().join("bushel-head");
    let pin_bytes = fs::copy(head.join("head.json"), trust.join("head.json"))?;
    let exported = Command::new(&bushel)
        .env_clear()
        .arg("export")
        .arg(p.custody.join("bushel"))
        .arg(&head)
        .arg(&archive)
        .output()?;
    ensure!(success(&exported)? == *account);
    let retained = fs::read_dir(&archive)?.try_fold(pin_bytes, |size, item| -> Result<u64> {
        Ok(size + item?.metadata()?.len())
    })?;
    // Race two cold processes at the first release, when no tx exists.
    let hash = std::thread::scope(|scope| -> Result<Word> {
        let other = scope.spawn(|| p.accepted());
        let first = p.accepted()?;
        ensure!(
            other.join().expect("collector thread")? == first,
            "concurrent collectors disagreed"
        );
        Ok(first)
    })?;
    println!("two concurrent cold collectors returned the same receipt");
    order.check_paid(chain, bank, &hash, p.tick)?;
    let paid = p.statement(bank, order, &hash)?;
    let earned = account["spent"].as_u64().context("missing debit")?
        * account["price_wei"].as_u64().context("missing quote")?;
    ensure!(
        paid["wei"] == earned
            && paid["tick"] == p.tick
            && paid["refunded"] == false
            && paid["refundable_wei"] != 0
    );
    let now_paid = p.local("inspect")?;
    ensure!(now_paid["bushel"] == *account && now_paid["paid_ticks"] == p.tick);
    ensure!(p.accepted()? == hash && chain.count(order.signer)? == 1);
    order.refund(chain, bank)?;
    // A historical read is valid even after the original release window.
    bank.rpc(
        "evm_setNextBlockTimestamp",
        serde_json::json!([order.expiry + 1]),
    )?;
    bank.rpc("evm_mine", serde_json::json!([]))?;
    ensure!(p.accepted()? == hash && chain.count(order.signer)? == 1);
    let final_state = p.local("inspect")?;
    ensure!(final_state["bushel"] == *account && final_state["refunded"] == true);
    let refunded = p.statement(bank, order, &hash)?;
    ensure!(
        refunded["hash"] == paid["hash"]
            && refunded["block_hash"] == paid["block_hash"]
            && refunded["refunded_wei"] == paid["refundable_wei"]
            && refunded["refundable_wei"] == 0
    );
    println!(
        "reader verified {} wei paid and {} wei refunded, unchanged Bushel checkpoint",
        earned, refunded["refunded_wei"]
    );
    // Retire the disposable buyer, worker and deputy. The reader has no
    // signing material, no model, no raw R1 archive and no operator journal.
    for old in [&p.custody, &p.operator, &p.dir.join("alternate")] {
        fs::remove_dir_all(old)?;
    }
    let recovered = success(
        &Command::new(env::current_exe()?)
            .env_clear()
            .current_dir(&public)
            .args(["reconcile", "."])
            .arg(&archive)
            .arg(&trust)
            .arg(&bushel)
            .arg(eth::encode(&hash))
            .output()?,
    )?;
    ensure!(recovered["bushel"] == *account && recovered["payment"] == refunded);
    println!("returning holder: {retained} B Bushel evidence including {pin_bytes} B independent head, exact payment recovered without private journals");
    println!("native R1 query {} paid {} ticks once, {bytes} B evidence; exact receipt after capture loss and refund",24*p.tick,p.tick);
    Ok(())
}

fn ordinary(p: &Paths, order: &Order, chain: &Chain, bank: &Bank, case: Case) -> Result<Word> {
    let permit = crate::unconditional(&p.operator, &order.channel)?;
    if case != Case::Relay {
        let settlement = eth::collect(bank, &p.operator, &order.channel, &permit)?
            .context("missing settlement")?;
        order.check_paid(chain, bank, &settlement.hash, 3)?;
        order.refund(chain, bank)?;
        println!("{case:?} cut around final reply: paid 3 ticks, refunded 1");
        return Ok(settlement.hash);
    }
    let hash = eth::select_only(bank, &p.operator, &order.channel, &permit)?;
    let witness_dir = p.dir.join("relay");
    directory(&witness_dir)?;
    let exported = witness_dir.join(hex::encode(order.channel));
    let send_pin = eth::export_claim(&p.lease(), &exported)?;
    ensure!(send_pin == hash && chain.count(order.signer)? == 0);
    fs::copy(
        p.operator.join("native-deployment.json"),
        witness_dir.join("native-deployment.json"),
    )?;
    // No private source from the original worker or buyer is needed.
    fs::remove_dir_all(&p.operator)?;
    fs::remove_dir_all(p.dir.join("outbox"))?;
    let path = exported.join("earned");
    if let Some(binary) = &p.faest {
        let claim = exported.join("claim.json");
        let raw = [fs::read(&path)?, fs::read(&claim)?].concat();
        let packet_digest = Sha256::digest(&raw);
        let mut child = Command::new(binary)
            .arg("exercise")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        child
            .stdin
            .take()
            .context("missing FAEST input")?
            .write_all(&raw)?;
        drop(raw);
        fs::remove_file(&path)?;
        fs::remove_file(&claim)?;
        let output = child.wait_with_output()?;
        ensure!(
            output.status.success()
                && output.stdout.len() > 108
                && Sha256::digest(&output.stdout) == packet_digest,
            "FAEST claim handoff changed"
        );
        let (voucher, selected) = output.stdout.split_at(108);
        eth::atomic_write(&claim, selected)?;
        eth::atomic_write(&path, voucher)?;
        println!(
            "verified FAEST recovery of {}-byte claim package",
            output.stdout.len()
        );
    }
    let voucher = fs::read(&path)?;
    let handoff = |pin: &Word| -> Result<Output> {
        Ok(Command::new(env::current_exe()?)
            .arg("relay")
            .arg(&witness_dir)
            .arg(&exported)
            .arg(eth::encode(pin))
            .env_clear()
            .output()?)
    };
    let mut wrong = hash;
    wrong[0] ^= 1;
    let refused = handoff(&wrong)?;
    ensure!(refused.status.code() == Some(1) && refused.stdout.is_empty());
    eth::atomic_write(&path, &order.prior_voucher(chain, &voucher)?)?;
    let refused = handoff(&hash)?;
    ensure!(refused.status.code() == Some(1) && refused.stdout.is_empty());
    ensure!(chain.count(order.signer)? == 0);
    eth::atomic_write(&path, &voucher)?;
    let first = success(&handoff(&hash)?)?;
    ensure!(receipt(&first)? == hash && success(&handoff(&hash)?)? == first);
    order.check_paid(chain, bank, &hash, 4)?;
    println!("native keyless relay paid four ticks, earlier contract-valid voucher refused, retry used one nonce");
    Ok(hash)
}

pub use deployment::main as deployment;

pub fn run(args: &[String]) -> Result<()> {
    ensure!(args.len()>=4, "expected BUYER WORKER GGUF VERIFIER [--tick 1|2] [--case full|fault|reorg|no-ack|wrong-ack|cuts|relay|all] [--faest BINARY]");
    let mut tick = 2u64;
    let mut cases = vec![Case::Full];
    let mut faest = None;
    for pair in args[4..].chunks(2) {
        ensure!(pair.len() == 2, "missing option value");
        match pair[0].as_str() {
            "--tick" => tick = pair[1].parse()?,
            "--faest" => faest = Some(fs::canonicalize(&pair[1])?),
            "--case" => {
                cases = match pair[1].as_str() {
                    "full" => vec![Case::Full],
                    "fault" => vec![Case::Fault],
                    "reorg" => vec![Case::Reorg],
                    "no-ack" => vec![Case::NoAck],
                    "wrong-ack" => vec![Case::WrongAck],
                    "cuts" => vec![Case::Before, Case::After],
                    "relay" => vec![Case::Relay],
                    "all" => vec![
                        Case::Full,
                        Case::Fault,
                        Case::Reorg,
                        Case::NoAck,
                        Case::WrongAck,
                        Case::Before,
                        Case::After,
                        Case::Relay,
                    ],
                    _ => bail!("unknown case"),
                }
            }
            _ => bail!("unknown option"),
        }
    }
    ensure!(matches!(tick, 1 | 2));
    ensure!(
        faest.is_none() || cases.contains(&Case::Relay),
        "--faest requires relay or all"
    );
    ensure!(
        env::var_os("PRIVATE_SKETCH_DIR").is_some(),
        "provide a warm private sketch"
    );
    let (code, kernel) = local_chain::artifacts()?;
    for case in cases {
        let tmp = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()?;
        let dir = tmp.path().canonicalize()?;
        let chain = Chain::new()?;
        let operator = dir.join("operator");
        let mut order = chain.deploy(&operator, &code, &kernel)?;
        let bank = Bank::open(&operator)?;
        let custody = dir.join("deputy");
        directory(&custody)?;
        let capture = dir.join("ingress");
        directory(&capture)?;
        let p = Paths {
            buyer: fs::canonicalize(&args[0])?,
            worker: fs::canonicalize(&args[1])?,
            model: fs::canonicalize(&args[2])?,
            verifier: fs::canonicalize(&args[3])?,
            dir,
            operator,
            custody: custody.join(hex::encode(order.channel)),
            capture,
            tick,
            faest: faest.clone(),
        };
        let observer = rand::random();
        stream::session(&p, &order, &bank, case, &observer)
            .with_context(|| format!("R1 {case:?} stream"))?;
        if case == Case::Full || !case.conditional() {
            // Make the original payer and PayWord material unavailable
            // even to the test driver before starting the first collector.
            order.payer_key.fill(0);
            order.opening.fill(0);
            order.opening.clear();
            if case == Case::Full {
                fs::remove_dir_all(p.dir.join("outbox"))?;
            }
        }
        if case.conditional() {
            conditional(&p, &order, &chain, &bank, case, &observer)
        } else {
            ordinary(&p, &order, &chain, &bank, case)
                .and_then(|tx| private_return::read(&p, case, &order, &chain, &bank, &tx))
        }
        .with_context(|| format!("R1 {case:?} recovery"))?;
    }
    Ok(())
}
