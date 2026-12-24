//! Operator admission and restart against disposable Anvil. The wire grant
//! and each voucher are real. No external wallet, network or model needed.
#[path = "answer_test.rs"]
mod departure;
#[path = "../../driver/fixture.rs"]
mod fixture;
#[path = "../../driver/local_chain.rs"]
#[allow(dead_code)] // Shared with the native buyer driver, which exercises other entry points.
mod local_chain;

use super::super::{fingerprint, offer, Backend as ServiceBank, Service, Worker};
use super::*;
use dreggference_lease::eth::atomic_write;
use fixture::{directory, now, put_json, ChildGuard};
use local_chain::{Chain, PRICE, TICKS};
use rand::random;
use std::fs;

// Exercise real publication, file pins, GPU lock, startup scan and offer.
// Stop just short of launching the separate Vulkan worker.
fn reopen(root: &Path) -> Result<Service> {
    let bank = Backend::open(root.to_owned())?;
    if !root.join("offer.json").exists() {
        put_json(&root.join("offer.json"), &offer::test_terms())?;
    }
    if !root.join("serve.grant").exists() {
        offer::put_test_grant(root, now()? + 86_400);
    }
    let mut files = vec![];
    for name in ["deployment.json", "offer.json", "serve.grant", "signer.key", "worker.key"] {
        let file = root.join(name);
        files.push((file.clone(), fingerprint(&file)?));
    }
    Ok(Service {
        keep_final_reply: false,
        origins: Vec::new(),
        root: root.to_owned(),
        worker: Worker {
            key: root.join("worker.key"),
            model: root.join("model"),
            binary: root.join("worker"),
            probe: Default::default(),
        },
        files,
        pins: json!({}),
        seller: offer::Seller::open(root, &root.join("worker.key"))?,
        bank: ServiceBank::Eth(bank),
        job: tokio::sync::Semaphore::new(1),
        pending: Default::default(),
        recovering: true.into(),
        checked: Default::default(),
    })
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Funding {
    Established,
    Early,
    Replaced,
    Disconnected,
    ClosedSession,
    Expired,
    MinedTooLate,
    Full,
}

async fn run(code: &[u8], verifier: &[u8], funding: Funding) -> Result<()> {
    let private = tempfile::tempdir()?;
    let root = private.path().join("operator");
    let chain = Chain::new()?;
    let (order, secret, bank) = chain.fund_order(&root, code, verifier)?;
    let early = matches!(
        funding,
        Funding::Early | Funding::Replaced | Funding::Disconnected | Funding::ClosedSession
    );
    let mut config: Value =
        serde_json::from_slice(&fs::read(root.join("native-deployment.json"))?)?;
    if early {
        config["early_ticks"] = json!(4);
    }
    put_json(&root.join("deployment.json"), &config)?;
    let mut grant = json!({"version":1,"network":"ethereum-anvil","escrow":encode(&bank.contract),
        "channel":encode(&order.channel),"admissionSecret":encode(&secret)});
    if early {
        grant["fundingTx"] = chain.call("eth_getBlockByNumber", json!(["latest", false]))?
            ["transactions"][0]
            .clone();
    }
    let live = reopen(&root)?;
    ensure!(live.status() == "settlement_pending");
    live.refresh().await?;
    ensure!(live.status() == "ready");
    let signed = offer::read_signed(&live.offer())?;
    let dreggference_wire::service_offer::Settlement::Ethereum { chain_id, escrow, worker, early_ticks, .. } =
        signed.offer.settlement
    else {
        bail!("an Ethereum operator signed another settlement")
    };
    ensure!(
        chain_id == bank.chain
            && encode(&escrow) == grant["escrow"]
            && worker == order.signer
            && signed.offer.unit_price == PRICE
    );
    ensure!((early_ticks != 0) == early);

    let mut wrong = grant.clone();
    wrong["admissionSecret"] = json!(encode(&random::<Word>()));
    ensure!(live.admit(&serde_json::to_vec(&wrong)?).await.is_err());
    let wire = serde_json::to_vec(&grant)?;
    if funding == Funding::Established {
        let tx = chain.call("eth_getBlockByNumber", json!(["latest", false]))?;
        let mut id = [0; 32];
        hex::decode_to_slice(
            tx["transactions"][0]
                .as_str()
                .and_then(|s| s.strip_prefix("0x"))
                .context("funding transaction")?,
            &mut id,
        )?;
        // Even an included transaction cannot opt an operator into early risk.
        let stage = tempfile::tempdir_in(&root)?;
        ensure!(eth::stage_service(
            &bank,
            &root,
            stage.path(),
            &order.channel,
            &secret,
            Some(&id)
        )
        .is_err());
        ensure!(stage.path().read_dir()?.next().is_none());

        // Publication uses a fresh sponsor check after authenticating the
        // grant, even if the cached readiness offer still reports capacity.
        let snapshot = chain.call("evm_snapshot", json!([]))?;
        chain.call("anvil_setBalance", json!([encode(&order.signer), "0x0"]))?;
        ensure!(live.status() == "ready" && live.admit(&wire).await.is_err());
        ensure!(root.join("leases").read_dir()?.next().is_none());
        ensure!(chain.call("evm_revert", json!([snapshot]))? == true);
    }
    let busy = live.worker.reserve()?;
    ensure!(live.admit(&wire).await.is_err());
    ensure!(root.join("leases").read_dir()?.next().is_none());
    Worker::release(busy)?;
    let (dir, ticks, gpu) = live.admit(&wire).await?;
    ensure!(dir == root.join("leases").join(hex::encode(order.channel)) && ticks == 4);
    ensure!(live.status() == "busy" && !live.worker.free());
    ensure!(dir.join("early.json").try_exists()? == early);
    let credit = dir.join("credit");
    ensure!(fs::read(&credit)? == [order.channel.as_slice(), &[0]].concat());
    for entry in dir.read_dir()? {
        let b = fs::read(entry?.path())?;
        ensure!(
            !b.windows(32).any(|w| w == secret)
                && !b.windows(64).any(|w| w == hex::encode(secret).as_bytes())
        );
    }
    ensure!(live.admit(&wire).await.is_err());
    let lease = bank.lease(&order.channel)?;
    let voucher = order.frame(&lease, 1);
    let mut wrong = voucher.clone();
    wrong[76] ^= 1;
    ensure!(live.bank.deliver(&dir, &voucher, 1, 23).await.is_err());
    ensure!(live.bank.deliver(&dir, &voucher, 2, 24).await.is_err());
    ensure!(live.bank.deliver(&dir, &wrong, 1, 24).await.is_err());
    ensure!(live
        .bank
        .deliver(&dir, &order.frame(&lease, 2), 2, 48)
        .await
        .is_err());
    ensure!(!dir.join("earned").try_exists()? && fs::read(&credit)?[32] == 0);
    if !matches!(funding, Funding::Disconnected | Funding::ClosedSession) {
        live.bank.deliver(&dir, &voucher, 1, 24).await?;
        ensure!(fs::read(dir.join("earned"))? == voucher && fs::read(&credit)?[32] == 1);
        ensure!(live.bank.deliver(&dir, &voucher, 1, 24).await.is_err());
    }
    if funding == Funding::Full {
        for tick in 2..=ticks {
            live.bank
                .deliver(&dir, &order.frame(&lease, tick), tick, 24 * u32::from(tick))
                .await?;
        }
    }
    Worker::release(gpu)?;
    ensure!(live.status() == "settlement_pending");
    if funding == Funding::ClosedSession {
        live.refresh().await?;
        ensure!(
            live.bank.deliver(&dir, &voucher, 1, 24).await.is_err()
                && !dir.join("earned").try_exists()?
        );
    }
    drop(live);
    ensure!(chain.count(order.signer)? == 0);
    match funding {
        // Simulate loss of the credit publication after fsynced earned.
        Funding::Established => atomic_write(&credit, &[order.channel.as_slice(), &[0]].concat())?,
        Funding::Replaced => order.reorg(&chain, &bank)?,
        Funding::Expired => {
            chain.call("evm_setNextBlockTimestamp", json!([lease.expiry]))?;
            chain.call("evm_mine", json!([]))?;
            order.refund(&chain, &bank)?;
        }
        Funding::MinedTooLate => {
            chain.call("evm_setAutomine", json!([false]))?;
            let interrupted = reopen(&root)?;
            ensure!(interrupted.refresh().await.is_err());
            ensure!(
                dir.join("submitted.json").try_exists()?
                    && !dir.join("expired.json").try_exists()?
            );
            let selected = fs::read(dir.join("claim.json"))?;
            ensure!(interrupted.refresh().await.is_err());
            ensure!(
                fs::read(dir.join("claim.json"))? == selected
                    && !dir.join("settled.json").try_exists()?
            );
            let claim: Value = serde_json::from_slice(&selected)?;
            chain.call("anvil_dropTransaction", json!([claim["hash"]]))?;
            chain.call("evm_setNextBlockTimestamp", json!([lease.expiry]))?;
            chain.call("evm_mine", json!([]))?;
            // A submission may resurface after disappearing from this
            // provider's mempool. Expiry does not free its signer nonce.
            let pending = reopen(&root)?;
            ensure!(chain.count(order.signer)? == 0 && pending.refresh().await.is_err());
            ensure!(
                pending.status() == "settlement_pending"
                    && !dir.join("expired.json").try_exists()?
            );
            let hash = chain.call("eth_sendRawTransaction", json!([claim["wire"]]))?;
            ensure!(hash == claim["hash"]);
            chain.call("evm_mine", json!([]))?;
            chain.call("evm_setAutomine", json!([true]))?;
        }
        _ => {}
    }
    // A cold operator has durable collection authority only. Publication
    // already consumed admission, even when no voucher was delivered.
    let restarted = reopen(&root)?;
    ensure!(restarted.bank.check().await.is_ok() == (funding == Funding::ClosedSession));
    ensure!(restarted.bank.deliver(&dir, &voucher, 1, 24).await.is_err());
    restarted.refresh().await?;
    ensure!(restarted.status() == "ready");
    drop(restarted);
    let replay = reopen(&root)?;
    replay.refresh().await?;
    replay.bank.check().await?;
    ensure!(replay.admit(&wire).await.is_err());
    match funding {
        Funding::Expired | Funding::MinedTooLate => {
            let used = funding == Funding::MinedTooLate;
            let outcome: Value = serde_json::from_slice(&fs::read(dir.join("expired.json"))?)?;
            ensure!(
                outcome["nonce_used"] == used && chain.count(order.signer)? == u128::from(used)
            );
            ensure!(
                dir.join("claim.json").try_exists()? == used
                    && bank.lease(&order.channel)?.paid == 0
            );
            if used {
                order.refund(&chain, &bank)?;
            }
        }
        Funding::Replaced | Funding::Disconnected | Funding::ClosedSession => {
            let marker = if funding == Funding::Replaced {
                "orphaned.json"
            } else {
                "unearned.json"
            };
            ensure!(dir.join(marker).try_exists()?);
            ensure!(!dir.join("claim.json").try_exists()? && chain.count(order.signer)? == 0);
            ensure!(bank.lease(&order.channel)?.paid == 0);
        }
        _ => {
            let paid: Value = serde_json::from_slice(&fs::read(dir.join("settled.json"))?)?;
            let expected = if funding == Funding::Full { TICKS } else { 1 };
            ensure!(
                paid["tick"] == expected
                    && paid["wei"] == (PRICE * u128::from(expected)).to_string()
            );
            let mut hash = [0; 32];
            hex::decode_to_slice(
                paid["hash"]
                    .as_str()
                    .and_then(|s| s.strip_prefix("0x"))
                    .context("missing receipt")?,
                &mut hash,
            )?;
            order.check_paid(&chain, &bank, &hash, expected)?;
            if expected < TICKS {
                order.refund(&chain, &bank)?;
            }
            chain.call("anvil_setNonce", json!([encode(&order.signer), "0x2"]))?;
            ensure!(
                replay.bank.check().await.is_err(),
                "operator lost signer history"
            );
        }
    }
    put_json(&root.join("deployment.json"), &config)?;
    ensure!(replay.status() == "offline" && replay.offer().get("offer").is_none());
    Ok(())
}

#[tokio::test]
#[ignore = "local Foundry, cached solc 0.8.30 and Zku1SemVmVerifier.init.bin"]
async fn funded_grant_and_cold_collection() -> Result<()> {
    let (code, verifier) = local_chain::artifacts()?;
    for funding in [
        Funding::Established,
        Funding::Early,
        Funding::Replaced,
        Funding::Disconnected,
        Funding::ClosedSession,
        Funding::Expired,
        Funding::MinedTooLate,
        Funding::Full,
    ] {
        run(&code, &verifier, funding)
            .await
            .with_context(|| format!("service flow {funding:?}"))?;
        eprintln!("passed {funding:?}");
    }
    Ok(())
}
