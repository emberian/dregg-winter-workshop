//! A fresh local Anvil per case. The fixture never accepts an RPC URL or
//! payer credential from the caller. Only the escrow decides lease state.
use super::{directory, now, put_json, ChildGuard};
use anyhow::{bail, ensure, Context as _, Result};
use dreggference_lease::eth::{
    address, atomic_write, encode, keccak, pad, qty, rpc, sign_transaction, turbo, word, Address,
    Bank, Lease, Word,
};
use rand::random;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::{
    fs,
    net::TcpListener,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread::sleep,
    time::{Duration, Instant},
};

const CHAIN: u64 = 31337;
pub(super) const PRICE: u128 = 1_000_000_000_000;
pub(super) const TICKS: u64 = 4;
const MODEL: &str = dreggference_lease::eth::MODEL_SHA;
const BALANCE: &str = "0xde0b6b3a7640000";

fn bytes20(value: &Value) -> Result<Address> {
    let mut raw = [0; 20];
    let hex = value
        .as_str()
        .and_then(|s| s.strip_prefix("0x"))
        .context("not an address")?;
    hex::decode_to_slice(hex, &mut raw)?;
    Ok(raw)
}

pub(super) fn artifacts() -> Result<(Vec<u8>, Vec<u8>)> {
    let kernel_path = std::env::var_os("DWW_ZKU1_INIT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../evm/artifacts/Zku1SemVmVerifier.init.bin")
        });
    let kernel =
        fs::read(&kernel_path).with_context(|| format!("missing {}", kernel_path.display()))?;
    // Compiled as src/Experiment.sol with Foundry defaults: the Sepolia escrow
    // in fixtures/sepolia/inference-deployment.json was built this way, and the
    // source path is part of the metadata hash in the creation code.
    let source = include_str!("../../../../evm/script/InferenceLease.sol");
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    directory(&dir.join("src"))?;
    fs::write(dir.join("src/Experiment.sol"), source)?;
    let ok = Command::new("forge")
        .args([
            "build",
            "--offline",
            "-j2",
            "--use",
            "0.8.30",
            "--via-ir",
            "--optimize",
            "--optimizer-runs",
            "10000",
            "--evm-version",
            "cancun",
            "--silent",
            "--root",
        ])
        .arg(dir)
        .current_dir(dir)
        .status()?;
    ensure!(ok.success(), "cached Foundry build failed");
    let artifact: Value = serde_json::from_slice(&fs::read(
        dir.join("out/Experiment.sol/InferenceLease.json"),
    )?)?;
    let init = hex::decode(
        artifact["bytecode"]["object"]
            .as_str()
            .and_then(|s| s.strip_prefix("0x"))
            .context("Solidity creation bytecode")?,
    )?;
    Ok((init, kernel))
}

pub(super) struct Chain {
    _node: ChildGuard,
    url: String,
    from: Address,
}

impl Chain {
    pub fn new() -> Result<Self> {
        let port = TcpListener::bind(("127.0.0.1", 0))?.local_addr()?.port();
        let url = format!("http://127.0.0.1:{port}");
        let mut child = ChildGuard(
            Command::new("anvil")
                .args([
                    "--host",
                    "127.0.0.1",
                    "--port",
                    &port.to_string(),
                    "--hardfork",
                    "osaka",
                    "--chain-id",
                    "31337",
                    "--base-fee",
                    "7",
                    "--silent",
                ])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .spawn()?,
        );
        let until = Instant::now() + Duration::from_secs(8);
        loop {
            ensure!(
                child.0.try_wait()?.is_none(),
                "Anvil stopped during startup"
            );
            if let Ok(id) = rpc(&url, "eth_chainId", json!([])) {
                ensure!(
                    qty(&id)? == CHAIN as u128
                        && rpc(&url, "web3_clientVersion", json!([]))?
                            .as_str()
                            .is_some_and(|v| v.to_ascii_lowercase().contains("anvil")),
                    "not a private Anvil"
                );
                break;
            }
            ensure!(Instant::now() < until, "Anvil startup timed out");
            sleep(Duration::from_millis(25));
        }
        let from = bytes20(&rpc(&url, "eth_accounts", json!([]))?[0])?;
        Ok(Self {
            _node: child,
            url,
            from,
        })
    }

    pub(super) fn call(&self, name: &str, args: Value) -> Result<Value> {
        rpc(&self.url, name, args)
    }

    pub(super) fn receipt(&self, tx: &Value) -> Result<Value> {
        let until = Instant::now() + Duration::from_secs(8);
        while Instant::now() < until {
            let r = self.call("eth_getTransactionReceipt", json!([tx]))?;
            if !r.is_null() {
                ensure!(
                    r["transactionHash"] == *tx && r["status"] == "0x1",
                    "unexpected receipt"
                );
                return Ok(r);
            }
            sleep(Duration::from_millis(15));
        }
        bail!("no receipt from local Anvil")
    }

    fn send(&self, to: Option<Address>, data: &[u8]) -> Result<Value> {
        let mut tx = json!({"from":encode(&self.from),"data":encode(data),"gas":"0x1000000"});
        if let Some(recipient) = to {
            tx["to"] = json!(encode(&recipient));
        }
        self.receipt(&self.call("eth_sendTransaction", json!([tx]))?)
    }

    pub fn balance(&self, address: Address) -> Result<u128> {
        qty(&self.call("eth_getBalance", json!([encode(&address), "latest"]))?)
    }

    pub fn count(&self, address: Address) -> Result<u128> {
        qty(&self.call(
            "eth_getTransactionCount",
            json!([encode(&address), "pending"]),
        )?)
    }

    fn fund(&self, address: Address) -> Result<()> {
        self.call("anvil_setBalance", json!([encode(&address), BALANCE]))?;
        Ok(())
    }

    pub fn deploy(&self, root: &Path, code: &[u8], verifier: &[u8]) -> Result<Order> {
        let (order, secret, bank) = self.fund_order(root, code, verifier)?;
        dreggference_lease::eth::admit(&bank, root, &order.channel, &secret)?;
        Ok(order)
    }

    // A browser can fund its own order against this fresh installation.
    pub(super) fn deploy_bank(&self, root: &Path, code: &[u8], verifier: &[u8]) -> Result<Bank> {
        directory(root)?;
        directory(&root.join("leases"))?;
        let p12 = bytes20(&self.send(None, verifier)?["contractAddress"])?;
        let signer_key = random::<Word>();
        let signer = address(&signer_key)?;
        self.fund(signer)?;
        let owner = random::<Word>();
        let mut model = [0; 32];
        hex::decode_to_slice(MODEL, &mut model)?;
        let mut init = code.to_vec();
        for arg in [pad(&p12), pad(&signer), owner, model, word(PRICE)] {
            init.extend_from_slice(&arg);
        }
        let contract = bytes20(&self.send(None, &init)?["contractAddress"])?;
        let runtime = self.call("eth_getCode", json!([encode(&contract), "latest"]))?;
        let hash = keccak(&hex::decode(
            runtime
                .as_str()
                .and_then(|s| s.strip_prefix("0x"))
                .context("missing contract code")?,
        )?);
        put_json(
            &root.join("native-deployment.json"),
            &json!({
                "chain_id":CHAIN, "rpc":self.url, "worker":encode(&signer), "worker_owner":hex::encode(owner),
                "p12":encode(&p12), "escrow":encode(&contract), "code_hash":encode(&hash),
                "unit_price":PRICE.to_string()
            }),
        )?;
        let mut worker_key = [0u8; 57];
        rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut worker_key);
        atomic_write(&root.join("worker.key"), &worker_key)?;
        atomic_write(&root.join("signer.key"), &signer_key)?;
        Bank::open(root)
    }

    // Stop at the browser handoff so the service test can exercise the
    // real grant admission boundary against this same funded contract.
    pub(super) fn fund_order(
        &self,
        root: &Path,
        code: &[u8],
        verifier: &[u8],
    ) -> Result<(Order, Word, Bank)> {
        let bank = self.deploy_bank(root, code, verifier)?;
        let (contract, signer, owner, model) = (bank.contract, bank.worker, bank.owner, bank.model);
        let payer_key = random::<Word>();
        let payer = address(&payer_key)?;
        self.fund(payer)?;
        let secret = random::<Word>();
        let nonce: Word = Sha256::digest(secret).into();
        let mut label = [0; 32];
        let v = b"DRGFI/ETH/DTIK/v1";
        label[..v.len()].copy_from_slice(v);
        let scope = keccak(
            &[
                label,
                word(CHAIN as u128),
                pad(&contract),
                pad(&payer),
                pad(&signer),
                owner,
                model,
                nonce,
                word(PRICE),
            ]
            .concat(),
        );
        let expiry = now()? + 7200;
        let mut params = vec![];
        for n in [TICKS, 1, expiry] {
            params.extend_from_slice(&n.to_le_bytes());
        }
        let domain = turbo(&[&b"DRGPWDOM/1"[..], &params, &owner, &scope].concat());
        let seed = random::<Word>();
        let mut pay_root = seed;
        for _ in 0..TICKS {
            pay_root = turbo(&[&b"DRGPW12\x01"[..], &domain, &pay_root].concat());
        }
        let channel = keccak(&[scope, pay_root].concat());
        let session = random::<Word>();
        let mut opening = [seed, scope, channel, owner, scope, pay_root].concat();
        opening.extend_from_slice(&params);
        opening.extend_from_slice(&now()?.to_le_bytes());
        opening.extend_from_slice(&session);
        ensure!(opening.len() == 256);
        let snapshot = self.call("evm_snapshot", json!([]))?;
        let order = Order {
            payer_key,
            signer,
            contract,
            nonce,
            pay_root,
            channel,
            session,
            expiry,
            opening,
            snapshot,
            domain,
            signer_balance: self.balance(signer)?,
        };
        order.open(self, &bank, expiry)?;
        Ok((order, secret, bank))
    }
}

pub(super) struct Order {
    pub payer_key: Word,
    pub signer: Address,
    contract: Address,
    nonce: Word,
    pay_root: Word,
    pub channel: Word,
    pub session: Word,
    pub expiry: u64,
    pub opening: Vec<u8>,
    snapshot: Value,
    domain: Word,
    signer_balance: u128,
}

impl Order {
    // Independent browser frames for the supervisor and cold CLI tests.
    #[cfg(test)]
    #[allow(dead_code)] // The buyer-driver binary gets real frames over DPW.
    pub(super) fn frame(&self, lease: &Lease, tick: u8) -> Vec<u8> {
        let mut point = self.opening[..32].to_vec();
        for _ in u64::from(tick)..TICKS {
            point = turbo(&[&b"DRGPW12\x01"[..], &self.domain, &point].concat()).to_vec();
        }
        let app = turbo(&[&b"DRGPAYW/v1"[..], &lease.root, &self.domain].concat());
        [
            &b"DTIK0001"[..],
            &app,
            &lease.scope,
            &u32::from(tick).to_le_bytes(),
            &point,
        ]
        .concat()
    }

    fn open(&self, chain: &Chain, bank: &Bank, expiry: u64) -> Result<()> {
        let data = [
            &keccak(b"open(bytes32,bytes32,uint64,uint64)")[..4],
            &self.nonce,
            &self.pay_root,
            &word(TICKS as u128),
            &word(expiry as u128),
        ]
        .concat();
        let signed = sign_transaction(
            &self.payer_key,
            CHAIN,
            &self.contract,
            PRICE * TICKS as u128,
            &data,
            500_000,
            0,
        )?;
        let tx = chain.call("eth_sendRawTransaction", json!([encode(&signed)]))?;
        let rc = chain.receipt(&tx)?;
        ensure!(
            rc["logs"][0]["topics"][1] == encode(&self.channel),
            "unexpected opened channel"
        );
        let lease = bank.lease(&self.channel)?;
        ensure!(
            !lease.closed
                && !lease.refunded
                && lease.paid == 0
                && lease.expiry == expiry
                && lease.ticks == TICKS
                && lease.payer == address(&self.payer_key)?,
            "wrong funded lease"
        );
        Ok(())
    }

    pub fn reorg(&self, chain: &Chain, bank: &Bank) -> Result<()> {
        ensure!(chain.call("evm_revert", json!([self.snapshot]))? == true);
        self.open(chain, bank, self.expiry + 1)
    }

    pub fn prior_voucher(&self, chain: &Chain, earned: &[u8]) -> Result<Vec<u8>> {
        ensure!(earned.len() == 108 && earned[72..76] == 4u32.to_le_bytes());
        let mut prior = earned[..72].to_vec();
        prior.extend_from_slice(&3u32.to_le_bytes());
        prior.extend_from_slice(&turbo(
            &[&b"DRGPW12\x01"[..], &self.domain, &earned[76..]].concat(),
        ));
        let mut data = [
            &keccak(b"checkVoucher(bytes32,bytes)")[..4],
            &self.channel,
            &word(64),
            &word(108),
            &prior,
        ]
        .concat();
        data.resize(data.len() + 20, 0);
        let result = chain.call(
            "eth_call",
            json!([{"to":encode(&self.contract),"data":encode(&data)},"latest"]),
        )?;
        ensure!(result == encode(&word(3)), "earlier voucher must be valid");
        Ok(prior)
    }

    pub fn check_paid(&self, chain: &Chain, bank: &Bank, hash: &Word, paid: u64) -> Result<()> {
        let rc = chain.receipt(&json!(encode(hash)))?;
        let fees = qty(&rc["gasUsed"])? * qty(&rc["effectiveGasPrice"])?;
        let lease = bank.lease(&self.channel)?;
        ensure!(lease.closed && lease.paid == paid && chain.count(self.signer)? == 1);
        ensure!(chain.balance(self.signer)? + fees == self.signer_balance + PRICE * paid as u128);
        ensure!(chain.balance(self.contract)? == PRICE * (TICKS - paid) as u128);
        Ok(())
    }

    pub fn refund(&self, chain: &Chain, bank: &Bank) -> Result<()> {
        let data = [&keccak(b"refund(bytes32)")[..4], &self.channel].concat();
        let payer = bank.lease(&self.channel)?.payer;
        let before = chain.balance(payer)?;
        chain.send(Some(self.contract), &data)?;
        let lease: Lease = bank.lease(&self.channel)?;
        let returned = chain.balance(payer)? - before;
        ensure!(
            lease.refunded
                && chain.balance(self.contract)? == 0
                && returned == PRICE * (TICKS - lease.paid) as u128,
            "incorrect payer refund"
        );
        Ok(())
    }
}
