// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission and safe-head observations for the operator service. Only a
//! four-tick lease may execute speculatively. Selection always requires
//! the authenticated opening at the safe head.

use super::*;

/// Only the operator's deployment selects a provider. Parse the authority
/// literally before URL normalization and disallow proxy credentials,
/// fragments, alternate IP spellings and non-loopback cleartext RPC.
pub(super) fn endpoint(chain: u64, raw: &str) -> Result<()> {
    ensure!(matches!(chain, CHAIN | SEPOLIA), "unexpected chain");
    if raw.starts_with("http://") {
        return loopback(raw);
    }
    ensure!(
        chain == SEPOLIA
            && raw.starts_with("https://")
            && !raw
                .bytes()
                .any(|b| !b.is_ascii_graphic() || matches!(b, b'#' | b'\\')),
        "a protected Sepolia RPC is required"
    );
    let url = url::Url::parse(raw).map_err(|_| anyhow!("invalid operator provider"))?;
    let authority = raw["https://".len()..]
        .split(['/', '?'])
        .next()
        .unwrap_or("");
    ensure!(
        !authority.is_empty()
            && !authority.contains('@')
            && url.username().is_empty()
            && url.password().is_none()
            && url.port() != Some(0)
            && matches!(url.host(), Some(url::Host::Domain(_))),
        "invalid RPC authority"
    );
    Ok(())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Early {
    channel: Word,
    tx: Word,
    height: u64,
    block: Word,
    nonce: u64,
    payer: Address,
    expiry: u64,
}

impl Early {
    /// Matching heads can release provisional work. A missing or different
    /// lease still requires an independent canonical displacement check.
    fn reconciled(
        &self,
        height: u128,
        safe: Option<Lease>,
        latest: Option<Lease>,
    ) -> Result<Option<Lease>> {
        ensure!(height >= self.height as u128, "safe head behind funding");
        ensure!(safe == latest, "safe and latest disagree");
        Ok(safe.filter(|l| {
            l.ticks == 4
                && l.payer == self.payer
                && l.expiry == self.expiry
                && keccak(&[l.scope, l.root].concat()) == self.channel
        }))
    }
}

impl Bank {
    /// A lagging node may not have the opening at the safe head yet. Retry
    /// only absence. Divergent fields or RPC failures interrupt immediately.
    pub(super) fn established(&self, channel: &Word, lease: &Lease) -> Result<()> {
        for attempt in 0..6 {
            match self.lease_at(channel, self.safe())? {
                Some(safe) => {
                    ensure!(
                        safe == *lease && self.lease(channel)? == safe,
                        "opening differs from safe head"
                    );
                    ensure!(
                        lease.expiry.saturating_sub(now()?) >= MIN_REMAINING,
                        "lease too close to expiry"
                    );
                    return Ok(());
                }
                None if self.chain == SEPOLIA && attempt < 5 => {
                    std::thread::sleep(Duration::from_secs(4))
                }
                None => break,
            }
        }
        bail!("opening not yet safe")
    }

    /// Check the actual contract log and exact calldata at a canonical
    /// block. A public transaction hash is never the admission credential.
    fn early(&self, channel: &Word, nonce: Word, hash: &Word, lease: &Lease) -> Result<Early> {
        ensure!(
            self.early_ticks == 4 && lease.ticks == 4 && *hash != [0; 32],
            "provisional lease disabled"
        );
        let id = encode(hash);
        let (receipt, tx) = {
            let mut found = None;
            for attempt in 0..7 {
                let receipt = self.rpc("eth_getTransactionReceipt", json!([id]))?;
                if !receipt.is_null() {
                    let tx = self.rpc("eth_getTransactionByHash", json!([id]))?;
                    if !tx.is_null() {
                        found = Some((receipt, tx));
                        break;
                    }
                }
                if attempt == 6 || self.chain != SEPOLIA {
                    break;
                }
                std::thread::sleep(Duration::from_secs(2));
            }
            found.context("funding transaction is not included")?
        };
        let height = text(&receipt["blockNumber"])?;
        let header = self.rpc("eth_getBlockByNumber", json!([height, false]))?;
        let included = self
            .lease_at(channel, height)?
            .context("funding block lacks opening")?;
        ensure!(
            included == *lease && self.lease(channel)? == included,
            "funding changed"
        );
        self.check_open(channel, nonce, hash, lease, &receipt, &tx, &header)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_open(
        &self,
        channel: &Word,
        nonce: Word,
        hash: &Word,
        lease: &Lease,
        receipt: &Value,
        tx: &Value,
        header: &Value,
    ) -> Result<Early> {
        let id = encode(hash);
        let block = fixed::<32>(text(&receipt["blockHash"])?)?;
        let height = u64::try_from(qty(&receipt["blockNumber"])?)?;
        let pos = usize::try_from(qty(&receipt["transactionIndex"])?)?;
        let payer = lease.payer;
        ensure!(
            height > 0
                && block != [0; 32]
                && header["hash"] == receipt["blockHash"]
                && header["number"] == receipt["blockNumber"]
                && header["transactions"][pos] == id
                && lease.expiry as u128 <= qty(&header["timestamp"])?.saturating_add(7200),
            "invalid provisional block"
        );
        ensure!(
            receipt["transactionHash"] == id
                && qty(&receipt["status"])? == 1
                && tx["hash"] == id
                && qty(&tx["chainId"])? == self.chain as u128
                && qty(&tx["value"])? == self.price as u128 * lease.ticks as u128,
            "wrong funding amount or chain"
        );
        let terms = [word(lease.ticks as u128), word(lease.expiry as u128)].concat();
        let payload = [
            &keccak(b"open(bytes32,bytes32,uint64,uint64)")[..4],
            &nonce,
            &lease.root,
            &terms,
        ]
        .concat();
        ensure!(
            unhex(text(&tx["input"])?)? == payload,
            "wrong opening calldata"
        );
        for obj in [tx, receipt] {
            ensure!(
                fixed::<20>(text(&obj["from"])?)? == payer
                    && fixed::<20>(text(&obj["to"])?)? == self.contract,
                "wrong opening parties"
            );
        }
        let mut opened = None;
        for log in receipt["logs"].as_array().context("missing funding log")? {
            if fixed::<20>(text(&log["address"])?)? == self.contract {
                ensure!(opened.replace(log).is_none(), "ambiguous opening");
            }
        }
        let log = opened.context("no opening event")?;
        let event = keccak(b"Opened(bytes32,address,uint64,uint64)");
        ensure!(
            log["removed"] == false
                && log["transactionHash"] == id
                && log["data"] == encode(&terms)
                && log["topics"] == json!([encode(&event), encode(channel), encode(&pad(&payer))]),
            "wrong opening event"
        );
        for object in [tx, log] {
            ensure!(
                object["blockHash"] == receipt["blockHash"]
                    && object["blockNumber"] == receipt["blockNumber"]
                    && qty(&object["transactionIndex"])? == pos as u128,
                "inconsistent funding records"
            );
        }
        Ok(Early {
            channel: *channel,
            tx: *hash,
            height,
            block,
            nonce: qty(&tx["nonce"])?.try_into()?,
            payer,
            expiry: lease.expiry,
        })
    }

    /// None is a demonstrated displacement. RPC failures, a safe head behind
    /// the opening, or missing data with a reusable payer nonce are pending.
    pub(super) fn confirm_early(&self, dir: &Path, channel: &Word) -> Result<Option<Lease>> {
        let info: Early = serde_json::from_slice(&read(&dir.join("early.json"), 2048)?)?;
        ensure!(
            info.channel == *channel,
            "provisional lease belongs to another channel"
        );
        let head = self.rpc("eth_getBlockByNumber", json!([self.safe(), false]))?;
        let safe = self.lease_at(channel, self.safe())?;
        let absent = safe.is_none();
        if let Some(lease) = info.reconciled(
            qty(&head["number"])?,
            safe,
            self.lease_at(channel, "latest")?,
        )? {
            return Ok(Some(lease));
        }
        if absent && qty(&head["timestamp"])? < info.expiry as u128 {
            let nonce = self.rpc(
                "eth_getTransactionCount",
                json!([encode(&info.payer), self.safe()]),
            )?;
            ensure!(
                qty(&nonce)? > info.nonce as u128,
                "provisional opening may return"
            );
        }
        let original = self.rpc(
            "eth_getBlockByNumber",
            json!([format!("0x{:x}", info.height), false]),
        )?;
        let replacement = fixed::<32>(text(&original["hash"])?)?;
        let txs = original["transactions"]
            .as_array()
            .context("missing block transaction list")?;
        ensure!(
            qty(&original["number"])? == info.height as u128
                && replacement != [0; 32]
                && replacement != info.block,
            "no canonical replacement at funding height"
        );
        for tx in txs {
            ensure!(
                fixed::<32>(text(tx)?)? != info.tx,
                "funding transaction retained"
            );
        }
        Ok(None)
    }

    pub(super) fn safe_head(&self) -> Result<(u64, u64)> {
        let head = self.rpc("eth_getBlockByNumber", json!([self.safe(), false]))?;
        Ok((
            qty(&head["number"])?.try_into()?,
            qty(&head["timestamp"])?.try_into()?,
        ))
    }
}

/// For supervisor scheduling against its own trusted directory only.
/// Never interpret a transferred terminal marker as payment evidence.
pub(super) fn finished(dir: &Path) -> Result<bool> {
    for name in [
        "settled.json",
        "expired.json",
        "orphaned.json",
        "unearned.json",
    ] {
        if dir.join(name).try_exists()? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn check_capacity(bank: &Bank, root: &Path) -> Result<()> {
    collection::signer_key(bank, root)?;
    for entry in fs::read_dir(root.join("leases"))? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(id) = name.to_str() else { continue };
        if id.len() != 64 || !id.bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }
        let dir = entry.path();
        if !finished(&dir)? {
            for name in [
                "early.json",
                "earned",
                "claim.json",
                "conditional.json",
                "decision.json",
            ] {
                ensure!(!dir.join(name).try_exists()?, "unresolved lease");
            }
        }
    }
    collection::capacity(bank, root)?;
    Ok(())
}

/// The caller serializes the operator root and holds one job slot.
pub fn service_capacity(bank: &Bank, root: &Path) -> Result<()> {
    bank.pin()?;
    let _signer = lock(&root.join("leases"))?;
    check_capacity(bank, root)
}

/// Prepare a private candidate. The supervisor publishes it under the final
/// channel name only after acquiring the shared GPU lock.
pub fn stage_service(
    bank: &Bank,
    root: &Path,
    staging: &Path,
    channel: &Word,
    secret: &Word,
    funding_tx: Option<&Word>,
) -> Result<Lease> {
    let (stamp, _) = bank.pin()?;
    let lease = bank.lease(channel)?;
    bank.check_scope(&lease, secret, stamp)?;
    let provisional = match funding_tx {
        Some(tx) => Some(bank.early(channel, Sha256::digest(secret).into(), tx, &lease)?),
        None => {
            bank.established(channel, &lease)?;
            None
        }
    };
    let leases = root.join("leases");
    let _signer = lock(&leases)?;
    check_capacity(bank, root)?;
    ensure!(
        !leases.join(hex::encode(channel)).try_exists()?,
        "duplicate admission"
    );
    let stage = staging.join(hex::encode(channel));
    fs::DirBuilder::new().mode(0o700).create(&stage)?;
    if let Some(early) = provisional {
        atomic_write(&stage.join("early.json"), &serde_json::to_vec(&early)?)?;
    }
    atomic_write(&stage.join("credit"), &[channel.as_slice(), &[0]].concat())?;
    File::open(staging)?.sync_all()?;
    Ok(lease)
}

pub fn collect_service(bank: &Bank, root: &Path, channel: &Word) -> Result<()> {
    collection::service_attempt(bank, root, channel)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provider_is_pinned_to_chain_and_transport() {
        for chain in [CHAIN, SEPOLIA] {
            assert!(endpoint(chain, "http://127.0.0.1:8545").is_ok());
            assert!(endpoint(chain, "http://rpc.test").is_err());
            assert!(endpoint(chain, "http://127.0.0.1:8545@rpc.test").is_err());
        }
        assert!(endpoint(SEPOLIA, "https://rpc.test/v2/key").is_ok());
        assert!(endpoint(CHAIN, "https://rpc.test/v2/key").is_err());
        assert!(endpoint(1, "https://rpc.test/v2/key").is_err());
        for bad in [
            "file:///dev/null",
            "https://user@rpc.test",
            "https://@rpc.test",
            "https://rpc.test/#x",
            "https:///rpc.test",
            "https://rpc.test:0",
            "https://127.0.0.1",
            "https://rpc.test\\a",
            "https://r\npc.test",
        ] {
            assert!(endpoint(SEPOLIA, bad).is_err());
        }
    }

    // Offline public fields retained from the older Sepolia receipt test.
    // The local invocation has no network access or bearer credential.
    #[test]
    fn opening_requires_the_exact_event_and_canonical_block() -> Result<()> {
        let id = "0x8a761798d9716d8081c371f8e9e8ad2b49b5229763f4662bce03394cf1cc906d";
        let block = "0x53b818f24425e133d365f50f2ebfa0b2c89fa4ef401b54f44c0cc68084d4fe6d";
        let address = "0xddaae4ac5fc18a6710cd44b6b15d6eb23de051af";
        let payer = "0xcffa81f7541bb9c92eea5074bbb858bbc0fc5500";
        let ch = "0xe18d1621d0cc31076f8a6da759e86a126a60674f3be63d316aefb45487728b02";
        let nonce = fixed("0xc88bb356654b78a6c114a7da0f779de4f07d0b5a913156cda5f585e6867623f4")?;
        let lease = Lease {
            payer: fixed(payer)?,
            ticks: 4,
            expiry: 1797405708,
            root: fixed("0xe4d51195c9049361c4e86d6fba74d213e0b94ef3b7bf62d6c33774fb4263d5f7")?,
            scope: fixed("0x243d75910af8f73738471062c21039601a2be3c38bf1dd41c0c1f499a6fc6343")?,
            paid: 0,
            closed: false,
            refunded: false,
        };
        let bank = Bank {
            chain: SEPOLIA,
            owner: [3; 32],
            worker: [1; 20],
            contract: fixed(address)?,
            model: [0; 32],
            price: 1_000_000_000_000,
            p12: [2; 20],
            early_ticks: 4,
            code_hash: [0; 32],
            url: String::new(),
            client: client(),
        };
        let terms = [word(4), word(1797405708)].concat();
        let opened = json!({"transactionHash":id,"address":address,"removed":false,"blockHash":block,
            "blockNumber":"0xbc68a7","transactionIndex":"0xc6","data":encode(&terms),
            "topics":["0x775e76df3bcbddb437ea19585c557f6fc8c0c6118e060606bb2ff34e7ad16c53",ch,
                      encode(&pad(&lease.payer))]});
        let mut receipt = json!({"status":"0x1","transactionHash":id,"blockHash":block,
            "blockNumber":"0xbc68a7","transactionIndex":"0xc6","from":payer,"to":address,
            "logs":[{"address":"0xfffffffffffffffffffffffffffffffffffffffe"},opened]});
        let mut tx = json!({"hash":id,"chainId":"0xaa36a7","nonce":"0x18","value":"0x3a352944000",
            "blockHash":block,"blockNumber":"0xbc68a7","transactionIndex":"0xc6",
            "from":payer,"to":address,
            "input":encode(&[&[0xdf,0xdc,0x8a,0x74][..],&nonce,&lease.root,&terms].concat())});
        let mut txs = vec![Value::Null; 198];
        txs.push(json!(id));
        let mut header =
            json!({"hash":block,"number":"0xbc68a7","timestamp":"0x6b222004","transactions":txs});
        let check = |r: &Value, t: &Value, b: &Value| {
            bank.check_open(&fixed(ch)?, nonce, &fixed(id)?, &lease, r, t, b)
        };
        let prior = check(&receipt, &tx, &header)?;
        assert!(prior
            .reconciled(0, Some(lease.clone()), Some(lease.clone()))
            .is_err());
        assert!(prior
            .reconciled(u128::MAX, None, Some(lease.clone()))
            .is_err());
        let replacement = Lease {
            expiry: lease.expiry + 1,
            ..lease.clone()
        };
        assert_eq!(
            prior.reconciled(u128::MAX, Some(replacement.clone()), Some(replacement))?,
            None
        );
        let other = Lease {
            root: [11; 32],
            ..lease.clone()
        };
        assert_eq!(
            prior.reconciled(u128::MAX, Some(other.clone()), Some(other))?,
            None
        );
        assert_eq!(
            prior.reconciled(u128::MAX, Some(lease.clone()), Some(lease.clone()))?,
            Some(lease.clone())
        );
        tx["value"] = json!("0x1");
        assert!(check(&receipt, &tx, &header).is_err());
        tx["value"] = json!("0x3a352944000");
        header["timestamp"] = json!(format!("0x{:x}", lease.expiry - 7200));
        check(&receipt, &tx, &header)?;
        header["timestamp"] = json!(format!("0x{:x}", lease.expiry - 7201));
        assert!(check(&receipt, &tx, &header).is_err());
        header["timestamp"] = json!("0x6b222004");
        receipt["logs"].as_array_mut().unwrap().push(opened);
        assert!(check(&receipt, &tx, &header).is_err());
        Ok(())
    }
}
