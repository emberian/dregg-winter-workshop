//! Cold recovery never reads a prompt, buyer session key or GGUF.
use super::*;
use dreggference_node::{
    chain::payword::{sbf_key_digest, Route},
    paid_service::SettlementPackage,
};
use dreggference_sdk::dreggfi_router::WalletPublicDescriptor;
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms as Terms;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::FaceIdPrfCustody;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    version: u8,
    scope: Word,
    asset: Word,
    program: Word,
    pool_id: Word,
    verifier: Word,
    payword_vk: Word,
    pay_root: Word,
    payee_owner_root: Word,
    payer_refund_owner_root: Word,
    channel_secret: Word,
    channel_salt: Hex<24>,
    commitment: Word,
    note_preimage: Hex<135>,
    amount: String,
    max_ticks: String,
    unit_price: String,
    expiry_slot: String,
}
impl Drop for Request {
    fn drop(&mut self) {
        self.channel_secret.0.zeroize();
        self.channel_salt.0.zeroize();
        self.note_preimage.0.zeroize();
    }
}
impl Request {
    fn terms(&self, expected: Word) -> Result<Terms> {
        let number = |s: &str| s.parse::<u64>().map_err(|_| "bad wallet amount");
        let t = Terms {
            pay_root: self.pay_root.0,
            max_ticks: number(&self.max_ticks)?,
            unit_price: number(&self.unit_price)?,
            expiry_slot: number(&self.expiry_slot)?,
            payee_owner_root: self.payee_owner_root.0,
            payer_refund_owner_root: self.payer_refund_owner_root.0,
        };
        let amount = number(&self.amount)?;
        if self.version != 1
            || t.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
            || amount == 0
            || t.max_ticks.checked_mul(t.unit_price) != Some(amount)
            || self.payword_vk.0 != sbf_key_digest()
        {
            return Err("wrong channel parameters or deployment key".into());
        }
        let note = t.channel_note(
            self.asset.0,
            amount,
            &self.channel_secret.0,
            self.channel_salt.0,
        );
        if note.preimage() != self.note_preimage.0
            || note.commitment() != expected.0
            || self.commitment.0 != expected.0
        {
            return Err("request differs from wallet reservation".into());
        }
        Ok(t)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Recipient {
    pk_prf: Word,
    guardian_policy_root: Word,
    dir_id: Word,
    ek_1024: Hex<1568>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Wallet {
    version: u8,
    request: PathBuf,
    opening: PathBuf,
    output: PathBuf,
    rpc_url: String,
    min_slot: u64,
    first_index: u64,
    index: u64,
    scope: Word,
    expected_tick: Option<u64>,
    commitment: Word,
    prf: Word,
    guardian_policy_root: Word,
    vk: Word,
    recipient: Word,
    recipient_token: Option<Word>,
    collector_file: Option<PathBuf>,
    buyer: Option<Recipient>,
    tier: Option<String>,
}
impl Drop for Wallet {
    fn drop(&mut self) {
        self.prf.0.zeroize();
    }
}

pub(super) fn prepare(path: &Path, collect: bool) -> Result<()> {
    let w: Wallet = private_json(path)?;
    check_rpc(&w.rpc_url)?;
    if w.version != 1
        || w.prf.0 == [0; 32]
        || !w.request.is_absolute()
        || !w.opening.is_absolute()
        || !w.output.is_absolute()
        || w.output.try_exists().map_err(|_| "cannot check output")?
        || w.first_index >= 1 << 24
        || w.expected_tick.is_some() != collect
        || w.collector_file.is_some() != collect
        || w.collector_file.as_ref().is_some_and(|p| !p.is_absolute())
        || (!collect && w.buyer.is_some())
    {
        return Err(
            "expected private wallet, matching recovery mode and new absolute output".into(),
        );
    }
    let tier = match w.tier.as_deref() {
        Some("Everyday80") | None => SolanaSecurityTier::Everyday80,
        Some("Standard128") => SolanaSecurityTier::Standard128,
        _ => return Err("unknown proof tier".into()),
    };
    let r: Request = private_json(&w.request)?;
    let terms = r.terms(w.commitment)?;
    let o: Opening = private_json(&w.opening)?;
    if o.index != w.index
        || r.scope.0 != w.scope.0
        || o.version != 1
        || o.index >= 1 << 24
        || o.commitment.0 != w.commitment.0
    {
        return Err("wrong wallet opening".into());
    }
    let path: [QuadStep; POOL5_QUAD_DEPTH] = std::array::from_fn(|i| QuadStep {
        position: ((o.index >> (2 * i)) & 3) as u8,
        siblings: o.siblings[i].map(|x| x.0),
    });
    let custody = FaceIdPrfCustody::from_prf_secret(w.prf.0).map_err(|_| "invalid wallet")?;
    let guardian = w.guardian_policy_root.0;
    let owner = custody.owner_root(&guardian);
    if owner
        != if collect {
            terms.payee_owner_root
        } else {
            terms.payer_refund_owner_root
        }
    {
        return Err("wrong wallet for requested output".into());
    }
    let me = WalletPublicDescriptor {
        pk_prf: custody.pk_prf(),
        guardian_policy_root: guardian,
        owner_root: owner,
        dir_id: custody.dir_id(),
        ek_1024: *custody.mlkem1024_encapsulation_key(),
    };
    let pool = FundingPool {
        program: Address::new_from_array(r.program.0),
        pool_id: r.pool_id.0,
        scope: r.scope.0,
        asset: r.asset.0,
        verifier: Address::new_from_array(r.verifier.0),
        payword_vk: sbf_key_digest(),
    };
    let route = Route {
        program: r.program.0,
        pool_id: r.pool_id.0,
        verifier: r.verifier.0,
        vk: w.vk.0,
        recipient: w.recipient.0,
        recipient_token: w.recipient_token.map(|x| x.0),
        memo_hash: [0; 32],
    };
    let mut rpc = RpcChainClient::new(&w.rpc_url).map_err(|_| "invalid RPC")?;
    let package = if let Some(file) = &w.collector_file {
        let frame = private_bytes(file)?;
        let lease = pool
            .for_collection(
                &mut rpc,
                w.min_slot,
                o.index,
                terms,
                r.channel_secret.0,
                r.channel_salt.0,
                &path,
            )
            .map_err(|_| "cannot confirm unspent channel")?;
        let buyer = w.buyer.as_ref().map(|b| WalletPublicDescriptor {
            pk_prf: b.pk_prf.0,
            guardian_policy_root: b.guardian_policy_root.0,
            owner_root: terms.payer_refund_owner_root,
            dir_id: b.dir_id.0,
            ek_1024: b.ek_1024.0,
        });
        lease.prepare(
            &frame,
            w.expected_tick.ok_or("missing worker frontier")?,
            &custody,
            guardian,
            draw_os_bytes::<24>().map_err(|_| "payout entropy unavailable")?,
            route,
            [Some(&me), buyer.as_ref()],
            w.first_index,
            tier,
        )?
    } else {
        let (timeout, _) = pool
            .timeout_witness(
                &mut rpc,
                w.min_slot,
                o.index,
                terms,
                r.channel_secret.0,
                r.channel_salt.0,
                &path,
                &custody,
                guardian,
                [0; 32],
            )
            .map_err(|_| "cannot confirm unspent expired channel")?;
        SettlementPackage::timeout(route, &timeout, &me, w.first_index, tier)?
    };
    package
        .job
        .verify()
        .map_err(|_| "settlement proof failed verification")?;
    package
        .save_new(&w.output)
        .map_err(|_| "cannot persist new package")?;
    eprintln!("Saved verified package. No transaction submitted.");
    Ok(())
}

#[cfg(test)]
#[path = "../../inference_funding/bank.rs"]
#[allow(
    dead_code,
    reason = "The observer tests also inspect raw reserve accounts in this shared fixture."
)]
mod bank;

#[test]
#[ignore = "two depth-12 proofs against an HTTP bank fixture"]
fn cold_wallet_files_prepare_both_packages() {
    let bank::Fixture {
        pool,
        mut channel,
        path,
        keys,
        good,
        payer,
        ..
    } = bank::fixture(sbf_key_digest());
    let scope = pool.scope;
    let terms = *channel.terms();
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let cm = save_request(d, &pool, &terms, 10, &[7; 32], &[8; 24]).unwrap();
    let siblings: Vec<_> = path.iter().map(|q| q.siblings.map(|x| hex(&x))).collect();
    let write =
        |name: &str, v: serde_json::Value| save(&d.join(name), v.to_string().as_bytes()).unwrap();
    write(
        "opening.json",
        json!({"version":1,"index":1,"commitment":hex(&cm),"siblings":siblings}),
    );
    save(
        &d.join("tick.dtik"),
        &channel.issue_tick(3).unwrap().to_wire_bytes(),
    )
    .unwrap();
    for (name, seed, frontier) in [("stale", 10, 4), ("collect", 10, 3), ("refund", 11, 0)] {
        let mut response = good.clone();
        response["context"]["slot"] = json!(25);
        let output = d.join(name);
        let result = bank::at_url(&keys, response, |url| {
            let mut wallet = json!({"version":1,"request":d.join("request.json"),"opening":d.join("opening.json"),"output":output,"rpc_url":url,"min_slot":18,"index":1,"first_index":3,"commitment":hex(&cm),"scope":hex(&scope),"prf":hex(&[seed;32]),"guardian_policy_root":hex(&[0;32]),"vk":hex(&[6;32]),"recipient":hex(&[7;32])});
            if frontier > 0 {
                wallet["expected_tick"] = json!(frontier);
                wallet["collector_file"] = json!(d.join("tick.dtik"));
                wallet["buyer"] = json!({"pk_prf":hex(&payer.pk_prf()),"guardian_policy_root":hex(&[0;32]),"dir_id":hex(&payer.dir_id()),"ek_1024":hex(payer.mlkem1024_encapsulation_key())});
            }
            write("wallet.json", wallet);
            prepare(&d.join("wallet.json"), frontier > 0)
        });
        if name == "stale" {
            assert!(result.unwrap_err().contains("frontier"));
            assert!(!output.exists());
        } else {
            result.unwrap();
            let saved = SettlementPackage::load(&output).unwrap();
            assert_eq!(saved.envelopes.len(), if frontier > 0 { 2 } else { 1 });
            saved.job.verify().unwrap();
        }
    }
}
