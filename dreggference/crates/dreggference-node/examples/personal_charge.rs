//! One local workshop Bushel per conditional R1 offer.
//!
//! The payer host invokes `suspend` before acknowledging the buyer's pending
//! request. After arithmetic replay and a durable Conditional.fulfilled
//! decision, its trusted adapter invokes `certify` with the selected result.
//! Only this adapter may exercise the checker key. Neither `charge` nor
//! `inspect` reads a signing key. The verifier root, monotone head and local
//! ordering are installation assumptions. See PanZk.Bushel.AuthorizedCharge.
//! After charge, `export STATE TRUST DEST` writes just the reader records.
//! A holder uses `inspect DEST READER` with its independent READER/head.json.
#[path = "conditional/bushel.rs"]
mod bushel;
#[path = "conditional/request.rs"]
mod request;
#[path = "personal_charge/store.rs"]
mod store;
#[cfg(test)]
#[path = "personal_charge/tests.rs"]
mod tests;

use bushel::*;
use dreggference_node::{receipt_pq::ReceiptPqKey, worker_ed448::WorkerStreamReceipt};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use panzk_zkvm::{
    agent_continuation::{verify_tool_evidence, ResumeAction, ToolCallSpec, ToolEvidence},
    bushel_host::{AssetDelta, Digest50},
    residual_membrane::{prove_membrane_fill_with_mode, MembraneFillProof},
    spined::MLDSA44_AUTH_CONTEXT,
};
use rand_core::{OsRng, RngCore};
use request::{hex, pin, raw_hex, read, request, signed_inputs};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{env, path::Path};
use store::Store;
use zeroize::Zeroizing;

type Word = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const ARCHIVE: &[u8] = b"DWW/Bushel/CheckedArchive/v1";

#[derive(Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Ticket {
    mandate: String,
    request_sha256: String,
    channel: String,
    mldsa44_pin: String,
    seq: u64,
    price_wei: u128,
    tick: u64,
}

impl Ticket {
    fn tool_id(&self) -> Result<Vec<u8>> {
        for field in [
            &self.mandate,
            &self.request_sha256,
            &self.channel,
            &self.mldsa44_pin,
        ] {
            if hex(&pin::<32>(field)?) != *field {
                return Err("noncanonical ticket".into());
            }
        }
        if !matches!(self.tick, 1 | 2)
            || self.seq != self.tick * 24
            || self.price_wei == 0
            || self.price_wei.checked_mul(self.tick as u128).is_none()
        {
            return Err("invalid tick boundary or price".into());
        }
        let mut id = pin::<32>(&self.request_sha256)?.to_vec();
        id.extend_from_slice(&Sha256::digest(serde_json::to_vec(self)?));
        Ok(id)
    }

    fn model(&self, query_root: Word) -> Result<ToolCallSpec> {
        Ok(ToolCallSpec::ModelReceipt {
            channel: pin(&self.channel)?,
            model_id: 1,
            seq: self.seq,
            query_root,
            mldsa44_pk_hash: pin(&self.mldsa44_pin)?,
        })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Delivery {
    result: String,
    completion_tag: String,
    archive_tag: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    order: Ticket,
    domain: Word,
    owner: String,
    checker: String,
    query_root: Word,
    ksk_root: Word,
    min_slot: u64,
    form: String,
    proof: String,
    approval: String,
    checkpoint: String,
    delivery: Option<Delivery>,
    // After consumption the live host no longer contains the suspended
    // form. Retain its authenticated parked predecessor for the reader.
    parked: Option<String>,
}

#[derive(Serialize)]
struct Report<'a> {
    #[serde(flatten)]
    order: &'a Ticket,
    form: &'a str,
    phase: &'static str,
    checkpoint: &'a str,
    spent: u64,
    receipt_digest: Option<String>,
    result: Option<&'a str>,
}

fn random() -> Word {
    let mut word = [0; 32];
    OsRng.fill_bytes(&mut word);
    word
}

fn suspend(store: &Store<'_>, order: Ticket) -> Result<()> {
    let use_id = order.tool_id()?;
    let capture = read(&store.state.join("request.json"), 8 << 20)?;
    let (hash, auth, query, kb) = request(&capture)?;
    if hex(&hash) != order.request_sha256
        || auth.seq != order.seq
        || auth.fee != 0
        || hex(&auth.channel) != order.channel
    {
        return Err("signed request differs from approved order".into());
    }
    signed_inputs(&auth, &query, &kb, (order.seq - 1) as u32)?;
    let domain = random();
    let owner = ReceiptPqKey::from_xi(&Zeroizing::new(random()));
    let checker_pk = *ReceiptPqKey::from_xi(&*store.seed(true)?).pk();
    let (mut host, meta) = installation(*owner.pk(), checker_pk, domain);
    let (form, id, cap) = open_purchase(
        &mut host,
        meta,
        &owner,
        use_id,
        order.model(auth.query_root)?,
    );
    let (stmt, proof) = prove_membrane_fill_with_mode(
        &cap,
        &holes(order.tick, &form),
        form.profile,
        form.mode,
        random(),
    )
    .map_err(|e| format!("membrane proof: {e:?}"))?;
    if stmt != statement(&form, order.tick) {
        return Err("membrane cleared a different amount".into());
    }
    let approval = host
        .model_charge_message(TARGET, &id, CHECKER, &stmt)
        .map_err(|e| format!("charge approval: {e:?}"))?;
    let mut record = Record {
        order,
        domain,
        owner: hex(owner.pk()),
        checker: hex(&checker_pk),
        query_root: auth.query_root,
        ksk_root: auth.ksk_root,
        min_slot: auth.min_slot,
        form: hex(&id),
        proof: store.put(&proof.to_wire_bytes())?,
        approval: hex(&tag(&owner, &host, &approval)),
        checkpoint: String::new(),
        delivery: None,
        parked: None,
    };
    drop(owner);
    store.publish(&host, &mut record)
}

fn receipt(custody: &Path) -> Result<ToolEvidence> {
    #[derive(Deserialize)]
    struct Reply {
        seq: u64,
        receipt_wire_hex: String,
    }
    let reply: Reply = read(&custody.join("receipt.json"), 8 << 20)?;
    let wire = raw_hex(&reply.receipt_wire_hex, 8192)?;
    let signed = WorkerStreamReceipt::from_bytes(&wire).ok_or("invalid receipt")?;
    if signed.seq != reply.seq
        || !signed.verify_worker_sig()
        || signed.to_bytes().as_slice() != wire
    {
        return Err("invalid signed receipt".into());
    }
    let body = signed.court_body();
    Ok(ToolEvidence::ModelReceipt {
        body: Box::new(body),
        attestation: Box::new(signed.pq),
    })
}

fn signature(text: &str) -> Result<Vec<u8>> {
    let bytes = raw_hex(text, MLDSA44_SIG_LEN)?;
    if bytes.len() != MLDSA44_SIG_LEN {
        return Err("wrong signature length".into());
    }
    Ok(bytes)
}

impl Record {
    fn restore(&self, store: &Store<'_>, checkpoint: &str) -> Result<Host> {
        let (base, _) = installation(pin(&self.owner)?, pin(&self.checker)?, self.domain);
        store.host(&base, checkpoint)
    }

    fn check_body(&self, evidence: &ToolEvidence) -> Result<Word> {
        let ToolEvidence::ModelReceipt { body, .. } = evidence else {
            return Err("expected model receipt".into());
        };
        if body.ksk_root != self.ksk_root
            || body.fee != 0
            || body.issued_slot < self.min_slot
            || body.m_rows != 1
            || body.matrix_idx as u64 + 1 != self.order.seq
        {
            return Err("receipt does not describe the approved projection".into());
        }
        Ok(body.digest(sha256))
    }

    fn approval(&self, host: &Host, id: &Digest50) -> Result<Digest50> {
        let form = host
            .agent_pending_hole(CLASS, 1, id)
            .ok_or("missing pending form")?;
        if form.digest() != *id
            || form.owner != OWNER
            || form.target() != TARGET
            || form.tool_use_id != self.order.tool_id()?
            || form.spec != self.order.model(self.query_root)?
            || form.membrane_vk.is_none()
        {
            return Err("different form or order".into());
        }
        let approval = host
            .model_charge_message(TARGET, id, CHECKER, &statement(form, self.order.tick))
            .map_err(|e| format!("approval: {e:?}"))?;
        if !mldsa44_verify(
            &pin::<MLDSA44_PK_LEN>(&self.owner)?,
            &host.signing_message(&approval),
            MLDSA44_AUTH_CONTEXT,
            &signature(&self.approval)?,
        ) {
            return Err("owner did not approve this form and price".into());
        }
        Ok(approval)
    }

    fn completion(&self, host: &Host, evidence: &ToolEvidence) -> Result<Digest50> {
        let id = pin(&self.form)?;
        let approval = self.approval(host, &id)?;
        Host::model_completion_message(&approval, evidence)
            .map_err(|e| format!("checker statement: {e:?}").into())
    }

    fn certify(&mut self, store: &Store<'_>, custody: &Path, result: &str) -> Result<()> {
        let digest = pin::<32>(result)?;
        if hex(&digest) != result {
            return Err("noncanonical checked archive digest".into());
        }
        let mut host = self.restore(store, self.parked.as_ref().unwrap_or(&self.checkpoint))?;
        let id = pin(&self.form)?;
        let evidence = receipt(custody)?;
        self.check_body(&evidence)?;
        if let Some(delivery) = &self.delivery {
            let current = host
                .agent_parked_reply(CLASS, 1, &id)
                .ok_or("missing saved receipt")?;
            if delivery.result != result || current != &evidence {
                return Err("checker already selected another completion".into());
            }
            return Ok(());
        }
        host.park_agent_reply(CLASS, 1, &id, &evidence)
            .map_err(|e| format!("park: {e:?}"))?;
        let completion = self.completion(&host, &evidence)?;
        let key = ReceiptPqKey::from_xi(&*store.seed(false)?);
        if hex(key.pk()) != self.checker {
            return Err("different checker key".into());
        }
        let message = [host.signing_message(&completion).as_slice(), &digest].concat();
        self.delivery = Some(Delivery {
            result: result.to_owned(),
            completion_tag: hex(&tag(&key, &host, &completion)),
            archive_tag: hex(&key
                .sign_message(&message, ARCHIVE)
                .ok_or("archive signing failed")?),
        });
        drop(key);
        store.publish(&host, self)
    }
}

impl Record {
    fn report(&self, store: &Store<'_>) -> Result<Report<'_>> {
        let current = self.restore(store, &self.checkpoint)?;
        if self.parked.is_none() {
            // A pending checkpoint alone is insufficient to finish. The
            // signed statement requires the counterparty's exact proof.
            store.blob(&self.proof)?;
        }
        let previous = self
            .parked
            .as_ref()
            .map(|pin| self.restore(store, pin))
            .transpose()?;
        let before = previous.as_ref().unwrap_or(&current);
        let id = pin(&self.form)?;
        let approval = self.approval(before, &id)?;
        let boundary = current
            .agent_boundary(CLASS, 1)
            .ok_or("no result boundary")?;
        let form = before
            .agent_pending_hole(CLASS, 1, &id)
            .ok_or("no authorized form")?;
        let parked = before.agent_parked_reply(CLASS, 1, &id);
        let (phase, receipt_digest, result) = match (parked, &self.delivery) {
            (None, None) if previous.is_none() && boundary.spent == 0 => ("suspended", None, None),
            (Some(evidence), Some(delivery)) => {
                let receipt = self.check_body(evidence)?;
                let output = verify_tool_evidence(&form.spec, evidence, &id, before.tool_kernels())
                    .map_err(|e| format!("model evidence: {e:?}"))?;
                let msg = Host::model_completion_message(&approval, evidence)
                    .map_err(|e| format!("completion: {e:?}"))?;
                let signed = before.signing_message(&msg);
                let checker = pin::<MLDSA44_PK_LEN>(&self.checker)?;
                let archived = [signed.as_slice(), &pin::<32>(&delivery.result)?].concat();
                if !mldsa44_verify(
                    &checker,
                    &signed,
                    MLDSA44_AUTH_CONTEXT,
                    &signature(&delivery.completion_tag)?,
                ) || !mldsa44_verify(
                    &checker,
                    &archived,
                    ARCHIVE,
                    &signature(&delivery.archive_tag)?,
                ) {
                    return Err("invalid delivery or archive binding".into());
                }
                let phase = if previous.is_some() {
                    let expected = form
                        .pre_boundary
                        .write(&form.result_cell, &form.spec, &output)
                        .map_err(|e| format!("result cell: {e:?}"))?;
                    if current.agent_pending_hole(CLASS, 1, &id).is_some()
                        || current.agent_parked_reply(CLASS, 1, &id).is_some()
                        || boundary.spent != self.order.tick
                        || boundary.store != expected.store
                        || boundary.c_membrane != expected.c_membrane
                    {
                        return Err(
                            "committed result cell or meter does not match the earned claim".into(),
                        );
                    }
                    "charged"
                } else if boundary.spent == 0 {
                    "parked"
                } else {
                    return Err("meter already advanced".into());
                };
                (phase, Some(hex(&receipt)), Some(delivery.result.as_str()))
            }
            _ => return Err("incomplete approval or checkpoint".into()),
        };
        Ok(Report {
            order: &self.order,
            form: &self.form,
            phase,
            checkpoint: &self.checkpoint,
            spent: boundary.spent,
            receipt_digest,
            result,
        })
    }

    fn charge(&mut self, store: &Store<'_>) -> Result<()> {
        if self.parked.is_some() {
            return Ok(());
        }
        let delivery = self.delivery.as_ref().ok_or("no checked receipt")?;
        let mut host = self.restore(store, &self.checkpoint)?;
        let id = pin(&self.form)?;
        let form = host
            .agent_pending_hole(CLASS, 1, &id)
            .ok_or("missing parked form")?;
        let fill = ResumeAction {
            fill_stmt: statement(form, self.order.tick),
            fill_proof: MembraneFillProof::from_wire_bytes(&store.blob(&self.proof)?)
                .map_err(|e| format!("fill proof: {e:?}"))?,
            cap_handoff: None,
        };
        let result = host
            .resume_charged_model(
                TARGET,
                &id,
                fill,
                CHECKER,
                &signature(&self.approval)?,
                &signature(&delivery.completion_tag)?,
            )
            .map_err(|e| format!("model charge: {e:?}"))?;
        let accepted = result.accepted().ok_or("charge rejected")?;
        if accepted.deltas
            != [AssetDelta {
                asset: ASSET,
                delta: 0u64.wrapping_sub(self.order.tick),
            }]
        {
            return Err("unexpected debit".into());
        }
        self.parked = Some(self.checkpoint.clone());
        store.publish(&host, self)
    }
}

fn run(args: &[String]) -> Result<String> {
    let [op, state, trust, rest @ ..] = args else {
        return Err(
            "suspend|inspect|charge STATE TRUST | certify STATE TRUST CUSTODY RESULT | export STATE TRUST DEST".into(),
        );
    };
    let read_only = matches!(op.as_str(), "inspect" | "export");
    let store = Store::open(Path::new(state), Path::new(trust), read_only)?;
    let old = store.load()?;
    if let Some(mut record) = old {
        // Authenticate the current head before deriving a successor. After
        // each durable write, inspect only what another process can restore.
        let report = record.report(&store)?;
        match (op.as_str(), rest) {
            ("suspend", []) => {
                let supplied: Ticket = read(&store.state.join("order.json"), 2048)?;
                if supplied != record.order {
                    return Err("different order at suspension".into());
                }
            }
            ("certify", [custody, result]) => record.certify(&store, Path::new(custody), result)?,
            ("charge", []) => record.charge(&store)?,
            ("inspect", []) => return Ok(serde_json::to_string(&report)?),
            ("export", [dest]) => {
                store.export(&record, Path::new(dest))?;
                return Ok(serde_json::to_string(&report)?);
            }
            _ => return Err("unexpected operation".into()),
        }
    } else if op == "suspend" && rest.is_empty() {
        suspend(&store, read(&store.state.join("order.json"), 2048)?)?;
    } else {
        return Err("missing independently trusted head".into());
    }
    let saved = store.load()?.ok_or("missing committed record")?;
    Ok(serde_json::to_string(&saved.report(&store)?)?)
}

fn main() {
    match run(&env::args().skip(1).collect::<Vec<_>>()) {
        Ok(report) => println!("{report}"),
        Err(error) => {
            eprintln!("personal charge: {error}");
            std::process::exit(1);
        }
    }
}
