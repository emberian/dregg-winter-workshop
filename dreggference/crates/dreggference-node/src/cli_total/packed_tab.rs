//! Resolve the signed query from the exact locked tab the backend will attach.
//! The channel on a receipt identifies the escrow. Pool-funded PayWord chains
//! use a different id, so the two must never be substituted.
use super::{BonsaiInferCliOpts, MldsaPinSource, PqTabPayer};
use solana_address::Address;
use std::path::{Path, PathBuf};

fn resolve(path: &Path) -> Result<PathBuf, String> {
    if let Ok(real) = path.canonicalize() {
        return Ok(real);
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = parent
        .canonicalize()
        .map_err(|e| format!("{}: {e}", parent.display()))?;
    Ok(parent.join(path.file_name().ok_or("expected a file name")?))
}

pub(super) fn bind(
    opts: &mut BonsaiInferCliOpts,
    program: Option<&str>,
) -> Result<Option<(PqTabPayer, u64)>, String> {
    let Some(tab) = &opts.tab else {
        return Ok(None);
    };
    let auth = opts.dispute.as_mut().ok_or("tab needs --dispute-keypair")?;
    let session = PqTabPayer::resume(&tab.session).map_err(|e| e.to_string())?;
    if let Some(id) = program {
        if id.parse::<Address>().map_err(|_| "invalid --program-id")? != session.program() {
            return Err("--program-id differs from the escrow program".into());
        }
    }
    match &opts.mldsa44_pin {
        Some(MldsaPinSource::OnChain(worker)) => {
            if worker
                .parse::<Address>()
                .map_err(|_| "invalid --worker-operator")?
                != session.worker()
            {
                return Err("--worker-operator differs from the escrow payee".into());
            }
        }
        Some(MldsaPinSource::Given(pin)) if *pin != [0; 32] => (),
        _ => return Err("the tab needs a nonzero ML-DSA-44 pin".into()),
    }
    let channel = session.tab().to_bytes();
    let open = session.open_args();
    let fee = tab.fee_per_query.unwrap_or(open.unit_price);
    if auth.channel.is_some_and(|c| c != channel) {
        return Err("--channel must match the escrow address of --tab-session".into());
    }
    if auth.model_id.is_some_and(|id| id != open.model_id) {
        return Err("--model-id differs from the model funded by --tab-session".into());
    }
    if auth.fee.is_some_and(|f| f != fee) {
        return Err(format!("--fee must match the tab's fee of {fee} per query"));
    }
    if fee == 0 || fee > session.remaining_budget() {
        return Err("the remaining tab cannot cover even one packed query".into());
    }
    if auth.min_slot >= open.expiry_slot {
        return Err("--min-slot leaves no service window before tab expiry".into());
    }

    // A voucher or rejected answer must never replace the payer's session,
    // lock, signing key, model, sketch cache, or the other output.
    let mut lock = tab.session.as_os_str().to_owned();
    lock.push(".lock");
    let mut paths = vec![&tab.session, &auth.keypair_path, &opts.gguf];
    paths.extend(opts.sketch_keyfile.iter());
    paths.extend(opts.dsketch.iter());
    paths.extend(opts.dsketch_cache.iter());
    paths.extend(opts.sketch_bank.iter());
    for output in tab.voucher_out.iter().chain(auth.evidence_out.iter()) {
        let target = resolve(output)?;
        if target == resolve(Path::new(&lock))?
            || paths
                .iter()
                .any(|p| resolve(p).is_ok_and(|path| path == target))
        {
            return Err(
                "tab voucher and evidence require distinct paths separate from private inputs"
                    .into(),
            );
        }
        if output.exists() && !output.is_file() {
            return Err(format!(
                "expected a regular output file at {}",
                output.display()
            ));
        }
        paths.push(output);
    }
    auth.channel = Some(channel);
    auth.model_id = Some(open.model_id);
    auth.fee = Some(fee);
    Ok(Some((session, fee)))
}

/// Attachment may already have advanced credit. Every subsequent return,
/// including a failed weight registration, must account for it. Attempt
/// all three outputs and report failures together with the original error.
pub(super) fn run_and_close<T>(
    backend: &mut super::DpwPackedGpuClient,
    ticks_at_start: u32,
    voucher: Option<&Path>,
    evidence: Option<&Path>,
    params: &dark_pouw::stream_reinspire::StreamParams,
    work: impl FnOnce(&mut super::DpwPackedGpuClient) -> Result<T, String>,
) -> Result<T, String> {
    let result = work(backend);
    let mut failures = Vec::new();
    if let Err(reason) = &result {
        failures.push(reason.clone());
    }
    if let Err(e) = backend.settle_pending_ticks() {
        failures.push(format!("deliver tab ticks: {e}"));
    }
    if let Some(payer) = backend.tab_payer() {
        if let Err(e) = super::report_tab_settlement(payer, ticks_at_start, voucher) {
            failures.push(format!("tab settlement: {e}"));
        }
    }
    if let Some(path) = evidence {
        if let Err(e) =
            super::export_packed_gpu_slash_evidence(path, params, backend.pending_slash_evidence())
        {
            failures.push(format!("packed evidence: {e}"));
        }
    }
    if failures.is_empty() {
        result
    } else {
        Err(failures.join("\n"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli_total::{parse_bonsai_infer_args, Flags};
    use dreggference_wire::tab_escrow::PoolTabTerms;

    fn config(path: &Path, extra: &[&str]) -> BonsaiInferCliOpts {
        let key = crate::channel::hex_encode(
            &dregg_id::ed448::Ed448SigningKey::from_seed([54; 57])
                .verifying_key()
                .0,
        );
        let pin = "43".repeat(32);
        let mut args = vec![
            "--gguf",
            "unused.gguf",
            "--worker",
            "127.0.0.1:1",
            "--worker-pubkey",
            &key,
            "--packed-gpu",
            "8",
            "--mldsa44-pin",
            &pin,
            "--dispute-keypair",
            "unused.key",
            "--tab-session",
            path.to_str().unwrap(),
        ];
        args.extend_from_slice(extra);
        parse_bonsai_infer_args(Flags(
            args.into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>()
                .into_iter(),
        ))
        .unwrap()
    }

    fn create(path: &Path) -> ([u8; 32], [u8; 32]) {
        let payer = PqTabPayer::for_pool(
            Address::new_from_array([3; 32]),
            [11; 32],
            [12; 32],
            6400,
            &Address::new_from_array([4; 32]),
            Address::new_from_array([5; 32]),
            [7; 32],
            PoolTabTerms {
                pay_root: [0; 32],
                payer_pq_root: [6; 32],
                max_ticks: 64,
                expiry_slot: 1_000,
                claim_grace_slots: 300,
                model_id: 11,
            },
            [8; 32],
        )
        .unwrap()
        .persist_to(path)
        .unwrap();
        (payer.tab().to_bytes(), payer.payword_id())
    }

    #[test]
    fn packed_tab_derives_receipt_from_escrow_before_connecting() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab");
        let (address, word) = create(&path);
        assert_ne!(address, word);
        let mut opts = config(&path, &[]);
        let (payer, fee) = bind(&mut opts, None).unwrap().unwrap();
        assert_eq!(fee, 100);
        let q = opts.dispute.unwrap();
        assert_eq!(
            (q.channel, q.model_id, q.fee),
            (Some(address), Some(11), Some(100))
        );
        assert_eq!(payer.released_ticks(), 0);
        drop(payer);
        let mut explicit = config(
            &path,
            &[
                "--channel",
                &crate::channel::hex_encode(&address),
                "--model-id",
                "11",
                "--tab-fee",
                "25",
                "--fee",
                "25",
            ],
        );
        let (_, fee) = bind(&mut explicit, None).unwrap().unwrap();
        assert_eq!(fee, 25);
    }

    #[test]
    fn packed_tab_mismatches_release_no_credit() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab");
        let (_, word) = create(&path);
        let prior = std::fs::read(&path).unwrap();
        let wrong = crate::channel::hex_encode(&word);
        let wrong_operator = Address::new_from_array([1; 32]).to_string();
        let zero = "00".repeat(32);
        for (flag, arg) in [
            ("--channel", wrong.as_str()),
            ("--channel", zero.as_str()),
            ("--model-id", "1"),
            ("--fee", "0"),
            ("--fee", "101"),
            ("--min-slot", "1000"),
            ("--tab-fee", "6401"),
            ("--tab-voucher-out", path.to_str().unwrap()),
            ("--dispute-evidence-out", path.to_str().unwrap()),
        ] {
            assert!(
                bind(&mut config(&path, &[flag, arg]), None).is_err(),
                "{flag} {arg}"
            );
        }
        let alias = dir.path().join("shared");
        let alias = alias.to_str().unwrap();
        let mut conflict = config(
            &path,
            &["--tab-voucher-out", alias, "--dispute-evidence-out", alias],
        );
        assert!(bind(&mut conflict, None).is_err());
        let mut opts = config(&path, &[]);
        assert!(bind(&mut opts, Some(&wrong_operator)).is_err());
        opts.mldsa44_pin = Some(MldsaPinSource::OnChain(wrong_operator));
        assert!(bind(&mut opts, None).is_err());
        assert_eq!(prior, std::fs::read(&path).unwrap());
        assert_eq!(PqTabPayer::resume(&path).unwrap().released_ticks(), 0);
    }

    #[test]
    fn packed_tab_rejects_ignored_dispute_controls_even_when_zero() {
        let pk = crate::channel::hex_encode(
            &dregg_id::ed448::Ed448SigningKey::from_seed([54; 57])
                .verifying_key()
                .0,
        );
        for flag in ["--min-slot", "--fee", "--model-id"] {
            let parse = |with_key: bool, value: &str| {
                let mut args = vec![
                    "--worker",
                    "127.0.0.1:1",
                    "--worker-pubkey",
                    &pk,
                    "--gguf",
                    "unused.gguf",
                    flag,
                    value,
                ];
                if with_key {
                    args.extend(["--dispute-keypair", "test.key"]);
                }
                parse_bonsai_infer_args(Flags(
                    args.into_iter()
                        .map(str::to_owned)
                        .collect::<Vec<_>>()
                        .into_iter(),
                ))
            };
            for value in ["0", "17"] {
                let err = parse(false, value).unwrap_err();
                assert!(
                    err.contains(flag) && err.contains("--dispute-keypair"),
                    "{err}"
                );
                let d = parse(true, value).unwrap().dispute.unwrap();
                let kept = match flag {
                    "--min-slot" => Some(d.min_slot),
                    "--fee" => d.fee,
                    _ => d.model_id,
                };
                assert_eq!(kept, Some(value.parse().unwrap()));
            }
        }
    }

    #[test]
    fn packed_tab_registration_failure_accounts_for_advance_and_reports_export_failure() {
        use crate::bonsai_engine::BonsaiProjectionBackend;
        use crate::dpw_packed_gpu::*;
        use dregg_id::ed448::Ed448SigningKey;
        use dreggference_wire::tab_voucher::{TabTickFrame, DEFAULT_MAX_STEP_TICKS};
        use std::{
            io::{Read, Write},
            net::TcpListener,
        };

        let model = crate::bonsai_engine::tests::synth_bonsai_model(false, &mut 83);
        let weight = model.worker_weights(false, false)[0];
        for fail_export in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("session");
            let (channel, _) = create(&path);
            let session = PqTabPayer::resume(&path).unwrap();
            let payer = DpwPackedTabPayer::new(session, 100).unwrap();
            let worker = Ed448SigningKey::from_seed([77; 57]);
            let worker_pk = worker.verifying_key().0;
            let pq = crate::receipt_pq::ReceiptPqKey::from_ed448(&worker);
            let cfg = DpwPackedGpuConfig {
                qauth: Some(DpwPackedQAuthConfig {
                    channel,
                    model_id: 11,
                    fee_per_query: 100,
                    client_ed448_sk: Ed448SigningKey::from_seed([55; 57]),
                    current_slot: 20,
                    max_slot_skew: 64,
                }),
                expected_mldsa44_pk_hash: Some(pq.pk_hash()),
                ..DpwPackedGpuConfig::default()
            };
            let params = cfg.params;
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let mut hello = Vec::from(4u32.to_le_bytes());
            hello.extend_from_slice(b"test");
            hello.extend_from_slice(&worker_pk);
            hello.extend_from_slice(&[0; 32]);
            hello.extend_from_slice(&pq.pk_hash());
            hello.extend_from_slice(pq.pk());
            let worker = std::thread::spawn(move || {
                let (mut socket, _) = listener.accept().unwrap();
                socket
                    .set_read_timeout(Some(std::time::Duration::from_secs(5)))
                    .unwrap();
                for opcode in [
                    DPW_MSG_HELLO,
                    DPW_MSG_REGISTER_TAB_VERIFIER,
                    DPW_MSG_PAY_TAB_TICK,
                    DPW_MSG_REGISTER_PACKED_GROUP,
                ] {
                    let mut header = [0; 16];
                    socket.read_exact(&mut header).unwrap();
                    assert_eq!(header[..4], DPW_WIRE_MAGIC.to_le_bytes());
                    assert_eq!(header[4..8], opcode.to_le_bytes());
                    let n = u64::from_le_bytes(header[8..].try_into().unwrap());
                    assert!(n < 1 << 22);
                    let mut body = vec![0; n as usize];
                    socket.read_exact(&mut body).unwrap();
                    let mut kind = DPW_MSG_OK;
                    let reply = match opcode {
                        DPW_MSG_HELLO => hello.clone(),
                        DPW_MSG_REGISTER_TAB_VERIFIER => {
                            let mut data = body[140..144].to_vec();
                            data.extend_from_slice(&0u32.to_le_bytes());
                            data.push(DPW_TAB_REG_FLAG_CLAIM_REQUIRED);
                            data
                        }
                        DPW_MSG_PAY_TAB_TICK => {
                            assert_eq!(TabTickFrame::from_wire_bytes(&body).unwrap().tick, 1);
                            crate::binwire::PayTabTickBinResp {
                                delta_ticks: 1,
                                highest_tick: 1,
                                accrued_payout: 100,
                            }
                            .encode()
                            .to_vec()
                        }
                        _ => {
                            kind = DPW_MSG_ERROR;
                            let mut data = Vec::from(7u32.to_le_bytes());
                            data.extend_from_slice(b"refused");
                            data
                        }
                    };
                    header[4..8].copy_from_slice(&kind.to_le_bytes());
                    header[8..].copy_from_slice(&(reply.len() as u64).to_le_bytes());
                    socket.write_all(&header).unwrap();
                    socket.write_all(&reply).unwrap();
                }
            });
            let mut client =
                DpwPackedGpuClient::connect_pinned(&addr.to_string(), worker_pk, cfg).unwrap();
            let attach = client
                .attach_tab_payer(payer, DEFAULT_MAX_STEP_TICKS)
                .unwrap();
            assert_eq!(attach.claim_ticks, 1);
            let voucher = dir.path().join("voucher");
            if fail_export {
                std::fs::create_dir(&voucher).unwrap();
            }
            let err = run_and_close(&mut client, 0, Some(&voucher), None, &params, |b| {
                b.prepare_weight(weight).map_err(|e| e.to_string())
            })
            .unwrap_err();
            assert!(err.contains("refused"), "{err}");
            drop(client);
            worker.join().unwrap();
            let reopened = PqTabPayer::resume(&path).unwrap();
            assert_eq!(reopened.released_ticks(), 1);
            if fail_export {
                assert!(
                    err.contains("tab settlement") && err.contains("voucher"),
                    "{err}"
                );
            } else {
                let wire = reopened
                    .released_voucher()
                    .unwrap()
                    .unwrap()
                    .to_wire_bytes();
                assert_eq!(
                    std::fs::read_to_string(voucher).unwrap().trim(),
                    crate::channel::hex_encode(&wire)
                );
            }
        }
    }
}
