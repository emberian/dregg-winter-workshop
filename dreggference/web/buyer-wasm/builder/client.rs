//! WASI only uses the authenticated packed transport. The wallet owns the
//! independent grant, the durable DTIK journal and the order of ticks.
use super::{locate, omit, replace, splice, Build};

pub(super) fn generate(b: &Build) {
    for name in ["row_bucket", "slot_clock"] {
        b.emit(name, &b.read(name));
    }
    for (module, name) in [
        ("http_node", "STREAM_CRS"),
        ("channel", "RECEIPT_MAX_SLOT_SKEW"),
    ] {
        b.emit(module, b.parse(module).item(name));
    }
    receipts(b);
    transport(b);
    buyer(b);
}

fn receipts(b: &Build) {
    // No worker signing keys or Ed25519 service in the browser guest.
    let src = b.parse("worker_ed448");
    let slot = src.method("WorkerStreamReceipt", "commitment_slot");
    let mut worker = src.text[..locate(&src.text, slot)].to_owned();
    worker.push_str("}\n");
    omit(&mut worker, "use crate::receipt_pq::ReceiptPqKey;");
    for name in ["sign", "sign_in", "sign_with", "sign_with_in"] {
        omit(&mut worker, src.method("WorkerStreamReceipt", name));
    }
    b.emit("worker_ed448", &worker);

    let src = b.parse("verified_receipt");
    let mut proof =
        src.text[..locate(&src.text, "impl ReceiptProof for SignedStreamReceipt")].to_owned();
    for item in [
        "use crate::stream_dispute::{SignedStreamQueryAuth, SignedStreamReceipt};",
        "    Ed25519(SignedStreamReceipt),",
        "    impl Sealed for crate::stream_dispute::SignedStreamReceipt {}",
        "            VerifiedReceiptKind::Ed25519(_) => None,",
    ] {
        omit(&mut proof, item);
    }
    omit(&mut proof, src.method("VerifiedReceipt", "as_ed25519"));
    b.emit("verified_receipt", &proof);
}

fn transport(b: &Build) {
    // The memo is a cache. Even a cache hit must pass the native MAC,
    // shape, model and record checks. A failed write just causes a miss.
    let memo = b.parse("dpw_packed_gpu/registration");
    let mut registration = memo.before("pipeline_tests").to_owned();
    splice(
        &mut registration,
        "    if let Ok(mut f) = tempfile::",
        "\n}\n\nfn read_scales",
        r#"    let _ = std::fs::write(dir.join(format!("registration-{layer}")), &data);"#,
    );
    omit(
        &mut registration,
        "    use std::os::unix::fs::OpenOptionsExt;",
    );
    omit(
        &mut registration,
        "        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)",
    );
    b.emit(
        "registration",
        &registration.replace("tempfile::tempdir()", r#"tempfile::tempdir_in("/tmp")"#),
    );

    b.emit("private_replay", &b.read("dpw_packed_gpu/private_replay"));
    let src = b.parse("dpw_packed_gpu");
    let mut dpw = src.before("tests").to_owned();
    splice(
        &mut dpw,
        src.item("DpwPackedStream"),
        src.item("DpwPackedGpuClient"),
        "",
    );
    splice(
        &mut dpw,
        src.item("TAB_OPEN_ATTEST_DOMAIN"),
        src.item("StagedPackedKskAck"),
        "",
    );
    for name in ["registration", "private_replay"] {
        replace(
            &mut dpw,
            &format!("mod {name};"),
            &format!(r#"mod {name} {{ include!(concat!(env!("OUT_DIR"), "/{name}.rs")); }}"#),
        );
    }
    for name in [
        "connect_pinned",
        "from_stream_pinned",
        "connect_blind_pinned",
        "tab_payer",
        "register_tab_verifier",
        "register_tab_verifier_claim",
        "attach_tab_payer",
        "send_released_tab_tick",
        "pay_verified_query",
        "release_query_fee",
        "defer_verified_barrier_fee",
        "deliver_tick",
        "settle_pending_ticks",
        "resync_pending_ticks",
    ] {
        omit(&mut dpw, src.method("DpwPackedGpuClient", name));
    }
    for item in [
        "pub mod cpp_header;",
        "use dregg_onion::blind_stream::{BlindRoute, BlindStreamClient, BlindStreamConfig};",
        "use crate::binwire::PayTabTickBinResp;",
        "use crate::channel::PqTabPayer;",
        "            tab_tick_ack: None,",
        "    tab_payer: Option<DpwPackedTabPayer>,",
        "            tab_payer: None,",
    ] {
        omit(&mut dpw, item);
    }
    replace(
        &mut dpw,
        "use std::net::{Shutdown, TcpStream, ToSocketAddrs};",
        "use std::net::Shutdown; use crate::stream::Stream as DpwPackedStream;",
    );
    replace(
        &mut dpw,
        "    fn from_transport_pinned(",
        "    pub fn from_stream_pinned(",
    );
    splice(
        &mut dpw,
        "impl DpwPackedGpuSlashEvidence {",
        "/// Verified & decrypted result",
        "",
    );
    splice(&mut dpw, "    /// Post-verify", "    pub scan_ms: f64,", "");
    // Guard 32-bit frame arithmetic before slicing.
    replace(
        &mut dpw,
        "if *off + n > buf.len()",
        "if n > buf.len() - *off",
    );
    replace(
        &mut dpw,
        "if off + resp_len > reply.len()",
        "if resp_len > reply.len() - off",
    );
    // Only the escrow-funded, zero per-projection fee path. Keep the native
    // Ed448/ML-DSA and pre-decrypt checks mandatory for every projection.
    omit(&mut dpw, " && self.tab_payer.is_none()");
    splice(
        &mut dpw,
        "            // With a tab attached",
        "            self.next_qauth_seq = seq.",
        "            let seq = self.next_qauth_seq;\n",
    );
    splice(
        &mut dpw,
        "            if let Some(ref mut payer) = this.tab_payer",
        "            InferenceError::StreamRejected(reject)",
        "",
    );
    replace(&mut dpw,"self.tab_payer.is_some() && !self.cfg.unbacked_dev_payment_allowed() && stream_receipt.is_none()",
        "stream_receipt.is_none() || prep.qauth.is_none() || self.cfg.qauth.is_none()");
    splice(
        &mut dpw,
        "        // A barrier's deferred",
        "        let prep = self.prepare_packed_query(&req)?;",
        "",
    );
    splice(
        &mut dpw,
        "        // 4. ONLY AFTER",
        "        Ok(res)\n    }\n\n    /// One barrier",
        "",
    );
    replace(
        &mut dpw,
        "let mut res = self.verify_packed_reply",
        "let res = self.verify_packed_reply",
    );
    splice(
        &mut dpw,
        "        let fee = if let Some(payer)",
        "        let mut preps = Vec::with_capacity(m);",
        "        let fee = 0_u64;\n",
    );
    splice(
        &mut dpw,
        "        let ticks: Vec<TabTickFrame> = self",
        "        let mut payload = Vec::with_capacity(\n",
        "        let ticks: Vec<TabTickFrame> = Vec::new();\n",
    );
    splice(
        &mut dpw,
        "            // Whether the worker applied",
        r#"            return Err(client_err(format!("DPW1 QUERY_PACKED_MULTI refused"#,
        "",
    );
    splice(
        &mut dpw,
        "        let ack = PayTabTickBinResp {",
        "        if echo_ticks != ticks.len()",
        "        let _ack = read_arr::<16>(&reply, &mut off)?;\n",
    );
    splice(
        &mut dpw,
        "        if let Some(last) = ticks.last()",
        "        let mut subs = Vec::with_capacity(m);",
        "",
    );
    splice(
        &mut dpw,
        "        // Every query of the barrier passed:",
        "        Ok(results)\n    }",
        "",
    );
    b.emit("dpw_packed_gpu", &dpw);
}

fn buyer(b: &Build) {
    // The private decoder and byte tokenizer are the same implementations
    // as the native node. The WASI prompt always lives in a private volume.
    for name in ["private_prompt", "private_decoder"] {
        let file = format!("market/{name}");
        let mut source = if name == "private_prompt" {
            b.parse(&file).before("MAGIC").to_owned()
        } else {
            b.read(&file)
        }
        .replace("dreggference_node::", "crate::");
        if name == "private_prompt" {
            omit(&mut source, "os::unix::fs::OpenOptionsExt, ");
            omit(
                &mut source,
                ".custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)",
            );
        }
        b.emit(name, &source);
    }

    let native = b.parse("../examples/confidential_buyer");
    let mut s = native.text.clone();
    // The guest supplies private_resume and the receipt-custody imports.
    // Unix wallet sockets and the old native-only DRGBUY01 reader are absent.
    for name in ["delivery", "conditional_request", "private_resume"] {
        omit(&mut s, native.item(name));
    }
    omit(
        &mut s,
        "use dreggference_node::dpw_packed_gpu::private_replay;",
    );
    for name in ["private_prompt", "private_decoder"] {
        replace(
            &mut s,
            native.item(name),
            &format!(r#"mod {name} {{ include!(concat!(env!("OUT_DIR"), "/{name}.rs")); }}"#),
        );
    }
    replace(&mut s, "use dreggference_node::{", "use crate::{");
    splice(
        &mut s,
        "    net::{Ipv4Addr, TcpStream},",
        "    path::{Path, PathBuf},",
        "",
    );
    omit(
        &mut s,
        "    conditional_payer: Option<ShieldedPayWordPayer>,",
    );
    splice(
        &mut s,
        "        let conditional_payer =",
        "        let payer = ShieldedPayWordPayer::new(*seed",
        "",
    );
    omit(&mut s, "            conditional_payer,");
    omit(
        &mut s,
        "    conditional_accepted: Option<conditional_request::Accepted>,",
    );
    replace(&mut s, "        mut lease: Lease,", "        lease: Lease,");
    splice(
        &mut s,
        "        let conditional_accepted =",
        "        client.load_dsketch(",
        "",
    );
    omit(&mut s, "            conditional_accepted,");
    omit(&mut s, "    _lock: fs::File,");
    omit(&mut s, "            _lock: lock,");
    splice(
        &mut s,
        "        let md = fs::symlink_metadata(&dir)?;",
        "        let packed = dir.join(",
        "        if !dir.is_dir() { return Err(\"missing sketch directory\".into()); }\n",
    );
    replace(
        &mut s,
        "            build_dsketch_from_loaded(",
        r#"
            let mut local = gpu::WebGpu;
            let device: Option<&mut dyn dark_pouw::stream_reinspire::LocalR1Adjoint> =
                match env::var_os("DREGG_WEBGPU") {
                    None => None,
                    Some(value) if value == "1" => Some(&mut local),
                    _ => return Err("invalid local accelerator setting".into()),
                };
            build_dsketch_from_loaded("#,
    );
    replace(
        &mut s,
        "                &SeedSource::OsEntropy,\n                None,",
        "                &SeedSource::OsEntropy,\n                device,",
    );
    omit(
        &mut s,
        r#"        let port: u16 = env::var("POOL5_PORT")?.parse()?;"#,
    );
    splice(
        &mut s,
        "        let timeout = Duration::from_secs(15);",
        "        stream.write_all(&lease.nonce",
        "        let mut stream = crate::stream::Stream::connect()?;\n",
    );

    // The host saves receipts, the result prefix and the voucher atomically
    // before sending the voucher. WASI itself has no durable local disk.
    splice(
        &mut s,
        "        let mut staged = tempfile::NamedTempFile",
        "        payments.write_all(&wire[..])?;",
        "",
    );
    replace(
        &mut s,
        "        outbox: &Path,\n        replies:",
        "        _outbox: &Path,\n        replies:",
    );
    splice(
        &mut s,
        "        if let Some(ref accepted) = s.conditional_accepted",
        "        s.verified = n;",
        r#"        let receipt = s.client.last_receipt.as_ref()
            .ok_or_else(|| io::Error::other("missing worker receipt"))?;
        let stream_receipt = s.client.last_stream_receipt.as_ref()
            .ok_or_else(|| io::Error::other("missing signed stream receipt"))?;
        let mut pair = receipt.to_bytes().to_vec();
        pair.extend_from_slice(&stream_receipt.to_bytes());
        fs::write(s.outbox.join(format!("receipt-{n}")), pair)?;
"#,
    );
    splice(
        &mut s,
        "        let staged = tempfile::tempdir_in(outbox)?;",
        "        Ok(pin)\n",
        r#"        let dir = outbox.join(format!("step-{paid}"));
        fs::create_dir(&dir)?;
        fs::write(dir.join("result.json"), data)?;
        fs::write(dir.join("result.pin"), pin)?;
"#,
    );
    splice(
        &mut s,
        "        // Keep offline replay",
        "    let mut previous = [0; 32];\n    let mut leaves = Vec::new();",
        "        return Err(\"missing private continuation\".into());\n    }\n",
    );
    replace(
        &mut s,
        "    fs::DirBuilder::new().mode(0o700).create(outbox)?;",
        "    fs::create_dir(outbox)?;",
    );
    replace(
        &mut s,
        "        fs::DirBuilder::new().mode(0o700).create(&receipts)?;",
        "        fs::create_dir(&receipts)?;",
    );
    omit(&mut s, "        fs::File::open(outbox)?.sync_all()?;");
    replace(
        &mut s,
        "fn main() -> Result<()> {",
        "fn main() -> Result<()> {\n    dark_3pc_core::par::set_num_threads(1);",
    );
    replace(
        &mut s,
        r#"            assert_eq!(sent, fs::read(outbox.join("authorized"))?);"#,
        "            assert!(lease.payer.issue_tick(i as u32).is_err());",
    );
    b.emit(
        "buyer",
        &s.replace("tempfile::tempdir()", r#"tempfile::tempdir_in("/tmp")"#),
    );
}
