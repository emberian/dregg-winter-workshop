"""Compile the Pool5 buyer against browser I/O, without linking node RPC or server code.

Keep registration, KSK generation, packed barrier framing, the proof constructor,
pre-decryption tests, replay, tick issuance and ACK checking in their native sources.
The named boundaries below fail the build on missing or ambiguous source anchors.
"""

from source import edit, emit, index, source, splice, until

for module in ("row_bucket", "slot_clock"):
    emit(module, source(module))
for module, name in (("http_node", "STREAM_CRS"), ("channel", "RECEIPT_MAX_SLOT_SKEW")):
    constant, = (line for line in source(module).splitlines() if line.startswith(f"pub const {name}:"))
    emit(module, constant)

# Include worker verification and QAUTH signing. Exclude worker signing and
# key derivation, and the unrelated L1 Ed25519 receipt path.
worker = until(source("worker_ed448"), "    /// The `session_id` of this receipt") + "}\n"
worker = edit(worker, "use crate::receipt_pq::ReceiptPqKey;")
worker = splice(worker, "    pub fn sign_in(self,", "    /// Both the Ed448 and")
emit("worker_ed448", worker)

proof = until(source("verified_receipt"), "impl ReceiptProof for SignedStreamReceipt")
proof = edit(proof, "use crate::stream_dispute::{SignedStreamQueryAuth, SignedStreamReceipt};")
proof = edit(proof, "    Ed25519(SignedStreamReceipt),")
proof = edit(proof, "    impl Sealed for crate::stream_dispute::SignedStreamReceipt {}")
proof = edit(proof, "            VerifiedReceiptKind::Ed25519(_) => None,")
proof = splice(proof, "    pub fn as_ed25519(", "\n}\n\nimpl ReceiptProof for WorkerStreamReceipt")
emit("verified_receipt", proof)

# Each invocation has its own private WASI volume. The cache is still bound
# to the DRGSKT04 entry, layer, shape, name and raw pinned PTQ1 weight.
memo = source("dpw_packed_gpu/registration")
memo = splice(memo, "    if let Ok(mut f) = tempfile::", "\n}\n\nfn read_scales",
              '    let _ = std::fs::write(dir.join(format!("registration-{layer}")), &data);')
memo = edit(memo, "    use std::os::unix::fs::OpenOptionsExt;")
memo = edit(memo, "        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)")
# WASI has no default temporary directory. Rust tests receive /tmp as their
# only preopen. Runtime temporary files always name their private directory.
emit("registration", memo.replace("tempfile::tempdir()", 'tempfile::tempdir_in("/tmp")'))

dpw = until(source("dpw_packed_gpu"), "#[cfg(test)]\nmod tests")
dpw = edit(dpw, "pub(crate) mod registration;",
           'pub(crate) mod registration { include!(concat!(env!("OUT_DIR"), "/registration.rs")); }')
dpw = edit(dpw, "pub mod cpp_header;")
dpw = edit(dpw, "use std::net::{Shutdown, TcpStream, ToSocketAddrs};",
           "use std::net::Shutdown; use crate::stream::Stream as DpwPackedStream;")
dpw = edit(dpw, "use dregg_onion::blind_stream::{BlindRoute, BlindStreamClient, BlindStreamConfig};")
dpw = splice(dpw, "enum DpwPackedStream {", "/// Self-contained `DPW1` binary framing client")
dpw = splice(dpw, "    /// Connect to a `llama-dark-pouw-worker`", "    fn from_transport_pinned(")
dpw = edit(dpw, "    fn from_transport_pinned(", "    pub fn from_stream_pinned(")
dpw = splice(dpw, "impl DpwPackedGpuSlashEvidence {", "/// Verified & decrypted result")
# On wasm32 untrusted u32 lengths must not wrap offset+len.
dpw = edit(dpw, "if *off + n > buf.len()", "if n > buf.len() - *off")
dpw = edit(dpw, "if off + resp_len > reply.len()", "if resp_len > reply.len() - off")

# Pool5 only. No per-projection tab on the compute connection. Keep DPW
# QUERY_PACKED_MULTI exactly as sent for a client with tab_payer == None.
dpw = edit(dpw, "use crate::binwire::PayTabTickBinResp;")
dpw = edit(dpw, "use crate::channel::PqTabPayer;")
dpw = splice(dpw, "/// Domain of the Ed448", "#[derive(Clone, Copy, Debug, PartialEq)]\npub struct StagedPackedKskAck")
dpw = splice(dpw, "    /// Post-verify", "    pub scan_ms: f64,")
dpw = edit(dpw, "            tab_tick_ack: None,")
dpw = edit(dpw, "    tab_payer: Option<DpwPackedTabPayer>,")
dpw = edit(dpw, "            tab_payer: None,")
dpw = splice(dpw, "    pub fn tab_payer(", "    /// The `QAUTH` sequence number")
dpw = splice(dpw, "    /// Register a `TabTickVerifier`", "    /// Register a raw GGUF")
dpw = splice(dpw, "    /// Stream one canonical", "    fn prepare_packed_query(")
dpw = splice(dpw, "            // With a tab attached", "            self.next_qauth_seq = seq.",
             "            let seq = self.next_qauth_seq;\n")
dpw = splice(dpw, "            if let Some(ref mut payer) = this.tab_payer",
             "            InferenceError::StreamRejected(reject)")
dpw = edit(dpw, "self.tab_payer.is_some() && !self.cfg.unbacked_dev_payment_allowed() && stream_receipt.is_none()",
           "stream_receipt.is_none() || prep.qauth.is_none() || self.cfg.qauth.is_none()")
dpw = splice(dpw, "        // A barrier's deferred", "        let prep = self.prepare_packed_query(&req)?;")
dpw = splice(dpw, "        // 4. ONLY AFTER", "        Ok(res)\n    }\n\n    /// One barrier")
dpw = splice(dpw, "        let fee = if let Some(payer)", "        let mut preps = Vec::with_capacity(m);",
             "        let fee = 0_u64;\n")
dpw = splice(dpw, "        let ticks: Vec<TabTickFrame> = self", "        let mut payload = Vec::with_capacity(\n",
             "        let ticks: Vec<TabTickFrame> = Vec::new();\n")
dpw = splice(dpw, "            // Whether the worker applied", '            return Err(client_err(format!("DPW1 QUERY_PACKED_MULTI refused')
dpw = splice(dpw, "        let ack = PayTabTickBinResp {", "        if echo_ticks != ticks.len()",
             "        let _ack = read_arr::<16>(&reply, &mut off)?;\n")
dpw = splice(dpw, "        if let Some(last) = ticks.last()", "        let mut subs = Vec::with_capacity(m);")
dpw = splice(dpw, "        // Every query of the barrier passed:", "        Ok(results)\n    }\n\n    /// Deliver one")
dpw = splice(dpw, "    /// Deliver one released tick", "    /// Pre-stage a lookahead")
dpw = edit(dpw, "let mut res = self.verify_packed_reply", "let res = self.verify_packed_reply")
emit("dpw_packed_gpu", dpw)

# The browser host owns exclusive local storage and writes each DTIK,
# its receipts and any completed token prefix durably before forwarding it.
# The private, symlink-free in-memory WASI volume has no Unix uid or flock.
buyer = until(source("../examples/confidential_buyer"), "#[cfg(test)]\nmod tests")
buyer = splice(buyer, "// Original DRGBUY01", "use dark_pouw::xof::SeedSource;")
buyer = edit(buyer, "use dreggference_node::{", "use crate::{")
buyer = splice(buyer, "    net::{Ipv4Addr, TcpStream},", "    path::{Path, PathBuf},")
buyer = edit(buyer, "        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)")
buyer = edit(buyer, "    _lock: fs::File,")
buyer = edit(buyer, "            _lock: lock,")
buyer = splice(buyer, "        let md = fs::symlink_metadata(&dir)?;", "        let packed = dir.join(",
               '        if !dir.is_dir() { return Err("missing sketch directory".into()); }\n')
# The host selects a local device before preparation starts. Preserve the
# native canary and propagate every accelerator error without a second try.
buyer = edit(buyer, "            build_dsketch_from_loaded(", """
            let mut local = gpu::WebGpu;
            let device: Option<&mut dyn dark_pouw::stream_reinspire::LocalR1Adjoint> =
                match env::var_os("DREGG_WEBGPU") {
                    None => None,
                    Some(value) if value == "1" => Some(&mut local),
                    _ => return Err("invalid local accelerator setting".into()),
                };
            build_dsketch_from_loaded(""")
buyer = edit(buyer, "                &SeedSource::OsEntropy,\n                None,",
             "                &SeedSource::OsEntropy,\n                device,")
buyer = edit(buyer, '        let port: u16 = env::var("POOL5_PORT")?.parse()?;')
buyer = splice(buyer, "        let timeout = Duration::from_secs(15);", "        stream.write_all(&lease.nonce",
               "        let mut stream = crate::stream::Stream::connect()?;\n")
buyer = splice(buyer, "        let mut staged = tempfile::NamedTempFile", "        payments.write_all(&wire[..])?;")
buyer = edit(buyer, "        outbox: &Path,\n        replies:", "        _outbox: &Path,\n        replies:")
buyer = edit(buyer, "        s.verified = n;", """
        let receipt = s.client.last_receipt.as_ref()
            .ok_or_else(|| io::Error::other("missing worker receipt"))?;
        let stream_receipt = s.client.last_stream_receipt.as_ref()
            .ok_or_else(|| io::Error::other("missing signed stream receipt"))?;
        let mut pair = receipt.to_bytes().to_vec();
        pair.extend_from_slice(&stream_receipt.to_bytes());
        fs::write(s.outbox.join(format!("receipt-{n}")), pair)?;
        s.verified = n;""")
buyer = splice(buyer, "        let staged = tempfile::tempdir_in(outbox)?;", "        Ok(pin)\n",
               """        let dir = outbox.join(format!("step-{paid}"));
        fs::create_dir(&dir)?;
        fs::write(dir.join("result.json"), data)?;
        fs::write(dir.join("result.pin"), pin)?;
""")
buyer = splice(buyer, "        // Keep offline replay", "    let mut previous = [0; 32];\n    let mut leaves = Vec::new();",
               '        return Err("missing private continuation".into());\n    }\n')
buyer = edit(buyer, "    fs::DirBuilder::new().mode(0o700).create(outbox)?;", "    fs::create_dir(outbox)?;")
buyer = edit(buyer, "        fs::DirBuilder::new().mode(0o700).create(&receipts)?;", "        fs::create_dir(&receipts)?;")
buyer = edit(buyer, "        fs::File::open(outbox)?.sync_all()?;")
buyer = edit(buyer, "fn main() -> Result<()> {", "fn main() -> Result<()> {\n    dark_3pc_core::par::set_num_threads(1);")

# Run native lease, tick, acknowledgement, tokenizer and prefix tests under
# WASI too. Here the durable copy of the voucher belongs to the host.
native = source("../examples/confidential_buyer")
tests = native[index(native, "#[cfg(test)]\nmod tests"):]
tests = edit(tests, '            assert_eq!(sent, fs::read(outbox.join("authorized"))?);',
             '            assert!(lease.payer.issue_tick(i as u32).is_err());')
emit("buyer", buyer + "\n" + tests.replace("tempfile::tempdir()", 'tempfile::tempdir_in("/tmp")'))
