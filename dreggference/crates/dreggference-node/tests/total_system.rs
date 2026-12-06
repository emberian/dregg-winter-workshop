// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-process system tests over real TCP, driving the `dreggference-node` binary:
//!
//! 1. four `shard-serve` processes (SEV-SNP under two operators, TDX, Nitro) forming a
//!    `(t = 1, N = 4, e = 1)` quorum, each presenting vendor-native evidence under a synthetic PKI
//!    whose root the client pins from disk, and one `serve` worker process on real Bonsai `PTQ1_0`
//!    tiles; the quorum decrypts to exactly `X * W`;
//! 2. (`--ignored`, needs `$DRGNODE_SMOLLM_DIR`) confidential `SmolLM2-135M-Instruct` text
//!    generation against a `chat-serve` process, token-for-token equal to the in-process
//!    reference, through the shard quorum, through a keygate-protocol signer, and under a
//!    passkey-delegated channel key.

use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dreggference_node::binwire::decode_cosigned_bin;
use dreggference_node::inference::{Ptq1MatrixWorker, PTJ1_K};
use dreggference_wire::channel::ChannelState;
use tee_verify_core::synthetic::{self, Pki};
use tee_verify_core::TeeVendor;
use dsig_field::dcbor::{self, Cbor};
use ed25519_dalek::{Signature, Signer as _, SigningKey, VerifyingKey};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "bonsai_column/mod.rs"]
mod bonsai_column;
mod passkey_fixture;
mod synthetic_llama;

const BIN: &str = env!("CARGO_BIN_EXE_dreggference-node");

/// A daemon this test started; stopped through its own handle.
struct Daemon {
    child: Child,
    banner: String,
}

impl Daemon {
    fn spawn(args: &[&str]) -> Self {
        let mut child = Command::new(BIN).args(args).stdout(Stdio::piped()).spawn().unwrap();
        let mut banner = String::new();
        BufReader::new(child.stdout.take().unwrap()).read_line(&mut banner).unwrap();
        assert!(!banner.is_empty(), "daemon {args:?} exited without a banner");
        eprintln!("[daemon] {}", banner.trim_end());
        Self { child, banner }
    }

    fn field(&self, name: &str) -> String {
        field(&self.banner, name)
    }
}

impl Drop for Daemon {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn field(text: &str, name: &str) -> String {
    text.split_whitespace()
        .find_map(|w| w.strip_prefix(&format!("{name}=")))
        .unwrap_or_else(|| panic!("no {name}= in {text}"))
        .to_string()
}

fn run(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().unwrap()
}

fn ok(args: &[&str]) -> String {
    let out = run(args);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "{args:?}\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    eprintln!("{}", stdout.trim_end());
    stdout
}

fn fails(args: &[&str]) -> String {
    let out = run(args);
    assert!(!out.status.success(), "{args:?} should fail\n{}", String::from_utf8_lossy(&out.stdout));
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    eprintln!("{}", err.trim_end());
    err
}

fn keypair_file(dir: &Path, name: &str) -> (String, Keypair) {
    let kp = Keypair::new();
    let path = dir.join(name);
    std::fs::write(&path, serde_json::to_vec(&kp.to_bytes().to_vec()).unwrap()).unwrap();
    (path.to_str().unwrap().to_string(), kp)
}

const VENDORS: [&str; 3] = ["snp", "tdx", "nitro"];
/// The quorum's shards: every vendor once, then a second SEV-SNP shard under another operator.
const SHARDS: [&str; 4] = ["snp", "tdx", "nitro", "snp"];

fn pki_dir(dir: &Path, v: &str) -> String {
    dir.join(format!("{v}.pki")).to_str().unwrap().to_string()
}

fn root_file(dir: &Path, v: &str) -> String {
    dir.join(format!("{v}-root.der")).to_str().unwrap().to_string()
}

fn vendor(v: &str) -> TeeVendor {
    match v {
        "snp" => TeeVendor::AmdSevSnp,
        "tdx" => TeeVendor::IntelTdx,
        _ => TeeVendor::AwsNitro,
    }
}

/// A fresh `root -> int -> leaf` chain for `v` in the vendor's curve, written as the four files
/// `shard-serve --evidence-pki` reads plus the root alone for `--pin-anchor`.
fn write_pki(dir: &Path, v: &str, tag: &str) -> Pki {
    let pki = synthetic::vendor_pki(vendor(v), tag);
    pki.write_dir(Path::new(&pki_dir(dir, v))).unwrap();
    std::fs::write(root_file(dir, v), &pki.root).unwrap();
    pki
}

struct Quorum {
    dir: PathBuf,
    shards: Vec<Daemon>,
}

impl Quorum {
    fn spawn(dir: &Path) -> Self {
        for v in VENDORS {
            write_pki(dir, v, v);
        }
        let shards = SHARDS
            .iter()
            .enumerate()
            .map(|(i, v)| {
                // Each shard answers as its own staked operator (57-byte Ed448 seed, 114 hex digits).
                let key = dir.join(format!("operator{i}.key"));
                std::fs::write(&key, format!("{:02x}", i + 1).repeat(57)).unwrap();
                let pq_root = format!("{:02x}", 0x40 + i).repeat(32);
                Daemon::spawn(&[
                    "shard-serve",
                    "--listen",
                    "127.0.0.1:0",
                    "--vendor",
                    v,
                    "--evidence-pki",
                    &pki_dir(dir, v),
                    "--operator-key",
                    key.to_str().unwrap(),
                    "--pq-root",
                    &pq_root,
                ])
            })
            .collect();
        Self { dir: dir.to_path_buf(), shards }
    }

    /// `--shard`/`--pin-anchor` for every vendor, pinning each PKI's root, and the daemons'
    /// measurement (the executable's SHA-384) as the only allowed one.
    fn flags(&self) -> Vec<String> {
        let mut f = Vec::new();
        for (i, (v, d)) in SHARDS.iter().zip(&self.shards).enumerate() {
            f.extend(["--shard".into(), format!("{v}/operator{i}={}", d.field("addr"))]);
            if i < VENDORS.len() {
                f.extend(["--pin-anchor".into(), format!("{v}={}", root_file(&self.dir, v))]);
            }
        }
        // Four shards on three silicon vendors put two on SEV-SNP: say so explicitly.
        f.extend(["--quorum-max-per-silicon".into(), "2".into()]);
        f.extend(["--allow-binary".into(), self.shards[0].field("measurement")]);
        f
    }
}

fn with<'a>(base: &[&'a str], extra: &'a [String]) -> Vec<&'a str> {
    base.iter().copied().chain(extra.iter().map(String::as_str)).collect()
}

#[test]
fn four_shard_processes_and_a_worker_process_decrypt_exactly() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let path = |n: &str| d.join(n).to_str().unwrap().to_string();
    let weights = bonsai_column::packed_weights();
    std::fs::write(path("w.ptq1"), &weights).unwrap();
    let (worker_kp, _) = keypair_file(d, "worker.json");
    let (user_kp, _) = keypair_file(d, "user.json");
    let program = Address::new_unique().to_string();
    ok(&["export-sketch", "--weights", &path("w.ptq1"), "--dim-n", "128", "--max-rows", "2", "--out", &path("m.sketch")]);

    let quorum = Quorum::spawn(d);
    let serve = |cheat: bool| {
        let (w, kp) = (path("w.ptq1"), worker_kp.clone());
        let mut args = vec![
            "--program-id", &program, "serve", "--listen", "127.0.0.1:0", "--weights", &w, "--dim-n", "128",
            "--max-rows", "2", "--keypair", &kp,
        ];
        if cheat {
            args.extend(["--cheat-cell", "1:7"]);
        }
        Daemon::spawn(&args)
    };
    let worker = serve(false);
    let pids: std::collections::BTreeSet<u32> =
        quorum.shards.iter().chain([&worker]).map(|d| d.child.id()).collect();
    assert_eq!(pids.len(), 5, "four shards and one worker are five processes");

    let k = PTJ1_K;
    let x: Vec<i8> = (0..2 * k).map(|i| ((i * 31 + i / 7) % 9) as i8 - 4).collect();
    std::fs::write(path("x.i8"), x.iter().map(|&v| v as u8).collect::<Vec<_>>()).unwrap();
    let w = Ptq1MatrixWorker::new_with_k(2, k as u32, 128)
        .unwrap()
        .with_weight_tiles(weights.clone())
        .unwrap()
        .decode_int_weights()
        .unwrap();
    let expected: Vec<i64> = (0..2)
        .flat_map(|r| {
            let (x, w) = (&x, &w);
            (0..128).map(move |c| (0..k).map(|i| i64::from(x[r * k + i]) * i64::from(w[i * 128 + c])).sum::<i64>())
        })
        .collect();

    let channel = Address::new_unique().to_string();
    let flags = quorum.flags();
    let url = worker.field("url");
    let (sketch, input, out) = (path("m.sketch"), path("x.i8"), path("y.i64"));
    let query = |url: &str, flags: &[String]| -> Vec<String> {
        with(
            &[
                "quorum-query", "--worker", url, "--channel", &channel, "--keypair", &user_kp, "--sketch", &sketch,
                "--input", &input, "--out", &out, "--deposit-cap", "1000000", "--prompts", "2",
            ],
            flags,
        )
        .into_iter()
        .map(String::from)
        .collect()
    };
    let refs = |v: &[String]| -> Vec<String> { v.to_vec() };
    let good = refs(&query(&url, &flags));
    let stdout = ok(&good.iter().map(String::as_str).collect::<Vec<_>>());
    assert!(stdout.contains("quorum attested | shards=4 live=4 t=1 e=1 round=4 distinct_vendors=3"), "{stdout}");
    assert!(stdout.contains("local_sk_reads=0"), "{stdout}");
    let got: Vec<i64> = std::fs::read(&out)
        .unwrap()
        .chunks_exact(8)
        .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    assert_eq!(got, expected, "quorum decryption must equal X * W");

    // A measurement not on the allowlist, a root the client does not pin, a vendor with no
    // pinned root at all, and a vendor floor that two shards cannot meet. Flags are
    // [--shard V/op=addr --pin-anchor V=file] x3, --shard snp/op=addr, --quorum-max-per-silicon 2,
    // then --allow-binary HEX. With N = t + 1 + 2e every shard must attest.
    let foreign = root_file(d, "snp-foreign");
    std::fs::write(&foreign, &synthetic::vendor_pki(TeeVendor::AmdSevSnp, "foreign").root).unwrap();
    let refused = |mutate: &dyn Fn(&mut Vec<String>), why: &str| {
        let mut f = flags.clone();
        mutate(&mut f);
        let a = query(&url, &f);
        let err = fails(&a.iter().map(String::as_str).collect::<Vec<_>>());
        assert!(err.contains(why), "{err}");
    };
    refused(&|f| *f.last_mut().unwrap() = "00".repeat(48), "not in the governance allowlist");
    refused(
        &|f| f[3] = format!("snp={foreign}"),
        "AmdSevSnp evidence does not verify: chain does not end at a pinned root",
    );
    refused(
        &|f| {
            f.drain(2..4);
        },
        "no pinned attestation root for AmdSevSnp",
    );
    refused(&|f| f.extend(["--min-vendors".into(), "4".into()]), "3 distinct vendors attested, 4 required");
    refused(&|f| { f.drain(f.len() - 4..f.len() - 2); }, "2 shards on AmdSevSnp silicon, at most 1 allowed");

    // A worker that flips one coefficient is refused before payment and before any shard unmasks.
    let cheat = serve(true);
    let a = query(&cheat.field("url"), &flags);
    let err = fails(&a.iter().map(String::as_str).collect::<Vec<_>>());
    assert!(err.contains("REJECTED pre-decrypt seq=1"), "{err}");
}

// ---------------------------------------------------------------------------------------------
// Text generation
// ---------------------------------------------------------------------------------------------

/// A broker speaking keygate's channel protocol (`channel-status`, `channel-sign`) over a Unix
/// socket. It is a test double: it applies no policy.
fn protocol_keygate(sock: &Path, key: SigningKey) {
    let listener = UnixListener::bind(sock).unwrap();
    std::thread::spawn(move || {
        for conn in listener.incoming() {
            let Ok(mut conn) = conn else { break };
            let mut len = [0u8; 4];
            conn.read_exact(&mut len).unwrap();
            let mut buf = vec![0u8; u32::from_be_bytes(len) as usize];
            conn.read_exact(&mut buf).unwrap();
            let req: serde_json::Value = serde_json::from_slice(&buf).unwrap();
            let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
            let pk = hex(&key.verifying_key().to_bytes());
            let resp = match req["op"].as_str().unwrap() {
                "channel-status" => serde_json::json!({ "type": "channel", "signer_pubkey": pk }),
                "channel-sign" => {
                    let raw = BASE64.decode(req["action"].as_str().unwrap()).unwrap();
                    let Some(Cbor::Array(a)) = dcbor::decode(&raw) else { panic!("action") };
                    let uint = |v: &Cbor| match v {
                        Cbor::Uint(u) => *u,
                        _ => panic!("uint"),
                    };
                    let bytes = |v: &Cbor| -> [u8; 32] {
                        match v {
                            Cbor::Bytes(b) => b[..].try_into().unwrap(),
                            _ => panic!("bytes"),
                        }
                    };
                    let state = ChannelState {
                        seq: uint(&a[2]),
                        cum_fee: uint(&a[3]),
                        settled_mmr_root: bytes(&a[5]),
                        receipt_leaf: bytes(&a[6]),
                    };
                    let msg = state.message(&bytes(&a[1]));
                    serde_json::json!({
                        "type": "channel-signed",
                        "signer_pubkey": pk,
                        "message": BASE64.encode(msg),
                        "signature": hex(&key.sign(&msg).to_bytes()),
                    })
                }
                other => panic!("unexpected op {other}"),
            };
            let raw = serde_json::to_vec(&resp).unwrap();
            conn.write_all(&(raw.len() as u32).to_be_bytes()).unwrap();
            conn.write_all(&raw).unwrap();
        }
    });
}

fn line(stdout: &str, prefix: &str) -> String {
    stdout.lines().find(|l| l.starts_with(prefix)).unwrap_or_else(|| panic!("no {prefix} in {stdout}")).to_string()
}

#[test]
fn confidential_chat_on_a_synthetic_llama_equals_the_reference() {
    let dir = tempfile::tempdir().unwrap();
    let model = dir.path().join("model");
    synthetic_llama::write(&model);
    chat_system(dir.path(), &model, 4);
}

#[test]
#[ignore = "needs SmolLM2-135M-Instruct in $DRGNODE_SMOLLM_DIR; tens of minutes of CPU"]
fn confidential_smollm_chat_equals_the_reference_token_for_token() {
    let model = PathBuf::from(std::env::var("DRGNODE_SMOLLM_DIR").expect("DRGNODE_SMOLLM_DIR"));
    let max_new = std::env::var("DRGNODE_MAX_NEW").map_or(8, |v| v.parse().unwrap());
    let dir = tempfile::tempdir().unwrap();
    chat_system(dir.path(), &model, max_new);
}

/// `chat-serve`, four shards and `chat-query` processes over one model directory.
fn chat_system(d: &Path, model: &Path, max_new: usize) {
    let model = model.to_str().unwrap();
    let path = |n: &str| d.join(n).to_str().unwrap().to_string();
    let (worker_kp, worker) = keypair_file(d, "worker.json");
    let (user_kp, user) = keypair_file(d, "user.json");
    let (signer_kp, signer) = keypair_file(d, "signer.json");
    let signer = signer.pubkey().to_string();
    let program = Address::new_unique().to_string();
    let client = path("client");
    ok(&["chat-export", "--model-dir", model, "--out-dir", &client, "--sign-keypair", &signer_kp]);

    // The client directory holds no projection tensor.
    let core = std::fs::read(Path::new(&client).join("client_core.safetensors")).unwrap();
    let header = usize::try_from(u64::from_le_bytes(core[..8].try_into().unwrap())).unwrap();
    assert!(!String::from_utf8_lossy(&core[8..8 + header]).contains("_proj"));
    assert!(!Path::new(&client).join("model.safetensors").exists());

    let serve = |extra: &[&str]| {
        let mut args = vec![
            "--program-id", &program, "chat-serve", "--listen", "127.0.0.1:0", "--model-dir", model, "--keypair", &worker_kp,
        ];
        args.extend_from_slice(extra);
        Daemon::spawn(&args)
    };
    let server = serve(&[]);
    let addr = server.field("addr");
    let quorum = Quorum::spawn(d);
    let max_new = max_new.to_string();

    let keygate_key = SigningKey::from_bytes(&[0x6b; 32]);
    let sock = d.join("keygate.sock");
    protocol_keygate(&sock, keygate_key.clone());
    let sock = sock.to_str().unwrap().to_string();

    let cases: [(&str, Vec<String>, [u8; 32]); 2] = [
        (
            "What is the capital of France?",
            [vec!["--keypair".to_string(), user_kp.clone()], quorum.flags()].concat(),
            user.pubkey().to_bytes(),
        ),
        (
            "How many r's are in strawberry?",
            vec!["--keygate-sock".to_string(), sock],
            keygate_key.verifying_key().to_bytes(),
        ),
    ];
    for (i, (prompt, flags, user_pk)) in cases.iter().enumerate() {
        let channel = Address::new_unique();
        let voucher = path(&format!("voucher{i}.bin"));
        let channel_s = channel.to_string();
        let got = ok(&with(
            &[
                "chat-query", "--worker", &addr, "--client-dir", &client, "--pin-signer", &signer, "--channel",
                &channel_s, "--prompt", prompt, "--max-new", &max_new, "--voucher-out", &voucher,
            ],
            flags,
        ));
        let reference = ok(&["chat-reference", "--model-dir", model, "--prompt", prompt, "--max-new", &max_new]);
        assert_eq!(line(&got, "token_ids="), line(&reference, "token_ids="), "{prompt}");
        assert_eq!(line(&got, "text="), line(&reference, "text="));
        let summary = line(&got, "chat-query OK");
        assert_eq!(field(&summary, "local_sk_reads") == "0", i == 0, "{summary}");
        assert_eq!(field(&summary, "vouchers"), field(&summary, "projections"));

        // The final voucher is co-signed over the 127-byte channel state by both parties.
        let cs = decode_cosigned_bin(&std::fs::read(&voucher).unwrap()).unwrap();
        let msg = cs.state.message(channel.as_array());
        assert_eq!(msg.len(), 127);
        for (pk, sig) in [(*user_pk, cs.user_signature), (worker.pubkey().to_bytes(), cs.worker_signature)] {
            VerifyingKey::from_bytes(&pk).unwrap().verify_strict(&msg, &Signature::from_bytes(&sig)).unwrap();
        }
        assert_eq!(cs.state.cum_fee.to_string(), field(&summary, "cum_fee"));
    }

    drop(server);

    // A worker that pins a passkey serves only the channel key that passkey delegated.
    let passkey = passkey_fixture::Credential::new(7);
    let (chan_kp, chan) = keypair_file(d, "pk_chan.json");
    let channel_addr = Address::new_unique();
    let channel = channel_addr.to_string();
    let scope = panzk_passkey::delegation::ChannelDelegationScope {
        channel_id: channel_addr.to_bytes(),
        spend_cap: 100_000_000,
        expiry_epoch: 10,
    };
    let delegated = passkey.delegate_unlinkable(chan.pubkey().to_bytes(), 1, scope, [0x42; 32]);
    let commitment: String = delegated.key_commitment.iter().map(|b| format!("{b:02x}")).collect();
    let pinned = serve(&[
        "--passkey-commitment", &commitment, "--passkey-rp-id", passkey_fixture::RP_ID, "--passkey-origin",
        passkey_fixture::ORIGIN,
    ]);
    let bundle = path("delegation.drgdel");
    std::fs::write(&bundle, delegated.to_bytes()).unwrap();
    let addr = pinned.field("addr");
    let base = [
        "chat-query", "--worker", &addr, "--client-dir", &client, "--pin-signer", &signer, "--channel", &channel,
        "--keypair", &chan_kp, "--prompt", "What is the capital of France?", "--max-new", "2",
    ];
    let err = fails(&base);
    assert!(err.contains("no accepted passkey delegation"), "{err}");
    let got = ok(&with(&base, &["--passkey-bundle".to_string(), bundle]));
    let reference = ok(&["chat-reference", "--model-dir", model, "--prompt", "What is the capital of France?", "--max-new", "2"]);
    assert_eq!(line(&got, "token_ids="), line(&reference, "token_ids="));
    drop(pinned);

    // A worker that flips one coefficient of the first matrix gets no signature and causes no
    // decryption, locally or on the shards.
    let cheat = serve(&["--cheat-matrix", "0"]);
    let addr = cheat.field("addr");
    let flags = quorum.flags();
    for extra in [flags.clone(), Vec::new()] {
        // The refused answer stays unpaid, so the worker serves that channel nothing more.
        let channel = Address::new_unique().to_string();
        let err = fails(&with(
            &[
                "chat-query", "--worker", &addr, "--client-dir", &client, "--pin-signer", &signer, "--channel",
                &channel, "--keypair", &user_kp, "--prompt", "hello", "--max-new", "1",
            ],
            &extra,
        ));
        assert!(
            err.contains("REJECTED pre-decrypt at matrix 0 seq 1")
                && err.contains("vouchers_signed=0 sk_reads_total=0 quorum_unmask_rounds=0"),
            "{err}"
        );
    }
}
