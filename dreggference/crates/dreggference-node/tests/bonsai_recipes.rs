//! Run README flags through the native dispatcher. Only loopback endpoints,
//! temporary keys, no funded balance and no worker connection required.
use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::{
    channel::PqTabPayer,
    cli_total,
    dsketch::{bonsai_dsketch_spec_from_gguf, SketchMacKey},
    paid_service::{config, PaidModel},
};
use dreggference_wire::tab_escrow::PoolTabTerms;
use solana_address::Address;
use std::path::PathBuf;

fn recipe(sub: &str, selector: &str) -> Vec<String> {
    let prefix = format!("dreggference-node {sub} ");
    let text = include_str!("../../../README.md").replace("\\\n", " ");
    let mut matches = text
        .lines()
        .filter_map(|line| line.strip_prefix(&prefix))
        .filter(|line| line.contains(selector));
    let command = matches.next().expect("missing README recipe");
    assert!(matches.next().is_none(), "ambiguous README recipe");
    command
        .split_ascii_whitespace()
        .map(str::to_string)
        .collect()
}

fn value<'a>(args: &'a [String], flag: &str) -> &'a str {
    &args[args.iter().position(|x| x == flag).expect(flag) + 1]
}

fn dispatch(mut args: Vec<String>, extra: &[&str]) -> String {
    args.extend(extra.iter().map(|s| s.to_string()));
    cli_total::run("bonsai-infer", "http://127.0.0.1:1", None, args).unwrap_err()
}

fn without(mut args: Vec<String>, flag: &str) -> Vec<String> {
    let i = args.iter().position(|x| x == flag).unwrap();
    args.drain(i..i + 2);
    args
}

fn fixture(dir: &std::path::Path, selector: &str) -> Vec<String> {
    let key = |n| {
        Ed448SigningKey::from_seed([n; 57])
            .verifying_key()
            .0
            .iter()
            .map(|v| format!("{v:02x}"))
            .collect::<String>()
    };

    recipe("bonsai-infer", selector)
        .into_iter()
        .map(|s| match s.trim_matches('"') {
            "$WORKER_ED448_HEX114" => key(54),
            "$STANDBY_ED448_HEX114" => key(55),
            "$WORKER_MLDSA44_HASH" => "42".repeat(32),
            "$STANDBY_MLDSA44_HASH" => "43".repeat(32),
            "$CHANNEL_HEX64" => "44".repeat(32),
            f if f.ends_with(".gguf") || f == "tab.session" || f == "tab.voucher" => {
                dir.join(f).display().to_string()
            }
            _ => s,
        })
        .collect::<Vec<_>>()
}

fn create(path: &std::path::Path) {
    let session = PqTabPayer::for_pool(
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
            expiry_slot: 1000,
            claim_grace_slots: 300,
            model_id: 11,
        },
        [8; 32],
    )
    .unwrap()
    .persist_to(path)
    .unwrap();
    drop(session);
}

#[test]
fn documented_buyer_flags_bind_before_model_and_payment() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("tab.session");
    create(&path);
    let paid = fixture(dir.path(), "--tab-session");
    let standby = fixture(dir.path(), "--standby-worker ");
    for args in [&paid, &standby] {
        let err = dispatch(args.clone(), &[]);
        let missing = std::io::Error::from(std::io::ErrorKind::NotFound);
        assert!(
            err.to_lowercase().contains("no such file") || err.contains(&missing.to_string()),
            "{err}"
        );
    }
    for flag in ["--mldsa44-pin", "--dispute-keypair"] {
        let err = dispatch(without(paid.clone(), flag), &[]);
        assert!(err.contains(flag), "{err}");
    }
    assert!(dispatch(without(standby, "--standby-mldsa44-pin"), &[]).contains("pin every standby"));
    for (extra, want) in [
        (["--model-id", "12"], "differs from the model"),
        (["--fee", "101"], "must match the tab"),
        (["--dsketch", "other.dsketch"], "mutually exclusive"),
        (["--prove", "stapled"], "in-process-dev"),
    ] {
        let err = dispatch(paid.clone(), &extra);
        assert!(err.contains(want), "{err}");
    }
    assert_eq!(PqTabPayer::resume(&path).unwrap().released_ticks(), 0);
    assert!(!dir.path().join("tab.voucher").exists());
}

#[test]
#[ignore = "requires pinned DREGG_BONSAI_2B_GGUF"]
fn prebuild_matches_paid_2b_worker_plan() {
    let path = PathBuf::from(std::env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let model = PaidModel::load(&path).unwrap().into_weights();
    let paid = recipe("bonsai-infer", "--tab-session");
    let build = recipe("build-dsketch", "--packed-rows");
    let direct = recipe("export-sketch", "--import-dir");
    assert_eq!(value(&paid, "--gguf"), value(&build, "--gguf"));
    assert_eq!(value(&paid, "--dsketch-cache"), value(&build, "--out"));
    assert_ne!(value(&direct, "--out"), value(&build, "--out"));
    assert_eq!(value(&paid, "--packed-gpu"), value(&build, "--packed-rows"));
    let cfg = config();
    let spec = bonsai_dsketch_spec_from_gguf(
        &path,
        cfg.stream_params(),
        cfg.crs_seed,
        value(&build, "--packed-rows").parse().unwrap(),
        true,
    )
    .unwrap();
    let plan = |stream| {
        model
            .worker_weights(false, stream)
            .iter()
            .enumerate()
            .map(|(i, w)| (w.name.clone(), i as u64))
            .collect::<Vec<_>>()
    };
    let stream = !paid.iter().any(|s| s == "--local-cpu-lm-head");
    assert_eq!(spec.tensors, plan(stream));
    assert_eq!(spec.tensors.len(), 96);
    assert_eq!(plan(true).len(), 97);
    assert_eq!(value(&paid, "--tokens"), "760,6511,314,9338,369");
    assert_eq!(value(&paid, "--chunk-w"), "8");
    assert!(paid.iter().any(|arg| arg == "--verifiable-token"));
    drop(model);

    // The explicit --dsketch form must refuse a broken prebuilt cache.
    // --dsketch-cache deliberately rebuilds it and is not used for this control.
    let dir = tempfile::tempdir().unwrap();
    let session = dir.path().join("tab.session");
    let signer = dir.path().join("client.key");
    let key = dir.path().join("sketch.key");
    let broken = dir.path().join("broken");
    create(&session);
    std::fs::write(&signer, [7u8; 57]).unwrap();
    SketchMacKey::create(&key).unwrap();
    std::fs::write(&broken, b"truncated").unwrap();
    let mut args = without(fixture(dir.path(), "--tab-session"), "--dsketch-cache");
    for (flag, file) in [("--gguf", &path), ("--dispute-keypair", &signer)] {
        let i = args.iter().position(|arg| arg == flag).unwrap();
        args[i + 1] = file.display().to_string();
    }
    args.extend(
        [
            "--dsketch",
            broken.to_str().unwrap(),
            "--sketch-keyfile",
            key.to_str().unwrap(),
            "--min-slot",
            "10",
        ]
        .map(str::to_owned),
    );
    for (result, reason) in [
        ("null", "cannot confirm current slot"),
        ("9", "precedes --min-slot"),
        ("1000", "tab expired"),
        ("10", "file too short"),
    ] {
        let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", server.local_addr().unwrap());
        let rpc = std::thread::spawn(move || {
            use std::io::{BufRead, BufReader, Read, Write};
            let (mut socket, _) = server.accept().unwrap();
            let mut reader = BufReader::new(&socket);
            let mut len = 0;
            loop {
                let mut line = String::new();
                assert!(reader.read_line(&mut line).unwrap() > 0);
                if line.trim().is_empty() {
                    break;
                }
                if let Some(s) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    len = s.trim().parse::<usize>().unwrap();
                }
            }
            let mut req = vec![0; len];
            reader.read_exact(&mut req).unwrap();
            let body = format!(r#"{{"id":1,"jsonrpc":"2.0","result":{result}}}"#);
            write!(socket,"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",body.len()).unwrap();
            String::from_utf8(req).unwrap()
        });
        let err = cli_total::run("bonsai-infer", &url, None, args.clone()).unwrap_err();
        assert!(err.contains(reason), "{result}: {err}");
        let request = rpc.join().unwrap();
        assert!(
            request.contains("getSlot") && request.contains("confirmed"),
            "{request}"
        );
        assert_eq!(PqTabPayer::resume(&session).unwrap().released_ticks(), 0);
    }
    assert_eq!(std::fs::read(broken).unwrap(), b"truncated");
    assert_eq!(PqTabPayer::resume(&session).unwrap().released_ticks(), 0);
    assert!(!dir.path().join("tab.voucher").exists());
}
