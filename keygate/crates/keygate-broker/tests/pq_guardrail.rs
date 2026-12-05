//! `#tooth`: end-to-end post-quantum guardrail admission over both the loopback
//! HTTP gateway (`x-keygate-guardrail-receipt`) and the Unix socket protocol
//! (`Client` + `Request::Present`) using the default `PqGuardrailVerifier`
//! wired into `BrokerOptions::default()` / `keygate serve`.

use base64::Engine;
use dsig_agg::xmss::XmssKey;
use dsig_certs::nfa_absence::{commit_akia_bytes, NfaAbsenceCircuit, WordSalt};
use dsig_field::rng::XofRng;
use keygate_broker::client::Client;
use keygate_broker::guardrail::{
    akia_descriptor_pin, receipt_signing_message, xmss_pk_pin, PqGuardrailReceipt,
};
use keygate_broker::{Broker, BrokerOptions, Caller, GuardrailVerifier, Listeners};
use keygate_core::config::Config;
use keygate_core::macaroon::{Caveat, GuardrailPolicy};
use keygate_core::proto::{Call, Code, Request, Response};
use keygate_core::secret::SecretBytes;
use keygate_core::Namespace;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpListener;

fn salt(seed: [u8; 32]) -> WordSalt {
    let mut rng = XofRng::from_seed(seed);
    core::array::from_fn(|_| rng.fp())
}

#[tokio::test]
async fn tooth_pq_guardrail_end_to_end_http_gateway_and_unix_socket() {
    use std::os::unix::fs::PermissionsExt;

    let upstream = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let upstream_addr = upstream.local_addr().unwrap();
    let hits = Arc::new(AtomicUsize::new(0));
    let seen_heads = Arc::new(Mutex::new(Vec::<String>::new()));
    let hits_bg = hits.clone();
    let heads_bg = seen_heads.clone();
    let upstream_task = tokio::spawn(async move {
        loop {
            let Ok((mut sock, _)) = upstream.accept().await else {
                return;
            };
            hits_bg.fetch_add(1, Ordering::SeqCst);
            let mut head = Vec::new();
            let mut b = [0u8; 1];
            while !head.ends_with(b"\r\n\r\n") {
                if sock.read_exact(&mut b).await.is_err() {
                    break;
                }
                head.push(b[0]);
            }
            let head_str = String::from_utf8_lossy(&head).to_ascii_lowercase();
            let len: usize = head_str
                .lines()
                .find_map(|l| l.strip_prefix("content-length:"))
                .and_then(|v| v.trim().parse().ok())
                .unwrap_or(0);
            let mut body = vec![0u8; len];
            if len > 0 {
                let _ = sock.read_exact(&mut body).await;
            }
            heads_bg.lock().unwrap().push(head_str);
            let reply = format!("accepted:{}", String::from_utf8_lossy(&body));
            let _ = sock
                .write_all(
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        reply.len(),
                        reply
                    )
                    .as_bytes(),
                )
                .await;
        }
    });

    let dir = tempfile::tempdir().unwrap();
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
    let state = dir.path().join("state");
    Broker::init_state(&state).unwrap();
    let cfg = Config::parse(&format!(
        r#"
[broker]
deployment = "development"
http_listen = "127.0.0.1:0"

[services.api]
origin = "http://{upstream_addr}"
methods = ["POST"]
buffered_paths = ["/"]
"#
    ))
    .unwrap();
    // Exact default options used by `keygate serve`: PqGuardrailVerifier is active out of the box.
    let broker = Broker::open(&state, cfg, BrokerOptions::default()).unwrap();
    let op = Caller { uid: None };
    broker
        .set(
            Namespace::Service,
            "api",
            SecretBytes::new(b"pq-e2e-upstream-secret-01".to_vec()),
            false,
            false,
            op,
        )
        .unwrap();

    let listeners = Listeners::bind(&broker).await.unwrap();
    let socket_path = listeners.socket_path.clone();
    let gw_addr = listeners.http_addr.unwrap();
    let serving = tokio::spawn(listeners.run(broker.clone()));

    let xmss_key = XmssKey::generate(&[0x37; 32], 5);
    let policy_id = [0x71; 32];
    let policy = GuardrailPolicy {
        policy_id,
        descriptor_pin: akia_descriptor_pin(),
        verifier_pk: xmss_pk_pin(&xmss_key.public_key()),
    };
    let token = broker
        .mint(
            "agent",
            None,
            vec![
                Caveat::GuardrailPolicy(policy),
                Caveat::MaxRequestBytes(128),
            ],
            op,
        )
        .unwrap();

    let clean_body = br#"{"action":"deploy","env":"staging"}"#;
    let leaked_body = b"aws_access_key_id=AKIAIOSFODNN7EXAMPLE";
    let s = salt([0x51; 32]);
    let mut rng = XofRng::from_seed([0x52; 32]);

    // Honest receipt for clean_body.
    let receipt =
        PqGuardrailReceipt::prove_and_sign_akia(&policy_id, &xmss_key, 0, clean_body, s, &mut rng)
            .expect("clean body proves");
    let receipt_wire = receipt.to_bytes();
    let receipt_b64 = base64::engine::general_purpose::STANDARD.encode(&receipt_wire);

    let client = reqwest::Client::builder().no_proxy().build().unwrap();
    let url = format!("http://{gw_addr}/v1/service/api/invoke");

    // 1. Missing receipt -> 403 Denied, 0 upstream hits.
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .body(clean_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 2. Leaked AWS key with replayed clean receipt -> 403 Denied.
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header("x-keygate-guardrail-receipt", &receipt_b64)
        .body(leaked_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 3. Leaked AWS key with forged empty-word WHIR proof + valid XMSS sig over leak commitment -> 403 Denied.
    let leak_commit = commit_akia_bytes(leaked_body, &s);
    let circuit = NfaAbsenceCircuit::akia();
    let empty_tr = circuit.trace(&[]).unwrap();
    let forged_proof = circuit.prove_against(&empty_tr, &s, &leak_commit, &mut rng);
    let leak_msg = receipt_signing_message(
        &policy_id,
        &policy.descriptor_pin,
        blake3::hash(leaked_body).as_bytes(),
        &leak_commit,
    );
    let forged_wire = PqGuardrailReceipt {
        xmss_pk: xmss_key.public_key(),
        xmss_sig: xmss_key.sign(1, &leak_msg),
        salt: s,
        commitment: leak_commit,
        proof: forged_proof,
    }
    .to_bytes();
    let forged_b64 = base64::engine::general_purpose::STANDARD.encode(&forged_wire);
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header("x-keygate-guardrail-receipt", &forged_b64)
        .body(leaked_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 4. Clean body with tampered WHIR proof -> 403 Denied.
    let mut bad_proof = receipt_wire.clone();
    let tail = bad_proof.len() - 1;
    bad_proof[tail] ^= 0x01;
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header(
            "x-keygate-guardrail-receipt",
            base64::engine::general_purpose::STANDARD.encode(&bad_proof),
        )
        .body(clean_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 5. Clean body with tampered XMSS signature -> 403 Denied.
    let mut bad_sig = receipt.clone();
    bad_sig.xmss_sig.wots[0][0] ^= 0x01;
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header(
            "x-keygate-guardrail-receipt",
            base64::engine::general_purpose::STANDARD.encode(bad_sig.to_bytes()),
        )
        .body(clean_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 6. Wrong policy_id in macaroon -> 403 Denied.
    let wrong_policy_token = broker
        .mint(
            "agent",
            None,
            vec![Caveat::GuardrailPolicy(GuardrailPolicy {
                policy_id: [0x99; 32],
                ..policy
            })],
            op,
        )
        .unwrap();
    let r = client
        .post(&url)
        .bearer_auth(&wrong_policy_token)
        .header("x-keygate-guardrail-receipt", &receipt_b64)
        .body(clean_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // Zero tickets and zero upstream hits across all 6 refusal cases.
    assert_eq!(hits.load(Ordering::SeqCst), 0);
    assert_eq!(broker.status().journal.tickets, 0);

    // 7. Clean body + honest PQ receipt over HTTP gateway -> 200 OK, header stripped.
    let pq_verifier = keygate_broker::PqGuardrailVerifier::new();
    pq_verifier.warm();
    let t_verify = std::time::Instant::now();
    pq_verifier
        .verify(&policy, clean_body, &receipt_wire)
        .unwrap();
    eprintln!(
        "pq_guardrail e2e verify_ms={:.2} receipt_bytes={}",
        t_verify.elapsed().as_secs_f64() * 1000.0,
        receipt_wire.len()
    );

    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header("x-keygate-guardrail-receipt", &receipt_b64)
        .body(clean_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 200);
    assert_eq!(
        r.text().await.unwrap(),
        format!("accepted:{}", String::from_utf8_lossy(clean_body))
    );
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    {
        let heads = seen_heads.lock().unwrap();
        assert_eq!(heads.len(), 1);
        assert!(!heads[0].contains("x-keygate-guardrail-receipt"));
    }

    // 8. Over the Unix socket (auto-triggers `Request::Present` for the ~199 KiB receipt
    //    even with `MaxRequestBytes(128)` on the token!): clean passes, leaked fails.
    let mut unix_client = Client::connect(&socket_path).await.unwrap();
    let unix_clean = unix_client
        .call(&Request::ServiceForward(Call {
            token: token.clone(),
            row: "api".into(),
            method: "POST".into(),
            path: "/invoke".into(),
            query: None,
            headers: vec![],
            body: clean_body.to_vec(),
            request_id: Some("unix-clean-1".into()),
            last_event_id: None,
            guardrail_receipt: Some(receipt_wire.clone()),
        }))
        .await
        .unwrap();
    match unix_clean {
        Response::Reply { status, body, .. } => {
            assert_eq!(status, 200);
            assert_eq!(
                body,
                format!("accepted:{}", String::from_utf8_lossy(clean_body)).into_bytes()
            );
        }
        Response::Error(e) => panic!("unexpected unix refusal: {e}"),
        _ => panic!("unexpected unix response"),
    }
    assert_eq!(hits.load(Ordering::SeqCst), 2);

    let unix_leaked = unix_client
        .call(&Request::ServiceForward(Call {
            token,
            row: "api".into(),
            method: "POST".into(),
            path: "/invoke".into(),
            query: None,
            headers: vec![],
            body: leaked_body.to_vec(),
            request_id: Some("unix-leaked-1".into()),
            last_event_id: None,
            guardrail_receipt: Some(receipt_wire),
        }))
        .await
        .unwrap();
    assert!(matches!(
        unix_leaked,
        Response::Error(refusal) if refusal.code == Code::Denied
    ));
    assert_eq!(hits.load(Ordering::SeqCst), 2);

    serving.abort();
    upstream_task.abort();
}
