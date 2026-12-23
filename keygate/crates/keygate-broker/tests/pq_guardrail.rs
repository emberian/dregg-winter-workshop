//! Guardrail admission over the loopback HTTP gateway (`x-keygate-guardrail-receipt`) and the Unix
//! socket, with the `PqGuardrailVerifier` that `BrokerOptions::default()` and `keygate serve` use.

use base64::Engine;
use dsig_agg::xmss::XmssKey;
use keygate_broker::client::Client;
use keygate_broker::guardrail::{
    akia_descriptor_pin, receipt_signing_message, xmss_pk_pin, PqGuardrailReceipt,
};
use keygate_broker::{Broker, BrokerOptions, Caller, Listeners};
use keygate_core::config::Config;
use keygate_core::token::{Caveat, GuardrailPolicy};
use keygate_core::proto::{Call, Code, Request, Response};
use keygate_core::secret::SecretBytes;
use keygate_core::Namespace;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpListener;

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
            vec![Caveat::GuardrailPolicy(policy)],
            op,
        )
        .unwrap();

    // Longer than the 128 rows of the descriptor the pin names.
    let clean_body =
        format!(r#"{{"action":"deploy","env":"staging","notes":"{}"}}"#, "ok ".repeat(3000))
            .into_bytes();
    let leaked_body = b"aws_access_key_id=AKIAIOSFODNN7EXAMPLE";
    let b64 = |bytes: &[u8]| base64::engine::general_purpose::STANDARD.encode(bytes);

    let receipt = PqGuardrailReceipt::sign_akia(&policy_id, &xmss_key, 0, &clean_body)
        .expect("the body holds no access key");
    let receipt_wire = receipt.to_bytes();
    let receipt_b64 = b64(&receipt_wire);

    let client = reqwest::Client::builder().no_proxy().build().unwrap();
    let url = format!("http://{gw_addr}/v1/service/api/invoke");

    // 1. Missing receipt -> 403 Denied, 0 upstream hits.
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .body(clean_body.clone())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 2. A body with an access key under the clean body's receipt -> 403 Denied.
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header("x-keygate-guardrail-receipt", &receipt_b64)
        .body(leaked_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 3. A body with an access key that the policy's own key signed -> 403 Denied.
    let leak_msg = receipt_signing_message(&policy_id, &policy.descriptor_pin, leaked_body);
    let signed_leak = PqGuardrailReceipt {
        xmss_pk: xmss_key.public_key(),
        xmss_sig: xmss_key.sign(1, &leak_msg),
    };
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header("x-keygate-guardrail-receipt", b64(&signed_leak.to_bytes()))
        .body(leaked_body.as_slice())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 4. Clean body, edited signature -> 403 Denied.
    let mut bad_sig = receipt.clone();
    bad_sig.xmss_sig.wots[0][0] ^= 0x01;
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header(
            "x-keygate-guardrail-receipt",
            b64(&bad_sig.to_bytes()),
        )
        .body(clean_body.clone())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // 5. Another policy_id in the token -> 403 Denied.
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
        .body(clean_body.clone())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 403);

    // No refusal opened a ticket or reached the upstream.
    assert_eq!(hits.load(Ordering::SeqCst), 0);
    assert_eq!(broker.status().journal.tickets, 0);

    // 6. Clean body and its receipt over the HTTP gateway -> 200, the receipt not forwarded.
    let r = client
        .post(&url)
        .bearer_auth(&token)
        .header("x-keygate-guardrail-receipt", &receipt_b64)
        .body(clean_body.clone())
        .send()
        .await
        .unwrap();
    assert_eq!(r.status(), 200);
    assert_eq!(
        r.text().await.unwrap(),
        format!("accepted:{}", String::from_utf8_lossy(&clean_body))
    );
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    {
        let heads = seen_heads.lock().unwrap();
        assert_eq!(heads.len(), 1);
        assert!(!heads[0].contains("x-keygate-guardrail-receipt"));
    }

    // 7. The same over the Unix socket.
    let mut unix_client = Client::connect(&socket_path).await.unwrap();
    let unix_clean = unix_client
        .call(&Request::ServiceForward(Call {
            token: token.clone(),
            row: "api".into(),
            method: "POST".into(),
            path: "/invoke".into(),
            query: None,
            headers: vec![],
            body: clean_body.clone(),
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
                format!("accepted:{}", String::from_utf8_lossy(&clean_body)).into_bytes()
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
