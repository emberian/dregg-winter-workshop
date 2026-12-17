//! Abrupt child-process exits with real file locks, signed packets and the
//! loopback bank fixture. No private RPC endpoint or validator required.
use super::*;
use std::{cell::Cell, process};

thread_local! {
    static ARMED: Cell<Option<&'static str>> = const { Cell::new(None) };
}

const EXIT: i32 = 79;
const CHILD: &str = "DREGG_TEST_PAYWORD_CUT";

pub(in crate::chain::payword) fn cut(point: &str) {
    if ARMED.get() == Some(point) {
        // No Rust stack unwinding or Drop. The OS must release the book lock.
        process::exit(EXIT);
    }
}

fn payer() -> Keypair {
    Keypair::new_from_array([71; 32])
}

fn hash(tag: u8) -> Reply {
    (
        "getLatestBlockhash",
        json!({"value":{"blockhash":Hash::new_from_array([tag;32]).to_string(),"lastValidBlockHeight":250}}),
    )
}

fn retry() -> Vec<Reply> {
    vec![
        genesis(),
        status(Value::Null),
        ("isBlockhashValid", json!({"value":true})),
        ("sendTransaction", json!("echo")),
    ]
}

fn success(slot: u64) -> Reply {
    status(json!({"slot":slot,"confirmationStatus":"confirmed","err":null}))
}

fn child(phase: &str) -> ! {
    let payer = payer();
    let path = Path::new("sponsor");
    let job: Job =
        serde_json::from_reader(std::io::BufReader::new(File::open("job").unwrap())).unwrap();
    let (_, pool, _) = fixture();
    let stage = account(job.route.verifier, &verified_stage(&job, &payer));
    let arm = |point| ARMED.set(Some(point));
    match phase {
        "approved" => {
            SponsorBook::create(path, payer.pubkey(), 10_000).unwrap();
        }
        "prepared" => {
            let (mut rpc, _) = mock(vec![
                genesis(),
                bank(51, json!([stage, pool, null])),
                hash(1),
            ]);
            arm("prepared");
            let _ = job.step(&mut rpc, &payer, path);
            panic!("did not exit before send");
        }
        "delivered" => {
            let (mut rpc, _) = mock_delivery(retry(), |params| {
                // Server has verified the signature but has not replied.
                std::fs::write("delivery", params[0].as_str().unwrap()).unwrap();
                process::exit(EXIT);
            });
            let _ = job.step(&mut rpc, &payer, path);
            panic!("did not exit on delivery");
        }
        "response" => {
            let (mut rpc, server) = mock(retry());
            let Progress::Pending(signature) = job.step(&mut rpc, &payer, path).unwrap() else {
                panic!("missing acknowledgement");
            };
            let calls = server.join().unwrap();
            assert_eq!(calls[1][0][0], signature);
            assert_eq!(calls[3][0], std::fs::read_to_string("delivery").unwrap());
        }
        "cancelled" => {
            let (mut rpc, _) = mock(vec![genesis()]);
            arm("cancelled");
            let _ = job.close(&mut rpc, &payer, path);
            panic!("did not exit on cancel");
        }
        "confirmed" => {
            let (mut rpc, _) = mock(vec![
                genesis(),
                success(56),
                bank(56, json!([marker(&job, 56)])),
            ]);
            arm("confirmed");
            let _ = job.close(&mut rpc, &payer, path);
            panic!("did not exit after checking marker");
        }
        "closing" => {
            let (mut rpc, _) = mock(vec![
                genesis(),
                bank(58, json!([stage, pool, null])),
                hash(2),
            ]);
            arm("prepared");
            let _ = job.close(&mut rpc, &payer, path);
            panic!("did not exit before close send");
        }
        "closed" => {
            let (mut rpc, server) = mock(vec![genesis(), success(61)]);
            assert_eq!(job.close(&mut rpc, &payer, path).unwrap(), Progress::Closed);
            server.join().unwrap();
        }
        _ => panic!("unknown interruption"),
    }
    process::exit(EXIT)
}

fn interrupt(dir: &Path, phase: &str) {
    let module = module_path!().split_once("::").unwrap().1;
    let result = process::Command::new(std::env::current_exe().unwrap())
        .current_dir(dir)
        .env(CHILD, phase)
        .args([
            "--exact",
            &format!("{module}::abrupt_exit_preserves_payment_or_cleanup"),
        ])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(EXIT), "{phase}: {result:?}");
}

#[test]
fn abrupt_exit_preserves_payment_or_cleanup() {
    if let Ok(phase) = std::env::var(CHILD) {
        child(&phase);
    }
    let payer = payer();
    let (job, _, _) = fixture();
    for landed in [true, false] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let path = root.join("sponsor");
        std::fs::write(root.join("job"), serde_json::to_vec(&job).unwrap()).unwrap();
        let read = || SponsorBook::read(&path).unwrap();
        interrupt(root, "approved");
        assert!(SponsorBook::create(&path, payer.pubkey(), 20_000).is_err());
        assert_eq!((read().budget(), read().committed()), (10_000, 0));
        interrupt(root, "prepared");
        let book = read();
        let pending = book.states().next().unwrap().pending.as_ref().unwrap();
        assert!(pending.kind == Kind::Consume);
        assert_eq!(
            (book.committed(), book.cleanup_reserve(), book.unresolved()),
            (5_000, 5_000, 1)
        );
        let original = std::fs::read(&path).unwrap();
        interrupt(root, "delivered");
        assert_eq!(
            std::fs::read_to_string(root.join("delivery")).unwrap(),
            pending.bytes
        );
        interrupt(root, "response");
        assert_eq!(std::fs::read(&path).unwrap(), original);
        interrupt(root, "cancelled");
        assert!(read().states().next().unwrap().cancelling);

        // A stale settlement controller gets no send, even with a valid blockhash.
        let mut script = retry();
        script.pop();
        let (mut rpc, server) = mock(script);
        assert_eq!(
            job.step(&mut rpc, &payer, &path).unwrap(),
            Progress::Pending(pending.signature.clone())
        );
        server.join().unwrap();
        if landed {
            interrupt(root, "confirmed");
            assert_eq!(read().unresolved(), 1);
            let (mut rpc, server) = mock(vec![
                genesis(),
                success(56),
                bank(57, json!([marker(&job, 56)])),
            ]);
            assert_eq!(
                job.step(&mut rpc, &payer, &path).unwrap(),
                Progress::Confirmed {
                    signature: pending.signature.clone(),
                    slot: 56
                }
            );
            let calls = server.join().unwrap();
            assert_eq!(calls[1][0][0], pending.signature);
            // Tie the signed consumer to the exact marker queried on recovery.
            let signed = BASE64.decode(&pending.bytes).unwrap();
            let tx: solana_transaction::versioned::VersionedTransaction =
                wincode::deserialize(&signed).unwrap();
            let ix = &tx.message.instructions()[0];
            assert_eq!(ix.data, job.args);
            let (args, _) = job.statement().unwrap();
            let (marker_key, _) = dreggference_sdk::coreceipt_flash::pool5_nullifier_pda(
                &job.route.program.into(),
                &job.route.pool_id,
                &args.nullifier,
            );
            assert_eq!(
                tx.message.static_account_keys()[ix.accounts[3] as usize],
                marker_key
            );
            assert_eq!(calls[2][0], json!([marker_key.to_string()]));
            assert_eq!(calls[2][1]["minContextSlot"], 56);
            let b = read();
            assert_eq!(
                (b.committed(), b.cleanup_reserve(), b.unresolved()),
                (5_000, 0, 0)
            );
            continue;
        }

        // No receipt from a missing status. Even past expiry the original fee stays charged.
        let (mut rpc, server) = mock(vec![
            genesis(),
            status(Value::Null),
            ("isBlockhashValid", json!({"value":false})),
            ("getBlockHeight", json!(251)),
            genesis(),
        ]);
        assert!(job
            .close(&mut rpc, &payer, &path)
            .unwrap_err()
            .to_string()
            .contains("expired"));
        assert!(job
            .step(&mut rpc, &payer, &path)
            .unwrap_err()
            .to_string()
            .contains("cancellation"));
        server.join().unwrap();
        interrupt(root, "closing");
        let b = read();
        assert_eq!(
            (b.committed(), b.cleanup_reserve(), b.unresolved()),
            (10_000, 0, 2)
        );
        let close = b.states().next().unwrap().pending.as_ref().unwrap();
        assert!(close.kind == Kind::Close);
        let (mut rpc, server) = mock(retry());
        assert_eq!(
            job.close(&mut rpc, &payer, &path).unwrap(),
            Progress::Pending(close.signature.clone())
        );
        assert_eq!(server.join().unwrap()[3][0], close.bytes);
        interrupt(root, "closed");
        let (mut rpc, server) = mock(vec![genesis()]);
        assert_eq!(job.step(&mut rpc, &payer, &path).unwrap(), Progress::Closed);
        server.join().unwrap();
        let b = read();
        assert_eq!(
            (b.committed(), b.cleanup_reserve(), b.unresolved()),
            (10_000, 0, 1)
        );
        assert!(b.states().next().unwrap().settled.is_none());
    }
}

#[test]
fn failed_close_spends_one_ticket_and_retry_needs_exact_new_authority() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    let payer = payer();
    let (job, pool, _) = fixture();
    let stage = account(job.route.verifier, &verified_stage(&job, &payer));
    let snapshot = |slot| bank(slot, json!([stage, pool, null]));
    SponsorBook::create(&path, payer.pubkey(), 5_000).unwrap();
    // Recover an existing stage. The first close was delivered but failed.
    let (mut rpc, server) = mock(vec![
        genesis(),
        snapshot(54),
        hash(9),
        ("sendTransaction", json!("echo")),
        genesis(),
        status(json!({"slot":55,"confirmationStatus":"confirmed","err":"failed"})),
    ]);
    let Progress::Pending(first) = job.close(&mut rpc, &payer, &path).unwrap() else {
        panic!("expected close packet");
    };
    let retried = job.close(&mut rpc, &payer, &path);
    assert!(
        matches!(retried, Err(ChainError::TransactionFailed { .. })),
        "{retried:?}"
    );
    server.join().unwrap();
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!(
        (book.committed(), book.cleanup_reserve(), book.unresolved()),
        (5_000, 0, 0)
    );
    assert!(book.states().next().unwrap().cancelling);

    // An approval is absolute, including when the reply to raise-limit is lost.
    for limit in [5_000, 9_999, 9_999] {
        SponsorBook::raise_limit(&path, payer.pubkey(), limit).unwrap();
        let (mut rpc, server) = mock(vec![genesis(), snapshot(56)]);
        assert!(job
            .close(&mut rpc, &payer, &path)
            .unwrap_err()
            .to_string()
            .contains("budget exhausted"));
        server.join().unwrap();
        let book = SponsorBook::read(&path).unwrap();
        assert_eq!((book.budget(), book.committed()), (limit, 5_000));
    }
    SponsorBook::raise_limit(&path, payer.pubkey(), 10_000).unwrap();
    let (mut rpc, server) = mock(vec![
        genesis(),
        snapshot(57),
        hash(9),
        genesis(),
        snapshot(58),
        hash(10),
        ("sendTransaction", json!("echo")),
        genesis(),
        success(60),
    ]);
    // Repeated hash yields the already charged signature and no second ticket.
    assert_eq!(
        job.close(&mut rpc, &payer, &path).unwrap(),
        Progress::WaitingForBlockhash
    );
    assert_eq!(SponsorBook::read(&path).unwrap().committed(), 5_000);
    let Progress::Pending(second) = job.close(&mut rpc, &payer, &path).unwrap() else {
        panic!("expected new close packet");
    };
    assert_ne!(first, second);
    assert_eq!(
        job.close(&mut rpc, &payer, &path).unwrap(),
        Progress::Closed
    );
    server.join().unwrap();
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!(
        (book.budget(), book.committed(), book.unresolved()),
        (10_000, 10_000, 0)
    );
}
