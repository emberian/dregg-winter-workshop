//! Verify independently produced archives with the real model and CLI.
use super::{model, node};
use serde_json::{json, Value};
use std::{fs, io::Write, path::Path, process::Output, time::Instant};

type Pair<'a> = (&'a Path, &'a Path);

fn invoke(action: &str, pairs: &[Pair<'_>]) -> Output {
    let mut cmd = node();
    cmd.arg(action).arg(model());
    for &(requests, archive) in pairs {
        cmd.arg(requests).arg(archive);
    }
    cmd.output().unwrap()
}

fn reports(action: &str, pairs: &[Pair<'_>]) -> Value {
    let output = invoke(action, pairs);
    assert!(
        output.status.success(),
        "{action} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn refuse(pairs: &[Pair<'_>], expected: &str) {
    let output = invoke("audit-verify-many", pairs);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty(), "released a partial result");
    let reason = String::from_utf8_lossy(&output.stderr);
    assert!(
        reason.contains(expected),
        "expected {expected}, got {reason}"
    );
}

// Locate the original final frame without decoding any proof.
fn split_head(bytes: &[u8]) -> (&[u8], &[u8]) {
    let mut start = 0;
    let mut pos = 0;
    for _ in 0..97 {
        start = pos;
        let size = u32::from_le_bytes(bytes[pos..pos + 4].try_into().unwrap()) as usize;
        assert_eq!(&bytes[pos + 4..pos + 8], b"OWP1");
        pos += 4 + size;
    }
    assert_eq!(pos, bytes.len());
    bytes.split_at(start)
}

#[test]
#[ignore = "requires pinned DREGG_BONSAI_2B_GGUF"]
fn independent_archives() {
    let tmp = tempfile::tempdir().unwrap();
    let prompts = [
        json!([[760, 314]]),
        json!([[314, 760]]),
        json!([[760], [314, 760], [760, 279, 314, 279]]),
    ];
    let files = [0usize, 1, 2].map(|i| {
        let requests = tmp.path().join(format!("{i}.json"));
        fs::write(&requests, prompts[i].to_string()).unwrap();
        (requests, tmp.path().join(format!("{i}.owp")))
    });
    let pairs = files
        .each_ref()
        .map(|(input, archive)| (input.as_path(), archive.as_path()));
    let made = pairs.map(|pair| reports("audit-prove", &[pair]));
    for (i, result) in made.iter().enumerate() {
        assert_eq!(
            result["results"].as_array().unwrap().len(),
            prompts[i].as_array().unwrap().len()
        );
        let pin = result["pin"].as_str().unwrap();
        assert!(
            made[..i].iter().all(|prior| prior["pin"] != pin),
            "duplicate archive pin"
        );
    }
    assert!(
        made[1]["results"][0] == made[2]["results"][1],
        "grouping changed the same sequence"
    );

    let start = Instant::now();
    let single = pairs.map(|pair| reports("audit-verify", &[pair]));
    let separate = start.elapsed();
    assert!(single == made, "individual replays disagree with producers");

    let replay = |order: [usize; 3]| {
        let start = Instant::now();
        let result = reports("audit-verify-many", &order.map(|i| pairs[i]));
        let elapsed = start.elapsed();
        let rows = result.as_array().unwrap();
        assert!(
            rows.iter().eq(order.iter().map(|&i| &single[i])),
            "changed or reordered results"
        );
        elapsed
    };
    let shared = replay([0, 1, 2]);
    let [a, b, mixed] = pairs;
    refuse(
        &[mixed, (a.0, b.1), (b.0, a.1)],
        "archive 2: verify projection 0:",
    );

    // Both heads are valid for their original prompts. Move one intact
    // between jobs sharing this exact weight, after 96 correct projections.
    let first = fs::read(a.1).unwrap();
    let second = fs::read(b.1).unwrap();
    let (trunk, head) = split_head(&first);
    let (_, other) = split_head(&second);
    assert!(
        head[4..56] == other[4..56] && head != other,
        "expected distinct same-shape heads"
    );
    let mut spliced = tempfile::NamedTempFile::new_in(tmp.path()).unwrap();
    spliced.write_all(trunk).unwrap();
    spliced.write_all(other).unwrap();
    refuse(
        &[b, mixed, (a.0, spliced.path())],
        "archive 3: verify projection 96:",
    );

    // Each stream must reach EOF independently, including a non-final job.
    let mut trailing = tempfile::NamedTempFile::new_in(tmp.path()).unwrap();
    trailing.write_all(&first).unwrap();
    trailing.write_all(b"!").unwrap();
    refuse(
        &[(a.0, trailing.path()), b],
        "archive 1: trailing open-weight data",
    );
    let reordered = replay([1, 2, 0]);
    eprintln!(
        "3 archives, 5 requests, separate {separate:?}, shared {shared:?}, reordered {reordered:?}"
    );
}
