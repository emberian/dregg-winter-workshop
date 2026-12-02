//! One settled terminal Q5 decryption per invocation. The owner provisions the inputs locally.
//! Only the product and quotient witness may come from the miner.
use crate::bonsai_ternary_pouw::{settle_q5_lift, IntWeight, D_LWE5, H5};
use crate::proof_freivalds::signed_operand_digest;
use crate::threshold_decrypt::{
    client_collect_threshold_decrypt, BonsaiHintCustodianKey, NetworkedExt2Custodian,
    ThresholdDecryptError, ThresholdDecryptParams, ThresholdLink, ThresholdMesh,
};
use crate::xof::Digest;
use serde::Deserialize;
use std::fs::File;
use std::os::unix::{fs::PermissionsExt, net::UnixListener};
use std::path::Path;
use std::time::{Duration, Instant};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Job {
    job: Digest,
    key_id: Digest,
    nonce: Digest,
    rows: usize,
    k: usize,
    n: usize,
    delta_bits: u32,
    m_bias: u64,
    a_pub: Vec<i64>,
    bc: Vec<i64>,
    weights: Vec<i8>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Product {
    y: Vec<i64>,
    z: Vec<i32>,
}

fn json<T: serde::de::DeserializeOwned>(path: &str) -> Result<T, String> {
    serde_json::from_reader(std::io::BufReader::new(
        File::open(path).map_err(|e| e.to_string())?,
    ))
    .map_err(|e| e.to_string())
}

fn collect(dir: &Path, len: usize) -> Result<(), String> {
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    listener.set_nonblocking(true).map_err(|e| e.to_string())?;
    let start = Instant::now();
    let mut links = [None, None, None];
    while links.iter().any(Option::is_none) {
        let stream = match listener.accept() {
            Ok((stream, _)) => stream,
            Err(e)
                if e.kind() == std::io::ErrorKind::WouldBlock
                    && start.elapsed() < Duration::from_secs(60) =>
            {
                std::thread::sleep(Duration::from_millis(5));
                continue;
            }
            Err(e) => return Err(e.to_string()),
        };
        stream.set_nonblocking(false).map_err(|e| e.to_string())?;
        stream
            .set_read_timeout(Some(Duration::from_secs(60)))
            .map_err(|e| e.to_string())?;
        let mut link = ThresholdLink::new(stream);
        let hello = link.recv().map_err(|e| format!("{e:?}"))?;
        match hello.as_slice() {
            &[id @ 0..=2] if links[id as usize].is_none() => links[id as usize] = Some(link),
            _ => return Err("invalid threshold custodian identity".into()),
        }
    }
    let mut links = links.map(Option::unwrap);
    for link in &mut links {
        link.send(&[1]).map_err(|e| format!("{e:?}"))?;
    }
    let (output, _, _) =
        client_collect_threshold_decrypt(&mut links, len).map_err(|e| format!("{e:?}"))?;
    println!(
        "{}",
        serde_json::to_string(&output).map_err(|e| e.to_string())?
    );
    Ok(())
}

/// Run the local owner collector or a single custodian. Both binaries use this same entry point.
pub fn run(args: &[String]) -> Result<(), String> {
    let arg = |flag: &str| {
        args.windows(2)
            .find(|a| a[0] == flag)
            .map(|a| a[1].as_str())
            .ok_or_else(|| format!("missing {flag}"))
    };
    let dir = Path::new(arg("--dir")?);
    if !dir.is_dir()
        || dir
            .metadata()
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o077
            != 0
    {
        return Err("threshold sockets require an owner-private directory".into());
    }
    let job: Job = json(arg("--job")?)?;
    if job.rows == 0
        || job.k == 0
        || job.n == 0
        || job.rows.checked_mul(D_LWE5) != Some(job.a_pub.len())
        || job.rows.checked_mul(job.k) != Some(job.bc.len())
        || job.k.checked_mul(job.n) != Some(job.weights.len())
    {
        return Err("invalid owner job dimensions".into());
    }
    if job.bc.iter().chain(&job.a_pub).any(|v| v.unsigned_abs() > H5) {
        return Err("owner ciphertext outside the centered Q5 range".into());
    }
    let len = job.rows.checked_mul(job.n).ok_or("output too large")?;
    if args.iter().any(|a| a == "--threshold-client") {
        return collect(dir, len);
    }
    let id: usize = arg("--custodian")?
        .parse()
        .map_err(|_| "invalid custodian id")?;
    let keys: [Digest; 3] = json(arg("--pair-keys")?)?;
    if id >= 3
        || keys[id] != [0; 32]
        || keys[(id + 1) % 3] == [0; 32]
        || keys[(id + 2) % 3] == [0; 32]
        || keys[(id + 1) % 3] == keys[(id + 2) % 3]
    {
        return Err("invalid pair key configuration".into());
    }
    let state = Path::new(arg("--state-dir")?);
    let product_path = arg("--product")?;
    let w = IntWeight::from_integers(job.k, job.n, job.weights).ok_or("invalid weight shape")?;
    let params =
        ThresholdDecryptParams::q5(job.delta_bits, job.m_bias).map_err(|e| format!("{e:?}"))?;
    let key = BonsaiHintCustodianKey::from_coheld_weight(id, job.key_id, &w, keys)
        .map_err(|e| format!("{e:?}"))?;
    let ctx = key
        .q5_settlement_context(&params, &job.job, job.rows, &job.a_pub)
        .map_err(|e| format!("{e:?}"))?;
    let a_digest = signed_operand_digest(&job.bc, job.rows, job.k, H5);
    let mut mesh = ThresholdMesh::connect(id, dir).map_err(|e| format!("{e:?}"))?;
    if mesh.client.recv().map_err(|e| format!("{e:?}"))? != [1] {
        return Err("collector readiness check failed".into());
    }
    let checked = (|| {
        // Bound allocation before accepting an untrusted product. The budget accommodates
        // decimal i64/i32 entries and whitespace in the two JSON arrays.
        use std::io::Read;
        let cap = len
            .checked_mul(64)
            .and_then(|n| n.checked_add(1024))
            .ok_or(ThresholdDecryptError::DimensionMismatch)?;
        let mut bytes = Vec::new();
        File::open(product_path)
            .and_then(|f| f.take(cap as u64 + 1).read_to_end(&mut bytes))
            .map_err(|_| ThresholdDecryptError::SettledStatementMismatch)?;
        if bytes.len() > cap {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }
        let product: Product = if let Some(payload) = bytes.strip_prefix(b"Q5P1") {
            if len.checked_mul(12) != Some(payload.len()) {
                return Err(ThresholdDecryptError::DimensionMismatch);
            }
            let (y, z) = payload.chunks_exact(12).map(|entry| (
                i64::from_le_bytes(entry[..8].try_into().unwrap()),
                i32::from_le_bytes(entry[8..].try_into().unwrap()),
            )).unzip();
            Product { y, z }
        } else {
            serde_json::from_slice(&bytes).map_err(|_| ThresholdDecryptError::SettledStatementMismatch)?
        };
        settle_q5_lift(&job.bc, &w, &product.y, &product.z, job.rows, ctx.digest())
            .ok_or(ThresholdDecryptError::SettledStatementMismatch)
    })();
    if !mesh.broadcast_ok(checked.is_ok()).map_err(|e| format!("{e:?}"))? {
        let why = ThresholdDecryptError::SettledStatementMismatch;
        mesh.client.send_abort(&why).map_err(|e| format!("{e:?}"))?;
        return Err(format!("{why:?}"));
    }
    let settled = checked.map_err(|e| format!("{e:?}"))?;
    if !mesh.agree_settled(&settled, H5).map_err(|e| format!("{e:?}"))? {
        let why = ThresholdDecryptError::SettledStatementMismatch;
        mesh.client.send_abort(&why).map_err(|e| format!("{e:?}"))?;
        return Err(format!("{why:?}"));
    }
    let mut party = NetworkedExt2Custodian::new(id, mesh, keys, &job.nonce, state)
        .map_err(|e| format!("{e:?}"))?;
    let result = party.decrypt_settled_q5_hints(
            &params,
            &key,
            &settled,
            &a_digest,
            &key.w_digest,
            &ctx,
            &job.a_pub,
        );
    party
        .send_client_result(&result)
        .map_err(|e| format!("{e:?}"))?;
    result.map(|_| ()).map_err(|e| format!("{e:?}"))
}
