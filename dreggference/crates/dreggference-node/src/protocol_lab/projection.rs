// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One encrypted projection and a separate, deliberately incorrect signed answer.
//! Both use local disposable identities, never the node's worker signer or payment channel.

use dark_pouw::stream_reinspire::{StreamParams, StreamReject, Q_STREAM};
use dreggference_wire::col_dispute::ptq1_0_encode;
use ed25519_dalek::SigningKey;
use rand_core::{OsRng, RngCore};
use serde_json::{json, Value};

use super::{demo_seed, hex, refused};
use base64::{engine::general_purpose::STANDARD as BASE64, Engine};
use crate::inference::{
    stream_query_from_bytes, InferenceError, Ptq1MatrixWorker, StreamReinsPireClient,
    StreamReinsPireServer, PTQ1_GROUP as WIDTH, PTQ1_TILE_BYTES,
};
use crate::receipt_pq::ReceiptPqKey;
use crate::slot_clock::SlotClock;
use crate::stream_dispute::{produce_signed_stream_receipt_from_scan, SignedStreamQueryAuth};
use crate::verified_receipt::{
    sketch_verify_direct, ReceiptExpectation, SketchVerifiedOutput, VerifiedReceipt,
};

type TrialResult<T> = Result<T, Box<dyn std::error::Error>>;

pub fn handle_run(body: &Value) -> (u16, Value) {
    let seed = match demo_seed(body) {
        Ok(s) => s,
        Err(response) => return response,
    };
    match run(seed) {
        Ok(report) => (200, report),
        Err(e) => refused(e.to_string()),
    }
}

// A Walsh–Hadamard basis fits one PTQ1 tile exactly. Each output is the correlation
// of the input with one of 128 orthogonal patterns, with no floating-point rounding.
fn pattern(column: usize, row: usize) -> i8 {
    if (column & row).count_ones() % 2 == 0 {
        1
    } else {
        -1
    }
}

fn matrix() -> Result<Ptq1MatrixWorker, InferenceError> {
    let mut tile = Vec::with_capacity(PTQ1_TILE_BYTES);
    for column in 0..WIDTH {
        let trits = std::array::from_fn(|row| pattern(column, row));
        tile.extend_from_slice(&ptq1_0_encode(&trits, 0x3c00)); // fp16 1.0
    }
    tile.extend_from_slice(&[1; WIDTH]); // exact integer scales
    Ptq1MatrixWorker::new_with_k(1, WIDTH as u32, WIDTH as u32)?.with_weight_tiles(tile)
}

fn signing_key() -> SigningKey {
    let mut bytes = [0; 32];
    OsRng.fill_bytes(&mut bytes);
    SigningKey::from_bytes(&bytes)
}

struct Trial {
    receipt: VerifiedReceipt,
    output: Result<(Vec<i64>, SketchVerifiedOutput), StreamReject>,
    key_reads: u64,
    probes: usize,
    retired: bool,
    upload_bytes: usize,
    query_bytes: usize,
    answer_bytes: usize,
    receipt_bytes: Vec<u8>,
    query_root: [u8; 32],
}

fn run(seed: u16) -> TrialResult<Value> {
    // Only the example signal is reproducible. Keys, encryption noise and client
    // sketch probes all come from OS entropy on every run.
    let target = usize::from(seed) % WIDTH;
    let mut noise = [0; WIDTH];
    blake3::Hasher::new()
        .update(&seed.to_le_bytes())
        .finalize_xof()
        .fill(&mut noise);
    let input: [i8; WIDTH] =
        std::array::from_fn(|i| 2 * pattern(target, i) + (noise[i] % 3) as i8 - 1);

    let params = StreamParams::insecure_test(WIDTH);
    let crs = *blake3::hash(b"dreggference/lab/projection/v1").as_bytes();
    let server = StreamReinsPireServer::setup(&params, &crs, 0, &matrix()?, 1)?;
    let lp = &server.layer.public;
    let client_key = signing_key();
    let worker_key = signing_key();
    let pq_key = ReceiptPqKey::from_ed25519(&worker_key);
    let clock = SlotClock::manual(1);
    let channel = client_key.verifying_key().to_bytes();
    let expected = ReceiptExpectation {
        expected_worker_pk: worker_key.verifying_key().to_bytes(),
        expected_model_id: 1,
        expected_matrix_idx: 0,
        expected_m_rows: 1,
        non_zero_mldsa44_pin: pq_key.pk_hash(),
        max_slot_skew: 0,
    };

    // A failed sketch retires its probes. Each trial gets an independent session
    // and sketch. The wrong answer is signed *after* alteration, so the negative
    // trial actually tests arithmetic verification, even with a valid signature.
    let trial = |seq: u64, alter: bool| -> TrialResult<Trial> {
        let client = StreamReinsPireClient::new(&params, &crs, 1)?;
        let sketch = server.build_direct_sketch()?;
        let (wire, query, pending) = client.encrypt(lp, &input)?;
        let auth = SignedStreamQueryAuth::sign(
            channel,
            seq,
            &query,
            client.upload(),
            clock.now(),
            0,
            &client_key,
        )?;
        if !auth.verify() {
            return Err("client query authorization failed".into());
        }
        let received = stream_query_from_bytes(lp.layer, 1, WIDTH, &wire)
            .ok_or("invalid encrypted query encoding")?;
        let pre = server.prestage(client.upload())?;
        let (mut reply, scan) = server.respond(&received, &pre)?;
        if alter {
            reply.b_star[0] = (reply.b_star[0] + 1) % Q_STREAM;
        }
        let (signed, _) = produce_signed_stream_receipt_from_scan(
            channel,
            1,
            0,
            seq,
            clock.now(),
            0,
            &received,
            client.upload(),
            &reply,
            &scan,
            &worker_key,
            &pq_key,
        )?;
        let receipt = VerifiedReceipt::verify(&signed, expected, &auth, &reply, &clock)?;
        let output = sketch_verify_direct(
            client.session(),
            pending,
            lp,
            &reply,
            &server.mask_public,
            &sketch,
        );
        Ok(Trial {
            receipt,
            output,
            key_reads: client.sk_reads(),
            probes: sketch.probes(),
            retired: sketch.is_retired(),
            upload_bytes: client.upload_bytes(),
            query_bytes: wire.len(),
            answer_bytes: reply.wire_bytes(),
            receipt_bytes: signed.to_bytes().to_vec(),
            query_root: auth.query_root,
        })
    };

    let bad = trial(1, true)?;
    if !matches!(bad.output, Err(StreamReject::Direct)) || !bad.retired || bad.key_reads != 0 {
        return Err("changed answer did not fail the sketch before decryption".into());
    }
    let good = trial(2, false)?;
    let (values, witness) = good.output.map_err(InferenceError::StreamRejected)?;
    let bound = good.receipt.bind_decrypted_output(witness)?;
    let clear: [i64; WIDTH] = std::array::from_fn(|column| {
        input
            .iter()
            .enumerate()
            .map(|(i, &x)| i64::from(x) * i64::from(pattern(column, i)))
            .sum()
    });
    if values != clear || good.key_reads != 1 {
        return Err("decrypted result or key-read count differed from the reference".into());
    }
    let peak = values
        .iter()
        .enumerate()
        .max_by_key(|(_, v)| **v)
        .ok_or("empty output")?;
    Ok(json!({
        "title": "Find a pattern in an encrypted signal",
        "receipt_digest_hex": hex(&bound.receipt_digest()),
        "output_digest_hex": hex(&bound.output_digest()),
        "projections": [
            {"altered": true, "query_root_hex": hex(&bad.query_root), "key_reads": bad.key_reads,
             "receipt_b64": BASE64.encode(&bad.receipt_bytes), "receipt_bytes": bad.receipt_bytes.len()},
            {"altered": false, "query_root_hex": hex(&good.query_root), "key_reads": good.key_reads,
             "receipt_b64": BASE64.encode(&good.receipt_bytes), "receipt_bytes": good.receipt_bytes.len()}
        ],
        "profile": format!("StreamReinsPIRe · PTQ1 · test ring n = {}", params.n),
        "steps": [
            {"role": "Client", "action": "Encrypt a noisy pattern",
             "detail": format!("Seed {seed} hides pattern {target} in {WIDTH} samples. The client signs the encrypted query and key upload. Query root {}…", hex(&good.query_root[..8]))},
            {"role": "Worker", "action": "Score every pattern",
             "detail": format!("The worker projects one encrypted row onto {WIDTH} Walsh patterns and signs a {} B receipt with Ed25519 and ML-DSA-44.", good.receipt_bytes.len())},
            {"role": "Verifier", "action": "Reject a signed wrong answer",
             "detail": format!("In a separate session the worker changed one coefficient before signing. The receipt verified, but the sketch failed with {} decryption key reads.", bad.key_reads)},
            {"role": "Client", "action": "Check the receipt and the arithmetic",
             "detail": format!("Receipt {}… binds the authorized query and the worker’s answer. All {} sketch probes passed before decryption.", hex(&bound.receipt_digest()[..8]), good.probes)},
            {"role": "Client", "action": "Read the strongest match",
             "detail": format!("Pattern {} wins with score {}. All {} scores match a direct plaintext calculation. The client bound the checked output to the receipt as {}…", peak.0, peak.1, values.len(), hex(&bound.output_digest()[..8]))}
        ],
        "metrics": [
            {"label": "Encrypted query", "value": format!("{} B", good.query_bytes)},
            {"label": "Key upload", "value": format!("{} B", good.upload_bytes)},
            {"label": "Encrypted answer", "value": format!("{} B", good.answer_bytes)},
            {"label": "Key reads · rejected / accepted", "value": format!("{} / {}", bad.key_reads, good.key_reads)}
        ],
        "scope": "Both roles run in one process with synthetic data, temporary keys and a local slot clock. The small test ring is insecure. No payment or chain transaction occurs."
    }))
}

#[cfg(test)]
mod tests {
    use super::super::route_waiting;

    #[test]
    fn signed_projection_checks_both_answers_before_reading_the_key() {
        let (status, report) = route_waiting("POST", "/v1/lab/projection/run", br#"{"seed":7}"#);
        assert_eq!(status, 200, "{report}");
        assert_eq!(report["metrics"][3]["value"], "0 / 1");
        use base64::Engine;
        for trial in report["projections"].as_array().unwrap() {
            let wire = super::BASE64.decode(trial["receipt_b64"].as_str().unwrap()).unwrap();
            let signed = crate::stream_dispute::SignedStreamReceipt::from_bytes(&wire).unwrap();
            assert!(signed.verify_worker_sig());
            assert_eq!(super::hex(&signed.receipt.query_root), trial["query_root_hex"]);
        }
        assert!(report["steps"][4]["detail"]
            .as_str()
            .unwrap()
            .contains("Pattern 7 wins"));
    }
}
