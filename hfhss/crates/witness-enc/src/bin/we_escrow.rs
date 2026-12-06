//! End-to-end Merkle-root escrow: build a tree of telemetry batches with one violation,
//! encrypt a random 32-byte key to "a leaf under this root violates the envelope", decrypt with
//! the violating leaf's evidence, and print one JSON line of measurements.
//!
//! we_escrow shape  DEPTH SAMPLES
//! we_escrow run    DEPTH SAMPLES toy|table4 CIPHERTEXT_PATH [--forced-non-witness]
//!
//! The node hash is RFC 6962 unless `WE_NODE=compress`. `WE_VALIDATE=0` reads points without
//! subgroup checks, to measure their share of decryption.
//!
//! `run` writes the ciphertext to CIPHERTEXT_PATH (created; never overwritten) and reads it
//! back for decryption. With `--forced-non-witness` it also pushes a within-envelope leaf
//! through the truncating decryption path, which must refuse.
use anyhow::{bail, ensure, Context, Result};
use rand::rngs::OsRng;
use rand::RngCore;
use std::fs::File;
use std::io::{BufReader, BufWriter};
use std::time::Instant;
use witness_enc::escrow::{batch_bytes, build, leaf_hash, levels, path, Evidence, NodeHash, Sample, Statement, DEMO_ENVELOPE};
use witness_enc::params::{ciphertext_bytes, Params};
use witness_enc::scheme::{decrypt, decrypt_forced, encrypt, DecryptOptions, Outcome};

type EscrowTree = (Statement, Vec<Vec<Sample>>, Vec<Vec<[u8; 32]>>);

fn tree(node: NodeHash, depth: usize, samples: usize, bad: u64) -> EscrowTree {
    let mut rng = OsRng;
    let mut batches: Vec<Vec<Sample>> = (0..1u64 << depth)
        .map(|_| {
            (0..samples)
                .map(|i| Sample { power: (rng.next_u32() % 200) as u8, link: if i % 2 == 0 { 200 } else { 30 } })
                .collect()
        })
        .collect();
    batches[bad as usize][samples / 2].power = 231;
    let (meter, epoch) = (7, 1_790_000_000);
    let leaves: Vec<[u8; 32]> = batches.iter().map(|b| leaf_hash(&batch_bytes(meter, epoch, b))).collect();
    let lv = levels(node, &leaves);
    let st = Statement { root: lv[depth][0], depth, node, meter_id: meter, epoch, samples, envelope: DEMO_ENVELOPE };
    (st, batches, lv)
}

fn main() -> Result<()> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let depth: usize = a.get(1).context("DEPTH")?.parse()?;
    let samples: usize = a.get(2).context("SAMPLES")?.parse()?;
    let node = match std::env::var("WE_NODE").as_deref() {
        Ok("compress") => NodeHash::Compress,
        Ok("rfc6962") | Err(_) => NodeHash::Rfc6962,
        Ok(x) => bail!("WE_NODE: rfc6962 | compress, not {x}"),
    };
    let bad = (1u64 << depth) - 2;
    let (st, batches, lv) = tree(node, depth, samples, bad);
    let t = Instant::now();
    let (s, _) = build(&st, None)?;
    let build_s = t.elapsed().as_secs_f64();
    let sh = s.shape();
    let ct_model = ciphertext_bytes(&sh, &Params::table4(), 32).ok();
    match a.first().map(String::as_str) {
        Some("shape") => {
            println!(
                "{{\"node\":\"{node:?}\",\"depth\":{depth},\"samples\":{samples},\"unknowns\":{},\"constraints\":{},\"fmax\":{},\"nonzeros\":{},\"table4_ciphertext_bytes\":{}}}",
                sh.unknowns,
                sh.constraints,
                sh.fmax,
                s.nonzeros(),
                ct_model.map_or("null".into(), |b| b.to_string())
            );
            Ok(())
        }
        Some("run") => {
            let p = match a.get(3).map(String::as_str) {
                Some("toy") => Params::insecure_toy(),
                Some("table4") => Params::table4(),
                _ => bail!("params: toy | table4"),
            };
            let ct_path = a.get(4).context("CIPHERTEXT_PATH")?;
            let forced = a.iter().any(|x| x == "--forced-non-witness");
            // WE_VALIDATE=0 skips subgroup checks of the points read, to measure what they cost.
            let validate = std::env::var("WE_VALIDATE").map_or(true, |v| v != "0");
            let opts = DecryptOptions { validate_points: validate, ..Default::default() };
            let mut key = [0u8; 32];
            OsRng.fill_bytes(&mut key);
            let t = Instant::now();
            let enc = {
                let mut out = BufWriter::with_capacity(1 << 22, File::options().write(true).create_new(true).open(ct_path)?);
                encrypt(&s, &p, &key, &mut out, &mut OsRng)?
            };
            let enc_s = t.elapsed().as_secs_f64();
            let ct_len = std::fs::metadata(ct_path)?.len();
            let layout_len = ciphertext_bytes(&sh, &p, 32)?;
            ensure!(ct_len as u128 == layout_len, "ciphertext is {ct_len} bytes, the layout counts {layout_len}");
            let ev = Evidence { index: bad, batch: batches[bad as usize].clone(), path: path(&lv, bad) };
            let (_, w) = build(&st, Some(&ev))?;
            let w = w.unwrap();
            let t = Instant::now();
            let mut input = BufReader::with_capacity(1 << 22, File::open(ct_path)?);
            let (out, rep) = decrypt(&s, &p, &w, &mut input, &opts)?;
            let dec_s = t.elapsed().as_secs_f64();
            let ok = matches!(&out, Outcome::Message(m) if m[..] == key[..]);
            ensure!(ok, "the violating leaf did not recover the key: {rep:?}");
            println!(
                "{{\"node\":\"{node:?}\",\"depth\":{depth},\"samples\":{samples},\"unknowns\":{},\"constraints\":{},\"fmax\":{},\"nonzeros\":{},\"build_s\":{build_s:.2},\"threads\":{},\"validate_points\":{validate},\"ciphertext_bytes\":{ct_len},\"g1\":{},\"g2\":{},\"encrypt_s\":{enc_s:.1},\"encrypt_qap_s\":{:.1},\"decrypt_s\":{dec_s:.1},\"decrypt_prepare_s\":{:.1},\"decrypt_combine_s\":{:.1},\"decrypt_search_s\":{:.1},\"baby_steps\":{},\"giant_steps\":{},\"full_checks\":{},\"roundtrip\":{ok}}}",
                sh.unknowns,
                sh.constraints,
                sh.fmax,
                s.nonzeros(),
                rayon::current_num_threads(),
                enc.g1,
                enc.g2,
                enc.seconds_qap,
                rep.seconds_prepare,
                rep.seconds_combine,
                rep.seconds_search,
                rep.search.baby_steps,
                rep.search.giant_steps,
                rep.search.full_checks,
            );
            if forced {
                // A non-witness cannot finish the full search at Table 4 ((N + 1)(g + 1) is
                // about 2^69), so its search is capped at four times the honest run's giant
                // steps: what the honest decryption needed, with room to spare.
                let cap = 4 * rep.search.giant_steps.max(1 << 16);
                let ev = Evidence { index: 0, batch: batches[0].clone(), path: path(&lv, 0) };
                let (_, w) = build(&st, Some(&ev))?;
                let w = w.unwrap();
                ensure!(s.check(&w).is_err(), "leaf 0 must be within the envelope");
                let t = Instant::now();
                let mut input = BufReader::with_capacity(1 << 22, File::open(ct_path)?);
                let fopts = DecryptOptions { max_giant_steps: Some(cap), ..opts.clone() };
                let (out, frep) = decrypt_forced(&s, &p, &w, &mut input, &fopts)?;
                ensure!(matches!(out, Outcome::Refused), "a within-envelope leaf decrypted");
                println!(
                    "{{\"forced_non_witness\":{{\"refused\":true,\"seconds\":{:.1},\"giant_step_cap\":{cap},\"giant_steps\":{},\"full_checks\":{}}}}}",
                    t.elapsed().as_secs_f64(),
                    frep.search.giant_steps,
                    frep.search.full_checks
                );
            }
            Ok(())
        }
        _ => bail!("usage: we_escrow shape DEPTH SAMPLES | run DEPTH SAMPLES toy|table4 CIPHERTEXT_PATH [--forced-non-witness]"),
    }
}
