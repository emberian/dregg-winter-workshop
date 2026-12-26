//! Benchmark of a qAx certificate over mainnet epoch 1117's voters
//! ([`dsig_agg::qax`]): the 644 ranked voters of Agave's rank map with their stakes, read from
//! the captured `SOLCAP01` sidecar of block 482,658,310, and the bitmap of the fast-finalisation
//! certificate in that block's footer (432 signers, 80.4% of the stake).
//!
//! `robust`: Alpenglow's 20 + 20 fault model by stake. Walking the ranks, voters go in turn to
//! a group that sends nothing and a group that sends a vote with one byte of a chain value
//! changed, each group taking a voter only while its stake stays under a fifth of the total; the
//! rest vote correctly (at least 3/5 of the stake). The aggregator
//! must include exactly the valid votes; the certificate is proved at Votor's 3/5 when their stake
//! reaches it, a 4/5 statement over the same votes is refused unless their stake reaches 4/5, and
//! dropping the heaviest included voters until the stake is under 3/5 makes `collect` refuse.
//!
//! `QAX_BENCH='[all|fast|robust] [ax192|q160|q128] [keccak|turboshake] [qrom128|classical128|common128|everyday80] [reps] [offchain|chain]' cargo
//! test -p dsig-agg --test qax_certificate_bench -- --ignored --nocapture` (default
//! `all ax192 keccak qrom128 3`;
//! `DSIG_THREADS` sets the threads; `DSIG_GKR_TRACE=1` prints the Keccak-GKR prover's phases).
//! `common128` is the opening tier of leanVM's accounting (128 bits round by round at the
//! Johnson radius, grinding credited, 32-byte digests); `everyday80` is our default tier.
//! `chain` takes the destination's row with the fewest bytes, `offchain` (default) the fastest.
//! For timings build it with the workspace's `measure` profile (no debug assertions).
//!
//! Every voter gets its own qAx key pair at the preset's full height (18).
//! Building a whole tree of 2^18 one-time keys per voter is not the point here, so each voter's
//! epoch key is the root its notarisation leaf reaches through a path of pseudo-random
//! siblings ([`KeyPair::key_with_path`]): the votes and the verification work are exactly those
//! of a whole tree. The signers sign `message(0, slot, BlockId)` of the captured certificate. The
//! aggregator verifies every vote natively ([`collect`]), then the prover traces the signers'
//! verifications, commits their permutations and proves the wired `Keccak-GKR`
//! ([`prove_certificate`]); the verifier checks the roster, the threshold and the proof
//! ([`verify_certificate`]). Times are wall clock; the counts beside them are deterministic.
//!
//! Built with `--features vulkan` and run with `QAX_GPU=1`, it then proves again inside a
//! `dsig_slab::gpu` scope (the Keccak-GKR layers, the commitment, opening and grinding on the GPU;
//! the wiring sumcheck stays on the CPU) and checks the proof is byte for byte the CPU's.

use std::time::Instant;

use dsig_agg::qax::{self, CertStatement, Hash, KeyPair, Kinds, Roster, collect, prove_certificate, verify_certificate};
use dsig_agg::wiring::total_permutations;
use dsig_binfield::{BinTarget, Destination};
use dsig_field::keccak::keccak256;
use dsig_sidecar::bls12381::alpenglow::{FastCertificate, rank_map, solcap_rows};

/// Agave's kinds: notarisation is kind 0, a full vote; the zero-bit kinds are not used here.
const KINDS: Kinds = Kinds { zero_bit: 0 };

#[test]
#[ignore]
fn qax_certificate_epoch_1117() {
    let args: Vec<String> = std::env::var("QAX_BENCH").unwrap_or_default().split_whitespace().map(str::to_string).collect();
    let arg = |i: usize, d: &str| args.get(i).cloned().unwrap_or_else(|| d.to_string());
    let which = arg(0, "all");
    let hash = match arg(2, "keccak").as_str() {
        "keccak" => Hash::Keccak256,
        "turboshake" => Hash::TurboShake256,
        h => panic!("hash {h}"),
    };
    let params = match arg(1, "ax192").as_str() {
        "ax192" => qax::ax192(hash),
        "q160" => qax::q160(hash),
        "q128" => qax::q128(hash),
        p => panic!("preset {p}"),
    };
    let target = match arg(3, "qrom128").as_str() {
        "qrom128" => BinTarget::Qrom128,
        "classical128" => BinTarget::Classical128,
        "common128" => BinTarget::Common128,
        "everyday80" => BinTarget::Everyday80,
        t => panic!("target {t}"),
    };
    let reps: usize = arg(4, "3").parse().expect("reps");
    let dest = match arg(5, "offchain").as_str() {
        "offchain" => Destination::Offchain,
        "chain" => Destination::Chain,
        d => panic!("destination {d}"),
    };

    // The crate directory at run time if cargo or the caller names it (a binary copied to another
    // box runs from that box's tree), else where it was built.
    let crate_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string());
    let repo = std::path::Path::new(&crate_dir).join("../../..");
    let sidecar = std::fs::read(repo.join("consensus/helius/mainnet/block-482658310.footer.solcap")).expect("sidecar");
    let footer = std::fs::read_to_string(repo.join("consensus/helius/mainnet/block-482658310.footer.json")).expect("footer");
    let (_, rows) = solcap_rows(&sidecar).expect("a SOLCAP01 sidecar");
    let table = rank_map(&rows);
    let cert = FastCertificate::from_footer(&footer, table.len()).expect("a fast certificate");
    assert!(cert.reaches_fast_threshold(&table));
    let voters = table.len();
    let stakes: Vec<u64> = table.iter().map(|r| r.1).collect();
    let robust = which == "robust";
    let signing: Vec<bool> = if which == "fast" { cert.bits.clone() } else { vec![true; voters] };
    // In `robust`, the voters whose vote is included: not absent, not changed.
    // `robust`: 0 votes correctly, 1 sends nothing, 2 sends a changed vote; groups 1 and 2 each
    // hold under a fifth of the stake.
    let total_stake: u128 = stakes.iter().map(|&s| u128::from(s)).sum();
    let mut group = vec![0u8; voters];
    if robust {
        let mut held = [0u128; 3];
        for i in 0..voters {
            let g = 1 + (i % 2);
            if 5 * (held[g] + u128::from(stakes[i])) < total_stake {
                held[g] += u128::from(stakes[i]);
                group[i] = g as u8;
            }
        }
    }
    let bits: Vec<bool> = (0..voters).map(|i| signing[i] && group[i] == 0).collect();
    let signers = bits.iter().filter(|&&b| b).count();
    println!("epoch 1117: {voters} ranked voters, {signers} signing ({which}), slot {}, preset n={} w={} v={} target={} height={}, {hash:?}, {target:?}",
        cert.slot, params.n, params.w(), params.v, params.target, params.height);

    let t0 = Instant::now();
    let leaf = params.leaf_of(cert.slot, 0);
    let kps: Vec<KeyPair> = (0..voters)
        .map(|i| {
            let k = keccak256(&[b"qax-bench-voter".as_slice(), &(i as u64).to_le_bytes()].concat());
            KeyPair { params, kinds: KINDS, sk: k[..params.n].to_vec(), seed: k[32 - params.n..].to_vec() }
        })
        .collect();
    let keyed: Vec<(Vec<u8>, Vec<Vec<u8>>)> = dsig_field::par::map_range(voters, 1, |i| {
        let path: Vec<Vec<u8>> = (0..params.height)
            .map(|l| keccak256(&[b"qax-bench-sibling".as_slice(), &(i as u64).to_le_bytes(), &(l as u64).to_le_bytes()].concat())[..params.n].to_vec())
            .collect();
        (kps[i].key_with_path(leaf, &path), path)
    });
    let roster = Roster { keys: keyed.iter().map(|k| k.0.clone()).collect(), stakes: stakes.clone() };
    let payload = cert.block_id;
    // Absent voters send nothing; changed voters send their vote with a chain value's byte flipped.
    let senders: Vec<usize> = (0..voters).filter(|&i| signing[i] && group[i] != 1).collect();
    let votes: Vec<(usize, Vec<u8>)> = dsig_field::par::map_range(senders.len(), 1, |j| {
        let i = senders[j];
        let (key, path) = &keyed[i];
        let mut sig = kps[i].sign_with_path(&key[params.n..], path, 0, cert.slot, &payload, 1 << 30).expect("a counter");
        if group[i] == 2 {
            sig[8 + 3] ^= 1;
        }
        (i, sig)
    });
    let ranks: Vec<usize> = (0..voters).filter(|&i| bits[i]).collect();
    println!("keys and votes: {:.2} s (setup, not measured further)", t0.elapsed().as_secs_f64());

    let t = Instant::now();
    let (num, den) = if robust { (3, 5) } else { (4, 5) };
    let (stmt, sigs) = collect(params, KINDS, &roster, cert.slot, 0, &payload, &votes, num, den).expect("the included voters reach the threshold");
    let collect_s = t.elapsed().as_secs_f64();
    assert_eq!(stmt.bits, bits);
    let (signed, total) = roster.tally(&stmt.bits);
    let calls = stmt.calls(&roster, &qax::trace_certificate(&stmt, &roster, &sigs).expect("trace").0).expect("calls");
    let perms = total_permutations(&calls);
    assert_eq!(perms, signers * params.calls_full(qax::NOTAR_MSG_LEN));
    let instances = dsig_keccak_gkr::table_instances(perms.max(4));
    println!("stake {signed} of {total} ({:.2}%); {} calls, {perms} permutations (GKR of {instances} instances, the prover's work on the {perms}); aggregator's native verification of {} votes: {collect_s:.3} s",
        100.0 * signed as f64 / total as f64, calls.len(), votes.len());
    if robust {
        // The same votes at 4/5: accepted exactly when the included stake reaches it.
        let at45 = collect(params, KINDS, &roster, cert.slot, 0, &payload, &votes, 4, 5);
        assert_eq!(at45.is_ok(), 5 * signed >= 4 * total, "4/5 over the valid votes");
        // Drop the heaviest included voters until the stake is under 3/5: no certificate.
        let mut by_stake = ranks.clone();
        by_stake.sort_by_key(|&i| std::cmp::Reverse(stakes[i]));
        let mut kept = signed;
        let mut dropped = std::collections::HashSet::new();
        for &i in &by_stake {
            if 5 * kept < 3 * total {
                break;
            }
            kept -= u128::from(stakes[i]);
            dropped.insert(i);
        }
        let fewer: Vec<(usize, Vec<u8>)> = votes.iter().filter(|(i, _)| !dropped.contains(i)).cloned().collect();
        assert!(collect(params, KINDS, &roster, cert.slot, 0, &payload, &fewer, 3, 5).is_err(), "under 3/5 is refused");
        println!("robust: {} absent, {} changed votes excluded, {} included at {:.2}% of stake; 4/5 {}; dropping the {} heaviest leaves {:.2}% and is refused",
            group.iter().filter(|&&g| g == 1).count(), group.iter().filter(|&&g| g == 2).count(), signers,
            100.0 * signed as f64 / total as f64, if at45.is_ok() { "reached" } else { "refused" }, dropped.len(), 100.0 * kept as f64 / total as f64);
    }

    let mut prove_times = Vec::new();
    let mut verify_times = Vec::new();
    let mut proof = None;
    for _ in 0..reps {
        let t = Instant::now();
        let p = prove_certificate(&stmt, &roster, &sigs, target, dest).expect("prove");
        prove_times.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        verify_certificate(&stmt, &roster, &p, target, dest).expect("verify");
        verify_times.push(t.elapsed().as_secs_f64());
        proof = Some(p);
    }
    let proof = proof.expect("one rep");
    // Every byte of the proof but the hints (which the statement fixes): the control a change to
    // the prover's algorithms is held to.
    let mut all = proof.batch.to_bytes();
    let w = &proof.wiring;
    for x in w.hi_rounds.iter().flatten().chain(&w.family_evals).chain(w.lo_rounds.iter().flatten()).chain([&w.table_eval]) {
        all.extend_from_slice(&x.to_bytes());
    }
    println!("proof digest: keccak256 {} over {} bytes", keccak256(&all).iter().map(|b| format!("{b:02x}")).collect::<String>(), all.len());
    let b = proof.bytes();
    let median = |v: &mut Vec<f64>| {
        v.sort_by(f64::total_cmp);
        v[v.len() / 2]
    };
    let framing = 28 + proof.hints.len();
    println!("wire proof {} bytes (hints {}, gkr {}, pcs {}, wiring {}, framing {})",
        b.total() + framing, b.hints, b.gkr, b.pcs, b.wiring, framing);
    println!("prove: median {:.3} s of {:?}", median(&mut prove_times), prove_times);
    println!("verify: median {:.4} s of {:?}", median(&mut verify_times), verify_times);
    // The statement's commitment is over the roster, so a proof for these signers does not verify
    // under another bitmap.
    let fewer = CertStatement { bits: { let mut b = stmt.bits.clone(); b[ranks[0]] = false; b }, ..stmt.clone() };
    assert!(verify_certificate(&fewer, &roster, &proof, target, dest).is_err());

    #[cfg(feature = "vulkan")]
    if std::env::var("QAX_GPU").is_ok_and(|v| v.trim() == "1") {
        use dsig_slab::gpu::{GpuService, try_with_gpu};
        let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
        let gpu = service.client();
        let mut gpu_times = Vec::new();
        for _ in 0..reps {
            let t = Instant::now();
            let (p, _) = try_with_gpu(&gpu, || prove_certificate(&stmt, &roster, &sigs, target, dest)).expect("a GPU scope");
            gpu_times.push(t.elapsed().as_secs_f64());
            assert!(p.expect("prove") == proof, "the GPU proof's bytes differ from the CPU proof's");
        }
        println!("prove on {} ({}): median {:.3} s of {:?}, bytes identical to the CPU proof", gpu.info().name, gpu.info().device_type, median(&mut gpu_times), gpu_times);
    }
}
