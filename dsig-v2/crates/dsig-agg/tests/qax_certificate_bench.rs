//! Benchmark of a qAx certificate over mainnet epoch 1117's voters
//! ([`dsig_agg::qax`]): the 644 ranked voters of Agave's rank map with their stakes, read from
//! the captured `SOLCAP01` sidecar of block 482,658,310, and the bitmap of the fast-finalisation
//! certificate in that block's footer (432 signers, 80.4% of the stake).
//!
//! `QAX_BENCH='[all|fast] [ax192|q160] [keccak|turboshake] [qrom128|classical128] [reps]' cargo
//! test -p dsig-agg --test qax_certificate_bench -- --ignored --nocapture` (default
//! `all ax192 keccak qrom128 3`;
//! `DSIG_THREADS` sets the threads). The test profile is optimised (opt-level 3).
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
use dsig_binfield::BinTarget;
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
        p => panic!("preset {p}"),
    };
    let target = match arg(3, "qrom128").as_str() {
        "qrom128" => BinTarget::Qrom128,
        "classical128" => BinTarget::Classical128,
        t => panic!("target {t}"),
    };
    let reps: usize = arg(4, "3").parse().expect("reps");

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
    let bits: Vec<bool> = if which == "fast" { cert.bits.clone() } else { vec![true; voters] };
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
    let ranks: Vec<usize> = (0..voters).filter(|&i| bits[i]).collect();
    let votes: Vec<(usize, Vec<u8>)> = dsig_field::par::map_range(ranks.len(), 1, |j| {
        let i = ranks[j];
        let (key, path) = &keyed[i];
        (i, kps[i].sign_with_path(&key[params.n..], path, 0, cert.slot, &payload, 1 << 30).expect("a counter"))
    });
    println!("keys and votes: {:.2} s (setup, not measured further)", t0.elapsed().as_secs_f64());

    let t = Instant::now();
    let (stmt, sigs) = collect(params, KINDS, &roster, cert.slot, 0, &payload, &votes, 4, 5).expect("the signers reach 4/5");
    let collect_s = t.elapsed().as_secs_f64();
    assert_eq!(stmt.bits, bits);
    let (signed, total) = roster.tally(&stmt.bits);
    let calls = stmt.calls(&roster, &qax::trace_certificate(&stmt, &roster, &sigs).expect("trace").0).expect("calls");
    let perms = total_permutations(&calls);
    assert_eq!(perms, signers * params.calls_full(qax::NOTAR_MSG_LEN));
    println!("stake {signed} of {total} ({:.2}%); {} calls, {perms} permutations (padded {}); aggregator's native verification of {} votes: {collect_s:.3} s",
        100.0 * signed as f64 / total as f64, calls.len(), perms.next_power_of_two(), votes.len());

    let mut prove_times = Vec::new();
    let mut verify_times = Vec::new();
    let mut proof = None;
    for _ in 0..reps {
        let t = Instant::now();
        let p = prove_certificate(&stmt, &roster, &sigs, target).expect("prove");
        prove_times.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        verify_certificate(&stmt, &roster, &p, target).expect("verify");
        verify_times.push(t.elapsed().as_secs_f64());
        proof = Some(p);
    }
    let proof = proof.expect("one rep");
    let b = proof.bytes();
    let median = |v: &mut Vec<f64>| {
        v.sort_by(f64::total_cmp);
        v[v.len() / 2]
    };
    println!("proof bytes: total {} (hints {}, gkr {}, pcs {}, wiring {})", b.total(), b.hints, b.gkr, b.pcs, b.wiring);
    println!("prove: median {:.3} s of {:?}", median(&mut prove_times), prove_times);
    println!("verify: median {:.4} s of {:?}", median(&mut verify_times), verify_times);
    // The statement's commitment is over the roster, so a proof for these signers does not verify
    // under another bitmap.
    let fewer = CertStatement { bits: { let mut b = stmt.bits.clone(); b[ranks[0]] = false; b }, ..stmt.clone() };
    assert!(verify_certificate(&fewer, &roster, &proof, target).is_err());

    #[cfg(feature = "vulkan")]
    if std::env::var("QAX_GPU").is_ok_and(|v| v.trim() == "1") {
        use dsig_slab::gpu::{GpuService, try_with_gpu};
        let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
        let gpu = service.client();
        let mut gpu_times = Vec::new();
        for _ in 0..reps {
            let t = Instant::now();
            let (p, _) = try_with_gpu(&gpu, || prove_certificate(&stmt, &roster, &sigs, target)).expect("a GPU scope");
            gpu_times.push(t.elapsed().as_secs_f64());
            assert!(p.expect("prove") == proof, "the GPU proof's bytes differ from the CPU proof's");
        }
        println!("prove on {} ({}): median {:.3} s of {:?}, bytes identical to the CPU proof", gpu.info().name, gpu.info().device_type, median(&mut gpu_times), gpu_times);
    }
}
