//! One Keccak WHIR opening per independent bit table. See docs/notes/whir-capacity.md.
//! Fixed RNG for benchmarking only. No parity, wiring or bitness argument.
use dsig_field::{Fp, keccak::keccak256, poly::mle_eval_base, rng::XofRng};
use dsig_whir::{
    Keccak256, WhirParams, commit_with,
    evm::{EvmProfile, EvmTier, KeccakChannel, encode_calldata, statements_root, vk_digest},
    open, verify,
};
use std::{path::PathBuf, time::Instant};

fn main() {
    let dir = PathBuf::from(std::env::args_os().nth(1).expect("new output directory"));
    std::fs::create_dir(&dir).unwrap();
    let mut profiles = Vec::new();
    for (n, count, folds) in [
        (20, 1 << 20, vec![4, 3, 3, 3, 3]),
        (16, 49152, vec![4, 3, 3, 3]),
    ] {
        let tier = EvmTier::Qrom128;
        let p = EvmProfile {
            num_vars: n,
            tier,
            zk: true,
        };
        let domains = (0..folds.len()).map(|i| n + 4 - i).collect();
        let params =
            WhirParams::with_plan_domains_grinding(p.config(), domains, folds, tier.grind_bits())
                .unwrap();
        let s = &params.schedule;
        let vk = vk_digest(&params);
        let hex = vk.iter().map(|x| format!("{x:02x}")).collect::<String>();
        let rounds: Vec<_> = s
            .rounds
            .iter()
            .map(|r| (r.fold_vars, r.log_domain, r.queries, r.ood_next))
            .collect();
        let profile = format!(
            "{{ name := \"{}\", vk := 0x{hex}, numVars := {n}, zk := true, vars := {}, blindCells := {}, maskDim := {}, regimeTag := {}, ood0 := {}, grind := {}, finalVars := {}, finalDim := {}, rounds := {rounds:?} }}",
            p.name(),
            s.vars,
            s.blind_cells,
            s.mask_dim,
            s.config.regime.tag(),
            s.ood0,
            s.rounds[0].grind_bits,
            s.final_vars,
            s.final_dim
        );
        eprintln!(
            "{profile} rbr={:.3} schedule_qrom={:.3}",
            s.rbr_bits, s.qrom_bits
        );
        profiles.push(profile);
        let mut rng = XofRng::from_seed(keccak256(p.name().as_bytes()));
        let mut bits = vec![Fp::ZERO; 1 << n];
        for x in &mut bits[..count] {
            if rng.next_u64() & 1 == 1 {
                *x = Fp::ONE;
            }
        }
        let start = Instant::now();
        let (c, state) = commit_with::<Keccak256>(&params, &bits, &mut rng);
        let commit = start.elapsed();
        let point: Vec<_> = (0..n).map(|_| rng.ext5()).collect();
        let value = mle_eval_base(&bits, &point);
        let claims = [(point, value)];
        let root = statements_root(&c, &claims);
        let channel = || {
            let mut t = KeccakChannel::evm();
            t.absorb(b"dreggfi/statements", &root);
            t
        };
        let proof = open(&params, state, &claims, &mut channel()).unwrap();
        let prove = start.elapsed();
        let start = Instant::now();
        verify(&params, &c, &claims, &proof, &mut channel()).unwrap();
        let check = start.elapsed();
        let bytes = encode_calldata(&params, &c, &claims, &proof);
        println!(
            "n={n} commit={commit:?} eval+open={:?} prove={prove:?} verify={check:?} bytes={}",
            prove - commit,
            bytes.len()
        );
        std::fs::write(
            dir.join(format!("n{n}.bin")),
            [&vk[..], &root, &bytes].concat(),
        )
        .unwrap();
    }
    std::fs::write(dir.join("profiles.txt"), profiles.join(",\n")).unwrap();
}
