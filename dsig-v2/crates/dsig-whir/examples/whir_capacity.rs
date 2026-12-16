//! One Keccak WHIR opening per independent bit table. See docs/notes/whir-capacity.md.
//! Fixed RNG for benchmarking only. No parity, wiring or bitness argument.
#[path = "support/sign_pairs.rs"]
mod sign_pairs;
use dsig_field::{Fp, keccak::keccak256, poly::mle_eval_base, rng::XofRng};
use dsig_whir::{
    Keccak256, WhirParams, commit_with,
    evm::{EvmProfile, EvmTier, KeccakChannel, encode_calldata, statements_root, vk_digest},
    open, verify,
};
use std::{path::PathBuf, time::Instant};

// Expected bytes of the EVM statement and proof, including 4-byte counts. For independent
// draws, the expected occupied prefixes at depth d are 2^d (1-(1-2^-d)^q).
// Each occupied internal node contributes two children minus occupied children.
fn expected(params: &WhirParams) -> f64 {
    let s = &params.schedule;
    let mut bytes = (68 + (s.config.num_vars + 1 + s.ood0 + s.final_dim) * 40) as f64;
    for (i, r) in s.rounds.iter().enumerate() {
        let height = r.log_domain - r.fold_vars;
        let mut prev = 1.0;
        for depth in 1..=height {
            let width = (1u64 << depth) as f64;
            let occupied = width * (1.0 - (1.0 - 1.0 / width).powi(r.queries as i32));
            bytes += (2.0 * prev - occupied) * 32.0;
            prev = occupied;
        }
        let leaf = if i == 0 {
            (8 << r.fold_vars) + 72
        } else {
            40 << r.fold_vars
        };
        bytes += prev * leaf as f64;
        bytes += (4 + 8 + 80 * r.fold_vars + 40 * r.ood_next) as f64;
        if i == 0 {
            bytes += 40.0;
        }
        if i + 1 < s.rounds.len() {
            bytes += 32.0;
        }
    }
    bytes
}

fn tune(p: EvmProfile, extra: usize) -> WhirParams {
    let mut best = None;
    for len in 1..=8 {
        for mask in 0..(1usize << len) {
            let folds: Vec<_> = (0..len)
                .map(|i| (if i == 0 { 4 } else { 2 }) + ((mask >> i) & 1))
                .collect();
            let total = folds.iter().sum::<usize>();
            // WhirKeccakVerifier.maxChal and maxFinal (at most 32 coefficients).
            if total > p.num_vars.min(16) || total + 5 < p.num_vars {
                continue;
            }
            let domains = (0..len).map(|i| p.num_vars + extra - i).collect();
            let Ok(params) = WhirParams::with_plan_domains_grinding(
                p.config(),
                domains,
                folds,
                p.tier.grind_bits(),
            ) else {
                continue;
            };
            let s = &params.schedule;
            if s.final_dim > 32
                || s.rounds.iter().any(|r| r.queries > 152)
                || s.ood0 + s.rounds.iter().map(|r| r.ood_next).sum::<usize>() > 8
            {
                continue;
            }
            let cost = expected(&params);
            if best.as_ref().is_none_or(|(prev, _)| cost < *prev) {
                best = Some((cost, params));
            }
        }
    }
    best.expect("no eligible plan").1
}

fn main() {
    let dir = PathBuf::from(std::env::args_os().nth(1).expect("new output directory"));
    std::fs::create_dir(&dir).unwrap();
    let primary = std::env::var("WHIR_TUNE")
        .ok()
        .map(|x| x.parse::<usize>().unwrap());
    let late = std::env::var("WHIR_TUNE_LATE")
        .ok()
        .map(|x| x.parse::<usize>().unwrap())
        .or(primary);
    // Optional synthetic +/-1 Exit2 trace. Measure a single opening, never
    // infer a valid Keccak computation from a polynomial evaluation.
    let signs = std::env::var_os("WHIR_EXIT_SIGNS").map(|path| std::fs::read(path).unwrap());
    let paired = signs.is_some() && std::env::var("WHIR_PAIRS").as_deref() == Ok("1");
    let two = paired && signs.as_ref().is_some_and(|table| table.len() == 1 << 21);
    for e in [primary, late].into_iter().flatten() {
        assert!(
            (4..=5).contains(&e) || (e == 6 && signs.is_some())
                || (paired && (7..=if two { 7 } else { 8 }).contains(&e)),
            "WHIR_TUNE selects 4 or 5 extra domain bits (also 6 for sign tables, up to domain 2^27 for pairs)"
        );
    }
    let mut profiles = Vec::new();
    let bridge = std::env::var("WHIR_BRIDGE").as_deref() == Ok("1");
    for (n, count, folds) in [
        (
            20,
            if bridge { 584320 } else { 1 << 20 },
            vec![4, 3, 3, 3, 3],
        ),
        if bridge {
            (15, 31684, vec![4, 3, 3, 2])
        } else {
            (16, 49152, vec![4, 3, 3, 3])
        },
    ] {
        if signs.is_some() && n != 20 {
            continue;
        }
        let extra = if n == 20 { primary } else { late };
        let n = if paired && !two { 19 } else { n };
        let tier = match std::env::var("WHIR_TIER").as_deref() {
            Err(std::env::VarError::NotPresent) | Ok("Qrom128") => EvmTier::Qrom128,
            Ok("Johnson106") => EvmTier::Johnson106,
            Ok("Johnson128") => EvmTier::Johnson128,
            _ => panic!("expected Qrom128, Johnson106 or Johnson128"),
        };
        let p = EvmProfile {
            num_vars: n,
            tier,
            zk: true,
        };

        let params = if let Some(e) = extra {
            tune(p, e)
        } else {
            let domains = (0..folds.len()).map(|i| n + 4 - i).collect();
            WhirParams::with_plan_domains_grinding(p.config(), domains, folds, tier.grind_bits())
                .unwrap()
        };
        println!("expected={:.1}", expected(&params));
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
        let mut rng = XofRng::from_seed(keccak256(
            EvmProfile {
                tier: EvmTier::Qrom128,
                ..p
            }
            .name()
            .as_bytes(),
        ));
        let mut bits = vec![Fp::ZERO; 1 << n];
        if paired {
            bits = sign_pairs::pack(signs.as_ref().unwrap());
        } else if let Some(table) = &signs {
            assert_eq!(table.len(), bits.len());
            for (x, &b) in bits.iter_mut().zip(table) {
                *x = match b {
                    0 => Fp::ONE,
                    1 => -Fp::ONE,
                    _ => panic!("expected sign bits"),
                };
            }
        } else {
            for x in &mut bits[..count] {
                if rng.next_u64() & 1 == 1 {
                    *x = Fp::ONE;
                }
            }
        }
        let start = Instant::now();
        let (c, state) = commit_with::<Keccak256>(&params, &bits, &mut rng);
        let commit = start.elapsed();
        let point: Vec<_> = if paired {
            let (point, messages) = sign_pairs::reduce(&c, &bits, signs.as_ref().unwrap());
            std::fs::write(dir.join("unpack.bin"), messages).unwrap();
            point
        } else {
            (0..n).map(|_| rng.ext5()).collect()
        };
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
        let mut paths = 0;
        let mut symbols = 0;
        for r in &proof.rounds {
            let o = &r.opening;
            paths += 32 * o.siblings.len();
            symbols += 8 * o.base.len() + 40 * o.ext.len() + 32 * o.salts.len();
        }
        println!(
            "paths={paths} samples_with_salts={symbols} remainder={}",
            bytes.len() - paths - symbols
        );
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
