//! Prove and verify a WebAuthn passkey assertion in zero knowledge (`ZkPasskeySystem`: VOLEitH
//! binary half + `p256_ecdsa_a_linked` hiding WHIR + 3-repetition `GF(2^128)` interface-only MAC
//! link), printing exact byte breakdown and prove/verify timings.
//!
//! ```text
//! RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-passkey --example zk_passkey -- [VECTOR] [qrom_s|qrom_f|faest_128s|faest_128f] [RUNS]
//! ```

use std::time::Instant;

use dsig_realcrypto::p256_ecdsa_circuit::EcdsaCircuit;
use dsig_realcrypto::p256_link::EcdsaLinkedCircuit;
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::zk_passkey::ZkPasskeySystem;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn vector(name: &str) -> (Statement, Assertion) {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == name).unwrap_or_else(|| panic!("no vector {name}"));
    let (st, a) = (&v["statement"], &v["assertion"]);
    let s = |x: &serde_json::Value| x.as_str().expect("string").to_string();
    let a32 = |x: &serde_json::Value| -> [u8; 32] { unhex(&s(x)).try_into().expect("32 bytes") };
    let cdj = unhex(&s(&a["client_data_json"]));
    (
        Statement {
            base: 1 << 20,
            rp_id: s(&st["rp_id"]).into_bytes(),
            challenge: unhex(&s(&st["challenge"])),
            origin: s(&st["origin"]),
            stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
            require_uv: st["require_uv"].as_bool().unwrap(),
            key_commitment: a32(&st["key_commitment"]),
            cdj_len: cdj.len(),
        },
        Assertion {
            auth_data: unhex(&s(&a["authenticator_data"])),
            client_data_json: cdj,
            cose_key: unhex(&s(&a["credential_public_key"])),
            blind: a32(&a["blind"]),
            sig_r: a32(&a["sig_r"]),
            sig_s: a32(&a["sig_s"]),
        },
    )
}

/// Count payloads after multi-opening deduplication and final-round syndrome coding.
fn report_wire(proof: &dsig_piop::ZkPiopProof) {
    use dsig_piop::zk::WhirOpenings;
    use dsig_whir::{Opening, RoundProof};

    if let Some(u) = &proof.unified {
        let mut q_bits = 0usize;
        let mut salts = 0usize;
        let mut siblings = 0usize;
        let mut sc_exts = 0usize;
        let mut ring71_tail = 0usize;
        let mut count = |o: &Opening| {
            q_bits += 61 * o.base.len() + 305 * o.ext.len();
            salts += o.salts.iter().map(|s| s.len()).sum::<usize>();
            siblings += o.siblings.iter().map(|h| h.len()).sum::<usize>();
        };
        match &proof.whir {
            WhirOpenings::Pair(pair) => {
                for i in 0..2 {
                    count(&pair.opening0[i]);
                    sc_exts += 2 * pair.sumcheck0[i].len() + usize::from(pair.mask0[i].is_some());
                }
                if let Some(rem) = &pair.rem_opening {
                    count(&rem.opening0);
                    sc_exts += 2 * rem.sumcheck0.len() + usize::from(rem.mask0.is_some());
                }
                for round in pair.prefix_rounds.iter().chain(&pair.rounds) {
                    count(&round.opening);
                    sc_exts += 2 * round.sumcheck.len() + usize::from(round.mask_claim.is_some());
                }
            }
            WhirOpenings::Ring71Tail(tail) => {
                for i in 0..3 {
                    count(&tail.opening0[i]);
                    sc_exts += 2 * tail.sumcheck0[i].len() + 1;
                }
                ring71_tail = tail.root_g.to_wire_bytes().len() + tail.akita_proof.wire_bytes();
            }
            WhirOpenings::Separate { .. } => panic!("unified uses Pair or Ring71Tail"),
        }
        let queries = q_bits.div_ceil(8);
        let whir_sc = (305 * sc_exts).div_ceil(8);
        let piop_sc_exts = 1
            + u.sumcheck.rounds.iter().map(Vec::len).sum::<usize>()
            + u.sumcheck.mask_evals.len();
        let piop_sc = (305 * piop_sc_exts).div_ceil(8);
        let eval_exts = u.ext_count() - piop_sc_exts;
        let evals = (305 * eval_exts).div_ceil(8);
        let openings = proof.whir_bytes().0;
        let total = proof.to_bytes().len();
        let other = total.saturating_sub(queries + salts + siblings + whir_sc + ring71_tail + piop_sc + evals);
        println!(
            "p256_bytes openings={openings} query_values={queries} salts={salts} merkle_siblings={siblings} whir_sumcheck={whir_sc} ring71_tail={ring71_tail} piop_sumcheck={piop_sc} column_evaluations={evals} other={other}"
        );
        return;
    }

    let mut queries = 0;
    let mut salts = 0;
    let mut siblings = 0;
    let mut whir_sc = 0;
    let mut count = |o: &Opening| {
        queries += 8 * o.base.len() + 40 * o.ext.len();
        salts += o.salts.iter().map(|s| s.len()).sum::<usize>();
        siblings += o.siblings.iter().map(|h| h.len()).sum::<usize>();
    };
    let mut rounds = Vec::<&RoundProof>::new();
    match &proof.whir {
        WhirOpenings::Separate { batch, psi } => {
            rounds.extend(&batch.rounds);
            rounds.extend(psi.iter().flat_map(|w| &w.rounds));
        }
        WhirOpenings::Pair(pair) => {
            for i in 0..2 {
                count(&pair.opening0[i]);
                whir_sc += 80 * pair.sumcheck0[i].len() + 40 * usize::from(pair.mask0[i].is_some());
            }
            if let Some(rem) = &pair.rem_opening {
                count(&rem.opening0);
                whir_sc += 80 * rem.sumcheck0.len() + 40 * usize::from(rem.mask0.is_some());
            }
            rounds.extend(&pair.prefix_rounds);
            rounds.extend(&pair.rounds);
        }
        WhirOpenings::Ring71Tail(_) => unreachable!("Ring71Tail is handled in the unified branch"),
    }
    let late = proof.phase2.as_ref().and_then(|p| p.proof.as_ref());
    rounds.extend(late.into_iter().flat_map(|w| &w.rounds));
    for round in rounds {
        count(&round.opening);
        whir_sc += 80 * round.sumcheck.len() + 40 * usize::from(round.mask_claim.is_some());
    }
    let piop_sc: usize = proof.zerochecks.iter().map(|z| &z.sumcheck)
        .chain(proof.inv_checks.iter().map(|z| &z.sumcheck))
        .chain(proof.channel_check.iter().map(|z| &z.sumcheck))
        .map(|s| 40 * (1 + s.mask_evals.len() + s.rounds.iter().map(Vec::len).sum::<usize>()))
        .sum();
    let evals = 40 * (proof.zerochecks.iter().map(|z| z.committed_evals.len()).sum::<usize>()
        + proof.inv_checks.iter().map(|z| z.committed_evals.len() + z.psi_evals.len()).sum::<usize>()
        + proof.channel_check.iter().flat_map(|c| &c.table_evals).map(|(c,p)| c.len() + p.len()).sum::<usize>());
    let (a,b) = proof.whir_bytes();
    let openings = a + b + late.map_or(0, |w| w.to_bytes().len());
    let other = proof.to_bytes().len() - queries - salts - siblings - whir_sc - piop_sc - evals;
    println!("p256_bytes openings={openings} query_values={queries} salts={salts} merkle_siblings={siblings} whir_sumcheck={whir_sc} piop_sumcheck={piop_sc} column_evaluations={evals} other={other}");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let name = args.get(1).map_or("valid", String::as_str);
    let params = match args.get(2).map(String::as_str) {
        None | Some("qrom_s") => panzk_voleith::Params::qrom_s(),
        Some("qrom_f") => panzk_voleith::Params::qrom_f(),
        Some("faest_128s") => panzk_voleith::Params::faest_128s(),
        Some("faest_128f") => panzk_voleith::Params::faest_128f(),
        Some(other) => panic!("unknown params {other}"),
    };
    let runs: usize = args.get(3).map_or(1, |s| s.parse().expect("positive run count"));
    let (stmt, assertion) = vector(name);
    let t_setup = Instant::now();
    let _ = EcdsaLinkedCircuit::get();
    let linked_ms = t_setup.elapsed().as_secs_f64() * 1e3;
    let _ = EcdsaCircuit::get_a_shared();
    let circuits_ms = t_setup.elapsed().as_secs_f64() * 1e3;
    let sys = ZkPasskeySystem::new(&stmt).expect("zk passkey system");
    let setup_s = t_setup.elapsed().as_secs_f64();

    if runs == 0 {
        println!("linked_load={linked_ms:.2}ms circuits_load={circuits_ms:.2}ms setup={:.2}ms", setup_s * 1e3);
    }
    for run in 0..runs {
        let mut seed = [0x42u8; 32];
        seed[0] = seed[0].wrapping_add(run as u8);
        let t_prove = Instant::now();
        let proof = sys.prove(&stmt, &assertion, &params, seed).expect("zk passkey prove");
        let prove_s = t_prove.elapsed().as_secs_f64();

        let t_verify = Instant::now();
        sys.verify(&stmt, &params, &proof).expect("zk passkey verify");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        report_wire(&proof.p256);
        let sz = proof.size_breakdown(&sys, &stmt, &params).expect("size breakdown");
        let wire = proof.to_bytes(&sys, &stmt, &params).expect("passkey wire encode");
        assert_eq!(wire.len(), sz.total_bytes, "canonical wire matches size_breakdown");
        let decoded = panzk_passkey::zk_passkey::ZkPasskeyProof::from_bytes(&wire, &sys, &stmt, &params)
            .expect("passkey wire decode");
        sys.verify(&stmt, &params, &decoded).expect("decoded passkey proof verifies");
        println!(
            "zk_passkey vector={name} params={} run={}/{runs} threads={} linked_load={linked_ms:.2}ms circuits_load={circuits_ms:.2}ms setup={setup_s:.2}s prove={prove_s:.2}s verify={verify_ms:.1}ms vole={}B p256={}B mac={}B total={}B ({:.1} KiB)",
            params.name,
            run + 1,
            dsig_field::par::threads(),
            sz.vole_bytes,
            sz.p256_bytes,
            sz.mac_bytes,
            sz.total_bytes,
            sz.total_bytes as f64 / 1024.0
        );
    }
}
