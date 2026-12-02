//! Release benchmark for `panzk-zktls`: measures circuit compilation, cold/warm 128-bit QROM
//! `ZkSpineProver` / `ZkSpineVerifier` and `panzk-voleith` (`qrom-s`, `faest-128s`) prove/verify
//! latency, exact proof byte breakdowns, and algebraic zero-knowledge distinguisher hits (`0`).

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use panzk_voleith::field::{Gf, and_bit};
use panzk_voleith::{Instance, Masking, Params, prove_with, verifier_view};
use panzk_xorand::Lin;
use panzk_xorand::zk::{BLIND_VARS, XorAndZkCo, rows_hide};
use panzk_zktls::{
    OracleQuote, PRICE_SCALE, ZKTLS_ZK_DOMAIN, ZkTlsProver, ZkTlsReceipt, ZkTlsShape,
    build_tls13_oracle_session,
};

const ENDPOINT_PREFIX: &[u8] =
    b"GET /v1/oracle/price HTTP/1.1\r\nHost: price.pyth.network\r\n";

fn vole_a1(inst: &Instance<'_>, w: &[bool], tag: &[Gf], chi: &[Gf]) -> Gf {
    let c = inst.circuit;
    let form = |l: &Lin| (l.eval(w), l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize]));
    let nonlinear_rows: Vec<_> = c
        .rows()
        .iter()
        .filter(|r| !r.a.ws.is_empty() && !r.b.ws.is_empty())
        .collect();
    let mut sa1 = Gf::ZERO;
    for (r, &x) in nonlinear_rows.iter().zip(chi) {
        let ((a, va), (b, vb), (_, vc)) = (form(&r.a), form(&r.b), form(&r.c));
        sa1 += x * (and_bit(vb, a) + and_bit(va, b) + vc + tag[r.out as usize]);
    }
    for ((l, _), &x) in inst.claims.iter().zip(&chi[nonlinear_rows.len()..]) {
        sa1 += x * form(l).1;
    }
    sa1
}

fn run_bench_for_shape(label: &str, shape: ZkTlsShape, prefix: &[u8], req_hdr: &[u8], resp_hdr: &[u8]) {
    let t_compile = Instant::now();
    let prover = ZkTlsProver::build(shape).expect("compile zkTLS circuit");
    let compile_ms = t_compile.elapsed().as_secs_f64() * 1e3;

    let stats = prover.stats();
    let spine_circ = prover.spine_circuit();
    let spine_layout = prover.spine_layout();
    println!("\n======================================================================");
    println!("=== {label} ===");
    println!(
        "Shape: req_pt_bytes={} B, resp_pt_bytes={} B, endpoint_prefix_len={} B, PRICE_SCALE={}",
        shape.req_pt_bytes, shape.resp_pt_bytes, shape.endpoint_prefix_len, PRICE_SCALE
    );
    println!(
        "CompiledGlue: input_wires={}, total_rows={} (coproc_rows={}, glue_rows={}), static_claims={}, coproc_calls={}",
        stats.input_wires,
        stats.total_rows,
        stats.coproc_rows,
        stats.glue_rows,
        stats.claims,
        stats.coprocessor_calls
    );
    println!(
        "ZkSpine Layout: spine_wires={}, spine_rows={}, bit_vars={} (hiding table 2^{} bits), compile_time={:.2} ms",
        spine_circ.wires(),
        spine_circ.rows().len(),
        spine_layout.bit_vars(),
        spine_layout.bit_vars() + 1,
        compile_ms
    );

    let quote = OracleQuote::new([0x42; 32], 185_420_000, 1_764_662_400).unwrap();
    let (stmt, wit) = build_tls13_oracle_session(
        &shape,
        prefix,
        req_hdr,
        resp_hdr,
        quote,
        [0x11; 32],
        [0x22; 32],
        [0x33; 32],
        *b"req_bench_01",
        *b"rsp_bench_01",
    )
    .unwrap();

    // 1. Cold & warm `ZkSpine` QROM-128 prove + verify:
    let mut rng = XofRng::from_seed([0x51; 32]);
    let t_cold_p = Instant::now();
    let receipt = prover.prove(&stmt, &wit, &mut rng).expect("ZkSpine prove");
    let cold_prove_ms = t_cold_p.elapsed().as_secs_f64() * 1e3;

    let t_cold_v = Instant::now();
    prover.verify(&stmt, &receipt).expect("ZkSpine verify");
    let cold_verify_ms = t_cold_v.elapsed().as_secs_f64() * 1e3;

    let warm_iters = 3usize;
    let mut warm_prove_sum = 0.0;
    let mut warm_verify_sum = 0.0;
    for i in 0..warm_iters {
        let mut r = XofRng::from_seed([0x60 + i as u8; 32]);
        let tp = Instant::now();
        let rec = prover.prove(&stmt, &wit, &mut r).unwrap();
        warm_prove_sum += tp.elapsed().as_secs_f64() * 1e3;
        let tv = Instant::now();
        prover.verify(&stmt, &rec).unwrap();
        warm_verify_sum += tv.elapsed().as_secs_f64() * 1e3;
    }

    let serialized = receipt.to_bytes();
    let decoded = ZkTlsReceipt::from_bytes(&serialized).expect("deserialize receipt");
    assert_eq!(decoded, receipt);

    println!(
        "\n[Engine 1: ZkSpine (XorAndZkCo + WiringZk, 128-bit QROM)]\n  cold prove:  {:.2} ms | warm prove ({}x avg):  {:.2} ms\n  cold verify: {:.2} ms | warm verify ({}x avg): {:.2} ms\n  proof bytes: co_proof={} B, wiring_proof={} B, opening={} B | raw_sum={} B, serialized={} B ({:.2} KiB)",
        cold_prove_ms,
        warm_iters,
        warm_prove_sum / warm_iters as f64,
        cold_verify_ms,
        warm_iters,
        warm_verify_sum / warm_iters as f64,
        receipt.co_proof.byte_len(),
        receipt.wiring_proof.byte_len(),
        receipt.opening.byte_len(),
        receipt.byte_len(),
        serialized.len(),
        serialized.len() as f64 / 1024.0
    );

    let co = XorAndZkCo::new(spine_layout, "zktls", spine_circ).unwrap();
    let mut t = BinTranscript::new(ZKTLS_ZK_DOMAIN);
    t.absorb(b"dsig-spine/zk/statement", &stmt.statement_bytes(&shape));
    t.absorb(b"dsig-spine/zk/statement", &spine_layout.descriptor());
    t.absorb_digest(b"dsig-spine/zk/roots", &receipt.opening.table.0.root);
    t.absorb_digest(b"dsig-spine/zk/roots", &receipt.opening.masks.root);
    t.absorb(b"dsig-spine/zk/coprocessor", &0u64.to_le_bytes());
    let (rho, _, rho2) = co.replay_points(spine_layout, &receipt.co_proof, &mut t).unwrap();
    let w_spine = prover.spine_witness_wires(&stmt, &wit).unwrap();
    let mut m_unblinded = vec![false; 1 << co.shape.vars];
    m_unblinded[..w_spine.len()].copy_from_slice(&w_spine);
    let revealed = [
        receipt.co_proof.finals[0],
        receipt.co_proof.finals[1],
        receipt.co_proof.finals[2],
        receipt.co_proof.value,
    ];
    let spine_hits = usize::from(co.revealed(&m_unblinded, &rho, &rho2) == revealed);
    println!(
        "  hiding check: rows_hide(rho)={} (BLIND_VARS={}, rank=320), unblinded distinguisher hits={}",
        rows_hide(&rho),
        BLIND_VARS,
        spine_hits
    );
    assert!(rows_hide(&rho) && spine_hits == 0);

    // 2. `panzk-voleith` (`qrom-s` 128-bit QROM & `faest-128s` 128-bit classical):
    for params in [Params::qrom_s(), Params::faest_128s()] {
        let tp_cold = Instant::now();
        let vp = prover.prove_vole(&params, &stmt, &wit, [0x71; 32]).unwrap();
        let vp_cold_ms = tp_cold.elapsed().as_secs_f64() * 1e3;
        let tv_cold = Instant::now();
        prover.verify_vole(&params, &stmt, &vp).unwrap();
        let vv_cold_ms = tv_cold.elapsed().as_secs_f64() * 1e3;

        let mut p_sum = 0.0;
        let mut v_sum = 0.0;
        for i in 0..warm_iters {
            let tp = Instant::now();
            let p = prover.prove_vole(&params, &stmt, &wit, [0x80 + i as u8; 32]).unwrap();
            p_sum += tp.elapsed().as_secs_f64() * 1e3;
            let tv = Instant::now();
            prover.verify_vole(&params, &stmt, &p).unwrap();
            v_sum += tv.elapsed().as_secs_f64() * 1e3;
        }
        let v_bytes = prover.vole_proof_bytes(&params, &stmt, &vp).unwrap();

        let (pub_in, glue_wit) = prover.inputs_and_witness(&stmt, &wit).unwrap();
        let inst = prover.compiled().instance(&pub_in).unwrap();
        let w_glue = prover.compiled().witness_wires(&pub_in, &glue_wit).unwrap();
        let (key, delta, chi) = verifier_view(&inst, &params, &vp).unwrap();
        let tag: Vec<Gf> = key.iter().zip(&w_glue).map(|(&q, &b)| q + and_bit(delta, b)).collect();
        let full_hits = usize::from(vole_a1(&inst, &w_glue, &tag, &chi) == vp.msg3.a_tilde);

        let leaky = prove_with(inst.clone(), &params, w_glue.clone(), [0x99; 32], Masking::NoQsMask).unwrap();
        let (lkey, ldelta, lchi) = verifier_view(&inst, &params, &leaky).unwrap();
        let ltag: Vec<Gf> = lkey.iter().zip(&w_glue).map(|(&q, &b)| q + and_bit(ldelta, b)).collect();
        let leaky_hits = usize::from(vole_a1(&inst, &w_glue, &ltag, &lchi) == leaky.msg3.a_tilde);
        assert_eq!(full_hits, 0);
        assert_eq!(leaky_hits, 1);

        println!(
            "\n[Engine 2: panzk-voleith ({})]\n  cold prove:  {:.2} ms | warm prove ({}x avg):  {:.2} ms\n  cold verify: {:.2} ms | warm verify ({}x avg): {:.2} ms\n  proof bytes: {} B ({:.2} KiB) | distinguisher hits={} (NoQsMask positive control={})",
            params.name,
            vp_cold_ms,
            warm_iters,
            p_sum / warm_iters as f64,
            vv_cold_ms,
            warm_iters,
            v_sum / warm_iters as f64,
            v_bytes,
            v_bytes as f64 / 1024.0,
            full_hits,
            leaky_hits
        );
    }
}

fn main() {
    run_bench_for_shape(
        "Profile A: Single-Record TLS 1.3 HTTP 200 OK Oracle Receipt (176B, hidden Set-Cookie/Api-Key)",
        ZkTlsShape::single_record_oracle(176),
        b"",
        b"",
        b"Set-Cookie: sid=sk_live_secret_9988\r\n",
    );
    run_bench_for_shape(
        "Profile B: Bidirectional Request + Response TLS 1.3 Session (128B Req + 192B Resp)",
        ZkTlsShape::default_oracle_feed(ENDPOINT_PREFIX.len()),
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_bench_secret_token_9988\r\n",
        b"Content-Type: application/json\r\n",
    );
}
