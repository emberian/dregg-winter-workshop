//! End-to-end PIOP + WHIR HVZK overhead benchmark (`prove` + `WHIR(zk=false)` vs `prove_zk_os`
//! with `Libra` univariate-sum masks + 2-bit hypercube column blinding + `WHIR(zk=true)`).

use std::time::Instant;

use dsig_field::{Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{Oracle, PiopDescriptor, Witness, prove, prove_zk_os, verify, verify_zk_closed};
use dsig_whir::{ProverState, WhirParams, commit_os, open, stack_columns, stacked_point};

const DETVPA_CBOR: &[u8] = include_bytes!("../../descriptors/detvpa_json.dsig.cbor");
const DETVPA_PIN: &str = "9b4f45701e0fff42068fb20abdd419909054e6f42ece0ce6b4361547dc8a194d";
const UMEM_CBOR: &[u8] = include_bytes!("../../descriptors/umem_rw.dsig.cbor");
const UMEM_PIN: &str = "4cf6022db23313b2fbb964dff9dbbd916a0353e419572cb6c5326f98fe7a6179";

fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

struct PlainWhirOracle {
    states: Vec<(usize, usize, WhirParams, dsig_whir::Commitment, ProverState)>,
}

impl Oracle for PlainWhirOracle {
    fn commit(&mut self, table: usize, columns: &[(usize, &[Fp])]) -> Vec<u8> {
        let slices: Vec<&[Fp]> = columns.iter().map(|(_, v)| *v).collect();
        let mut stacked = stack_columns(&slices);
        let wvars = (stacked.len().trailing_zeros() as usize).max(10);
        stacked.resize(1 << wvars, Fp::ZERO);
        let params = WhirParams::new(wvars, false).unwrap();
        let (comm, state) = commit_os(&params, &stacked).unwrap();
        let bytes = comm.to_bytes();
        self.states.push((table, slices.len(), params, comm, state));
        bytes
    }
}

fn build_umem_witness(desc: &PiopDescriptor) -> Witness<'_> {
    let mut w = Witness::new(desc);
    let mut dom = [0u64; 32];
    let mut addr = [0u64; 32];
    let mut is_write = [0u64; 32];
    let mut write_val = [0u64; 32];
    let mut live = [0u64; 32];
    let mut prev_clk = [0u64; 32];
    let mut clk = [0u64; 32];
    let mut read_val = [0u64; 32];
    let mut new_val = [0u64; 32];
    let mut last_clk = [0u64; 16];
    let mut cur_val = [0u64; 16];
    let mut range_m = [0u64; 32];

    for s in 0..24usize {
        let a = s % 8;
        let wr = (s % 3 != 2) as u64;
        let wv = (s as u64 + 1) * 13;
        dom[s] = 1;
        addr[s] = a as u64;
        is_write[s] = wr;
        write_val[s] = if wr == 1 { wv } else { 0 };
        live[s] = 1;
        prev_clk[s] = last_clk[a];
        clk[s] = s as u64 + 1;
        read_val[s] = cur_val[a];
        new_val[s] = if wr == 1 { wv } else { cur_val[a] };
        let gap = clk[s] - prev_clk[s] - 1;
        range_m[gap as usize] += 1;
        last_clk[a] = clk[s];
        cur_val[a] = new_val[s];
    }

    let fps = |xs: &[u64]| xs.iter().map(|&v| Fp::new(v)).collect();
    w.set("mem_op", "dom", fps(&dom)).unwrap();
    w.set("mem_op", "addr", fps(&addr)).unwrap();
    w.set("mem_op", "is_write", fps(&is_write)).unwrap();
    w.set("mem_op", "write_val", fps(&write_val)).unwrap();
    w.set("mem_op", "live", fps(&live)).unwrap();
    w.set("mem_op", "prev_clk", fps(&prev_clk)).unwrap();
    w.set("mem_op", "clk", fps(&clk)).unwrap();
    w.set("mem_op", "read_val", fps(&read_val)).unwrap();
    w.set("mem_op", "new_val", fps(&new_val)).unwrap();
    w.set("init_final", "dom", fps(&[1u64; 16])).unwrap();
    w.set("init_final", "init_val", fps(&[0u64; 16])).unwrap();
    w.set("init_final", "final_clk", fps(&last_clk)).unwrap();
    w.set("init_final", "final_val", fps(&cur_val)).unwrap();
    w.set("range", "m", fps(&range_m)).unwrap();
    w
}

fn main() {
    let _ = (DETVPA_CBOR, DETVPA_PIN);
    let desc = PiopDescriptor::from_canonical_dcbor(UMEM_CBOR, &pin(UMEM_PIN)).unwrap();
    let w = build_umem_witness(&desc);
    let pub_in = w.public_inputs();

    // 1. Plain PIOP + non-ZK WHIR.
    let t0 = Instant::now();
    let mut oracle = PlainWhirOracle { states: Vec::new() };
    let mut tp = Transcript::new(b"zk-bench/plain");
    let (piop_proof, claims) = prove(&w, &mut oracle, &mut tp).unwrap();
    let mut whir_bytes = 0usize;
    let mut whir_proofs = Vec::new();
    for (ti, n_comm, params, comm, state) in oracle.states {
        let mut tc = Vec::new();
        for e in claims.evals.iter().filter(|e| e.table == ti) {
            let ord = desc.tables()[ti]
                .columns()
                .iter()
                .take(e.column)
                .filter(|c| c.kind() == ColumnKind::Committed)
                .count();
            let mut sp = stacked_point(ord, n_comm, &e.point);
            sp.resize(params.num_vars(), dsig_field::Ext5::ZERO);
            tc.push((sp, e.value));
        }
        let wp = open(&params, state, &tc, &mut tp).unwrap();
        whir_bytes += wp.to_bytes().len() + comm.to_bytes().len();
        whir_proofs.push((ti, n_comm, params, comm, wp));
    }
    let plain_prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let plain_kib = (piop_proof.as_bytes().len() + whir_bytes) as f64 / 1024.0;

    let t1 = Instant::now();
    let mut tv = Transcript::new(b"zk-bench/plain");
    let v_claims = verify(&pub_in, &piop_proof, &mut tv).unwrap();
    for (ti, n_comm, params, comm, wp) in &whir_proofs {
        let mut tc = Vec::new();
        for e in v_claims.evals.iter().filter(|e| e.table == *ti) {
            let ord = desc.tables()[*ti]
                .columns()
                .iter()
                .take(e.column)
                .filter(|c| c.kind() == ColumnKind::Committed)
                .count();
            let mut sp = stacked_point(ord, *n_comm, &e.point);
            sp.resize(params.num_vars(), dsig_field::Ext5::ZERO);
            tc.push((sp, e.value));
        }
        dsig_whir::verify(params, comm, &tc, wp, &mut tv).unwrap();
    }
    let plain_verify_ms = t1.elapsed().as_secs_f64() * 1e3;

    // 2. Composed HVZK (`prove_zk_os`: Libra + 2-bit hypercube column blinding + ZK WHIR).
    let t2 = Instant::now();
    let (zk_proof, zk_keccak) = prove_zk_os(&w, &mut Transcript::new(b"zk-bench/hvzk")).unwrap();
    let zk_prove_ms = t2.elapsed().as_secs_f64() * 1e3;
    assert!(zk_keccak.is_empty());
    let zk_kib = zk_proof.to_bytes().len() as f64 / 1024.0;

    let t3 = Instant::now();
    let _ = verify_zk_closed(&pub_in, &zk_proof, &mut Transcript::new(b"zk-bench/hvzk")).unwrap();
    let zk_verify_ms = t3.elapsed().as_secs_f64() * 1e3;

    println!(
        "descriptor=umem_rw plain_prove_ms={plain_prove_ms:.2} plain_verify_ms={plain_verify_ms:.2} plain_proof_kib={plain_kib:.1} | hvzk_prove_ms={zk_prove_ms:.2} hvzk_verify_ms={zk_verify_ms:.2} hvzk_proof_kib={zk_kib:.1} | prove_ratio={:.2}x size_ratio={:.2}x",
        zk_prove_ms / plain_prove_ms,
        zk_kib / plain_kib,
    );
}
