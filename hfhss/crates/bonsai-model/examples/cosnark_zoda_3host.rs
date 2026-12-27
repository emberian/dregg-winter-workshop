// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real 3-host multi-process `cosnark_zoda` collaborative prover over `dark-3pc-core::net::tcp`
//! (CNSA 2.0 hybrid X448 + ML-KEM-1024 + Ed448 + ML-DSA-87 + ChaCha20-Poly1305 authenticated mesh)
//! using dealerless `(1, 3)` RSS Beaver triples from `dsig_binfield::rss_pcg`.
//!
//! `prepare` runs offline (acting as the witness owner / test setup): it draws fresh OS entropy
//! for a witness + 3 additive share files (`share-{0,1,2}.bin`), generates independent per-seat
//! CNSA 2.0 transport keys (`key-{0,1,2,3}.bin` + public `roster.bin`), and writes `stmt.bin`.
//! Operators ship ONLY `(share-i.bin, key-i.bin, roster.bin, stmt.bin)` to proving host `i`
//! (and delete `witness.bin` after running `single-baseline`), so NO proving host holds the
//! witness OR any other host's private transport key. Supports both plain (`Qrom128`) and
//! `--hiding` (`CoZodaHidingShape`, `Das80`/`Qrom128`) modes; every emitted proof is accepted by
//! `dsig_binfield::cosnark_zoda::verify_co_zoda` unchanged.

use std::net::{SocketAddr, TcpListener};
use std::path::PathBuf;
use std::time::{Duration, Instant};

use dark_3pc_core::net::tcp::{
    CLIENT_SEAT, ED448_PK_BYTES, ED448_SEED_BYTES, Roster, SEATS, SeatPublic, SeatSecret,
    TcpEndpoint,
};
use dark_3pc_core::net::{Mesh, Traffic, os_random_32};
use dsig_binfield::cosnark_zoda::rss_driver::{
    CoProverChannel, agree_rss_seeds_over_channel, prove_co_zoda_seat,
};
use dsig_binfield::cosnark_zoda::{
    CoSnarkError, CoZodaHidingShape, CoZodaStatement, LinearWordConstraint, SeatRng,
    split_additive_binary_shares_with_rng, verify_co_zoda,
};
use dsig_binfield::ext::{BIN_EXT_BYTES, BinExt};
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::poly::eq_table;
use dsig_binfield::rss_pcg::RssTopology;
use dsig_binfield::transcript::BinTranscript;
use dsig_binfield::zoda::{
    TensorZodaPlan, ZodaSecurityTarget, commit_zoda, open_zoda_mle, verify_zoda_mle,
};

struct DarkMeshChannel<'a>(&'a mut Mesh);

impl CoProverChannel for DarkMeshChannel<'_> {
    fn party(&self) -> usize {
        self.0.id
    }
    fn n_parties(&self) -> usize {
        3
    }
    fn exchange(
        &mut self,
        sends: &[(usize, Vec<u8>)],
        recv_from: &[usize],
    ) -> Result<Vec<(usize, Vec<u8>)>, CoSnarkError> {
        let replies = self.0.exchange(sends.to_vec(), recv_from, Traffic::Online);
        Ok(recv_from.iter().copied().zip(replies).collect())
    }
}

/// Read Linux peak resident set size (`VmHWM`) in KiB from `/proc/self/status` (0 on non-Linux).
fn peak_rss_kib() -> u64 {
    let Ok(s) = std::fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in s.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            if let Some(tok) = rest.split_whitespace().next() {
                if let Ok(v) = tok.parse::<u64>() {
                    return v;
                }
            }
        }
    }
    0
}

/// Load one seat's independent private transport key (`key-{seat}.bin`, 57 B Ed448 + 32 B ML-DSA-87)
/// and the public-only `roster.bin` (4 public keys, zero private keys).
fn load_seat_key_and_roster(key_path: &PathBuf, roster_path: &PathBuf) -> (Roster, SeatSecret) {
    let kraw = std::fs::read(key_path).unwrap();
    assert_eq!(kraw.len(), ED448_SEED_BYTES + 32);
    let ed_seed: [u8; ED448_SEED_BYTES] = kraw[..ED448_SEED_BYTES].try_into().unwrap();
    let mldsa_seed: [u8; 32] = kraw[ED448_SEED_BYTES..].try_into().unwrap();
    let secret = SeatSecret::from_seeds(&ed_seed, &mldsa_seed);

    let rraw = std::fs::read(roster_path).unwrap();
    let mut cur = rraw.as_slice();
    let read_vec = |s: &mut &[u8]| -> Vec<u8> {
        let (lb, r) = s.split_first_chunk::<4>().unwrap();
        let len = u32::from_le_bytes(*lb) as usize;
        let (v, r2) = r.split_at(len);
        *s = r2;
        v.to_vec()
    };
    let mut pubs: [Option<SeatPublic>; SEATS] = Default::default();
    for slot in pubs.iter_mut().take(4) {
        let operator_id = read_vec(&mut cur);
        let (ed_b, r) = cur.split_first_chunk::<ED448_PK_BYTES>().unwrap();
        cur = r;
        let mldsa87 = read_vec(&mut cur);
        *slot = Some(SeatPublic { operator_id, ed448: *ed_b, mldsa87 });
    }
    assert!(cur.is_empty());
    (Roster::new(pubs).expect("valid public roster"), secret)
}

fn generate_fresh_keys_and_roster(out_dir: &PathBuf) {
    let mut roster_bytes = Vec::new();
    for s in 0..4usize {
        let r1 = os_random_32();
        let r2 = os_random_32();
        let mut ed_seed = [0u8; ED448_SEED_BYTES];
        ed_seed[..32].copy_from_slice(&r1);
        ed_seed[32..].copy_from_slice(&r2[..ED448_SEED_BYTES - 32]);
        let mldsa_seed = os_random_32();
        let sec = SeatSecret::from_seeds(&ed_seed, &mldsa_seed);
        let op = format!("cosnark-host-{s}");
        let pk = sec.public(op.as_bytes());
        roster_bytes.extend_from_slice(&(pk.operator_id.len() as u32).to_le_bytes());
        roster_bytes.extend_from_slice(&pk.operator_id);
        roster_bytes.extend_from_slice(&pk.ed448);
        roster_bytes.extend_from_slice(&(pk.mldsa87.len() as u32).to_le_bytes());
        roster_bytes.extend_from_slice(&pk.mldsa87);

        let mut kbytes = Vec::with_capacity(ED448_SEED_BYTES + 32);
        kbytes.extend_from_slice(&ed_seed);
        kbytes.extend_from_slice(&mldsa_seed);
        std::fs::write(out_dir.join(format!("key-{s}.bin")), kbytes).unwrap();
    }
    std::fs::write(out_dir.join("roster.bin"), roster_bytes).unwrap();
}

fn encode_stmt(stmt: &CoZodaStatement) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(stmt.plan.row_vars as u32).to_le_bytes());
    out.extend_from_slice(&(stmt.plan.col_vars as u32).to_le_bytes());
    out.extend_from_slice(&(stmt.plan.log_inv_rate_r as u32).to_le_bytes());
    out.extend_from_slice(&(stmt.plan.log_inv_rate_c as u32).to_le_bytes());
    out.push(match stmt.plan.target {
        ZodaSecurityTarget::Das80 => 0,
        ZodaSecurityTarget::Qrom128 => 1,
        ZodaSecurityTarget::Das128 => 2,
    });
    match stmt.hiding_shape {
        None => out.push(0),
        Some(hs) => {
            out.push(1);
            out.extend_from_slice(&(hs.data_rows as u32).to_le_bytes());
            out.extend_from_slice(&(hs.data_cols as u32).to_le_bytes());
            out.extend_from_slice(&(hs.hiding_rows as u32).to_le_bytes());
            out.extend_from_slice(&(hs.hiding_cols as u32).to_le_bytes());
        }
    }
    for e in &stmt.r_row {
        out.extend_from_slice(&e.to_bytes());
    }
    for e in &stmt.r_col {
        out.extend_from_slice(&e.to_bytes());
    }
    out.extend_from_slice(&stmt.expected_eval.to_bytes());
    out.extend_from_slice(&(stmt.linear_constraints.len() as u32).to_le_bytes());
    for lc in &stmt.linear_constraints {
        out.extend_from_slice(&(lc.terms.len() as u32).to_le_bytes());
        for &(idx, coeff) in &lc.terms {
            out.extend_from_slice(&(idx as u64).to_le_bytes());
            out.extend_from_slice(&coeff.to_bytes());
        }
        out.extend_from_slice(&lc.target.to_bytes());
    }
    out
}

fn decode_stmt(mut b: &[u8]) -> CoZodaStatement {
    let u32_r = |s: &mut &[u8]| -> usize {
        let (c, r) = s.split_first_chunk::<4>().unwrap();
        *s = r;
        u32::from_le_bytes(*c) as usize
    };
    let u8_r = |s: &mut &[u8]| -> u8 {
        let (c, r) = s.split_first().unwrap();
        *s = r;
        *c
    };
    let ext_r = |s: &mut &[u8]| -> BinExt {
        let (c, r) = s.split_first_chunk::<BIN_EXT_BYTES>().unwrap();
        *s = r;
        BinExt::from_bytes(c)
    };
    let row_vars = u32_r(&mut b);
    let col_vars = u32_r(&mut b);
    let lir_r = u32_r(&mut b);
    let lir_c = u32_r(&mut b);
    let target = match u8_r(&mut b) {
        0 => ZodaSecurityTarget::Das80,
        1 => ZodaSecurityTarget::Qrom128,
        2 => ZodaSecurityTarget::Das128,
        other => panic!("bad target tag {other}"),
    };
    let plan = TensorZodaPlan::new(row_vars, col_vars, lir_r, lir_c, target).unwrap();
    let hiding_shape = match u8_r(&mut b) {
        0 => None,
        1 => Some(CoZodaHidingShape {
            data_rows: u32_r(&mut b),
            data_cols: u32_r(&mut b),
            hiding_rows: u32_r(&mut b),
            hiding_cols: u32_r(&mut b),
        }),
        other => panic!("bad hiding tag {other}"),
    };
    let r_row: Vec<BinExt> = (0..row_vars).map(|_| ext_r(&mut b)).collect();
    let r_col: Vec<BinExt> = (0..col_vars).map(|_| ext_r(&mut b)).collect();
    let expected_eval = ext_r(&mut b);
    let n_lc = u32_r(&mut b);
    let mut linear_constraints = Vec::with_capacity(n_lc);
    for _ in 0..n_lc {
        let nt = u32_r(&mut b);
        let mut terms = Vec::with_capacity(nt);
        for _ in 0..nt {
            let (c, r) = b.split_first_chunk::<8>().unwrap();
            b = r;
            let idx = u64::from_le_bytes(*c) as usize;
            let coeff = ext_r(&mut b);
            terms.push((idx, coeff));
        }
        let target = ext_r(&mut b);
        linear_constraints.push(LinearWordConstraint { terms, target });
    }
    assert!(b.is_empty());
    CoZodaStatement {
        plan,
        n_parties: 3,
        r_row,
        r_col,
        expected_eval,
        linear_constraints,
        hiding_shape,
    }
}

fn cmd_prepare(out_dir: PathBuf, row_vars: usize, col_vars: usize, hiding: bool) {
    std::fs::create_dir_all(&out_dir).unwrap();
    generate_fresh_keys_and_roster(&out_dir);
    let target = if hiding && row_vars <= 8 {
        ZodaSecurityTarget::Das80
    } else {
        ZodaSecurityTarget::Qrom128
    };
    let plan = TensorZodaPlan::new(row_vars, col_vars, 2, 2, target).unwrap();
    let nr = plan.rows();
    let nc = plan.cols();
    let hiding_shape = if hiding {
        let hr = plan.sample_rows + 5;
        let hc = plan.sample_cols + 5;
        let hs = CoZodaHidingShape {
            data_rows: nr - hr,
            data_cols: nc - hc,
            hiding_rows: hr,
            hiding_cols: hc,
        };
        hs.validate(&plan).unwrap();
        Some(hs)
    } else {
        None
    };
    let (data_rows, data_cols) = hiding_shape.map(|h| (h.data_rows, h.data_cols)).unwrap_or((nr, nc));
    let mut rng = SeatRng::from_os().unwrap();
    let witness: Vec<u64> = (0..nr * nc).map(|_| rng.next_u64()).collect();
    let shares = split_additive_binary_shares_with_rng(&witness, 3, &mut rng);

    let r_row: Vec<BinExt> = (0..row_vars).map(|_| rng.next_ext()).collect();
    let r_col: Vec<BinExt> = (0..col_vars).map(|_| rng.next_ext()).collect();
    let g_r = eq_table(&r_col);
    let g_rp = eq_table(&r_row);
    let mut expected_eval = BinExt::ZERO;
    for r in 0..data_rows {
        for c in 0..data_cols {
            expected_eval ^= (g_rp[r] * g_r[c]).mul_gf64(GF2_64(witness[r * nc + c]));
        }
    }
    let last_data_idx = (data_rows - 1) * nc + (data_cols - 1);
    let lc_target = BinExt::from_gf64(GF2_64(witness[0]))
        ^ (BinExt::Y * BinExt::from_gf64(GF2_64(witness[last_data_idx])));
    let stmt = CoZodaStatement {
        plan: plan.clone(),
        n_parties: 3,
        r_row: r_row.clone(),
        r_col: r_col.clone(),
        expected_eval,
        linear_constraints: vec![LinearWordConstraint {
            terms: vec![(0, BinExt::ONE), (last_data_idx, BinExt::Y)],
            target: lc_target,
        }],
        hiding_shape,
    };
    std::fs::write(out_dir.join("stmt.bin"), encode_stmt(&stmt)).unwrap();
    let mut raw_wit = Vec::with_capacity(witness.len() * 8);
    for &w in &witness {
        raw_wit.extend_from_slice(&w.to_le_bytes());
    }
    std::fs::write(out_dir.join("witness.bin"), raw_wit).unwrap();
    for (i, sh) in shares.iter().enumerate() {
        let mut raw = Vec::with_capacity(sh.len() * 8);
        for &w in sh {
            raw.extend_from_slice(&w.to_le_bytes());
        }
        std::fs::write(out_dir.join(format!("share-{i}.bin")), raw).unwrap();
    }
    println!(
        "PREPARED dir={} rows={} cols={} words={} witness_kib={:.1}",
        out_dir.display(),
        nr,
        nc,
        nr * nc,
        (nr * nc * 8) as f64 / 1024.0,
    );
}

fn cmd_single_baseline(wit_path: PathBuf, stmt_path: PathBuf) {
    let stmt = decode_stmt(&std::fs::read(&stmt_path).unwrap());
    let raw_wit = std::fs::read(&wit_path).unwrap();
    let gf_wit: Vec<GF2_64> = raw_wit
        .chunks_exact(8)
        .map(|c| GF2_64(u64::from_le_bytes(c.try_into().unwrap())))
        .collect();
    let plan = &stmt.plan;
    let t0 = Instant::now();
    let (com_single, st_single) = commit_zoda(plan, &gf_wit).unwrap();
    let mut tr_single = BinTranscript::new(b"bench/single-zoda");
    let (proof_single, eval_single) = open_zoda_mle(&st_single, &stmt.r_row, &stmt.r_col, &mut tr_single).unwrap();
    let single_s = t0.elapsed().as_secs_f64();
    let t_ver = Instant::now();
    let mut tr_ver = BinTranscript::new(b"bench/single-zoda");
    let ver_eval = verify_zoda_mle(plan, &com_single, &stmt.r_row, &stmt.r_col, &proof_single, &mut tr_ver).unwrap();
    let ver_s = t_ver.elapsed().as_secs_f64();
    if stmt.hiding_shape.is_none() {
        assert_eq!(eval_single, stmt.expected_eval);
        assert_eq!(ver_eval, stmt.expected_eval);
    } else {
        assert_eq!(ver_eval, eval_single);
    }
    let rss_kib = peak_rss_kib();
    println!(
        "SINGLE_HOST_ZODA rows={} cols={} words={} witness_kib={:.1} prove_s={:.4} verify_s={:.4} proof_bytes={} peak_rss_mib={:.2}",
        plan.rows(),
        plan.cols(),
        plan.rows() * plan.cols(),
        (plan.rows() * plan.cols() * 8) as f64 / 1024.0,
        single_s,
        ver_s,
        proof_single.byte_len(),
        rss_kib as f64 / 1024.0,
    );
}

fn cmd_client(bind: SocketAddr, key_path: PathBuf, roster_path: PathBuf) {
    let (roster, secret) = load_seat_key_and_roster(&key_path, &roster_path);
    let ep = TcpEndpoint {
        seat: CLIENT_SEAT,
        secret: secret.into(),
        roster: roster.into(),
        session_id: [0xC0; 32],
        setup_timeout: Duration::from_secs(60),
        io_timeout: Duration::from_secs(120),
    };
    let listener = TcpListener::bind(bind).unwrap();
    let mut links = ep.accept_custodians(&listener).unwrap();
    // Wait for completion ping from all 3 hosts
    for (i, link) in links.iter_mut().enumerate() {
        let msg = link.recv().unwrap();
        println!("CLIENT_ACK host={i} msg={}", String::from_utf8_lossy(&msg));
    }
}

fn cmd_seat(
    id: usize,
    share_path: PathBuf,
    stmt_path: PathBuf,
    key_path: PathBuf,
    roster_path: PathBuf,
    addrs_csv: String,
) {
    let parsed: Vec<SocketAddr> = addrs_csv.split(',').map(|s| s.parse().unwrap()).collect();
    assert_eq!(parsed.len(), 4, "need 3 host addrs + 1 client addr");
    let mut addrs: [Option<SocketAddr>; SEATS] = [None; SEATS];
    for i in 0..4 {
        addrs[i] = Some(parsed[i]);
    }
    let stmt = decode_stmt(&std::fs::read(&stmt_path).unwrap());
    let raw_sh = std::fs::read(&share_path).unwrap();
    let my_share: Vec<u64> = raw_sh
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect();

    let (roster, secret) = load_seat_key_and_roster(&key_path, &roster_path);
    let ep = TcpEndpoint {
        seat: id,
        secret: secret.into(),
        roster: roster.into(),
        session_id: [0xC0; 32],
        setup_timeout: Duration::from_secs(60),
        io_timeout: Duration::from_secs(120),
    };
    let listener = (id < 2).then(|| {
        let bind = SocketAddr::from(([0, 0, 0, 0], parsed[id].port()));
        TcpListener::bind(bind).unwrap()
    });
    let t_hs = Instant::now();
    let mut mesh = ep.start_mesh(listener.as_ref(), &addrs, false).unwrap();
    let hs_s = t_hs.elapsed().as_secs_f64();

    let mut rng = SeatRng::from_os().unwrap();
    let t_prove = Instant::now();
    let (com, proof, eval) = {
        let mut chan = DarkMeshChannel(&mut mesh);
        let seeds = agree_rss_seeds_over_channel(RssTopology::ThreeOfOne, &[0x55; 32], &mut chan, &mut rng).unwrap();
        let mut tr = BinTranscript::new(b"cosnark-zoda/3host/v1");
        prove_co_zoda_seat(RssTopology::ThreeOfOne, &seeds, &stmt, &my_share, &mut chan, &mut rng, &mut tr).unwrap()
    };
    let prove_s = t_prove.elapsed().as_secs_f64();

    // Verify with the UNCHANGED public verifier `verify_co_zoda`!
    let t_ver = Instant::now();
    let mut tr_ver = BinTranscript::new(b"cosnark-zoda/3host/v1");
    let verified_eval = verify_co_zoda(&stmt, &com, &proof, &mut tr_ver).unwrap();
    let ver_s = t_ver.elapsed().as_secs_f64();
    assert_eq!(eval, stmt.expected_eval);
    assert_eq!(verified_eval, stmt.expected_eval);

    let tx_bytes: u64 = mesh.peers.iter().flatten().map(|l| l.sent).sum();
    let rx_bytes: u64 = mesh.peers.iter().flatten().map(|l| l.recv).sum();
    let rss_kib = peak_rss_kib();
    let summary = format!(
        "COSNARK_3HOST host={id} rows={} cols={} hs_s={hs_s:.4} prove_s={prove_s:.4} verify_s={ver_s:.4} tx_bytes={tx_bytes} rx_bytes={rx_bytes} peak_rss_mib={:.2} verified_unchanged=true",
        stmt.plan.rows(),
        stmt.plan.cols(),
        rss_kib as f64 / 1024.0,
    );
    println!("{summary}");
    mesh.client.send(summary.as_bytes()).unwrap();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("prepare") => {
            let out_dir = PathBuf::from(&args[2]);
            let row_vars: usize = args[3].parse().unwrap();
            let col_vars: usize = args[4].parse().unwrap();
            let hiding = args.get(5).map(|s| s.as_str()) == Some("--hiding");
            cmd_prepare(out_dir, row_vars, col_vars, hiding);
        }
        Some("single-baseline") => {
            let wit_path = PathBuf::from(&args[2]);
            let stmt_path = PathBuf::from(&args[3]);
            cmd_single_baseline(wit_path, stmt_path);
        }
        Some("client") => {
            let bind: SocketAddr = args[2].parse().unwrap();
            let key_path = PathBuf::from(&args[3]);
            let roster_path = PathBuf::from(&args[4]);
            cmd_client(bind, key_path, roster_path);
        }
        Some("seat") => {
            let id: usize = args[2].parse().unwrap();
            let share_path = PathBuf::from(&args[3]);
            let stmt_path = PathBuf::from(&args[4]);
            let key_path = PathBuf::from(&args[5]);
            let roster_path = PathBuf::from(&args[6]);
            let addrs = args[7].clone();
            cmd_seat(id, share_path, stmt_path, key_path, roster_path, addrs);
        }
        _ => {
            eprintln!("Usage:\n  prepare <dir> <row_vars> <col_vars> [--hiding]\n  single-baseline <witness.bin> <stmt.bin>\n  client <bind:port> <key-3.bin> <roster.bin>\n  seat <0|1|2> <share.bin> <stmt.bin> <key.bin> <roster.bin> <h0:p0,h1:p1,h2:p2,client:pc>");
            std::process::exit(1);
        }
    }
}
