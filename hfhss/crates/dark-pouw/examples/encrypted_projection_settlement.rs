// SPDX-License-Identifier: AGPL-3.0-or-later
//! Measure a public replay of one encrypted StreamReinsPire projection.
//!
//! cargo run --profile test -p dark-pouw --example encrypted_projection_settlement -- /tmp/stream-public
//!
//! Deterministic benchmark keys only. The optional argument is an output path
//! prefix for binary test vectors. No secret probes are exported. Pass --batch
//! after the prefix to check the online and closed 2-row × 2-layer contractions.
//!
//! The context, query, upload and response files use the Stream codecs. The warm
//! EVM vector is signed i8 row-major W then m, B and b* as big-endian u64s.
//! The dot EVM vector contains [B, ksk, b*] then [Wρ, H′ᵀρ, −ρ] as big-endian
//! u64s. It tests a kernel. One public projection is insufficient for a
//! security claim. Its coefficients must be verified against the statement.
//! No compact argument, on-chain authentication, or proof of prompt encoding,
//! nonlinear execution, output delivery or payment is included.

use dark_pouw::{
    bonsai_ternary_pouw::IntWeight,
    proof_freivalds::exact_int_gemm,
    stream_reinspire::*,
    xof::{ds, FieldStream, SeedSource, Ts},
};
use std::time::Instant;

const K: usize = 128;
const N: usize = 16;
const Q: u64 = Q_STREAM;

fn residue(x: i128) -> u64 {
    x.rem_euclid(i128::from(Q)) as u64
}

fn export(name: &str, bytes: &[u8]) {
    println!(
        "{name} {} B ({} zero)",
        bytes.len(),
        bytes.iter().filter(|&&x| x == 0).count()
    );
    if let Some(prefix) = std::env::args().nth(1).filter(|s| s != "--batch") {
        std::fs::write(format!("{prefix}-{name}.bin"), bytes).unwrap();
    }
}

fn be(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_be_bytes()).collect()
}

fn sample(stream: &mut FieldStream) -> u64 {
    loop {
        let x = stream.next_u64() & ((1 << STREAM_Q_BITS) - 1);
        if x < Q {
            return x;
        }
    }
}

fn scan_entry(query: &StreamQuery, w: &IntWeight, i: usize, j: usize) -> i128 {
    (0..K)
        .map(|k| query.b[i * K + k] as i128 * w.w[k * N + j] as i128)
        .sum()
}

fn main() {
    dark_pouw::par::set_num_threads(3);
    let p = StreamReinsPireProfile::Standard128.params();
    assert!(p.is_production());
    let mut rng = hfhss_benches::SplitMix64::new(0x213b);
    let w = IntWeight::from_integers(
        K,
        N,
        (0..K * N).map(|_| (rng.next_u64() % 3) as i8 - 1).collect(),
    )
    .unwrap();
    let x: Vec<i8> = (0..K).map(|_| (rng.next_u64() % 31) as i8 - 15).collect();
    let crs = [9u8; 32];
    let start = Instant::now();
    let (server, mask) = StreamServerLayer::setup(&p, &crs, 5, &w, 1).unwrap();
    let lp = &server.public;
    println!("setup {:?}", start.elapsed());
    let session = StreamSession::new_single(
        &p,
        &crs,
        &SeedSource::FixedForBenchmark(b"ciphertext-projection/session"),
    )
    .unwrap();
    let (query, pending) = session.encrypt(lp, &x).unwrap();
    let start = Instant::now();
    let (resp, _, _) = server.respond(&w, &query, session.upload()).unwrap();
    println!("worker {:?}", start.elapsed());
    let context = lp.digest();
    let query_bytes = query.to_bytes();
    let upload = session.upload()[0].to_bytes(&p);
    let response = resp.to_bytes();
    export("context", &context);
    export("query", &query_bytes);
    export("upload", &upload);
    export("response", &response);

    // Treat these bytes as the independently authorized job. The worker
    // cannot choose the layer, upload or input after returning its answer.
    let public_key = KskUpload::from_bytes(&upload, &p).unwrap();
    let public_query = StreamQuery::from_bytes(&query_bytes).unwrap();
    let public_response = StreamResponse::from_bytes(&response).unwrap();
    let start = Instant::now();
    let pre = server.prestage_mask(&w, &[public_key]).unwrap();
    let m = pre.live_mask(N, p.n);
    println!("public mask {:?}", start.elapsed());
    let start = Instant::now();
    assert!(exact(&w, &public_query, &public_response, &m));
    let scan = StreamPending::from_centered(lp, 1, public_query.b.clone());
    assert_eq!(
        StreamSession::audit_y_root(lp, &w, &scan),
        public_response.y_root
    );
    println!(
        "public scan, all equations and Y root {:?}",
        start.elapsed()
    );
    for j in 0..N {
        let mut bad = public_response.clone();
        bad.b_star[j] = (bad.b_star[j] + 1) % Q;
        assert!(!exact(&w, &public_query, &bad, &m));
    }
    let mut wrong_query = public_query.clone();
    wrong_query.b[0] += 1;
    assert!(!exact(&w, &wrong_query, &public_response, &m));
    let mut wrong_mask = m.clone();
    wrong_mask[0] = (wrong_mask[0] + 1) % Q;
    assert!(!exact(&w, &public_query, &public_response, &wrong_mask));
    let mut other_weights = w.w.clone();
    other_weights[0] += 1;
    let other = IntWeight::from_integers(K, N, other_weights).unwrap();
    assert!(!exact(&other, &public_query, &public_response, &m));
    let b: Vec<u64> = query.b.iter().map(|&a| residue(a.into())).collect();
    let mut warm: Vec<u8> = w.w.iter().map(|&a| a as u8).collect();
    warm.extend(be(&m));
    warm.extend(be(&b));
    warm.extend(be(&resp.b_star));
    export("warm", &warm);

    let mut transcript = Ts::new(ds::FREIVALDS);
    transcript
        .absorb(b"dark-pouw/settlement/public-adjoint/v1")
        .absorb(&context)
        .absorb(&query_bytes)
        .absorb(&upload)
        .absorb(&response);
    let mut stream = transcript.reader();
    let rho: Vec<u64> = (0..N).map(|_| sample(&mut stream)).collect();
    let start = Instant::now();
    let adj = public_packing_adjoint(lp, &w, std::slice::from_ref(&rho)).unwrap();
    println!("public adjoint {:?}", start.elapsed());
    let mut a = b;
    a.extend(session.upload()[0].flatten_gadget_major());
    a.extend_from_slice(&resp.b_star);
    let mut c: Vec<u64> =
        w.w.chunks_exact(N)
            .map(|row| {
                residue(
                    row.iter()
                        .zip(&rho)
                        .map(|(&x, &y)| x as i128 * y as i128)
                        .sum(),
                )
            })
            .collect();
    c.extend(adj[0].iter().flatten().copied());
    c.extend(rho.iter().map(|&x| residue(-(x as i128))));
    assert_eq!(a.len(), c.len());
    assert_eq!(
        a.iter().zip(&c).fold(0, |s, (&x, &y)| add_product(s, x, y)),
        0
    );
    a.extend(c);
    export("dot", &be(&a));
    assert!(public_packing_adjoint(lp, &other, &[rho]).is_err());

    let sketch = DirectStreamSketch::build_tau(
        lp,
        &w,
        &SeedSource::FixedForBenchmark(b"ciphertext-projection/secret-sketch"),
        3,
    )
    .unwrap();
    let out = session
        .verify_and_decrypt(pending, lp, &resp, &mask, &sketch)
        .unwrap();
    let truth = exact_int_gemm(
        &x.iter().map(|&v| v as i64).collect::<Vec<_>>(),
        &w.w,
        1,
        K,
        N,
    );
    assert_eq!(out.into_iter().map(i128::from).collect::<Vec<_>>(), truth);
    if std::env::args().any(|arg| arg == "--batch") {
        batch(&p, &crs);
    }
}

// Public exact check once the verifier has independently computed the mask
// from the registered weights, layer, profile, CRS and client upload. The
// caller supplies independently authenticated query and key bytes. Checking
// a worker-supplied mask without binding it to those values is insufficient.
fn exact(w: &IntWeight, query: &StreamQuery, response: &StreamResponse, mask: &[u64]) -> bool {
    let rows = query.rows;
    if w.k != K
        || w.n != N
        || query.k != K
        || rows == 0
        || query.b.len() != rows * K
        || response.rows != rows
        || response.n_cols != N
        || response.b_star.len() != rows * N
        || mask.len() != rows * N
    {
        return false;
    }
    (0..rows).all(|i| {
        (0..N).all(|j| {
            let y = scan_entry(query, w, i, j);
            residue(y + i128::from(mask[i * N + j])) == response.b_star[i * N + j]
        })
    })
}

fn add_product(s: u64, x: u64, y: u64) -> u64 {
    residue(s as i128 + x as i128 * y as i128)
}

// 2 independent rows with separate secrets, 2 public layers, one upload per
// row. H' differs by layer but every row meets exactly the same layer maps.
// No assertion of activation continuity between layers is made here.
// After fixing all four pairs, contract the residuals with a_i * rho_j,
// so the key contribution is one inner product between sum_i a_i ksk_i
// and sum_j H'_j^T rho_j. Both sums still have to be authenticated. This
// identity alone saves neither the input bytes nor their binding cost.
fn batch(p: &StreamParams, crs: &[u8; 32]) {
    let mut rng = hfhss_benches::SplitMix64::new(0xa91e);
    let sess = StreamSession::new(
        p,
        crs,
        2,
        &SeedSource::FixedForBenchmark(b"ciphertext-projection/batch"),
    )
    .unwrap();
    let mut transcript = Ts::new(ds::FREIVALDS);
    transcript.absorb(b"dark-pouw/settlement/2x2/v1");
    let mut bytes = 0;
    for key in sess.upload() {
        let upload = key.to_bytes(p);
        bytes += upload.len();
        transcript.absorb(&upload);
    }
    let mut jobs = Vec::new();
    // This second, deterministic check exercises online arithmetic only.
    // Its fixed test coins are not used by the public transcript below.
    let mut online = OnlineWindow::new(p.n * p.ell);
    let mut local = Ts::new(ds::FREIVALDS);
    local.absorb(b"dark-pouw/online-window/test-only");
    let mut coins = local.reader();
    let alpha = [sample(&mut coins), sample(&mut coins)];
    for layer in [11, 12] {
        let w = IntWeight::from_integers(
            K,
            N,
            (0..K * N).map(|_| (rng.next_u64() % 3) as i8 - 1).collect(),
        )
        .unwrap();
        let (server, _) = StreamServerLayer::setup(p, crs, layer, &w, 2).unwrap();
        let x: Vec<_> = (0..2 * K)
            .map(|_| (rng.next_u64() % 31) as i8 - 15)
            .collect();
        let (q, _) = sess.encrypt(&server.public, &x).unwrap();
        let (r, _, _) = server.respond(&w, &q, sess.upload()).unwrap();
        let mask = server
            .prestage_mask(&w, sess.upload())
            .unwrap()
            .live_mask(N, p.n);
        assert!(exact(&w, &q, &r, &mask));
        let context = server.public.digest();
        bytes += context.len() + q.to_bytes().len() + r.to_bytes().len();
        transcript
            .absorb(&context)
            .absorb(&q.to_bytes())
            .absorb(&r.to_bytes());
        // Two scheduled layers. A row arriving late has one missing
        // label. Feed responses in opposite orders at the two layers.
        let rho: Vec<_> = (0..N).map(|_| sample(&mut coins)).collect();
        let projected =
            public_packing_adjoint(&server.public, &w, std::slice::from_ref(&rho)).unwrap();
        let v: Vec<_> = projected[0].iter().flatten().copied().collect();
        let l = jobs.len();
        online.add_layer(l, &v);
        for token in [l, 1 - l] {
            let key = sess.upload()[token].flatten_gadget_major();
            let delta = rho.iter().enumerate().fold(0, |acc, (j, &weight)| {
                let d = residue(i128::from(r.b_star[token * N + j]) - scan_entry(&q, &w, token, j));
                add_product(acc, weight, d)
            });
            assert!(online.accept(token, l, alpha[token], &key, delta));
            assert!(!online.accept(token, l, alpha[token], &key, delta));
            let (left, right, dots) = online.evaluate();
            assert_eq!(left, right);
            // A changed projected response at this position cannot disappear.
            let c = online.poly[token];
            assert_ne!(
                add_product(left, alpha[token], add_product(c[0], c[1], l as u64)),
                right
            );
            println!(
                "online: jobs={:?}, layer index={l}, row={token}, terminal dots={dots}",
                online.seen
            );
        }
        jobs.push((server.public, w, q, r));
    }
    assert_eq!(online.seen, [3, 3]);
    assert_eq!(online.evaluate().2, 1);
    let mut stream = transcript.reader();
    let a = [sample(&mut stream), sample(&mut stream)];
    let mut key = vec![0; p.n * p.ell];
    for (&ai, u) in a.iter().zip(sess.upload()) {
        for (dst, x) in key.iter_mut().zip(u.flatten_gadget_major()) {
            *dst = add_product(*dst, ai, x);
        }
    }
    let mut adj = vec![0; key.len()];
    let mut lhs = 0;
    let mut tampered_lhs = 0;
    for (layer, (lp, w, q, r)) in jobs.into_iter().enumerate() {
        let rho: Vec<_> = (0..N).map(|_| sample(&mut stream)).collect();
        let projected = public_packing_adjoint(&lp, &w, std::slice::from_ref(&rho)).unwrap();
        for (dst, &x) in adj.iter_mut().zip(projected[0].iter().flatten()) {
            *dst = (*dst + x) % Q;
        }
        for (i, &ai) in a.iter().enumerate() {
            for (j, &rj) in rho.iter().enumerate() {
                let y = scan_entry(&q, &w, i, j);
                let delta = residue(i128::from(r.b_star[i * N + j]) - y);
                let coeff = add_product(0, ai, rj);
                lhs = add_product(lhs, coeff, delta);
                // Compare against a one-cell change under these *fixed* coins.
                let change = u64::from((layer, i, j) == (1, 0, 3));
                tampered_lhs = add_product(tampered_lhs, coeff, (delta + change) % Q);
            }
        }
    }
    let rhs = key
        .iter()
        .zip(&adj)
        .fold(0, |s, (&x, &y)| add_product(s, x, y));
    assert_eq!(lhs, rhs);
    assert_ne!(tampered_lhs, rhs);
    println!("2x2: {bytes} B of contexts and ciphertexts, {} products in terminal key dot, both sides {lhs}",key.len());
}

/// Fixed two-layer horizon, labels 0 and 1. The application must fix
/// membership independently of this arithmetic. No decryption or plaintext
/// activations are needed for these updates. Layer availability is public.
struct OnlineWindow {
    seen: [u8; 2],
    poly: [[u64; 2]; 2],
    moments: [[u64; 2]; 2],
    keys: [Vec<u64>; 2],
    adjoints: [Vec<u64>; 2],
    layers: u8,
}

impl OnlineWindow {
    fn new(d: usize) -> Self {
        Self {
            seen: [0; 2],
            poly: [[0; 2]; 2],
            moments: [[0; 2]; 2],
            keys: std::array::from_fn(|_| vec![0; d]),
            adjoints: std::array::from_fn(|_| vec![0; d]),
            layers: 0,
        }
    }

    fn add_layer(&mut self, layer: usize, v: &[u64]) {
        assert!(layer < 2 && self.layers & (1 << layer) == 0);
        assert_eq!(v.len(), self.adjoints[0].len());
        self.layers |= 1 << layer;
        for (dst, factor) in self.adjoints.iter_mut().zip([1, layer as u64]) {
            for (x, &y) in dst.iter_mut().zip(v) {
                *x = add_product(*x, factor, y);
            }
        }
    }

    fn accept(&mut self, t: usize, layer: usize, a: u64, key: &[u64], delta: u64) -> bool {
        assert!(t < 2 && layer < 2 && self.layers & (1 << layer) != 0);
        assert_eq!(key.len(), self.keys[0].len());
        if self.seen[t] & (1 << layer) != 0 {
            return false;
        }
        self.seen[t] |= 1 << layer;
        let p = match self.seen[t] {
            1 => [Q - 1, 1], // X - 1 vanishes on the missing second layer
            2 => [0, 1],     // X vanishes on the missing first layer
            3 => [1, 0],     // no holes
            _ => unreachable!(),
        };
        for (i, power) in [1, layer as u64].into_iter().enumerate() {
            self.moments[t][i] = add_product(self.moments[t][i], power, add_product(0, a, delta));
            let change = (p[i] + Q - self.poly[t][i]) % Q;
            let factor = add_product(0, a, change);
            for (dst, &x) in self.keys[i].iter_mut().zip(key) {
                *dst = add_product(*dst, factor, x);
            }
        }
        self.poly[t] = p;
        true
    }

    fn evaluate(&self) -> (u64, u64, usize) {
        let mut lhs = 0;
        let mut rhs = 0;
        let mut dots = 0;
        for i in 0..2 {
            if self.poly.iter().all(|p| p[i] == 0) {
                continue;
            }
            for t in 0..2 {
                lhs = add_product(lhs, self.poly[t][i], self.moments[t][i]);
            }
            dots += 1;
            for (&x, &y) in self.keys[i].iter().zip(&self.adjoints[i]) {
                rhs = add_product(rhs, x, y);
            }
        }
        (lhs, rhs, dots)
    }
}
