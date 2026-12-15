//! A sumcheck and a WHIR opening of just the JSP2 product relation.
use p3_binary_pcs::whir::{CommitmentParams, WeightedClaim, WeightedOpening, preset::keccak64};
use p3_keccak::Keccak256Hash;
use p3_multilinear_util::point::Point;
fn sponge() -> keccak64::Challenger {
    keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash)
}
use p3_binary_field::{Poly64 as K, Poly192 as F};
use std::io::{self, Read};
#[allow(dead_code)]
#[path = "../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs"]
mod keccak;
use keccak::host_keccak256 as hash;

const O: K = K::new(0);
const Z: F = F::new([O; 3]);
const I: F = F::new([K::new(1), O, O]);
type Word = [K; 5];
type Row = [F; 15];

fn word(bytes: &[u8]) -> Word {
    std::array::from_fn(|i| K::from_le_bytes(bytes[8 * i..][..8].try_into().unwrap()))
}
fn plus(a: Word, b: Word) -> Word {
    std::array::from_fn(|i| a[i] + b[i])
}

// All products use the genuine quintic extension over the JSP2 base field,
// including after multilinear folding, when the coefficients lie in F.
fn product<T: Copy + std::ops::Mul<Output = T> + std::ops::AddAssign>(
    a: &[T],
    b: &[T],
    zero: T,
) -> [T; 5] {
    let mut p = [zero; 9];
    for i in 0..5 {
        for j in 0..5 {
            p[i + j] += a[i] * b[j];
        }
    }
    for i in (5..9).rev() {
        let h = p[i];
        p[i - 5] += h;
        p[i - 3] += h;
    }
    p[..5].try_into().unwrap()
}

fn draw(state: &mut [u8; 32], msg: &[F]) -> F {
    let mut wire = state.to_vec();
    for x in msg {
        for limb in x.coefficients() {
            wire.extend_from_slice(&limb.to_bits().to_le_bytes())
        }
    }
    *state = hash(&wire);
    F::new(std::array::from_fn(|i| {
        K::from_le_bytes(state[i * 8..][..8].try_into().unwrap())
    }))
}

fn residual(row: &Row, beta: F, linear: bool) -> F {
    let c = product(&row[..5], &row[5..10], Z);
    (0..5).rev().fold(Z, |x, i| {
        x * beta + c[i] + if linear { row[i + 10] } else { Z }
    })
}

// Verify a 3-coefficient-per-round proof. Only the final 15 openings are
// supplied separately. The caller still has to authenticate those openings.
fn verify(beta: F, point: &[F], mut state: [u8; 32], proof: &[[F; 3]], open: &Row) -> bool {
    let mut s = Z;
    let mut eq = I;
    for (&r, msg) in point.iter().zip(proof) {
        let t = draw(&mut state, msg);
        eq *= I + r + t;
        let [a, c, d] = *msg;
        s = a + t * (s + c + d + t * (c + t * d));
    }
    eq * residual(open, beta, true) == s
}

fn field_bytes<'a>(values: impl IntoIterator<Item = &'a F>) -> Vec<u8> {
    values
        .into_iter()
        .flat_map(|x| {
            x.coefficients()
                .into_iter()
                .flat_map(|y| y.to_bits().to_le_bytes())
        })
        .collect()
}

fn run(rows: &[[K; 15]], packet: &[u8]) {
    assert!(!rows.is_empty());
    if std::env::var_os("P3_EXPORT").is_some() {
        assert!(rows.len() <= 8192, "fixture has more than 8192 products");
        check(rows, packet, 5, 4);
        return;
    }
    check(rows, packet, 2, 4);
    if std::env::args().any(|x| x == "--sweep") {
        for (rate, fold) in [(2, 3), (3, 3), (3, 4), (4, 4), (4, 3), (5, 4)] {
            check(rows, packet, rate, fold)
        }
    }
}

fn check(rows: &[[K; 15]], packet: &[u8], rate: usize, fold: usize) {
    let exporting = std::env::var_os("P3_EXPORT");
    let n = if exporting.is_some() {
        8192
    } else {
        rows.len().next_power_of_two()
    };
    let mut words = vec![0u64; n * 16];
    for (i, x) in rows.iter().enumerate() {
        for j in 0..15 {
            words[16 * i + j] = x[j].to_bits();
        }
    }
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: rate,
        first_folding: fold,
        first_reduction: fold / 2,
        folding: fold,
        commitment_ood: true,
    };
    let Ok(pcs) = keccak64::witness_commitment(n.ilog2() as usize + 10, &params, 1) else {
        assert!(exporting.is_none() && (rate != 2 || fold != 4));
        println!("rate={rate} fold={fold} refused by PCS");
        return;
    };
    let mut sponge_p = sponge();
    let (root, witness) = pcs.commit(words, &mut sponge_p).unwrap();
    let root_bytes = postcard::to_allocvec(&root).unwrap();
    let mut seed = b"JSP2/public-products/control/v1".to_vec();
    seed.extend_from_slice(&hash(packet));
    seed.extend_from_slice(&root_bytes);
    let mut state = hash(&seed);
    let beta = draw(&mut state, &[]);
    let point: Vec<_> = (0..n.ilog2()).map(|_| draw(&mut state, &[])).collect();
    let start = state;
    let mut eq = vec![I];
    for &t in &point {
        for i in 0..eq.len() {
            let d = eq[i] * t;
            eq[i] += d;
            eq.push(d);
        }
    }
    let mut data: Vec<Row> = rows.iter().map(|row| row.map(F::from)).collect();
    data.resize(n, [Z; 15]);
    let mut proof = Vec::new();
    let mut challenges = Vec::new();
    while data.len() > 1 {
        let end = data.len() / 2;
        let mut msg = [Z; 3];
        for j in 0..end {
            let (a, b) = (&data[2 * j], &data[2 * j + 1]);
            let diff = std::array::from_fn(|k| a[k] + b[k]);
            let (e, h) = (eq[2 * j], eq[2 * j] + eq[2 * j + 1]);
            let p0 = residual(a, beta, true);
            let p2 = residual(&diff, beta, false);
            let p1 = residual(b, beta, true) + p0 + p2;
            msg[0] += e * p0;
            msg[1] += e * p2 + h * p1;
            msg[2] += h * p2;
        }
        let t = draw(&mut state, &msg);
        challenges.push(t);
        proof.push(msg);
        for i in 0..end {
            let (a, b) = (data[2 * i], data[2 * i + 1]);
            data[i] = std::array::from_fn(|j| a[j] + t * (a[j] + b[j]));
            eq[i] = eq[2 * i] + t * (eq[2 * i] + eq[2 * i + 1]);
        }
        data.truncate(end);
        eq.truncate(end);
    }
    // Independent dense terminal oracle, deliberately not a PCS.
    let mut opening = [Z; 15];
    for (i, row) in rows.iter().enumerate() {
        let weight = challenges.iter().enumerate().fold(I, |v, (j, &x)| {
            v * if (i >> j) & 1 == 0 { I + x } else { x }
        });
        for k in 0..15 {
            opening[k] += weight * row[k]
        }
    }
    assert_eq!(opening, data[0]);
    assert!(verify(beta, &point, start, &proof, &opening));
    for i in 0..15 {
        let mut bad = opening;
        bad[i] += I;
        assert!(!verify(beta, &point, start, &proof, &bad));
    }
    for i in 0..proof.len() * 3 {
        let mut bad = proof.clone();
        bad[i / 3][i % 3] += I;
        assert!(!verify(beta, &point, start, &bad, &opening));
    }
    // Combine 15 authenticated endpoints and one zero pad at a random
    // four-coordinate position after absorbing the alleged endpoints.
    let mut mixed = opening.to_vec();
    mixed.push(Z);
    let mut variables = Vec::new();
    for i in 0..4 {
        let x = draw(&mut state, if i == 0 { &opening } else { &[] });
        variables.push(x);
        mixed = mixed
            .chunks_exact(2)
            .map(|v| v[0] + x * (v[0] + v[1]))
            .collect();
    }
    let point = Point::new(
        challenges
            .iter()
            .rev()
            .chain(variables.iter().rev())
            .copied()
            .collect(),
    );
    let mut claim = WeightedClaim {
        opening: WeightedOpening {
            high: point,
            low_weights: (0..64).map(|i| F::from(K::new(1 << i))).collect(),
        },
        value: mixed[0],
    };
    let proof_pcs = pcs
        .open(witness, std::slice::from_ref(&claim), &[], &mut sponge_p)
        .unwrap();
    let bytes = postcard::to_allocvec(&proof_pcs).unwrap();
    let decoded: keccak64::OpeningProof = postcard::from_bytes(&bytes).unwrap();
    let verify_pcs = |claim: &WeightedClaim<F>| {
        let mut sponge_v = sponge();
        pcs.observe(&root, &mut sponge_v);
        pcs.verify(&root, std::slice::from_ref(claim), &decoded, &mut sponge_v)
            .is_ok()
    };
    assert!(verify_pcs(&claim));
    claim.value += I;
    assert!(!verify_pcs(&claim));
    claim.value += I;
    if let Some(path) = exporting {
        assert_eq!((rate, fold, n, root_bytes.len()), (5, 4, 8192, 33));
        let path = std::path::PathBuf::from(path);
        std::fs::create_dir_all(&path).unwrap();
        let put = |name: &str, b: &[u8]| std::fs::write(path.join(name), b).unwrap();
        let sumcheck = field_bytes(proof.iter().flatten().chain(opening.iter()));
        let high = field_bytes(claim.opening.high.as_slice());
        assert_eq!((sumcheck.len(), high.len()), (1296, 408));
        put("packet.bin", packet);
        put("root.bin", &root_bytes);
        put("sumcheck.bin", &sumcheck);
        put("point.bin", &high);
        put("value.bin", &field_bytes([&claim.value]));
        put("opening.bin", &bytes);
        put("opening.json", &serde_json::to_vec(&decoded).unwrap());
        let table: Vec<_> = rows
            .iter()
            .flatten()
            .flat_map(|x| x.to_bits().to_le_bytes())
            .collect();
        put("products.bin", &table);
    }
    let zeros = bytes.iter().filter(|&&v| v == 0).count();
    println!(
        "rate={rate} fold={fold} WHIR proof={} B zeros={zeros} commitment={} B PCS-only calldata floor={}",
        bytes.len(),
        root_bytes.len(),
        21000 + 40 * bytes.len() - 30 * zeros
    );
    println!(
        "products={} padded={n} raw={} B rounds={} messages={} B terminals=360 B",
        rows.len(),
        rows.len() * 120,
        proof.len(),
        proof.len() * 72
    );
}

fn pair(raw: &[u8]) -> [u8; 64] {
    assert_eq!(raw[0], 4);
    let mut second = raw.to_vec();
    second[0] = 5;
    let mut out = [0u8; 64];
    out[..32].copy_from_slice(&hash(raw));
    out[32..].copy_from_slice(&hash(&second));
    out
}

fn main() {
    if let Some(filename) = std::env::var_os("P3_PRODUCT_ROWS") {
        let packet =
            std::fs::read(std::env::var_os("P3_PACKET").expect("P3_PACKET required")).unwrap();
        let raw = std::fs::read(filename).unwrap();
        assert!(raw.len() % 120 == 0 && (120..=8192 * 120).contains(&raw.len()));
        let rows: Vec<[K; 15]> = raw
            .chunks_exact(120)
            .map(|chunk| {
                let row = std::array::from_fn(|i| {
                    K::from_le_bytes(chunk[i * 8..][..8].try_into().unwrap())
                });
                assert_eq!(&product(&row[..5], &row[5..10], O), &row[10..]);
                row
            })
            .collect();
        run(&rows, &packet);
        return;
    }

    let mut data = Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    let mut input = data.as_slice();
    let mut take = |n| {
        let (a, b) = input.split_at(n);
        input = b;
        a
    };
    let mut u32le = || u32::from_le_bytes(take(4).try_into().unwrap()) as usize;
    let (count, ops, live, prefix, n) = (u32le(), u32le(), u32le(), u32le(), u32le());
    let program: Vec<[usize; 4]> = (0..live)
        .map(|_| std::array::from_fn(|_| u32le()))
        .collect();
    let outputs: [usize; 579] = std::array::from_fn(|_| u32le());
    let sends: [(usize, usize); 571] = std::array::from_fn(|_| (u32le(), u32le()));
    let mut v = vec![[O; 5]; count + ops];
    for slot in &mut v[..count] {
        *slot = word(take(40));
    }
    let mut trace = take(prefix);
    let bind = take(142312);
    let fs = take(480);
    let proof = take(n);
    assert!(input.is_empty());
    let mut keccaks = 0;
    for i in 0..264 {
        let len = u32::from_le_bytes(trace[..4].try_into().unwrap()) as usize;
        let output = pair(&trace[4..4 + len]);
        trace = &trace[4 + len..];
        let next = if trace.is_empty() { bind } else { &trace[4..] };
        assert_eq!(&output, next[8..72].as_ref());
        assert_eq!(word(&output), v[6 + i]);
        keccaks += 2 * (1 + len / 136);
    }
    assert!(trace.is_empty());
    let mut table = vec![];
    let mut times = |a: Word, b: Word| {
        let c = product(&a, &b, O);
        table.push(std::array::from_fn::<_, 15, _>(|j| [a, b, c][j / 5][j % 5]));
        c
    };
    for [dst, k, a, b] in program {
        v[dst] = if k == 1 {
            times(v[a], v[b])
        } else {
            assert_eq!(k, 0);
            plus(v[a], v[b])
        };
    }
    let mut s = v[outputs[0]];
    for (j, p) in sends {
        s = plus(s, times(v[j], word(&proof[p..])));
    }
    assert_eq!(s, word(&bind[984..]));
    for (i, &idx) in outputs[1..].iter().enumerate() {
        let mut x = v[idx];
        for k in 0..5 {
            let j = 5 * i + k;
            let off = 1032 + 48 * j;
            let addr = (j / 192) * 256 + 64 + j % 192;
            assert_eq!(
                addr as u64,
                u64::from_le_bytes(bind[off..off + 8].try_into().unwrap())
            );
            assert_eq!(x, word(&bind[off + 8..]));
            x = [x[4], x[0], x[1] + x[4], x[2], x[3]];
        }
    }
    let mut next = bind[..72].to_vec();
    next[2] = 8;
    next[8..].copy_from_slice(&pair(bind));
    assert_eq!(&pair(&next), fs[8..72].as_ref());
    println!(
        "prefix={keccaks} bank={} permutations, 2890 terms matched",
        2 * (1 + bind.len() / 136) + 2
    );
    run(&table, proof);
}
