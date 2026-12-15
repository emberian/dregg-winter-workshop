//! A sumcheck and a WHIR opening of just the JSP2 product relation.
use p3_binary_pcs::whir::{CommitmentParams, WeightedClaim, WeightedOpening, preset::keccak64};
use p3_keccak::Keccak256Hash;

fn sponge() -> keccak64::Challenger {
    keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash)
}
use p3_binary_field::{Poly64 as K, Poly192 as F};
use std::io::{self, Read};
#[path = "p3_reduce.rs"]
mod reduction;
use reduction::*;
fn run(rows: &[[K; 15]], packet: &[u8]) {
    assert!(!rows.is_empty());
    if std::env::var_os("P3_EXPORT").is_some() {
        assert!(rows.len() <= 8192, "fixture has more than 8192 products");
        let rate = std::env::args()
            .nth(1)
            .map(|x| x.parse::<usize>().unwrap())
            .unwrap_or(5);
        assert!(matches!(rate, 5 | 8));
        check(rows, packet, rate, 4);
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
    let (point, value, sumcheck) = reduce(rows, n, packet, &root_bytes, false);
    let mut claim = WeightedClaim {
        opening: WeightedOpening {
            high: point,
            low_weights: (0..64).map(|i| F::from(K::new(1 << i))).collect(),
        },
        value,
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
        assert_eq!((fold, n, root_bytes.len()), (4, 8192, 33));
        let path = std::path::PathBuf::from(path);
        std::fs::create_dir_all(&path).unwrap();
        let put = |name: &str, b: &[u8]| std::fs::write(path.join(name), b).unwrap();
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
        n.ilog2(),
        n.ilog2() * 72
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
