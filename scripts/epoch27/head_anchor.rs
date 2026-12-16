//! Authenticated two-mask certificates over the pinned PTQ1_0 head.
//! This is a local differential control. Use head_anchor.run in a new private
//! directory. The verifier has the trusted input and locally derived setup.
//! No logits from the reference enter verification.
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    gguf_import::{quantize_ptq1_columns, ScaleQuantMode},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufReader, Read},
    path::Path,
    time::Instant,
};

const N: usize = 248320;
const K: usize = 5120;
const ROW: usize = K / 128 * 28;
const WIDTH: usize = N.next_power_of_two();
const ROWS: usize = 72;
const P: i64 = 2_147_483_647;
const GGUF: &str = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431";
type Hash = [u8; 32];
type Tag = [i64; 5];

#[allow(dead_code)]
mod baseline {
    include!("refine_head.rs");
    pub(super) fn check(b: &[Tag], image: &[Tag], x: &[i16], z: &[i32]) -> bool {
        auth(b, image, x, z)
    }
}

fn hash(domain: &str, parts: &[&[u8]]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key(domain);
    for s in parts {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s);
    }
    *h.finalize().as_bytes()
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Meta {
    scale: f32,
    lo: i32,
    hi: i32,
}
impl Meta {
    fn leaf(self, id: usize, raw: &[u8]) -> Hash {
        hash(
            "epoch27/ptq1/readout/leaf/v1",
            &[
                GGUF.as_bytes(),
                b"ColMaxNorm7/Q10/split4/f64-f64-f32/first-id",
                &(N as u32).to_le_bytes(),
                &(K as u32).to_le_bytes(),
                &(id as u32).to_le_bytes(),
                raw,
                &self.scale.to_le_bytes(),
                &self.lo.to_le_bytes(),
                &self.hi.to_le_bytes(),
            ],
        )
    }
    fn score(self, q: &Input, dot: i32) -> f32 {
        (dot as f64 * q.scale as f64 * self.scale as f64) as f32
    }
}
fn parent(a: &Hash, b: &Hash) -> Hash {
    hash("epoch27/ptq1/readout/node/v1", &[a, b])
}
fn decode(raw: &[u8], n: usize) -> (Vec<i8>, Vec<Meta>) {
    let mut w = quantize_ptq1_columns(raw, K, n, ScaleQuantMode::ColMaxNorm7).unwrap();
    for (tr, &s) in w.trits.chunks_exact_mut(128).zip(&w.group_scales) {
        assert!(s <= 127);
        for t in tr {
            *t *= s as i8;
        }
    }
    let meta = w
        .trits
        .chunks_exact(K)
        .zip(w.col_scales)
        .map(|(v, scale)| {
            assert!(scale.is_finite() && scale >= 0.);
            let lo = v.iter().map(|&x| 3 * (x as i32).min(0)).sum();
            let hi = v.iter().map(|&x| 3 * (x as i32).max(0)).sum();
            Meta { scale, lo, hi }
        })
        .collect();
    (w.trits, meta)
}

struct Store {
    raw: Vec<u8>,
    tree: Vec<Hash>,
}
#[derive(Clone)]
struct Opening {
    rows: BTreeMap<usize, Vec<u8>>,
    path: Vec<Hash>,
}
impl Opening {
    // Order is implicit: sorted leaf IDs followed by missing siblings,
    // level by level and left to right.
    fn bytes(&self) -> usize {
        4 + self.rows.len() * (4 + ROW) + 32 * self.path.len()
    }
    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes());
        out.extend_from_slice(&(self.rows.len() as u32).to_le_bytes());
        for (&id, raw) in &self.rows {
            out.extend_from_slice(&(id as u32).to_le_bytes());
            out.extend_from_slice(raw);
        }
        for hash in &self.path {
            out.extend_from_slice(hash);
        }
        out
    }
    fn parse(bytes: &[u8]) -> Option<Self> {
        let count = u32::from_le_bytes(bytes.get(..4)?.try_into().ok()?) as usize;
        if count > N {
            return None;
        }
        let tail = 4 + count * (4 + ROW);
        let path = bytes.get(tail..)?;
        if path.len() % 32 != 0 || path.len() / 32 > WIDTH - 1 {
            return None;
        }
        let mut rows = BTreeMap::new();
        for leaf in bytes[4..tail].chunks_exact(4 + ROW) {
            let id = u32::from_le_bytes(leaf[..4].try_into().ok()?) as usize;
            if id >= N || rows.last_key_value().is_some_and(|(&prev, _)| id <= prev) {
                return None;
            }
            rows.insert(id, leaf[4..].to_vec());
        }
        let path = path
            .chunks_exact(32)
            .map(|h| h.try_into().unwrap())
            .collect();
        Some(Opening { rows, path })
    }
    fn valid(&self, meta: &[Meta], root: &Hash) -> bool {
        if self.rows.is_empty() {
            return self.path.is_empty();
        }
        let mut front = BTreeMap::new();
        for (&i, row) in &self.rows {
            if i >= N || row.len() != ROW {
                return false;
            }
            front.insert(i + WIDTH, meta[i].leaf(i, row));
        }
        let mut p = self.path.iter();
        while !front.contains_key(&1) {
            let mut next = BTreeMap::new();
            for (&i, d) in &front {
                if i % 2 == 1 && front.contains_key(&(i - 1)) {
                    continue;
                }
                let Some(t) = front.get(&(i ^ 1)).or_else(|| p.next()) else {
                    return false;
                };
                next.insert(
                    i / 2,
                    if i % 2 == 0 {
                        parent(d, t)
                    } else {
                        parent(t, d)
                    },
                );
            }
            front = next;
        }
        p.next().is_none() && front.get(&1) == Some(root)
    }
}
impl Store {
    fn open(&self, ids: &BTreeSet<usize>) -> Opening {
        let mut rows = BTreeMap::new();
        let mut front = BTreeSet::new();
        for &id in ids {
            rows.insert(id, self.raw[id * ROW..][..ROW].to_vec());
            front.insert(WIDTH + id);
        }
        let mut path = Vec::new();
        while !front.is_empty() && !front.contains(&1) {
            for &idx in &front {
                if !front.contains(&(idx ^ 1)) {
                    path.push(self.tree[idx ^ 1]);
                }
            }
            front = front.iter().map(|v| v / 2).collect();
        }
        Opening { rows, path }
    }
}

fn probe(seed: &Hash) -> Vec<Tag> {
    let mut h = blake3::Hasher::new_keyed(seed);
    h.update(b"epoch27/ptq1/readout/probes/v1");
    let mut r = h.finalize_xof();
    let mut buf = [0; 4096];
    let mut i = 4096;
    (0..N)
        .map(|_| {
            std::array::from_fn(|_| loop {
                if i == 4096 {
                    r.fill(&mut buf);
                    i = 0;
                }
                let v = (u32::from_le_bytes(buf[i..i + 4].try_into().unwrap()) & P as u32) as i64;
                i += 4;
                if v != P {
                    break v;
                }
            })
        })
        .collect()
}
struct Setup {
    root: Hash,
    meta: Vec<Meta>,
    seed: Hash,
    image: Vec<[u32; 5]>,
}
fn prepare(raw: Vec<u8>) -> (Setup, Store) {
    assert_eq!(raw.len(), N * ROW);
    let (w, meta) = decode(&raw, N);
    let mut tree = vec![[0; 32]; 2 * WIDTH];
    for (j, col) in raw.chunks_exact(ROW).enumerate() {
        tree[WIDTH + j] = meta[j].leaf(j, col);
    }
    for j in N..WIDTH {
        tree[WIDTH + j] = hash(
            "epoch27/ptq1/readout/padding/v1",
            &[&(j as u32).to_le_bytes()],
        );
    }
    for j in (1..WIDTH).rev() {
        tree[j] = parent(&tree[2 * j], &tree[2 * j + 1]);
    }
    let mut seed = [0; 32];
    File::open("/dev/urandom")
        .unwrap()
        .read_exact(&mut seed)
        .unwrap();
    let tags = probe(&seed);
    // Per coordinate the absolute value is at most N*127*(P-1) < 2^56.
    let mut accum = vec![[0i64; 5]; K];
    for (col, b) in w.chunks_exact(K).zip(tags) {
        for (&t, a) in col.iter().zip(&mut accum) {
            for l in 0..5 {
                a[l] += t as i64 * b[l];
            }
        }
    }
    let image = accum
        .into_iter()
        .map(|x| x.map(|v| v.rem_euclid(P) as u32))
        .collect();
    (
        Setup {
            root: tree[1],
            meta,
            seed,
            image,
        },
        Store { raw, tree },
    )
}

struct Input {
    x: Vec<i16>,
    scale: f32,
}
struct Claim {
    c: usize,
    take: bool,
    coarse: Vec<i32>,
}
fn beats(j: usize, s: f32, c: usize, t: f32) -> bool {
    s > t || (s == t && j < c)
}
fn exact(x: &Input, meta: Meta, w: &[i8]) -> f32 {
    let d = x.x.iter().zip(w).map(|(&a, &b)| a as i32 * b as i32).sum();
    meta.score(x, d)
}
fn check_coarse(setup: &Setup, q: &[Input], claims: &[Claim]) -> bool {
    if q.len() != ROWS || q.len() != claims.len() {
        return false;
    }
    let probe = probe(&setup.seed);
    let image: Vec<_> = setup.image.iter().map(|a| a.map(i64::from)).collect();
    q.iter().zip(claims).all(|(row, c)| {
        if c.c >= N
            || c.coarse.len() != N
            || row.x.len() != K
            || !row.scale.is_finite()
            || row.scale < 0.
            || row.x.iter().any(|&x| !(-511..=511).contains(&x))
        {
            return false;
        }
        let high: Vec<_> = row.x.iter().map(|x| x.div_euclid(4)).collect();
        baseline::check(&probe, &image, &high, &c.coarse)
    })
}

// Takes only authenticated scores or bounds, never the provider's
// candidate list. Any missing or redundant row makes the opening invalid.
fn check_rows(setup: &Setup, q: &[Input], claims: &[Claim], proof: &Opening) -> bool {
    if !proof.valid(&setup.meta, &setup.root) {
        return false;
    }
    let decoded: BTreeMap<_, _> = proof
        .rows
        .iter()
        .map(|(&j, raw)| (j, decode(raw, 1).0))
        .collect();
    let mut used = BTreeSet::new();
    for (x, r) in q.iter().zip(claims) {
        let c = r.c;
        let metric = setup.meta[c];
        let threshold = if r.take {
            let Some(row) = decoded.get(&c) else {
                return false;
            };
            used.insert(c);
            exact(x, metric, row)
        } else {
            metric.score(x, 4 * r.coarse[c] + metric.lo)
        };
        if !threshold.is_finite() {
            return false;
        }
        for (j, (&v, &m)) in r.coarse.iter().zip(&setup.meta).enumerate() {
            if j == c {
                continue;
            }
            let hi = m.score(x, 4 * v + m.hi);
            if !hi.is_finite() {
                return false;
            }
            if beats(j, hi, c, threshold) {
                let Some(row) = decoded.get(&j) else {
                    return false;
                };
                used.insert(j);
                let y = exact(x, m, row);
                if !y.is_finite() || beats(j, y, c, threshold) {
                    return false;
                }
            }
        }
    }
    used.len() == proof.rows.len()
}

fn verify(s: &Setup, q: &[Input], r: &[Claim], proof: &Opening) -> bool {
    check_coarse(s, q, r) && check_rows(s, q, r, proof)
}

// A test prover already has the full reference logits. A deployment could
// learn its hint from partial arithmetic. An incorrect hint may be refused.
fn masks(meta: &[Meta], x: &Input, r: &Claim, y: &[f32]) -> (Vec<usize>, Option<Vec<usize>>) {
    let c = r.c;
    let lo = meta[c].score(x, 4 * r.coarse[c] + meta[c].lo);
    let mut take = vec![c];
    let mut skip = vec![];
    let mut possible = true;
    for j in 0..N {
        if j == c {
            continue;
        }
        let u = meta[j].score(x, 4 * r.coarse[j] + meta[j].hi);
        assert!(u >= y[j] && y[j] >= meta[j].score(x, 4 * r.coarse[j] + meta[j].lo));
        if beats(j, u, c, y[c]) {
            take.push(j)
        }
        if beats(j, u, c, lo) {
            skip.push(j);
            possible &= !beats(j, y[j], c, lo);
        }
    }
    (take, possible.then_some(skip))
}

fn read<const D: usize>(r: &mut impl Read) -> [u8; D] {
    let mut b = [0; D];
    r.read_exact(&mut b).unwrap();
    b
}

// Exchange two unequal packed trits in one group at equal x coordinates.
// Both the exact and high-part dot, scale and two bounds must stay fixed.
fn equal_score_edit(raw: &[u8], x: &Input) -> Vec<u8> {
    let (orig, m) = decode(raw, 1);
    let digit = |v: u8, d: u32| (((v as u32 * 3u32.pow(d)) & 255) * 3) >> 8;
    for g in 0..K / 128 {
        for a in 0..16 {
            for b in a + 1..16 {
                let (i, j) = (g * 128 + a, g * 128 + b);
                if x.x[i] != x.x[j] || orig[i] == orig[j] {
                    continue;
                }
                let (u, v) = (28 * g + a, 28 * g + b);
                let mut out = raw.to_vec();
                for (l, r) in [(u, v), (v, u)] {
                    out[l] = (0..=255)
                        .find(|&q| {
                            digit(q, 0) == digit(raw[r], 0)
                                && (1..5).all(|k| digit(q, k) == digit(raw[l], k))
                        })
                        .unwrap();
                }
                let (other, metadata) = decode(&out, 1);
                assert_eq!(orig.iter().zip(&other).filter(|(a, b)| a != b).count(), 2);
                assert_eq!(metadata, m);
                assert_eq!(
                    exact(x, m[0], &other).to_bits(),
                    exact(x, m[0], &orig).to_bits()
                );
                let coarse = |weights: &[i8]| {
                    weights
                        .iter()
                        .zip(&x.x)
                        .map(|(&w, &v)| i32::from(w) * i32::from(v.div_euclid(4)))
                        .sum::<i32>()
                };
                assert_eq!(coarse(&orig), coarse(&other));
                return out;
            }
        }
    }
    panic!("no equal-score fixture");
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 4);
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    assert_eq!((model.lm_head.k, model.lm_head.n), (K, N));
    let raw = model.lm_head.raw_blocks.to_vec();
    drop(model);
    let time = Instant::now();
    let (setup, store) = prepare(raw);
    let prep = time.elapsed().as_secs_f64();
    let mut f = BufReader::new(File::open(&args[2])?);
    let mut p = BufReader::new(File::open(&args[3])?);
    let (mut q, mut claims, mut oracle) = (vec![], vec![], vec![]);
    for _ in 0..ROWS {
        let c = u32::from_le_bytes(read(&mut f)) as usize;
        let scale = f32::from_le_bytes(read(&mut f));
        let x = (0..K).map(|_| i16::from_le_bytes(read(&mut f))).collect();
        let y: Vec<_> = (0..N).map(|_| f32::from_le_bytes(read(&mut f))).collect();
        assert!(y
            .iter()
            .enumerate()
            .all(|(j, &v)| v.is_finite() && !beats(j, v, c, y[c])));
        let coarse = (0..N).map(|_| i32::from_le_bytes(read(&mut p))).collect();
        claims.push(Claim {
            c,
            take: false,
            coarse,
        });
        q.push(Input { x, scale });
        oracle.push(y);
    }
    assert_eq!(f.read(&mut [0])? + p.read(&mut [0])?, 0);
    let mut ids = BTreeSet::new();
    let mut count = 0;
    let mut personal = 0;
    let mut requests = vec![];
    for i in 0..ROWS {
        let (a, b) = masks(&setup.meta, &q[i], &claims[i], &oracle[i]);
        claims[i].take = b.as_ref().map_or(true, |s| s.len() >= a.len());
        let used = if claims[i].take { a } else { b.unwrap() };
        count += used.len();
        personal += store.open(&used.iter().copied().collect()).bytes();
        ids.extend(&used);
        requests.push(used);
    }
    assert_eq!(count, 29);
    let t = Instant::now();
    let proof = store.open(&ids);
    let encoded = proof.encode();
    assert_eq!(encoded.len(), proof.bytes());
    let issue = t.elapsed().as_secs_f64();
    let mut timings = vec![];
    for _ in 0..4 {
        let t = Instant::now();
        let decoded = Opening::parse(&encoded).expect("canonical opening");
        assert!(verify(&setup, &q, &claims, &decoded));
        timings.push(t.elapsed().as_secs_f64() * 1e3);
    }
    // Tests use the same fixtures and private state in-process, with no
    // feedback to any provider. These are differential controls only.
    for i in 0..ROWS {
        let answer = claims[i].c;
        let alt = (0..N)
            .filter(|&j| j != answer)
            .max_by(|&a, &b| {
                oracle[i][a]
                    .partial_cmp(&oracle[i][b])
                    .unwrap()
                    .then(b.cmp(&a))
            })
            .unwrap();
        let single = std::slice::from_ref(&q[i]);
        let mut wrong = Claim {
            c: alt,
            take: true,
            coarse: claims[i].coarse.clone(),
        };
        let (mut pending, _) = masks(&setup.meta, &q[i], &wrong, &oracle[i]);
        assert!(pending.contains(&answer));
        pending.retain(|&j| j != answer);
        let omitted = store.open(&pending.into_iter().collect());
        assert!(omitted.valid(&setup.meta, &setup.root));
        for mode in [false, true] {
            wrong.take = mode;
            assert!(!check_rows(
                &setup,
                single,
                std::slice::from_ref(&wrong),
                &omitted
            ));
        }
    }
    claims[0].coarse[N - 1] ^= 1;
    assert!(!verify(&setup, &q, &claims, &proof));
    claims[0].coarse[N - 1] ^= 1;
    let idx = requests.iter().position(|v| !v.is_empty()).unwrap();
    let id = requests[idx][0];
    let mut changed = proof.clone();
    changed
        .rows
        .insert(id, equal_score_edit(&proof.rows[&id], &q[idx]));
    assert!(!changed.valid(&setup.meta, &setup.root));
    let mut broken = proof.clone();
    broken.path.pop();
    assert!(!broken.valid(&setup.meta, &setup.root));
    let mut other = proof.clone();
    let data = other.rows.remove(&id).unwrap();
    other
        .rows
        .insert((0..N).find(|i| !ids.contains(i)).unwrap(), data);
    assert!(!other.valid(&setup.meta, &setup.root));
    let mut forged_meta = setup.meta.clone();
    forged_meta[id].hi -= 1;
    assert!(!proof.valid(&forged_meta, &setup.root));
    let mut root = setup.root;
    root[0] ^= 1;
    assert!(!proof.valid(&setup.meta, &root));
    assert!(Opening::parse(&encoded[..encoded.len() - 1]).is_none());
    let mut duplicate = encoded.clone();
    duplicate.copy_within(4..8, 8 + ROW);
    assert!(Opening::parse(&duplicate).is_none());
    let mut reordered = encoded.clone();
    let (first, second) = reordered[4..4 + 2 * (4 + ROW)].split_at_mut(4 + ROW);
    first.swap_with_slice(second);
    assert!(Opening::parse(&reordered).is_none());
    let mut trailing = encoded.clone();
    trailing.extend_from_slice(&[0; 32]);
    assert!(!Opening::parse(&trailing)
        .unwrap()
        .valid(&setup.meta, &setup.root));
    let hex = setup
        .root
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect::<String>();
    println!(
        r#"{{"model":"{GGUF}","root":"{hex}","decisions":{ROWS},"row_references":{count},"distinct_openings":{},"sibling_hashes":{},"separate_proof_bytes":{personal},"joint_proof_bytes":{},"score_bytes":{},"retained_setup_bytes":{},"setup_s":{prep:.5},"issue_s":{issue:.6},"verify_ms":{timings:?},"wrong_modes_rejected":144,"same_score_edit_rejected":true}}"#,
        ids.len(),
        proof.path.len(),
        proof.bytes(),
        ROWS * N * 4,
        N * 12 + K * 5 * 4 + 64
    );
    Ok(())
}
