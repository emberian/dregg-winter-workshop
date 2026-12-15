//! Open the 17-coordinate product polynomial directly over Poly64.
//! The only added weight is eq(point, _). No bit-alphabet reduction.
#[allow(dead_code)]
#[path = "p3_reduce.rs"]
mod reduction;
use p3_binary_field::{BinaryChallenger, Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{
    BinaryWhirDomain, BinaryWhirProfile, BooleanWhirProver, preset::keccak64,
    recommended_cap_height,
};
use p3_challenger::{CanObserve, HashChallenger};
use p3_commit::MultilinearPcs;
use p3_keccak::Keccak256Hash;
use p3_matrix::dense::RowMajorMatrix;
use p3_multilinear_util::{point::Point, poly::Poly};
use p3_sumcheck::{
    TableShape,
    layout::{InitialWeight, Layout, SuffixProver, Table},
    strategy::VariableOrder,
};
use p3_symmetric::CryptographicHasher;
use p3_whir::InitialWeightCheck;
use std::{
    path::PathBuf,
    sync::{Arc, Mutex},
};

type L = SuffixProver<K, F>;
type C = BinaryChallenger<K, HashChallenger<u8, Record, 32>>;
type P = BooleanWhirProver<K, F, BinaryWhirDomain<K>, keccak64::Mmcs, C>;
const TAG: &[u8; 24] = b"Dregg/WHIR/words/v1.....";
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);
#[derive(Clone, Default)]
struct Record(Arc<Mutex<Vec<u8>>>);
impl CryptographicHasher<u8, [u8; 32]> for Record {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, i: I) -> [u8; 32] {
        let msg: Vec<_> = i.into_iter().collect();
        let digest = Keccak256Hash.hash_slice(&msg);
        let mut out = self.0.lock().unwrap();
        out.extend_from_slice(&(msg.len() as u32).to_le_bytes());
        out.extend_from_slice(&msg);
        out.extend_from_slice(&digest);
        digest
    }
}

struct Dense {
    values: Poly<F>,
    weights: Poly<F>,
    bound: usize,
}
impl Dense {
    fn fold(&mut self, r: &[F]) {
        for &v in &r[self.bound..] {
            VariableOrder::Suffix.fix_var(&mut self.values, v);
            VariableOrder::Suffix.fix_var(&mut self.weights, v);
        }
        self.bound = r.len();
    }
}
impl InitialWeight<F> for Dense {
    fn claimed_sum(&self) -> F {
        self.values
            .as_slice()
            .iter()
            .zip(self.weights.as_slice())
            .map(|(&x, &w)| x * w)
            .sum()
    }
    fn round(&mut self, r: &[F]) -> (F, F) {
        self.fold(r);
        let m = VariableOrder::Suffix
            .sumcheck_coefficients(self.values.as_slice(), self.weights.as_slice());
        (m.c_a, m.c_inf)
    }
    fn into_folded(mut self, r: &[F]) -> Poly<F> {
        self.fold(r);
        self.weights
    }
}
fn bind(c: &mut C, p: &Point<F>, sum: F) {
    for v in TAG.chunks_exact(8) {
        c.observe(K::from_le_bytes(v.try_into().unwrap()));
    }
    for x in p.as_slice().iter().chain([&sum]) {
        for &k in x.coefficients().iter() {
            c.observe(k);
        }
    }
}
fn main() {
    let root_dir = PathBuf::from(std::env::args().nth(1).unwrap());
    let out = PathBuf::from(std::env::args().nth(2).unwrap());
    let read = |s: &str| std::fs::read(root_dir.join(format!("{s}.bin"))).unwrap();
    let k = |s: &[u8]| K::from_le_bytes(s.try_into().unwrap());
    let rate = std::env::args()
        .nth(3)
        .map(|v| v.parse::<usize>().unwrap())
        .unwrap_or(5);
    assert!(matches!(rate, 5 | 8));
    let dot = std::env::args().nth(4).as_deref() == Some("dot");
    let packet = read("packet");
    let products = read("products");
    assert_eq!(products.len() % 120, 0);
    assert!(products.len() <= 8192 * 120);
    let mut table = vec![K::new(0); 1 << 17];
    for (i, row) in products.chunks_exact(120).enumerate() {
        for (j, v) in row.chunks_exact(8).enumerate() {
            table[16 * i + j] = k(v);
        }
    }
    let values = Poly::new(table.iter().copied().map(F::from).collect());
    let domain = BinaryWhirDomain::<K>::default();
    let cfg = BinaryWhirProfile::proven_list_decoding(104, rate, 4)
        .with_first_round(4, 2)
        .with_query_grinding(0)
        .config::<F, K, C, _>(17, &domain)
        .unwrap();
    let mmcs = keccak64::Mmcs::new(
        keccak64::Hash::new(Keccak256Hash),
        keccak64::Compress::new(Keccak256Hash),
        recommended_cap_height(&cfg),
    );
    let pcs = P::new(cfg, domain, mmcs);
    let prover_trace = Record::default();
    let mut pro = C::from_hasher(Vec::new(), prover_trace.clone());
    let wit = L::new_witness(vec![Table::new(RowMajorMatrix::new(table, 1 << 17))], 4);
    let (root, data) = <P as MultilinearPcs<F, C>>::commit(&pcs, wit, &mut pro).unwrap();
    let root_bytes = postcard::to_allocvec(&root).unwrap();
    assert_eq!(root_bytes.len(), 33);
    let rows: Vec<[K; 15]> = products
        .chunks_exact(120)
        .map(|v| std::array::from_fn(|i| k(&v[8 * i..8 * i + 8])))
        .collect();
    let (point, sum, messages) = reduction::reduce(&rows, 8192, &packet, &root_bytes, dot);
    let high = reduction::field_bytes(point.as_slice());
    let value = reduction::field_bytes([&sum]);
    for (key, bytes) in [
        ("root", &root_bytes),
        ("sumcheck", &messages),
        ("point", &high),
        ("value", &value),
    ] {
        if rate == 5 && root_dir.join(format!("{key}.bin")).exists() {
            assert_eq!(bytes, &read(key));
        }
        std::fs::write(out.join(format!("{key}.bin")), bytes).unwrap();
    }
    let weight = Dense {
        values,
        weights: Poly::new_from_point(point.as_slice(), ONE),
        bound: 0,
    };
    assert_eq!(weight.claimed_sum(), sum);
    bind(&mut pro, &point, sum);
    let proof = pcs
        .open_with_initial_weight(data, weight, &mut pro)
        .unwrap();
    let bytes = postcard::to_allocvec(&proof).unwrap();
    let proof = postcard::from_bytes(&bytes).unwrap();
    let check = |point: &Point<F>, value: F, trace: Record| {
        let mut ver = C::from_hasher(Vec::new(), trace);
        <P as MultilinearPcs<F, C>>::observe_commitment(&pcs, &root, &mut ver);
        bind(&mut ver, point, value);
        pcs.verify_with_initial_weight(
            &root,
            &proof,
            &[TableShape::new(17, 1)],
            InitialWeightCheck {
                sum: value,
                eval: &|q: &Point<F>| Point::eval_eq(point.as_slice(), q.as_slice()),
            },
            &mut ver,
        )
    };
    let trace = Record::default();
    check(&point, sum, trace.clone()).unwrap();
    assert_eq!(*prover_trace.0.lock().unwrap(), *trace.0.lock().unwrap());
    assert!(check(&point, sum + ONE, Record::default()).is_err());
    let mut bad = point.as_slice().to_vec();
    bad[0] += ONE;
    assert!(check(&Point::new(bad), sum, Record::default()).is_err());
    std::fs::write(out.join("opening.bin"), &bytes).unwrap();
    std::fs::write(
        out.join("opening.json"),
        serde_json::to_vec(&proof).unwrap(),
    )
    .unwrap();
    std::fs::write(out.join("trace.bin"), &*trace.0.lock().unwrap()).unwrap();
    println!(
        "{} bytes, derived root, accepted dense weight, changed point and sum refused",
        bytes.len()
    );
}
