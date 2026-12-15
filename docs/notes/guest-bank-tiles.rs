//! Differential for FpPcs.bankSlot. See guest-bank-tiles.md.
//! Optional paths are public schedule files from RegisteredOrdinals.
use dsig_binfield::{BinExt as F, GF2_64};
const B: usize = 256;
fn eq(r: &[F], x: usize) -> F {
    r.iter().enumerate().fold(F::ONE, |a, (i, &z)| {
        a * if x >> i & 1 == 1 { z } else { F::ONE ^ z }
    })
}

// Same column increment and reserved-pad skip as the guest, one limb at a time.
fn direct(r: &[F], f: usize, n: usize) -> Vec<F> {
    let step = 1 << f;
    let mut index = B * step;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let mut w = F::ZERO;
        let mut basis = F::ONE;
        for _ in 0..5 {
            w ^= eq(r, index) * basis;
            basis = basis.mul_y();
            index += step;
            if index >= 1 << r.len() {
                index += 1 + B * step;
                index -= 1 << r.len();
            }
        }
        out.push(w);
    }
    out
}

struct Tables {
    low: [[F; 2]; B],
    high: Vec<F>,
}
impl Tables {
    fn new(r: &[F], f: usize, n: usize) -> Self {
        let p = (1 << (r.len() - f - 8)) - 1;
        assert!(n > 0 && 5 * n <= ((1 << f) - 16) * p * B);
        let e: [F; B] = std::array::from_fn(|i| eq(&r[f..f + 8], i));
        let low = std::array::from_fn(|i| {
            let mut pair = [F::ZERO; 2];
            for l in (0..5).rev() {
                pair = pair.map(F::mul_y);
                pair[(i + l) / B] ^= e[(i + l) % B];
            }
            pair
        });
        let high = (0..(5 * n).div_ceil(B))
            .map(|j| eq(&r[..f], j / p) * eq(&r[f + 8..], 1 + j % p))
            .collect();
        Self { low, high }
    }
    fn weight(&self, i: usize) -> F {
        let t = 5 * i;
        let [a, b] = self.low[t % B];
        a * self.high[t / B] ^ b * self.high[(t + 4) / B]
    }
}

fn check(bits: usize, n: usize) {
    let f = match bits {
        20 => 5,
        28 | 31 | 32 => 6,
        _ => panic!("unknown route"),
    };
    let mut seed = 934252372u64;
    let mut random = || {
        F(std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            GF2_64(seed)
        }))
    };
    let mut r: Vec<_> = (0..bits - 6).map(|_| random()).collect();
    let w = direct(&r, f, n);
    let table = Tables::new(&r, f, n);
    for (i, &v) in w.iter().enumerate() {
        assert_eq!(table.weight(i), v, "q{bits} slot {i}");
    }
    let split = (0..n).filter(|i| (5 * i) % B >= B - 4).count();
    let row = (1 << (bits - 6 - f)) - B;
    let wraps = (0..n).filter(|i| (5 * i) % row >= row - 4).count();
    // Source counts only. Charge a guest that recomputes five low entries
    // per address directly from the challenges, with four carry selectors.
    let w = r.len();
    let chunks = w.div_ceil(8);
    let width = w.div_ceil(chunks);
    let mut reads = 5;
    let mut products = 0;
    let mut terms = 5;
    for k in 1..chunks {
        if terms == 5 && width * k >= f + 1 {
            terms = 3;
            products += 2;
        }
        if terms == 3 && width * k >= f + 2 {
            terms = 2;
            products += 1;
        }
        reads += terms;
        products += terms;
    }
    let old = products * n + (1 << width) * w;
    let new = 2 * n + B * (5 * 8 + 4) + table.high.len() * (w - 8);
    println!("q{bits} slots={n} high={} split={split} row_split={wraps} table_reads={}->{} ext_muls={old}->{new}",
        table.high.len(), reads*n, 4*n);
    // Boolean points select exactly one physical word. Include both sides
    // of the first tile boundary and of the first reserved-pad rollover.
    for t in [0, 1, B - 1, B, row - 1, row, 5 * n - 1] {
        if t >= 5 * n {
            continue;
        }
        let x = ((B + t % row) << f) + t / row;
        for (j, v) in r.iter_mut().enumerate() {
            *v = if x >> j & 1 == 0 { F::ZERO } else { F::ONE };
        }
        let tables = Tables::new(&r, f, n);
        let y = (0..t % 5).fold(F::ONE, |z, _| z.mul_y());
        for i in 0..n {
            assert_eq!(tables.weight(i), if i == t / 5 { y } else { F::ZERO });
        }
    }
}

fn main() {
    #[cfg(semvm)]
    for n in [1, 52, 28_871, 32_768] {
        guest(std::env::var_os("TILES_BOOK").expect("set TILES_BOOK"), n);
    }
    let fixtures = [(28, 15901), (31, 27620), (32, 28852), (32, 28871)];
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !args.is_empty() {
        assert_eq!(args.len(), fixtures.len());
        for (path, (bits, n)) in args.iter().zip(fixtures) {
            let s = std::fs::read_to_string(path).unwrap();
            let mut lines = s.lines();
            let width: usize = lines
                .next()
                .unwrap()
                .split_whitespace()
                .next()
                .unwrap()
                .parse()
                .unwrap();
            lines.next().unwrap();
            let slots: usize = lines
                .map(|l| {
                    let v: Vec<usize> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
                    assert_eq!(v.len(), 8);
                    (v[1] + 3 * v[2]).max(1)
                })
                .sum();
            assert_eq!((width, slots + 2 * width), (bits, n));
        }
    }
    check(20, 563);
    for (bits, n) in fixtures {
        check(bits, n)
    }
    check(32, 32768);
}

// Optional SVB6 differential. Keep the default arithmetic probe field-only.
#[cfg(semvm)]
fn guest(path: std::ffi::OsString, n: usize) {
    use dsig_field::keccak::{turboshake256, DOMAIN_SEM_STATEMENT};
    use panzk_zkvm::sem_vm::{SemOutcome, SemVmProgram};
    let program = SemVmProgram::from_lean_book_bytes(&std::fs::read(path).unwrap()).unwrap();
    let mut seed = 498507_u64;
    let mut random = || {
        F(std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            GF2_64(seed)
        }))
    };
    let r: Vec<_> = (0..26).map(|_| random()).collect();
    let table = Tables::new(&r, 6, 32768);
    let coeff: Vec<_> = (0..n).map(|_| random()).collect();
    let expected = direct(&r, 6, n)
        .into_iter()
        .zip(&coeff)
        .fold(F::ZERO, |s, (w, &v)| s ^ (w * v));
    let words = |v: F| v.0.map(|a| a.0);
    let field = |a: &mut Vec<u64>, v: F| {
        a.extend(words(v));
        a.push(0)
    };
    let mut a = vec![];
    for &v in &r {
        field(&mut a, v)
    }
    field(&mut a, expected);
    let mut digest = [7u64, 11, 13, 17];
    a.extend(digest);
    for k in 0..2 {
        for pair in &table.low {
            field(&mut a, pair[k])
        }
    }
    for &v in &table.high {
        field(&mut a, v)
    }
    let start = a.len();
    for &v in &coeff {
        let c = words(v);
        a.extend(c);
        let bytes: Vec<_> = digest
            .into_iter()
            .chain(c)
            .flat_map(u64::to_le_bytes)
            .collect();
        let mut out = [0u8; 32];
        turboshake256(&bytes, DOMAIN_SEM_STATEMENT, &mut out);
        digest =
            std::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()));
    }
    if a.len() % 2 != 0 {
        a.push(0)
    }
    let run = |a: Vec<u64>, count: usize| {
        program
            .execute(0, 0, count as u64, 1 << 30, [0; 4], a)
            .unwrap()
    };
    let ok = run(a.clone(), n);
    assert_eq!(ok.statement.outcome, SemOutcome::Ok);
    assert_eq!(ok.post_root, digest);
    assert_eq!(ok.activation_counts, [1, 256, 640, n]);
    drop(ok);
    for i in [
        0,
        2 * 83 + 6 * 255,
        2 * 83 + 6 * (256 + 255),
        2 * 83 + 6 * (512 + 639),
        2 * 78,
        start + 5 * 51.min(n - 1),
    ] {
        let mut bad = a.clone();
        bad[i] ^= 1;
        assert_eq!(run(bad, n).statement.outcome, SemOutcome::Trap, "word {i}");
    }
    for size in [0, 32769] {
        assert_eq!(run(a.clone(), size).statement.outcome, SemOutcome::Trap)
    }
    println!("SemVM q32 n={n} sum, digest and activation counts matched, eight controls trapped");
}
