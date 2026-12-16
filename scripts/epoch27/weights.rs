use dark_pouw::bonsai_ternary_pouw::IntWeight;
use std::{
    fs::File,
    io::{Read, Seek, SeekFrom},
    time::Instant,
};
struct Columns {
    k: usize,
    n: usize,
    tr: Vec<i8>,
    scales: Vec<f32>,
    groups: Vec<i8>,
}
fn columns(f: &mut File, line: &str) -> Columns {
    let dims: Vec<usize> = line
        .split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect();
    let k = dims[0];
    let mut raw = vec![];
    let mut n = 0;
    for part in dims[1..].chunks(2) {
        f.seek(SeekFrom::Start(part[0] as u64)).unwrap();
        let p = raw.len();
        n += part[1];
        raw.resize(p + part[1] * (k / 128) * 28, 0);
        f.read_exact(&mut raw[p..]).unwrap();
    }
    let (tr, sc) = bonsai_model::algebraic::decode_ptq1_0_matrix(&raw, k, n).unwrap();

    let mut scales = vec![0.; n];
    let kb = k / 128;
    let mut groups = vec![0i8; n * kb];
    for j in 0..n {
        let row = &sc[j * kb..j * kb + kb];
        let m = row.iter().copied().fold(0.0f32, f32::max);
        scales[j] = m / 127.;
        if m > 0. {
            for (p, v) in row.iter().enumerate() {
                groups[j * kb + p] = (*v as f64 * 127. / m as f64).round() as i8;
            }
        }
    }
    Columns {
        k,
        n,
        tr,
        scales,
        groups,
    }
}
pub fn weights(f: &mut File, line: &str) -> IntWeight {
    let Columns {
        k,
        n,
        tr,
        scales,
        groups,
    } = columns(f, line);
    let mut w = vec![0i8; k * n];
    let kb = k / 128;
    for c in (0..n).step_by(64) {
        for i in 0..k {
            for j in c..(c + 64).min(n) {
                w[i * n + j] = groups[j * kb + i / 128] * tr[j * k + i];
            }
        }
    }
    let mut iw = IntWeight::from_integers(k, n, w).unwrap();
    iw.col_scale = scales;
    iw.lq = 127;
    iw
}
fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let v = f();
    (v, t.elapsed().as_secs_f64())
}
