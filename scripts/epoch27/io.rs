use kernel::Matrix;
use std::io::{BufReader, BufWriter, Write};

fn serve(mut call: impl FnMut(usize, usize, usize, usize, &[f32]) -> Vec<f32>) {
    let mut tx = BufWriter::new(std::io::stdout().lock());
    let mut rx = BufReader::new(std::io::stdin().lock());
    tx.write_all(b"EPOCH027").unwrap();
    tx.flush().unwrap();
    let mut calls = 0;
    let mut cursor = 0;
    let mut batch = 0;
    loop {
        let mut b = [0u8; 16];
        if rx.read(&mut b[..1]).unwrap() == 0 {
            break;
        }
        rx.read_exact(&mut b[1..]).unwrap();
        let [index, rows, k, n] = std::array::from_fn(|i| {
            u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as usize
        });
        assert_eq!(index, calls % 256);
        if index == 0 {
            batch = rows;
        }
        assert_eq!(batch, rows);
        assert!(rows > 0 && rows <= 64 - cursor && k <= 17408 && n <= 34816);
        let mut x = vec![0; rows * k * 4];
        rx.read_exact(&mut x).unwrap();
        let a: Vec<_> = x
            .chunks_exact(4)
            .map(|v| f32::from_le_bytes(v.try_into().unwrap()))
            .collect();
        let y = call(index, cursor, k, n, &a);
        assert_eq!(y.len(), rows * n);
        for v in y {
            tx.write_all(&v.to_le_bytes()).unwrap();
        }
        tx.flush().unwrap();
        calls += 1;
        if index == 255 {
            cursor += rows;
        }
    }
    assert!(calls > 0 && calls % 256 == 0);
    eprintln!("completed calls={calls} rows={cursor}");
}

fn project(
    w: &Matrix,
    k: usize,
    n: usize,
    x: &[f32],
    compute: impl FnMut(&[i16], usize) -> Vec<i64>,
) -> Vec<f32> {
    assert_eq!((w.k, w.n), (k, n));
    project_scaled(&w.scales, k, n, x, compute)
}

fn project_scaled(
    scales: &[f32],
    k: usize,
    n: usize,
    x: &[f32],
    mut compute: impl FnMut(&[i16], usize) -> Vec<i64>,
) -> Vec<f32> {
    assert_eq!(scales.len(), n);
    let rows = x.len() / k;
    let qa = bonsai_model::fast_lm_head::quantize_activations_absmax(x, rows, k, 10).unwrap();
    let y = compute(&qa.data, rows);
    assert_eq!(y.len(), rows * n);
    y.iter()
        .enumerate()
        .map(|(i, &a)| (a as f64 * qa.act_scales[i / n] as f64 * scales[i % n] as f64) as f32)
        .collect()
}
