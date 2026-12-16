include!("weights.rs");
mod kernel;
use dark_pouw::stream_reinspire::Q_STREAM;
use kernel::Matrix;
#[test]
fn direct_signed() {
    for k in [128, 5120, 6144, 17408] {
        let n = 48;
        let c = Columns {
            k,
            n,
            tr: (0..k * n)
                .map(|i| ((i * 17 + i / 23) % 3) as i8 - 1)
                .collect(),
            scales: vec![1.; n],
            groups: (0..k * n / 128).map(|i| (127 - i % 128) as i8).collect(),
        };
        let answers: Vec<_> = [2147483647, Q_STREAM]
            .map(|p| {
                let x: Vec<_> = (0..k)
                    .map(|i| match i % 4 {
                        0 => p - 1,
                        1 => 0,
                        _ => (i as u64).wrapping_mul(0x9876543212345678) % p,
                    })
                    .collect();
                let expected: Vec<_> = (0..n)
                    .map(|j| {
                        let v: i128 = (0..k)
                            .map(|i| {
                                x[i] as i128
                                    * c.tr[j * k + i] as i128
                                    * c.groups[(j * k + i) / 128] as i128
                            })
                            .sum();
                        v.rem_euclid(p as i128) as u64
                    })
                    .collect();
                (x, p, expected)
            })
            .into();
        let w = Matrix::new(c);
        for (x, p, v) in answers {
            if p != Q_STREAM {
                assert_eq!(w.scan::<4>(&x, p), v);
            }
            assert_eq!(w.scan::<8>(&x, p), v);
        }
    }
}
