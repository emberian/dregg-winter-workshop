// Open weights, provider-visible inputs. Provider and buyer run the same
// pinned local engine. Only the ordered row outputs move between them.
// This is a private randomized verifier, not a transferable ZK proof.
#[allow(dead_code)]
mod replay {
    include!("stock.rs");

    const SIZE: usize = 9 * 3_899_392 * 4;
    fn centered(v: u32) -> i64 {
        if v as u64 > P / 2 {
            v as i64 - P as i64
        } else {
            v as i64
        }
    }
    pub fn run() {
        let args: Vec<_> = std::env::args().collect();
        let mut file = File::open(&args[1]).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        assert_eq!(index.lines().count(), 256);
        let write = match args[2].as_str() {
            "record" => true,
            "verify" => false,
            _ => panic!("expected record or verify"),
        };
        let mut output = if write {
            Some(BufWriter::new(File::create_new(&args[3]).unwrap()))
        } else {
            None
        };
        // Freeze the complete untrusted record before drawing any probes.
        let tape = if write {
            vec![]
        } else {
            let mut bytes = Vec::with_capacity(SIZE + 1);
            File::open(&args[3])
                .unwrap()
                .take((SIZE + 1) as u64)
                .read_to_end(&mut bytes)
                .unwrap();
            assert_eq!(bytes.len(), SIZE);
            bytes
        };
        let mut tables = Vec::new();
        let mut scales = Vec::new();
        let mut checks = Vec::new();
        let (mut load, mut prep) = (0., 0.);
        for line in index.lines() {
            let (c, d) = timed(|| columns(&mut file, line));
            load += d;
            // Integer lifting must be unique in every output column.
            let mut bound = 0u128;
            for j in 0..c.n {
                let mut l1 = 0u128;
                for (group, &scale) in c.tr[j * c.k..(j + 1) * c.k]
                    .chunks_exact(128)
                    .zip(&c.groups[j * (c.k / 128)..])
                {
                    assert!(scale >= 0);
                    l1 += group.iter().map(|v| v.unsigned_abs() as u128).sum::<u128>() * scale as u128;
                }
                bound = bound.max(l1);
            }
            assert!(bound * 511 <= (P / 2) as u128);
            let (check, d) = timed(|| (!write).then(|| Check::new(&c)));
            prep += d;
            checks.push(check);
            scales.push(c.scales.clone());
            let (table, d) = timed(|| write.then(|| Matrix::new(c)));
            load += d;
            tables.push(table);
        }
        eprintln!(
            "{} decode_and_pack_s={load:.4} private_check_setup_s={prep:.4}",
            args[2]
        );
        let mut at = 0;
        let mut checked = 0;
        let mut seconds = 0.;
        serve(|i, t, k, n, x| {
            project_scaled(&scales[i], k, n, x, |a, rows| {
                assert!(t + rows <= 9);
                assert!(a.iter().all(|&v| (-511..=511).contains(&v)));
                let v: Vec<_> = a
                    .iter()
                    .map(|&z| (z as i64).rem_euclid(P as i64) as u64)
                    .collect();
                let end = at + 4 * n * rows;
                let y = if let Some(w) = &tables[i] {
                    let (y, d) = timed(|| w.scan_rows::<4>(&v, P));
                    seconds += d;
                    let out = output.as_mut().unwrap();
                    for &z in &y {
                        out.write_all(&(z as u32).to_le_bytes()).unwrap();
                    }
                    y.into_iter().map(|z| z as u32).collect::<Vec<_>>()
                } else {
                    let y: Vec<_> = tape[at..end]
                        .chunks_exact(4)
                        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
                        .collect();
                    let check = checks[i].as_ref().unwrap();
                    let start = Instant::now();
                    for (row, answer) in v.chunks_exact(k).zip(y.chunks_exact(n)) {
                        let q: Vec<_> = row.iter().map(|&v| v as u32).collect();
                        assert!(
                            check.valid(&q, answer),
                            "open projection rejected at matrix {i} position {t}"
                        );
                        checked += 1;
                    }
                    seconds += start.elapsed().as_secs_f64();
                    y
                };
                at = end;
                y.into_iter().map(centered).collect()
            })
        });
        assert_eq!(at, SIZE);
        if let Some(mut out) = output {
            out.flush().unwrap();
        } else {
            assert_eq!(checked, 2304);
        }
        eprintln!(
            "{} tape_bytes={at} checked_rows={checked} arithmetic_s={seconds:.6}",
            args[2]
        );
    }
}
fn main() {
    replay::run();
}
