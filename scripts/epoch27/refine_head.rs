// Co-design probe. Generate exact readout operands from whole 27B, then
// quantify the work of a token-only certificate. See cox-decision.md.
use dreggference_node::{bonsai_engine::*, gguf_import::quantize_activations_absmax};
use std::{
    io::{BufWriter, Write},
    path::Path,
};
type Error = Box<dyn std::error::Error>;

#[allow(dead_code)]
mod portable {
    include!("teacher.rs");

    #[derive(Default)]
    struct Readout(Vec<f32>);
    impl BonsaiProjectionBackend for Readout {
        fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
            Ok(())
        }
        fn project_rotated(
            &mut self,
            w: &BonsaiPtq1Weight,
            x: &[f32],
            rows: usize,
        ) -> Result<Vec<f32>, InferenceError> {
            assert!(self.0.is_empty());
            self.0 = x.to_vec();
            w.apply_col_quant_rows(x, rows, QUANT.0, QUANT.1)
        }
        fn stats(&self) -> BonsaiProjStats {
            BonsaiProjStats::default()
        }
    }
    pub fn collect(
        model: &BonsaiGgufModel,
        prompt: &[u32],
        claim: &[u32],
    ) -> Result<(Vec<f32>, Vec<f32>), super::Error> {
        let ids: Vec<_> = prompt
            .iter()
            .chain(&claim[..claim.len() - 1])
            .copied()
            .collect();
        let cfg = BonsaiRunConfig {
            chunk_w: 8,
            ..Default::default()
        };
        let mut state = BonsaiModelState::new_for_model(model, cfg.try_chunk_buf_config()?);
        let mut b = Backend::new(model, Some(model.embed(&ids)?));
        let (last, y, ..) = forward_tokens_verifiable(
            model,
            &mut b,
            &mut state,
            &ids,
            VerifiableTokenMode::ChunkBuf,
            false,
            Some(QUANT),
        )?;
        assert_eq!((b.calls, state.total_gdn_wraps()), (256, 0));
        let h = b.hidden.unwrap();
        let d = model.config.hidden_size;
        assert_eq!(&h[h.len() - d..], last.as_slice());
        let mut read = Readout::default();
        let logits = model.lm_head_rows(
            &mut read,
            &h[(prompt.len() - 1) * d..],
            claim.len(),
            &model.output_norm,
            true,
            None,
        )?;
        assert_eq!(&logits[logits.len() - y.len()..], y.as_slice());
        for (c, row) in claim.iter().zip(logits.chunks_exact(model.lm_head.n)) {
            assert_eq!(*c, argmax_f32(row));
        }
        Ok((read.0, logits))
    }
}

fn main() -> Result<(), Error> {
    let args: Vec<_> = std::env::args().collect();
    let model = BonsaiGgufModel::load(Path::new(&args[1]), true)?;
    let head = &model.lm_head;
    assert_eq!((head.k, head.n), (5120, 248320));
    if args[2] == "collect" {
        let mut out = BufWriter::new(std::io::stdout());
        for pair in args[3..].chunks(2) {
            let ids = |x: &str| {
                x.split(',')
                    .map(|s| s.parse::<u32>().unwrap())
                    .collect::<Vec<_>>()
            };
            let claim = ids(&pair[1]);
            let (x, logits) = portable::collect(&model, &ids(&pair[0]), &claim)?;
            let q = quantize_activations_absmax(&x, claim.len(), head.k, 10)?;
            for i in 0..claim.len() {
                out.write_all(&claim[i].to_le_bytes())?;
                out.write_all(&q.act_scales[i].to_le_bytes())?;
                for x in &q.data[i * head.k..(i + 1) * head.k] {
                    out.write_all(&x.to_le_bytes())?;
                }
                for x in &logits[i * head.n..(i + 1) * head.n] {
                    out.write_all(&x.to_le_bytes())?;
                }
            }
            eprintln!("captured {} draws", claim.len());
        }
        out.flush()?;
        return Ok(());
    }
    assert!(args[2] == "probe" || args[2] == "bench");
    probe(head)
}

use std::io::{BufReader, Read};
use std::time::Instant;
const P: i64 = 2147483647;
const LANES: usize = 5;
type Tag = [i64; LANES];

struct Row {
    winner: usize,
    scale: f32,
    x: Vec<i16>,
    y: Vec<f32>,
}

fn dot(w: &[i8], x: &[i16]) -> i32 {
    assert_eq!(w.len(), x.len());
    w.iter()
        .zip(x)
        .map(|(&a, &b)| i32::from(a) * i32::from(b))
        .sum()
}

fn auth(tags: &[Tag], image: &[Tag], coarse: &[i16], z: &[i32]) -> bool {
    if z.len() != tags.len()
        || coarse.len() != image.len()
        || z.iter().any(|&x| x.unsigned_abs() > 128 * 127 * 5120)
    {
        return false;
    }
    let mut lhs = [0i64; LANES];
    let mut rhs = [0i64; LANES];
    for (&h, a) in coarse.iter().zip(image) {
        for l in 0..LANES {
            lhs[l] += i64::from(h) * a[l];
        }
    }
    for (v, keys) in z.chunks(32).zip(tags.chunks(32)) {
        let mut tmp = [0i64; LANES];
        for (&p, b) in v.iter().zip(keys) {
            for l in 0..LANES {
                tmp[l] += i64::from(p) * b[l];
            }
        }
        for l in 0..LANES {
            rhs[l] += tmp[l] % P;
        }
    }
    (0..LANES).all(|l| (lhs[l] - rhs[l]) % P == 0)
}

fn probe(head: &BonsaiPtq1Weight) -> Result<(), Error> {
    use dreggference_node::gguf_import::{quantize_ptq1_columns, ScaleQuantMode};
    let (n, k) = (head.n, head.k);
    let mut f = BufReader::new(std::io::stdin());
    let mut rng = BufReader::new(std::fs::File::open("/dev/urandom")?);
    fn get<const N: usize>(r: &mut impl Read) -> [u8; N] {
        let mut b = [0; N];
        r.read_exact(&mut b).unwrap();
        b
    }
    let rows: Vec<_> = (0..72)
        .map(|_| Row {
            winner: u32::from_le_bytes(get(&mut f)) as usize,
            scale: f32::from_le_bytes(get(&mut f)),
            x: (0..k).map(|_| i16::from_le_bytes(get(&mut f))).collect(),
            y: (0..n).map(|_| f32::from_le_bytes(get(&mut f))).collect(),
        })
        .collect();
    assert_eq!(f.read(&mut [0])?, 0);
    let setup = Instant::now();
    let mut w = quantize_ptq1_columns(&head.raw_blocks, k, n, ScaleQuantMode::ColMaxNorm7)?;
    for (chunk, &scale) in w.trits.chunks_mut(128).zip(&w.group_scales) {
        assert!(scale <= 127);
        for v in chunk {
            *v *= scale as i8;
        }
    }
    let columns = &w.trits;
    let weights = |j: usize| &columns[j * k..(j + 1) * k];
    let mut l1 = Vec::new();
    let mut bias = Vec::new();
    let mut tail = Vec::new();
    for col in columns.chunks_exact(k) {
        l1.push(col.iter().map(|&x| i32::from(x).abs()).sum::<i32>());
        bias.push(col.iter().map(|&x| i32::from(x)).sum::<i32>());
        let norm = col.iter().map(|&x| i32::from(x).pow(2)).sum::<i32>();
        let a = i64::from(norm) * 511 * 511 * 56;
        let t = a.isqrt();
        tail.push(t + i64::from(t * t < a));
    }
    let unpack = setup.elapsed().as_secs_f64();
    let t = Instant::now();
    let tags: Vec<Tag> = (0..n)
        .map(|_| {
            std::array::from_fn(|_| loop {
                let x = u32::from_le_bytes(get(&mut rng)) as i64 & P;
                if x < P {
                    break x;
                }
            })
        })
        .collect();
    let mut image = vec![[0; LANES]; k];
    for (col, b) in columns.chunks_exact(k).zip(&tags) {
        for (&v, acc) in col.iter().zip(&mut image) {
            for l in 0..LANES {
                acc[l] += i64::from(v) * b[l];
            }
        }
    }
    for acc in &mut image {
        for a in acc {
            *a %= P;
        }
    }
    eprintln!(
        "unpack_bounds_s={unpack:.3} auth_setup_s={:.3}",
        t.elapsed().as_secs_f64()
    );
    assert!(w.col_scales.iter().all(|v| v.is_finite() && *v >= 0.));
    // Each arm models a separate protocol. A failed check in a live
    // protocol retires the private projections immediately.
    #[cfg(target_arch = "x86_64")]
    if std::env::args().nth(2).as_deref() == Some("bench") {
        assert!(std::is_x86_feature_detected!("avx512vnni"));
        for rep in 0..4 {
            for pass in 0..2 {
                if (rep + pass) % 2 == 0 {
                    bench::<false>(
                        &rows,
                        columns,
                        &w.col_scales,
                        &bias,
                        &l1,
                        &tags,
                        &image,
                        rep,
                    );
                } else {
                    bench::<true>(
                        &rows,
                        columns,
                        &w.col_scales,
                        &bias,
                        &l1,
                        &tags,
                        &image,
                        rep,
                    );
                }
            }
        }
        return Ok(());
    }
    for (bits, random, uniform) in [
        (8, false, false),
        (8, false, true),
        (6, false, false),
        (4, false, false),
        (8, true, false),
        (6, true, false),
        (4, true, false),
    ] {
        let radix = 1i16 << (10 - bits);
        let hmax = (1i32 << (bits - 1)) - 1;
        eprintln!("bits={bits} dither={random} uniform={uniform}");
        let hs: Vec<Vec<i16>> = rows
            .iter()
            .map(|row| {
                assert!(row.x.iter().all(|x| (-511..=511).contains(x)));
                row.x
                    .iter()
                    .map(|&x| {
                        if !random {
                            return x.div_euclid(radix);
                        }
                        let r = loop {
                            let r = u16::from_le_bytes(get(&mut rng)) & 511;
                            if r < 511 {
                                break i32::from(r);
                            }
                        };
                        ((hmax * i32::from(x) + r).div_euclid(511)) as i16
                    })
                    .collect()
            })
            .collect();
        assert!(hs
            .iter()
            .flatten()
            .all(|&h| (-hmax - 1..=hmax).contains(&i32::from(h))));
        let mut z = vec![0i32; n * rows.len()];
        let t = Instant::now();
        std::thread::scope(|s| {
            for (i, out) in z.chunks_mut(n / 4 * rows.len()).enumerate() {
                let inputs = &hs;
                let rows = rows.len();
                s.spawn(move || {
                    for (j, v) in out.chunks_mut(rows).enumerate() {
                        let col = weights(i * (n / 4) + j);
                        for (dst, h) in v.iter_mut().zip(inputs) {
                            *dst = dot(col, h);
                        }
                    }
                });
            }
        });
        eprintln!("random={random} coarse_s={:.4}", t.elapsed().as_secs_f64());
        let mut check = 0.;
        let mut filter = 0.;
        let mut refine = 0.;
        for (i, row) in rows.iter().enumerate() {
            let mut coarse: Vec<i32> = z.chunks_exact(rows.len()).map(|v| v[i]).collect();
            let t = Instant::now();
            assert!(auth(&tags, &image, &hs[i], &coarse));
            check += t.elapsed().as_secs_f64();
            coarse[n - 1] += 1;
            assert!(!auth(&tags, &image, &hs[i], &coarse));
            coarse[n - 1] -= 1;
            let t = Instant::now();
            let a = f64::from(row.scale);
            assert!(a >= 0. && a.is_finite());
            let rescale = |j: usize, v: i64| (v as f64 * a * f64::from(w.col_scales[j])) as f32;
            let exact = |j: usize| rescale(j, i64::from(dot(weights(j), &row.x)));
            let c = row.winner;
            let top = exact(c);
            assert_eq!(top.to_bits(), row.y[c].to_bits());
            let mut selected = Vec::new();
            let mut raw_top = f32::NEG_INFINITY;
            let mut raw_id = 0;
            let mut uppers = Vec::with_capacity(n);
            for (j, &v) in coarse.iter().enumerate() {
                let (upper, center) = if random {
                    let p = i64::from(v) * 511;
                    (
                        (p + tail[j]).div_euclid(i64::from(hmax)),
                        p.div_euclid(i64::from(hmax)),
                    )
                } else {
                    let base = i64::from(radix);
                    let offset = if uniform {
                        127 * k as i64
                    } else {
                        i64::from((l1[j] + bias[j]) / 2)
                    };
                    let p = i64::from(v) * base;
                    (p + (base - 1) * offset, p)
                };
                let (u, y) = (rescale(j, upper), rescale(j, center));
                uppers.push(u);
                if y > raw_top {
                    raw_top = y;
                    raw_id = j;
                }
                if j != c && (u > top || (u == top && j < c)) {
                    selected.push(j);
                }
            }
            filter += t.elapsed().as_secs_f64();
            let t = Instant::now();
            for &j in &selected {
                let y = exact(j);
                assert_eq!(y.to_bits(), row.y[j].to_bits());
                assert!(y < top || (y == top && j > c));
            }
            refine += t.elapsed().as_secs_f64();
            assert!(uppers.iter().zip(&row.y).all(|(&u, &y)| u >= y));
            // Negative decision control. Take the best false claim,
            // confirm the true winner must be opened, and compare the
            // two exact dots. Full y is a test oracle outside timing.
            let alt = row
                .y
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != c)
                .max_by(|(j, x), (k, y)| x.total_cmp(y).then(k.cmp(j)))
                .unwrap()
                .0;
            let alt_value = exact(alt);
            assert!(uppers[c] > alt_value || (uppers[c] == alt_value && c < alt));
            assert!(top > alt_value || (top == alt_value && c < alt));
            println!(
                "{bits},{random},{uniform},{i},{c},{raw_id},{}",
                1 + selected.len()
            );
        }
        eprintln!("random={random} check_s={check:.4} filter_s={filter:.4} refine_s={refine:.4}");
    }
    Ok(())
}

// Expanded weights isolate byte dot arithmetic. Both arms traverse the same
// matrix and use the original column multiplier, output tie order and rows.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512vnni")]
unsafe fn tile<const FULL: bool>(w: &[i8], inputs: &[Vec<u8>], carry: &[Vec<u8>], out: &mut [i32]) {
    use std::arch::x86_64::*;
    let mut lo = [_mm512_setzero_si512(); 8];
    let mut hi = lo;
    for k in (0..5120).step_by(64) {
        let wt = _mm512_loadu_si512(w.as_ptr().add(k).cast());
        for r in 0..8 {
            let v = _mm512_loadu_si512(inputs[r].as_ptr().add(k).cast());
            lo[r] = _mm512_dpbusd_epi32(lo[r], v, wt);
            if FULL {
                let u = _mm512_loadu_si512(carry[r].as_ptr().add(k).cast());
                hi[r] = _mm512_dpbusd_epi32(hi[r], u, wt);
            }
        }
    }
    for r in 0..8 {
        out[r] = _mm512_reduce_add_epi32(lo[r]);
        if FULL {
            out[r] += 256 * _mm512_reduce_add_epi32(hi[r]);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[allow(clippy::too_many_arguments)]
fn bench<const FULL: bool>(
    rows: &[Row],
    columns: &[i8],
    scales: &[f32],
    bias: &[i32],
    l1: &[i32],
    tags: &[Tag],
    image: &[Tag],
    rep: usize,
) {
    const N: usize = 248320;
    const K: usize = 5120;
    assert_eq!(rows.len(), 72);
    assert_eq!(columns.len(), N * K);
    let mut dense = 0.;
    let mut verification = 0.;
    let mut n_exact = 0;
    let mut readout = 0.;
    let mut exact = 0.;
    let mut selection = Vec::new();
    let mut all = Vec::new();
    let start = Instant::now();
    for tile_rows in rows.chunks_exact(8) {
        let lo = tile_rows
            .iter()
            .map(|r| {
                r.x.iter()
                    .map(|&x| {
                        assert!((-511..=511).contains(&x));
                        if FULL {
                            (x + 512) as u8
                        } else {
                            ((x + 512) >> 2) as u8
                        }
                    })
                    .collect::<Vec<u8>>()
            })
            .collect::<Vec<_>>();
        let hi = if FULL {
            tile_rows
                .iter()
                .map(|r| {
                    r.x.iter()
                        .map(|&x| ((x + 512) >> 8) as u8)
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        } else {
            vec![]
        };
        let mut y = vec![0i32; 8 * N];
        let t = Instant::now();
        std::thread::scope(|s| {
            for (block, output) in y.chunks_mut(8 * N / 4).enumerate() {
                let input = &lo;
                let carry = &hi;
                s.spawn(move || {
                    for (j, v) in output.chunks_exact_mut(8).enumerate() {
                        let id = block * (N / 4) + j;
                        // SAFETY: checked VNNI, eight rows, 5120 divisible
                        // by 64, and all arrays have exact complete widths.
                        unsafe {
                            tile::<FULL>(&columns[id * K..][..K], input, carry, v);
                        }
                        let offset = if FULL { 512 } else { 128 } * bias[id];
                        for a in v {
                            *a -= offset;
                        }
                    }
                });
            }
        });
        dense += t.elapsed().as_secs_f64();
        for (i, r) in tile_rows.iter().enumerate() {
            let scores: Vec<i32> = y.chunks_exact(8).map(|v| v[i]).collect();
            let cast =
                |j: usize, v: i32| (v as f64 * f64::from(r.scale) * f64::from(scales[j])) as f32;
            if FULL {
                let t = Instant::now();
                let mut best = f32::NEG_INFINITY;
                let mut id = 0;
                for (j, &v) in scores.iter().enumerate() {
                    let y = cast(j, v);
                    if y > best {
                        best = y;
                        id = j;
                    }
                }
                selection.push(id);
                readout += t.elapsed().as_secs_f64();
                if rep == 0 {
                    all.push(
                        scores
                            .iter()
                            .enumerate()
                            .map(|(j, &v)| cast(j, v))
                            .collect::<Vec<_>>(),
                    );
                }
                continue;
            }
            let t = Instant::now();
            let h = lo[i]
                .iter()
                .map(|&b| i16::from(b) - 128)
                .collect::<Vec<_>>();
            assert!(auth(tags, image, &h, &scores));
            verification += t.elapsed().as_secs_f64();
            let t = Instant::now();
            // Token generation does not consume an oracle ID. Choose
            // provisional winner from dense coarse scores alone.
            let mut id = 0;
            let mut best = f32::NEG_INFINITY;
            for (j, &p) in scores.iter().enumerate() {
                let v = cast(j, p * 4);
                if v > best {
                    best = v;
                    id = j;
                }
            }
            let refine = |j: usize| cast(j, dot(&columns[j * K..][..K], &r.x));
            best = refine(id);
            n_exact += 1;
            let mut pending = vec![];
            for (j, &p) in scores.iter().enumerate() {
                let u = cast(j, p * 4 + 3 * ((l1[j] + bias[j]) / 2));
                if j != id && (u > best || (u == best && j < id)) {
                    pending.push(j);
                }
            }
            readout += t.elapsed().as_secs_f64();
            let t = Instant::now();
            for j in pending {
                let v = refine(j);
                n_exact += 1;
                if v > best || (v == best && j < id) {
                    best = v;
                    id = j;
                }
            }
            selection.push(id);
            exact += t.elapsed().as_secs_f64();
        }
    }
    let total = start.elapsed().as_secs_f64();
    assert!(selection.iter().copied().eq(rows.iter().map(|r| r.winner)));
    if FULL && rep == 0 {
        assert!(all
            .iter()
            .flatten()
            .map(|v| v.to_bits())
            .eq(rows.iter().flat_map(|r| &r.y).map(|v| v.to_bits())));
    } else if !FULL {
        assert_eq!(n_exact, 84);
    }
    println!(
        "{rep},{FULL},{total:.6},{dense:.6},{verification:.6},{readout:.6},{exact:.6},{n_exact}"
    );
}
