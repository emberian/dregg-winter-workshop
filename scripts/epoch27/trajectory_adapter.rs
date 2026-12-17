//! Three modes of trajectory_replay for the default coffee prompt or optional public token IDs.
//!   MODEL 64 --adapter NEW_OUTPUT  < 128_sign_bits_as_bytes
//!   MODEL 64 --features NEW_OUTPUT < 64_token_ids_u32le
//!   MODEL 64 --produce NEW_OUTPUT < 128_sign_bits_as_bytes
//! --produce skips capture and local self-comparison. --adapter generates serially, then repeats the public model on those
//! IDs and compares every feature, logit, hidden boundary and final state.
//! --features only reconstructs features. A separate check must bind the
//! chosen IDs to the private adapter in either case.
use super::*;
use std::{
    fs::File,
    io::{Read, Write},
};
type ResultBox<T> = Result<T, Box<dyn std::error::Error>>;
const K: usize = 128;
const N: usize = 64;

#[derive(Debug, PartialEq)]
struct Candidates {
    u: [i8; K],
    ids: [u32; K],
}
impl Candidates {
    fn extract(row: &[f32]) -> ResultBox<Self> {
        let mut order: Vec<usize> = row
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.is_finite().then_some(i))
            .collect();
        if order.len() < K {
            return Err("fewer than 128 finite logits".into());
        }
        let cmp =
            |&i: &usize, &j: &usize| row[j].partial_cmp(&row[i]).unwrap().then_with(|| i.cmp(&j));
        order.select_nth_unstable_by(K - 1, cmp);
        order.truncate(K);
        order.sort_unstable_by(cmp);
        let best = f64::from(row[order[0]]);
        Ok(Self {
            ids: std::array::from_fn(|i| order[i] as u32),
            u: std::array::from_fn(|i| {
                let v = f64::from(row[order[i]]);
                (127. - 24. * (best - v)).round().clamp(-128., 127.) as i8
            }),
        })
    }
    fn choose(&self, signs: &[i32; K]) -> (usize, i32, i32) {
        let mut x = [0i32; K];
        for _ in 0..15 {
            x = std::array::from_fn(|i| {
                (256 * i32::from(self.u[i]) + signs[i] * x[(i + 1) % K]).max(0) >> 1
            });
        }
        let mut order: [usize; K] = std::array::from_fn(|i| i);
        order.sort_unstable_by_key(|&i| (-x[i], i));
        let mut max_abs = 0;
        for i in 0..K {
            let gx = (256 * i32::from(self.u[i]) + signs[i] * x[(i + 1) % K]).max(0);
            let residual = 2 * x[i] - gx;
            assert!(
                (-2..=1).contains(&residual),
                "outside signed residual domain"
            );
            max_abs = max_abs.max(residual.abs());
        }
        (order[0], x[order[0]] - x[order[1]], max_abs)
    }
    fn encode(&self, out: &mut Vec<u8>, chosen: u32) {
        out.extend(self.u.map(|v| v as u8));
        for id in self.ids {
            out.extend(id.to_le_bytes());
        }
        out.extend(chosen.to_le_bytes());
    }
}
fn read_exactly(n: usize) -> ResultBox<Vec<u8>> {
    let mut data = Vec::new();
    std::io::stdin()
        .take((n + 1) as u64)
        .read_to_end(&mut data)?;
    if data.len() != n {
        return Err("wrong stdin byte count".into());
    }
    Ok(data)
}
fn generate(
    prompt: &[u32],
    m: &BonsaiGgufModel,
    weights: &[Packed],
    signs: [i32; K],
    capture: bool,
) -> ResultBox<(Trace, Vec<Candidates>)> {
    let mut features = Vec::new();
    let mut min_gap = i32::MAX;
    let mut changed = 0;
    let mut rescued = 0;
    let mut residual_counts = [0usize; 3];
    let mut min_slack = i32::MAX;
    let trace = run_head(
        prompt,
        m,
        N,
        1,
        weights,
        None,
        None,
        capture,
        Head::Local,
        |row, t| {
            let c = Candidates::extract(row)?;
            let (i, gap, max_abs) = c.choose(&signs);
            residual_counts[max_abs as usize] += 1;
            min_slack = min_slack.min(gap - 2 * max_abs);
            rescued += (gap <= 4) as usize;
            min_gap = min_gap.min(gap);
            if gap <= 2 * max_abs {
                return Err(
                    format!("insufficient margin of {gap} ticks at draw {t} (zero based)").into(),
                );
            }
            changed += (i != 0) as usize;
            let winner = c.ids[i];
            features.push(c);
            Ok(winner)
        },
    )?;
    eprintln!("minimum_margin_ticks={min_gap} nongreedy={changed} residual_counts={residual_counts:?} minimum_slack={min_slack} newly_admitted={rescued}");
    Ok((trace, features))
}

fn reconstruct(
    prompt: &[u32],
    m: &BonsaiGgufModel,
    weights: &[Packed],
    ids: &[u32],
    capture: bool,
) -> ResultBox<(Trace, Vec<Candidates>)> {
    let mut features = Vec::new();
    let trace = run_head(
        prompt,
        m,
        N,
        N,
        weights,
        None,
        Some(ids),
        capture,
        Head::Local,
        |row, t| {
            features.push(Candidates::extract(row)?);
            Ok(ids[t])
        },
    )?;
    Ok((trace, features))
}
pub(super) fn execute(
    m: &BonsaiGgufModel,
    n: usize,
    mode: &str,
    path: &Path,
    prompt: &[u32],
) -> ResultBox<()> {
    if n != N {
        return Err("adapter requires 64 draws".into());
    }
    let (weights, reference, ids) = if mode == "--adapter" || mode == "--produce" {
        let bytes = read_exactly(K)?;
        if bytes.iter().any(|b| *b > 1) {
            return Err("signs must be bytes 0 or 1".into());
        }
        let weights = pack(m);
        let a = generate(
            prompt,
            m,
            &weights,
            std::array::from_fn(|i| 2 * i32::from(bytes[i]) - 1),
            mode == "--adapter",
        )?;
        if mode == "--produce" {
            return save(path, &a.1, a.0.tokens);
        }
        let ids = a.0.tokens.clone();
        (weights, Some(a), ids)
    } else {
        let ids = read_exactly(4 * N)?
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect::<Vec<_>>();
        if ids.iter().any(|id| *id as usize >= m.lm_head.n) {
            return Err("invalid vocabulary ID".into());
        }
        (pack(m), None, ids)
    };
    let (trace, features) = reconstruct(prompt, m, &weights, &ids, reference.is_some())?;
    assert_eq!(features.len(), N);
    if let Some((a, serial)) = reference {
        assert!(serial == features);
        assert!(a.logits == trace.logits && a.layers == trace.layers);
        assert!(a.state.state_bit_eq(&trace.state, true));
        eprintln!(
            "matched_feature_rows={N} logits={} state_equal=true",
            trace.logits.len()
        );
    }
    save(path, &features, ids)
}

fn save(path: &Path, features: &[Candidates], ids: Vec<u32>) -> ResultBox<()> {
    let mut fixture = Vec::new();
    for (row, id) in features.iter().zip(ids) {
        row.encode(&mut fixture, id);
    }
    assert_eq!(fixture.len(), N * (K * 5 + 4));
    let mut output = File::create_new(path)?;
    output.write_all(&fixture)?;
    output.flush()?;
    eprintln!("feature_bytes={}", fixture.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_finite_ties_and_signed_rounding() {
        let mut scores = vec![-20.; 256];
        scores[..7].copy_from_slice(&[
            f32::NAN,
            -0.0,
            0.0,
            -0.0625,
            -5.3125,
            f32::INFINITY,
            f32::NEG_INFINITY,
        ]);
        let c = Candidates::extract(&scores).unwrap();
        assert_eq!(&c.ids[..5], &[1, 2, 3, 4, 7]);
        assert_eq!(&c.u[..5], &[127, 127, 126, -1, -128]);
        assert_eq!(c.ids[K - 1], 130);
        assert!(Candidates::extract(&scores[..128]).is_err());
        let mut bytes = Vec::new();
        c.encode(&mut bytes, 0x04030201);
        assert_eq!(bytes.len(), 644);
        assert_eq!(&bytes[..5], &[127, 127, 126, 255, 128]);
        assert_eq!(&bytes[640..], &[1, 2, 3, 4]);
    }

    #[test]
    fn exact_small_gap_and_tie() {
        // The six active entries at public v1 position 31. Saturated
        // negative entries cut off further dependence around the ring.
        let mut c = Candidates {
            u: [-128; K],
            ids: [0; K],
        };
        c.u[..6].copy_from_slice(&[127, 112, 99, 70, 42, 15]);
        let mut signs = [1; K];
        signs[1] = -1;
        assert_eq!(c.choose(&signs), (0, 4, 0));
        c.u = [127; K];
        let (_, gap, radius) = c.choose(&[1; K]);
        assert_eq!(gap, 0);
        assert!(gap <= 2 * radius);
    }
}
