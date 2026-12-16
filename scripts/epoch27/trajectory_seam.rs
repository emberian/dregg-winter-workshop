//! Do valid neighboring chunks use the same continuation? Compare two
//! genuine, equal-length prefix states with one word changed in the prompt.
//! Uses local states for the equality oracle. No serialized state is trusted.
//! The audit fixes all 65 boundary digests first, then enumerates every
//! possible one-layer challenge. Real attribution requires a pinned record.
use super::*;
type Error = Box<dyn std::error::Error>;
const ANSWER: [u32; 10] = [271, 248068, 198, 760, 1156, 369, 9859, 728, 310, 7276];

struct Window {
    ids: Vec<u32>,
    logits: Vec<u32>,
    layers: Vec<Vec<u32>>,
}
fn eval(
    m: &BonsaiGgufModel,
    w: &[Packed],
    s: &mut BonsaiModelState,
    inputs: &[u32],
    draws: usize,
) -> Result<Window, Error> {
    assert!(draws > 0 && draws <= inputs.len());
    let mut b = Backend {
        weights: w,
        calls: 0,
        hidden: m.embed(inputs)?,
        layers: vec![vec![]; 64],
        projection: Duration::ZERO,
    };
    let offset = s.pos;
    let (_, tail, ..) = forward_tokens_verifiable(
        m,
        &mut b,
        s,
        inputs,
        VerifiableTokenMode::ChunkBuf,
        false,
        Some(Q),
    )?;
    let end = (inputs.len() - 1) * 5120;
    let hidden = std::mem::take(&mut b.hidden);
    let mut scores = m.lm_head_rows(
        &mut b,
        &hidden[end - (draws - 1) * 5120..end],
        draws - 1,
        &m.output_norm,
        false,
        Some(Q),
    )?;
    scores.extend(tail);
    assert_eq!(
        (s.pos, b.calls, scores.len()),
        (offset + inputs.len(), 256, draws * m.lm_head.n)
    );
    let ids = scores.chunks_exact(m.lm_head.n).map(argmax_f32).collect();
    Ok(Window {
        ids,
        logits: scores.iter().map(|v| v.to_bits()).collect(),
        layers: b.layers,
    })
}

fn same(x: &[f32], words: &[u32]) -> bool {
    x.iter().map(|x| x.to_bits()).eq(words.iter().copied())
}
fn floats(words: &[u32]) -> Vec<f32> {
    words.iter().map(|&x| f32::from_bits(x)).collect()
}
fn backend<'a>(w: &'a [Packed], i: usize, x: &[f32]) -> Backend<'a> {
    Backend {
        weights: w,
        calls: 4 * i,
        hidden: x.to_vec(),
        layers: vec![vec![]; 64],
        projection: Duration::ZERO,
    }
}
// One challenge to a layer only. Rebuild its own cache using the supplied
// input stream, check the prefix output and return the predicted suffix.
// No trust in the supplied prefix's upstream layers is implied.
fn edge(
    m: &BonsaiGgufModel,
    w: &[Packed],
    i: usize,
    prefix: &[f32],
    out: &[u32],
    suffix: &[f32],
) -> Result<Vec<f32>, Error> {
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let mut l = BonsaiLayerReplay::new(m, i, cfg)?;
    let mut start = backend(w, i, prefix);
    let y = l.advance(&mut start, prefix)?;
    assert!(same(&y, out));
    let mut continuation = backend(w, i, suffix);
    let z = l.advance(&mut continuation, suffix)?;
    assert_eq!((start.calls, continuation.calls), (4 * i + 4, 4 * i + 4));
    Ok(z)
}
fn bad_rows(y: &[f32], z: &[u32]) -> usize {
    assert_eq!(y.len(), z.len());
    y.chunks_exact(5120)
        .zip(z.chunks_exact(5120))
        .filter(|(a, b)| !same(a, b))
        .count()
}

const CUT: usize = 4;
type Hash = [u8; 32];
fn digest(x: &[f32], y: &[f32]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("epoch27/trajectory/ordered-boundary/v1");
    for stream in [x, y] {
        h.update(&(stream.len() as u64).to_le_bytes());
        for row in stream.chunks(256) {
            let mut buf = [0; 1024];
            for (v, bytes) in row.iter().zip(buf.chunks_exact_mut(4)) {
                assert!(v.is_finite());
                bytes.copy_from_slice(&v.to_bits().to_le_bytes());
            }
            h.update(&buf[..4 * row.len()]);
        }
    }
    h.finalize().into()
}
struct Boundary {
    prefix: Vec<f32>,
    suffix: Vec<f32>,
}
impl Boundary {
    fn pin(&self) -> Hash {
        digest(&self.prefix, &self.suffix)
    }
}
fn audit(
    m: &BonsaiGgufModel,
    w: &[Packed],
    name: &str,
    input: &[u32],
    p: &Window,
    s: &Window,
) -> Result<Vec<usize>, Error> {
    // In this fixture the model, two-call schedule, job and prompt are
    // local constants. A verifier fixes the ordered answer and pin vector
    // in that context before it chooses a layer.
    let tokens: Vec<_> = p.ids.iter().chain(&s.ids).copied().collect();
    assert_eq!(
        (input.len(), p.ids.len(), s.ids.len()),
        (PROMPT.len() + CUT - 1, CUT, ANSWER.len() - CUT)
    );
    assert_eq!(&input[PROMPT.len()..], &tokens[..CUT - 1]);
    let mut openings = vec![Boundary {
        prefix: m.embed(input)?,
        suffix: m.embed(&tokens[CUT - 1..tokens.len() - 1])?,
    }];
    openings.extend(p.layers.iter().zip(&s.layers).map(|(x, y)| Boundary {
        prefix: floats(x),
        suffix: floats(y),
    }));
    assert_eq!(openings.len(), 65);
    let pins: Vec<_> = openings.iter().map(Boundary::pin).collect();
    assert_eq!(
        digest(
            &m.embed(input)?,
            &m.embed(&tokens[CUT - 1..tokens.len() - 1])?
        ),
        pins[0]
    );
    assert_eq!(openings[64].pin(), pins[64]);
    let last = &openings[64];
    let mut h = last.prefix[last.prefix.len() - CUT * 5120..].to_vec();
    h.extend_from_slice(&last.suffix);
    let scores = m.lm_head_rows(
        &mut backend(w, 0, &[]),
        &h,
        tokens.len(),
        &m.output_norm,
        false,
        Some(Q),
    )?;
    assert!(scores.chunks_exact(m.lm_head.n).map(argmax_f32).eq(tokens));
    let mut bad = vec![];
    let mut times = vec![];
    for i in 0..64 {
        let t = Instant::now();
        let x = &openings[i];
        assert_eq!(x.pin(), pins[i]);
        let mut l = BonsaiLayerReplay::new(
            m,
            i,
            BonsaiRunConfig {
                chunk_w: 8,
                ..Default::default()
            }
            .try_chunk_buf_config()?,
        )?;
        let prefix = l.advance(&mut backend(w, i, &x.prefix), &x.prefix)?;
        let suffix = l.advance(&mut backend(w, i, &x.suffix), &x.suffix)?;
        let mismatch = digest(&prefix, &suffix) != pins[i + 1];
        times.push(t.elapsed().as_secs_f64());
        // The verifier only needs the next digest. An experiment with
        // private access to both openings can also count different rows.
        assert!(same(&prefix, &p.layers[i]));
        let count = bad_rows(&suffix, &s.layers[i]);
        assert_eq!(mismatch, count != 0);
        bad.push(count);
    }
    println!("{name}_bad={bad:?}");
    println!("{name}_seconds={times:?}");
    Ok(bad)
}

pub(super) fn compare(m: &BonsaiGgufModel) -> Result<(), Error> {
    const L: usize = 37;
    let w = pack(m);
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
    .try_chunk_buf_config()?;
    let mut a = BonsaiModelState::new_for_model(m, cfg);
    let mut b = a.clone();
    let mut ia = PROMPT.to_vec();
    ia.extend_from_slice(&ANSWER[..CUT - 1]);
    let mut ib = ia.clone();
    ib[2] = 13159;
    let pa = eval(m, &w, &mut a, &ia, CUT)?;
    let pb = eval(m, &w, &mut b, &ib, CUT)?;
    assert_eq!(pa.ids, &ANSWER[..CUT]);
    assert_eq!(pb.ids, pa.ids);
    assert!(!a.state_bit_eq(&b, true) && a.pos == b.pos);
    println!(
        "prefix={:?} state_position={} states_equal=false",
        pa.ids, a.pos
    );
    let mut carried = b.clone();
    assert!(b.state_bit_eq(&carried, true));
    let suffix = &ANSWER[CUT - 1..ANSWER.len() - 1];
    let sa = eval(m, &w, &mut a, suffix, suffix.len())?;
    let sb = eval(m, &w, &mut b, suffix, suffix.len())?;
    let replay = eval(m, &w, &mut carried, suffix, suffix.len())?;
    assert_eq!(sa.ids, &ANSWER[CUT..]);
    assert_eq!(sb.ids, &[1156, 369, 9859, 728, 310, 328]);
    assert!(
        replay.ids == sb.ids
            && replay.logits == sb.logits
            && replay.layers == sb.layers
            && carried.state_bit_eq(&b, true)
    );
    let changed = sa
        .logits
        .iter()
        .zip(&sb.logits)
        .filter(|(a, b)| a != b)
        .count();
    println!(
        "suffix_A={:?} suffix_B={:?} changed_logits={changed} supplied_state_replay=true",
        sa.ids, sb.ids
    );
    let mut xp = m.embed(&ia)?;
    let mut other = m.embed(&ib)?;
    let mut partial = m.embed(suffix)?;
    let mut mixed_layers = vec![];
    let mut propagated = vec![];
    for i in 0..64 {
        // Only the cache of L from B. Every other layer runs with its
        // own A cache and the actual output of the preceding layer.
        let z = if i == L {
            edge(m, &w, i, &other, &pb.layers[i], &partial)?
        } else {
            edge(m, &w, i, &xp, &pa.layers[i], &partial)?
        };
        let bits: Vec<_> = z.iter().map(|a| a.to_bits()).collect();
        mixed_layers.push(bits);
        propagated.push(bad_rows(&z, &sa.layers[i]));
        partial = z;
        xp = floats(&pa.layers[i]);
        other = floats(&pb.layers[i]);
    }
    let logits = m.lm_head_rows(
        &mut backend(&w, 0, &[]),
        &partial,
        suffix.len(),
        &m.output_norm,
        false,
        Some(Q),
    )?;
    let ids: Vec<_> = logits.chunks_exact(m.lm_head.n).map(argmax_f32).collect();
    let changed = logits
        .iter()
        .zip(&sa.logits)
        .filter(|(a, b)| a.to_bits() != **b)
        .count();
    println!("propagated={propagated:?}");
    println!("partial_ids={ids:?} partial_logits_changed={changed}");
    assert_eq!(ids, sa.ids);
    let mixed = Window {
        ids,
        layers: mixed_layers,
        logits: logits.iter().map(|x| x.to_bits()).collect(),
    };
    let honest_a = audit(m, &w, "honest_a", &ia, &pa, &sa)?;
    let honest_b = audit(m, &w, "honest_b", &ib, &pb, &sb)?;
    let full_bad = audit(m, &w, "crossed", &ia, &pa, &sb)?;
    let partial_bad = audit(m, &w, "one", &ia, &pa, &mixed)?;
    assert!(honest_a.iter().chain(&honest_b).all(|&z| z == 0));
    for i in 0..64 {
        assert_eq!(full_bad[i], suffix.len());
        assert_eq!(partial_bad[i], usize::from(i == L) * suffix.len());
        assert_eq!(propagated[i], usize::from(i >= L) * suffix.len());
    }
    Ok(())
}
