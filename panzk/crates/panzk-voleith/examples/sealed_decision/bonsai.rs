//! Prove a 64-token sequence of private reranker choices. The verifier
//! reconstructs the public feature file from the registered public trunk,
//! fixed prompt and claimed IDs using trajectory_replay --features.
use super::*;
use std::fs;
use std::io::Write;

const T: usize = 64;
const RECORD: usize = N + 4 * N + 4;
const TAG_V1: &[u8] = b"syndropil/colmaxnorm7-10/chunk8/128-rank/127-24gap/eq-v1";
const MODEL: &[u8] = b"e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431";
const PROMPT: [u32; 7] = [72240, 279, 21388, 314, 7478, 10482, 13];

fn secret() -> Result<Release, String> {
    let mut data = Vec::new();
    std::io::stdin()
        .take(145)
        .read_to_end(&mut data)
        .map_err(|e| e.to_string())?;
    if data.len() != 144 || data[..128].iter().any(|&b| b > 1) {
        return Err("sign bytes and salt".into());
    }
    Ok(Release {
        weights: std::array::from_fn(|i| 2 * (data[i] as i8) - 1),
        salt: data[128..].try_into().unwrap(),
    })
}
fn hex(pin: &[u8]) -> String {
    pin.iter().map(|v| format!("{v:02x}")).collect()
}
fn read_pin(s: &str) -> Result<[u8; 32], String> {
    if s.len() != 64 || !s.is_ascii() {
        return Err("release length".into());
    }
    let mut p = [0; 32];
    for (i, a) in p.iter_mut().enumerate() {
        *a = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).map_err(|_| "release pin")?;
    }
    Ok(p)
}

fn circuit(width: usize) -> Circuit {
    let public = NSHA + N * 8 * width + JOB;
    let inputs = public + N * WIDTH * width;
    let (mut b, mut outputs, weights) = registration(inputs);
    let mut bad = outputs.pop().unwrap();
    for (p, n) in &weights {
        bad = b.or(&bad, &p.xor(n).xor(&Lin::one()));
    }
    for t in 0..width {
        let query: Vec<Word> = (0..N)
            .map(|i| {
                (0..8)
                    .map(|j| Lin::wire((NSHA + 8 * (t * N + i) + j) as u32))
                    .collect()
            })
            .collect();
        let (invalid, id) = layer(
            &mut b,
            Rule::Adaptive,
            &weights,
            &query,
            public + t * N * WIDTH,
            bad,
        );
        bad = invalid;
        outputs.extend(id);
    }
    outputs.insert(256, bad);
    Circuit::from_rows(inputs, b.rows, outputs).unwrap()
}

fn statements(
    data: &[u8],
    nonce: &[u8],
    pin: [u8; 32],
    width: usize,
) -> Result<Vec<Statement>, String> {
    if data.len() != T * RECORD || nonce.len() != 32 {
        return Err("trajectory or nonce size".into());
    }
    let mut context = TAG_V1.to_vec();
    context.extend_from_slice(MODEL);
    for id in PROMPT {
        context.extend(id.to_le_bytes());
    }
    context.extend(pin);
    context.extend(nonce);
    context.extend([T as u8, width as u8]);
    context.extend_from_slice(data);
    let root = hash(&context);
    let mut out = vec![];
    for (index, chunk) in data.chunks_exact(width * RECORD).enumerate() {
        let mut query = Vec::new();
        let mut tokens = Vec::new();
        for row in chunk.chunks_exact(RECORD) {
            query.extend_from_slice(&row[..N]);
            let mut ids: Vec<_> = row[N..]
                .chunks_exact(4)
                .map(|p| u32::from_le_bytes(p.try_into().unwrap()))
                .collect();
            let chosen = ids.pop().unwrap();
            let rank = ids
                .iter()
                .position(|&x| x == chosen)
                .ok_or("ID outside shortlist")?;
            ids.sort_unstable();
            if ids[N - 1] >= 248320 || ids.windows(2).any(|w| w[0] == w[1]) {
                return Err("invalid shortlist".into());
            }
            tokens.push(rank as u8);
        }
        let mut job = root.to_vec();
        job.push(index as u8);
        out.push(Statement {
            pin,
            requests: vec![Request {
                query,
                tokens,
                job: hash(&job),
            }],
        });
    }
    Ok(out)
}

fn bound<'a>(g: &'a Circuit, s: &Statement) -> Instance<'a> {
    let req = &s.requests[0];
    let answers = req
        .tokens
        .iter()
        .flat_map(|&v| bits(&[v]).into_iter().take(7))
        .collect();
    pinned_instance(g, &s.pin, |block| s.inputs(block), answers)
}
fn issue(g: &Circuit, s: &Statement, r: &Release) -> Result<(Vec<u8>, i32), String> {
    let req = &s.requests[0];
    let mut input = s.inputs(&pad(&r.message())[0]);
    let mut margin = i32::MAX;
    for (q, &expected) in req.query.chunks_exact(N).zip(&req.tokens) {
        let y = solve(r, q, K);
        let (id, m) = decision(&y);
        let mut radius = 0;
        for (x, gx) in y.iter().zip(eval(r, q, &y)) {
            let residual = 2 * x - gx;
            if !(-2..=1).contains(&residual) {
                return Err("residual out of range".into());
            }
            radius = radius.max(residual.abs());
        }
        if id != expected || m <= 2 * radius {
            return Err("decision missing or ambiguous".into());
        }
        margin = margin.min(m);
        for v in y {
            assert!((0..1 << WIDTH).contains(&v));
            input.extend(bits(&v.to_le_bytes()).into_iter().take(WIDTH));
        }
    }
    let w = g.eval(&input);
    let inst = bound(g, s);
    assert!(inst.claims.iter().all(|(f, b)| f.eval(&w) == *b));
    Ok((Slab::from_instance(inst).issue(s, &w), margin))
}

fn verify_set(g: &Circuit, statements: &[Statement], mut wire: &[u8]) -> Option<()> {
    for s in statements {
        let (len, tail) = wire.split_at_checked(4)?;
        let (part, rest) =
            tail.split_at_checked(u32::from_le_bytes(len.try_into().ok()?) as usize)?;
        Slab::from_instance(bound(g, s)).check(s, part)?;
        wire = rest;
    }
    wire.is_empty().then_some(())
}

pub(crate) fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(2).collect();
    if args == ["register"] {
        println!("{}", hex(&secret()?.digest()));
        return Ok(());
    }
    let [mode, w, features, job, release, file] = args.as_slice() else {
        return Err("expected register or (issue|verify) WIDTH FEATURES NONCE PIN RECEIPT".into());
    };
    let width = w.parse::<usize>().map_err(|_| "width")?;
    if ![1, 8, 64].contains(&width) {
        return Err("width".into());
    }
    let pin = read_pin(release)?;
    let rows = fs::read(features).map_err(|e| e.to_string())?;
    let nonce = fs::read(job).map_err(|e| e.to_string())?;
    let s = statements(&rows, &nonce, pin, width)?;
    let start = Instant::now();
    let g = circuit(width);
    let layout_time = start.elapsed().as_secs_f64();
    let t = Instant::now();
    let size = match mode.as_str() {
        "issue" => {
            let r = secret()?;
            if r.digest() != pin {
                return Err("wrong release".into());
            }
            let mut wire = vec![];
            for group in &s {
                let (part, _) = issue(&g, group, &r)?;
                wire.extend(u32::try_from(part.len()).unwrap().to_le_bytes());
                wire.extend(part);
            }
            let mut out = fs::File::create_new(file).map_err(|e| e.to_string())?;
            out.write_all(&wire).map_err(|e| e.to_string())?;
            wire.len()
        }
        "verify" => {
            let wire = fs::read(file).map_err(|e| e.to_string())?;
            verify_set(&g, &s, &wire).ok_or("invalid proof")?;
            wire.len()
        }
        _ => return Err("mode".into()),
    };
    println!(
        "mode={mode} width={width} groups={} rows_per_group={} bytes={size} graph_s={layout_time:.6} work_s={:.6}",
        s.len(),
        g.rows().len(),
        t.elapsed().as_secs_f64()
    );
    Ok(())
}

#[test]
fn three_ticks_is_enough_for_radius_one() {
    // The circuit input is one 128-byte query. These twelve coordinates
    // make a strict gap of 3 ticks. The remaining inputs force zero.
    let mut query = [128u8; N];
    query[..12].copy_from_slice(&[11, 17, 30, 8, 26, 0, 15, 7, 3, 11, 28, 23]);
    let mut weights = [-1; N];
    for j in [3, 5, 11] {
        weights[j] = 1;
    }
    let release = Release {
        weights,
        salt: random(),
    };
    let y = solve(&release, &query, K);
    let r = eval(&release, &query, &y);
    assert_eq!(
        y.iter().zip(r).map(|(&v, gx)| (2 * v - gx).abs()).max(),
        Some(1)
    );
    assert_eq!(decision(&y), (4, 3));
    assert_eq!(exact_decision(&release, &query), Some(4));
    let good = claim(&release, &query, 4);
    let adaptive = circuit(1);
    let fixed = graph(Rule::Residual);
    let w = witness(&adaptive, &release, &good, &y);
    assert!(satisfied(&adaptive, &good, &w));
    assert!(!satisfied(
        &fixed,
        &good,
        &witness(&fixed, &release, &good, &y)
    ));
    // Hold the graph, assignment, pin, query and job unchanged. Only
    // replace the expected rank in the public claim with the runner-up.
    let mut wrong = good.clone();
    wrong.requests[0].tokens[0] = 11;
    assert!(!satisfied(&adaptive, &wrong, &w));
    let wire = Slab::from_instance(bound(&adaptive, &good)).issue(&good, &w);
    assert!(check(&adaptive, &good, &wire));
    assert!(!check(&adaptive, &wrong, &wire));
}
