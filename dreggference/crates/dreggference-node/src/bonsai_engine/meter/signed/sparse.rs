//! Audit one scheduled layer over an ordered stream of signed paid-model
//! steps. A spot result never advances a payment meter. The verifier owns
//! the schedule and the ordered receipts before asking for any openings.
use super::{draw_token, engine_err, open, replay, InferenceError, Receipt, Word, MLDSA44_PK_LEN};
use crate::bonsai_engine::{BonsaiGgufModel, BonsaiLayerReplay, BonsaiModelState};

/// One entry from the verifier's private bonsai-audit-plan output.
#[derive(Clone, Copy, Debug)]
pub struct Assignment {
    root: Word,
    layer: usize,
    extra: usize,
}

/// Parse private bonsai-audit-plan output in ranked order. Both indices
/// must be cyclic shifts by one pair of offsets. Return manifest order.
pub fn read_plan(text: &str, roots: &[Word; 64]) -> Result<[Assignment; 64], InferenceError> {
    let mut assigned = [None; 64];
    let mut offsets = None;
    let invalid = || engine_err("malformed Bonsai audit schedule");
    for (rank, line) in text.lines().enumerate() {
        let mut columns = line.split_whitespace();
        let number = |s: &str| s.parse::<usize>().ok();
        let index = columns.next().and_then(number).ok_or_else(invalid)?;
        let root = columns.next().ok_or_else(invalid)?;
        let layer = columns.next().and_then(number).ok_or_else(invalid)?;
        let extra = columns.next().and_then(number).ok_or_else(invalid)?;
        if rank >= 64
            || index >= 64
            || layer >= 64
            || extra >= 64
            || columns.next().is_some()
            || assigned[index].is_some()
            || root != blake3::Hash::from(roots[index]).to_hex().as_str()
        {
            return Err(invalid());
        }
        let (a, b) = *offsets.get_or_insert((layer, extra));
        if layer != (rank + a) % 64 || extra != (rank + b) % 64 {
            return Err(invalid());
        }
        assigned[index] = Some(Assignment {
            root: roots[index],
            layer,
            extra,
        });
    }
    if assigned.iter().any(Option::is_none) {
        return Err(invalid());
    }
    Ok(assigned.map(Option::unwrap))
}

impl Assignment {
    /// Escalations need no openings. Otherwise disclose this slot.
    pub fn requested_slot(&self) -> Option<usize> {
        (self.extra != 0).then_some(self.layer)
    }
}

/// Each step commits the ordered vector of leaf digests. Only the selected
/// input and the terminal activation need to be supplied as floats.
#[derive(Clone)]
pub struct Opening {
    pub leaves: Vec<Word>,
    pub input: Vec<f32>,
    pub terminal: Vec<f32>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Full,
    Spot(usize),
}

/// Freeze the entire signed stream, including its length and boundaries.
/// The manifest supplied to the Lean scheduler contains these roots in hex.
pub fn manifest_root(receipts: &[Vec<u8>]) -> Word {
    let mut h = blake3::Hasher::new_derive_key("dreggference/signed-prefix-audit/v1");
    h.update(&(receipts.len() as u64).to_le_bytes());
    for bytes in receipts {
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    }
    h.finalize().into()
}

/// Use the exact 64-slot schedule on 64-layer models. Smaller paid models
/// visit each layer at least once. Their marginal probabilities differ.
fn layer(model: &BonsaiGgufModel, slot: usize) -> Result<usize, InferenceError> {
    let count = model.layers.len();
    if !(1..=64).contains(&count) || slot >= 64 {
        return Err(engine_err("invalid layer count or assignment"));
    }
    Ok(slot % count)
}

fn check_prompt(model: &BonsaiGgufModel, prompt: &[u32]) -> Result<(), InferenceError> {
    if prompt.is_empty()
        || prompt
            .iter()
            .any(|&x| x as usize >= model.config.vocab_size)
    {
        return Err(engine_err("invalid audit prompt"));
    }
    Ok(())
}

/// Provider side. Regenerate one opening per draw, in the original pass
/// order. No cache or recurrent state is disclosed to the verifier.
pub fn disclose(
    model: &BonsaiGgufModel,
    prompt: &[u32],
    tokens: &[u32],
    slot: usize,
) -> Result<Vec<Opening>, InferenceError> {
    let i = layer(model, slot)?;
    check_prompt(model, prompt)?;
    let cfg = crate::paid_service::config();
    let mut state = BonsaiModelState::new_for_model(model, cfg.chunk_buf_config());
    let mut result = Vec::with_capacity(tokens.len());
    let mut input = prompt;
    for token in tokens {
        let mut q = Opening {
            leaves: Vec::with_capacity(model.layers.len() + 1),
            input: Vec::new(),
            terminal: Vec::new(),
        };
        replay::observed_forward(model, &mut state, input, |hash, row| {
            if q.leaves.len() == i {
                q.input.extend_from_slice(row);
            }
            if q.leaves.len() == model.layers.len() {
                q.terminal.extend_from_slice(row);
            }
            q.leaves.push(hash);
        })?;
        result.push(q);
        input = std::slice::from_ref(token);
    }
    Ok(result)
}

/// Check signatures and all challenge-dependent evidence against the
/// verifier's local weights, prompt, lease and draw nonces. The expected
/// length comes from the frozen request, independently of the provider.
#[allow(clippy::too_many_arguments)]
pub fn screen(
    model: &BonsaiGgufModel,
    prompt: &[u32],
    temperature: u32,
    lease: Word,
    draws: &[(Word, Word)],
    worker: &[u8; MLDSA44_PK_LEN],
    receipts: &[Vec<u8>],
    plan: Assignment,
    openings: &[Opening],
) -> Result<Verdict, InferenceError> {
    let i = layer(model, plan.layer)?;
    check_prompt(model, prompt)?;
    if plan.extra >= 64
        || receipts.is_empty()
        || receipts.len() != draws.len()
        || manifest_root(receipts) != plan.root
    {
        return Err(engine_err("wrong signed prefix or schedule"));
    }
    let pin = open::pin_of(model)?;
    if plan.extra == 0 {
        open::OpenRun {
            model,
            pin,
            prompt,
            temperature,
            lease,
        }
        .recompute(receipts, worker, |step| draws[step as usize])
        .map_err(|(_, err)| err)?;
        return Ok(Verdict::Full);
    }
    if openings.len() != receipts.len() {
        return Err(engine_err("missing prefix opening"));
    }

    let cfg = crate::paid_service::config();
    let mut selected = BonsaiLayerReplay::new(model, i, cfg.chunk_buf_config())?;
    let mut local = replay::LocalProjections::new(&cfg, None);
    let mut chain = open::chain_of(prompt);
    let mut input = prompt.to_vec();
    for ((bytes, q), &(client, server)) in receipts.iter().zip(openings).zip(draws) {
        let r = Receipt::open(bytes, worker)?;
        r.check(&pin, &chain, temperature, client, lease)?;
        if r.server_nonce != server || r.token as usize >= model.config.vocab_size {
            return Err(engine_err("wrong draw or out-of-range token"));
        }
        let n = model.layers.len();
        let width = input
            .len()
            .checked_mul(model.config.hidden_size)
            .ok_or_else(|| engine_err("audit shape overflow"))?;
        if q.leaves.len() != n + 1
            || width == 0
            || q.input.len() != width
            || q.terminal.len() != width
            || q.input.iter().chain(&q.terminal).any(|v| !v.is_finite())
        {
            return Err(engine_err("wrong prefix shape"));
        }
        let mut h = replay::step_hasher(n);
        for leaf in &q.leaves {
            h.update(leaf);
        }
        if h.finalize().as_bytes() != &r.boundaries
            || replay::leaf(0, &model.embed(&input)?) != q.leaves[0]
            || replay::leaf(i, &q.input) != q.leaves[i]
            || replay::leaf(n, &q.terminal) != q.leaves[n]
        {
            return Err(engine_err("wrong signed boundary opening"));
        }
        let out = selected.advance(&mut local, &q.input)?;
        if replay::leaf(i + 1, &out) != q.leaves[i + 1] {
            return Err(engine_err("scheduled layer mismatch"));
        }
        let mut head = replay::LocalProjections::new(&cfg, None);
        let (values, digest) = replay::readout(model, &mut head, &q.terminal)?;
        if digest != r.logits
            || draw_token(&pin, &chain, temperature, client, server, &values)? != r.token
        {
            return Err(engine_err("signed readout mismatch"));
        }
        chain.advance(r.step, r.token);
        input = vec![r.token];
    }
    Ok(Verdict::Spot(i))
}

#[test]
fn scheduled_signed_prefix_crosses_a_chunk_flush() {
    use crate::{bonsai_engine::fixtures::synth_bonsai_model, receipt_pq::ReceiptPqKey};
    let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let key = ReceiptPqKey::from_xi(&[21; 32]);
    let prompt = [1, 2, 3, 4, 5, 6, 7];
    assert_eq!(crate::paid_service::config().chunk_w, 8);
    let draws = [
        ([8; 32], [9; 32]),
        ([10; 32], [11; 32]),
        ([12; 32], [13; 32]),
    ];
    let run = open::OpenRun {
        model: &model,
        prompt: &prompt,
        pin: open::pin_of(&model).unwrap(),
        temperature: 65_536,
        lease: [6; 32],
    };
    let (tokens, signed) = run.issue(draws.len(), |i| draws[i as usize], &key).unwrap();
    let check = |bytes: &[Vec<u8>], slot: usize, extra: usize, q: &[Opening]| {
        screen(
            &model,
            &prompt,
            run.temperature,
            run.lease,
            &draws,
            key.pk(),
            bytes,
            Assignment {
                layer: slot,
                extra,
                root: manifest_root(bytes),
            },
            q,
        )
    };
    assert_eq!(check(&signed, 0, 0, &[]).unwrap(), Verdict::Full);
    for i in 0..model.layers.len() {
        let mut q = disclose(&model, &prompt, &tokens, i).unwrap();
        assert_eq!(check(&signed, i, 1, &q).unwrap(), Verdict::Spot(i));
        assert!(check(&signed, i, 1, &q[1..]).is_err());
        q[1].leaves.pop();
        assert!(check(&signed, i, 1, &q).is_err());
    }
    let mut q = disclose(&model, &prompt, &tokens, 0).unwrap();
    let mut broken = q.clone();
    broken[1].input[0] = f32::NAN;
    assert!(check(&signed, 0, 1, &broken)
        .unwrap_err()
        .to_string()
        .contains("wrong prefix shape"));
    let frozen = Assignment {
        root: manifest_root(&signed),
        layer: 0,
        extra: 1,
    };
    for edit in [
        (|r: &mut Receipt| r.plan[0] ^= 1) as fn(&mut Receipt),
        |r| r.chain[0] ^= 1,
        |r| r.logits[0] ^= 1,
        |r| r.token ^= 1,
    ] {
        let mut bad = signed.clone();
        bad[2] = super::changed(&signed[2], &key, edit);
        assert!(screen(
            &model,
            &prompt,
            run.temperature,
            run.lease,
            &draws,
            key.pk(),
            &bad,
            frozen,
            &q,
        )
        .unwrap_err()
        .to_string()
        .contains("wrong signed prefix or schedule"));
        assert!(check(&bad, 0, 1, &q).is_err());
        assert!(check(&bad, 0, 0, &[]).is_err());
    }
    // Mutate the signed successor itself. Matching the recomputed vector
    // root still cannot replace replay of the selected transition.
    q[2].leaves[1][0] ^= 1;
    let mut h = replay::step_hasher(model.layers.len());
    for leaf in &q[2].leaves {
        h.update(leaf);
    }
    let mut bad = signed.clone();
    bad[2] = super::changed(&signed[2], &key, |r| r.boundaries = h.finalize().into());
    assert!(check(&bad, 0, 1, &q)
        .unwrap_err()
        .to_string()
        .contains("scheduled layer"));
    assert!(check(&bad, 0, 0, &[]).is_err());
}

#[test]
fn private_schedule_binds_rank_and_request() {
    let roots = std::array::from_fn(|i| [i as u8; 32]);
    let mut lines: Vec<_> = (0..64)
        .map(|i| {
            let root = blake3::Hash::from(roots[63 - i]).to_hex();
            format!("{} {root} {} {}", 63 - i, (i + 11) % 64, (i + 1) % 64)
        })
        .collect();
    let plan = read_plan(&lines.join("\n"), &roots).unwrap();
    assert_eq!(plan[0].requested_slot(), None);
    assert_eq!(plan[63].requested_slot(), Some(11));
    assert!(read_plan(&lines[1..].join("\n"), &roots).is_err());
    let mut wrong = roots;
    wrong[18][0] ^= 1;
    assert!(read_plan(&lines.join("\n"), &wrong).is_err());
    lines.swap(5, 6);
    assert!(read_plan(&lines.join("\n"), &roots).is_err());
}

#[test]
#[ignore = "requires the registered bonsai-audit-plan executable"]
fn lean_schedule_screens_signed_streams() {
    use crate::{bonsai_engine::fixtures::synth_bonsai_model, receipt_pq::ReceiptPqKey};
    use std::{
        io::Write,
        process::{Command, Stdio},
    };

    let model = synth_bonsai_model(false, &mut 0x17E5_0001);
    let key = ReceiptPqKey::from_xi(&[42; 32]);
    let prompt = [4, 5, 6, 7, 1, 2, 3, 1, 2];
    let draws = [([1; 32], [2; 32]), ([3; 32], [4; 32]), ([5; 32], [6; 32])];
    let mut streams = Vec::new();
    for n in 0..64 {
        let run = open::OpenRun {
            model: &model,
            prompt: &prompt[..7 + n as usize % 3],
            pin: open::pin_of(&model).unwrap(),
            temperature: 65_536,
            lease: [n; 32],
        };
        let (tokens, receipts) = run.issue(draws.len(), |i| draws[i as usize], &key).unwrap();
        streams.push((run, tokens, receipts));
    }
    let roots: [Word; 64] = std::array::from_fn(|i| manifest_root(&streams[i].2));
    let mut child = Command::new(std::env::var_os("BONSAI_AUDIT_PLAN").expect("BONSAI_AUDIT_PLAN"))
        .arg("/dev/stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut manifest = child.stdin.take().unwrap();
    for root in roots {
        writeln!(manifest, "{}", blake3::Hash::from(root).to_hex()).unwrap();
    }
    drop(manifest);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let schedule = read_plan(std::str::from_utf8(&output.stdout).unwrap(), &roots).unwrap();
    let mut full = 0;
    for (assignment, (run, tokens, receipts)) in schedule.into_iter().zip(streams) {
        let openings = assignment
            .requested_slot()
            .map(|slot| disclose(&model, run.prompt, &tokens, slot).unwrap())
            .unwrap_or_default();
        let verdict = screen(
            &model,
            run.prompt,
            run.temperature,
            run.lease,
            &draws,
            key.pk(),
            &receipts,
            assignment,
            &openings,
        )
        .unwrap();
        full += usize::from(verdict == Verdict::Full);
        run.recompute(&receipts, key.pk(), |i| draws[i as usize])
            .unwrap();
    }
    assert_eq!(full, 1);
}
