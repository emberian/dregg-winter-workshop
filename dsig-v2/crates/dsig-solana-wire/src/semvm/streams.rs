// SPDX-License-Identifier: AGPL-3.0-or-later
//! The words that Lean's programs read of a proof: what its transcript absorbs, what it draws, and what one run hands another.
//!
//! A program reads three streams by offsets that Lean fixed (`PanZk.Zkvm.TransparentRun.Streams`): the first counts from a header of the length Lean wrote the
//! programs for, the second from the first block a duplex draws, seventeen words a block, and the third is written by nobody. A run states a value of the third
//! as `x + v = 0` for a value `x` it has, so [`streams`] takes from each run what it states and gives it to the ones after. The rows of the last proof
//! (`ssq-lastproof-emit`) are over these streams.

use super::*;

/// A value of a run whose exports are not all known.
#[derive(Clone, Copy)]
enum Known {
    Value(E),
    /// The value plus the export at a place.
    Plus(E, u32),
    Open,
}

/// The three streams of a proof that absorbs `absorbed` and draws `drawn`, in the order of `events`, for the programs `programs`. The proof's header has `header`
/// words, the last of them its root's four. `own` is the header Lean wrote the programs for, whose words are constants of them. It is of a proof opened with other
/// parameters, so the first stream begins with `own`, and has of this proof's header the statement's words that vary and the root: that a proof has the
/// header its opening should have is not something these streams can say. An export that no run states before it is used is an error; whether the runs accept the streams is for whoever runs them to find.
pub fn streams(programs: &[u8], own: &[u64], events: &[Event], header: usize, absorbed: &[u64], drawn: &[u64]) -> Made<[Vec<u64>; 3]> {
    let (steps, places) = emitted(programs)?;
    let start = steps[0].first as usize;
    let end = steps.iter().map(|s| s.last as usize).max().unwrap_or(start);

    if own.len() != start {
        return Err(format!("a header of {} words for programs that start at word {start}", own.len()));
    }
    // The two headers end alike, from the statement on.
    let mut first = own.to_vec();
    for at in places.iter().map(|p| p[0] as usize).chain(start - 4..start) {
        first[at] = *(header + at).checked_sub(start).and_then(|i| absorbed.get(i)).ok_or("a proof shorter than its header")?;
    }
    // The opening's words come after those of the programs.
    if absorbed.len() < header + end - start {
        return Err("a proof shorter than its programs".into());
    }
    first.extend(&absorbed[header..]);

    let (_, map) = turns(events);
    if map.len() != drawn.len() {
        return Err(format!("{} drawn words where the transcript draws {}", drawn.len(), map.len()));
    }
    let blocks = map.keys().last().map_or(0, |at| at / 17 + 1);
    let mut second = vec![0; 17 * blocks as usize];
    map.iter().for_each(|(at, i)| second[*at as usize] = drawn[*i as usize]);

    let third = stated_by(&steps, &places, &first, &second)?;
    Ok([first, second, third])
}

/// The third stream of a proof whose header is the one the programs `programs` were written for, `own`: it absorbs `absorbed` and its duplex exposes the
/// words `drawn`, seventeen a call that is drawn from. The header's words are `own`'s but for the statement's that vary and the root.
pub fn exports(programs: &[u8], own: &[u64], absorbed: &[u64], drawn: &[u64]) -> Made<Vec<u64>> {
    let (steps, places) = emitted(programs)?;
    let start = steps[0].first as usize;
    if own.len() != start {
        return Err(format!("a header of {} words for programs that start at word {start}", own.len()));
    }
    let varies = |at: usize| at + 4 >= start || places.iter().any(|p| p[0] as usize == at);
    let header = absorbed.get(..start).ok_or("a proof shorter than its header")?;
    if let Some(at) = (0..start).find(|at| header[*at] != own[*at] && !varies(*at)) {
        return Err(format!("word {at} of the header is not the one the programs were written for"));
    }
    stated_by(&steps, &places, absorbed, drawn)
}

/// The runs of `programs`, at least one, and of each word of the statement that varies its places in the header and in the wiring run and the export its bits
/// start at.
fn emitted(programs: &[u8]) -> Made<(Vec<Step>, Vec<[u32; 3]>)> {
    let mut r = Reader(programs);
    let steps = steps(&mut r)?;
    let places = (0..r.u32()?).map(|_| Ok([r.u32()?, r.u32()?, r.u32()?])).collect::<Made<Vec<_>>>()?;
    match (steps.is_empty(), r.0.is_empty()) {
        (false, true) => Ok((steps, places)),
        (true, _) => Err("no programs".into()),
        _ => Err("words after the programs".into()),
    }
}

/// The exports of `steps` on the words `first` and `second`.
fn stated_by(steps: &[Step], places: &[[u32; 3]], first: &[u64], second: &[u64]) -> Made<Vec<u64>> {
    let mut third: BTreeMap<u32, E> = BTreeMap::new();
    for &[_, word, bits] in places {
        let w = *first.get(word as usize).ok_or("the wiring is past the programs")?;
        third.extend((0..64).map(|b| (bits + EXPORT * b, [w >> b & 1, 0, 0])));
    }
    for (i, step) in steps.iter().enumerate() {
        // Each pass finds what the run states of values it has by then.
        while !stated(&step.ops, first, second, &mut third).map_err(|e| format!("run {i}: {e}"))? {}
    }
    let mut exports = vec![0; third.keys().last().map_or(0, |at| *at as usize + EXPORT as usize)];
    third.iter().for_each(|(at, x)| exports[*at as usize..][..LIMBS].copy_from_slice(x));
    Ok(exports)
}

/// Put in `exports` what `ops` state of them. Whether nothing the operations read is left open.
fn stated(ops: &[Op], absorbed: &[u64], drawn: &[u64], exports: &mut BTreeMap<u32, E>) -> Made<bool> {
    use Known::*;
    let (before, mut open) = (exports.len(), None);
    let mut v: Vec<Known> = Vec::with_capacity(ops.len());
    let given = |s: &[u64], at: u32| -> Made<Known> { Ok(Value(s.get(at as usize..at as usize + LIMBS).ok_or("a word past the streams")?.try_into().expect("three words"))) };
    for op in ops {
        let x = match op {
            Op::Input(0, at) => given(absorbed, *at)?,
            Op::Input(1, at) => given(drawn, *at)?,
            Op::Input(_, at) => exports.get(at).map_or_else(|| { open = Some(*at); Plus(ZERO, *at) }, |x| Value(*x)),
            Op::Const(c) => Value(*c),
            Op::Lin(c, terms) => terms.iter().fold(Value(*c), |sum, (x, k)| match (sum, v[*x as usize]) {
                (Value(s), Value(x)) => Value(add(&s, &mul(&x, k))),
                (Value(s), Plus(x, at)) if *k == ONE => Plus(add(&s, &x), at),
                (Plus(s, at), Value(x)) => Plus(add(&s, &mul(&x, k)), at),
                _ => Open,
            }),
            Op::Mul(a, b) => match (v[*a as usize], v[*b as usize]) {
                (Value(a), Value(b)) => Value(mul(&a, &b)),
                _ => Open,
            },
            Op::Zero(a) => {
                if let Plus(x, at) = v[*a as usize] {
                    exports.entry(at).or_insert(x);
                }
                continue;
            }
            Op::Word(..) => continue,
        };
        v.push(x);
    }
    match open {
        None => Ok(true),
        Some(at) if exports.len() == before => Err(format!("it reads the export at {at}, which nothing before states")),
        Some(_) => Ok(false),
    }
}
