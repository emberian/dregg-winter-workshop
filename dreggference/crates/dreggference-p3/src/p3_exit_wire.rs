//! Export the public artifacts of an independently verified native Exit1 proof.
#[cfg(not(target_arch = "wasm32"))]
use super::{Circuit, ORDINARY, Permutation, Request};
use super::{OUTER_BYTES, Verified, encode, salted};
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_symmetric::CryptographicHasher;
use p3_whir::QueryOpenings;
use std::sync::{Arc, Mutex};
#[cfg(not(target_arch = "wasm32"))]
use std::{fs, path::Path};

#[derive(Clone, Default)]
pub(super) struct Recorder(
    Arc<Mutex<Vec<u8>>>,
    // Externally fixed public coins for the measurements of the screen.
    #[cfg(test)] Arc<Mutex<Option<std::collections::VecDeque<Fixed>>>>,
);

/// One fixed hash answer. A grinding check's answer is given only to the
/// released packet's witness: the prover's search tries other candidates
/// first, and each of those gets the digest with its lowest bit set, which
/// the check refuses. The entry stays until a call for another message.
#[cfg(test)]
#[derive(Clone, Copy)]
pub(super) struct Fixed {
    pub digest: [u8; 32],
    pub witness: Option<[u8; 8]>,
    pub answered: bool,
}

impl Recorder {
    /// Every hash call so far: u32-LE length, message, digest.
    pub(super) fn recorded(&self) -> Vec<u8> {
        self.0.lock().map(|r| r.clone()).unwrap_or_default()
    }
    /// The digests of every hash call so far, in order.
    #[cfg(test)]
    pub(super) fn digests(&self) -> Vec<[u8; 32]> {
        let trace = self.recorded();
        let mut rest = &trace[..];
        let mut out = Vec::new();
        while !rest.is_empty() {
            let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
            out.push(rest[4 + n..36 + n].try_into().unwrap());
            rest = &rest[36 + n..];
        }
        out
    }
    /// The hash calls so far as fixed answers: a call whose message ends
    /// with one of `witnesses` (8 little-endian bytes) is a grinding check.
    #[cfg(test)]
    pub(super) fn fixed(&self, witnesses: &[u64]) -> Vec<Fixed> {
        let trace = self.recorded();
        let mut rest = &trace[..];
        let mut out = Vec::new();
        while !rest.is_empty() {
            let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
            let message = &rest[4..4 + n];
            let witness = witnesses
                .iter()
                .map(|w| w.to_le_bytes())
                .find(|w| n >= 40 && message.ends_with(w));
            out.push(Fixed {
                digest: rest[4 + n..36 + n].try_into().unwrap(),
                witness,
                answered: false,
            });
            rest = &rest[36 + n..];
        }
        out
    }
    /// Answer every later hash call from these fixed answers.
    #[cfg(test)]
    pub(super) fn fix(&self, tape: &[Fixed]) {
        *self.1.lock().unwrap() = Some(tape.iter().copied().collect());
    }
    /// Whether every fixed answer was drawn.
    #[cfg(test)]
    pub(super) fn drained(&self) -> bool {
        self.1
            .lock()
            .unwrap()
            .as_ref()
            .is_none_or(|t| t.is_empty() || (t.len() == 1 && t[0].answered))
    }
}

impl CryptographicHasher<u8, [u8; 32]> for Recorder {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, input: I) -> [u8; 32] {
        let preimage: Vec<_> = input.into_iter().collect();
        let digest = salted::digest::<2>(&preimage);
        #[cfg(test)]
        let digest = match self.1.lock().unwrap().as_mut() {
            Some(tape) => {
                if tape.front().is_some_and(|f| {
                    f.answered && !f.witness.is_some_and(|w| preimage.ends_with(&w))
                }) {
                    tape.pop_front();
                }
                let next = tape.front_mut().expect("fixed tape exhausted");
                match next.witness {
                    Some(w) if preimage.ends_with(&w) => {
                        next.answered = true;
                        next.digest
                    }
                    Some(_) => {
                        let mut refused = next.digest;
                        refused[31] |= 1;
                        refused
                    }
                    None => tape.pop_front().unwrap().digest,
                }
            }
            None => digest,
        };
        let mut output = self.0.lock().unwrap();
        output.extend_from_slice(&u32::try_from(preimage.len()).unwrap().to_le_bytes());
        output.extend_from_slice(&preimage);
        output.extend_from_slice(&digest);
        digest
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn write(dir: &Path, name: &str, data: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(dir.join(name), data).map_err(|error| format!("{name}: {error}"))
}

fn words(data: impl IntoIterator<Item = K>) -> Vec<u8> {
    data.into_iter()
        .flat_map(|word| word.to_bits().to_le_bytes())
        .collect()
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn plan(dir: &Path, permutation: &Permutation) -> Result<(), String> {
    let public: Request = std::array::from_fn(|i| 0xeeee_0000_0000_0000 + i as u64);
    let circuit = Circuit::build(permutation, &public, None);
    let ordinary: Vec<_> = circuit.gates[ORDINARY..]
        .iter()
        .map(|gate| {
            gate.each_ref().map(|side| {
                let terms: Vec<_> = side
                    .terms
                    .iter()
                    .map(|term| (term.word, term.tag, term.arg))
                    .collect();
                (side.constant, terms)
            })
        })
        .collect();
    let json = serde_json::to_vec(&ordinary).map_err(|error| error.to_string())?;
    write(dir, "plan.json", json)
}

pub(super) struct Frame {
    pub wire: Vec<u8>,
    pub body: Vec<u8>,
    pub trace: Vec<u8>,
}

/// The opening of one packet in EVM order: the 4,424-byte wire (root, the
/// 21-coordinate claim point, tensor rows, the first out-of-domain answer and
/// sumcheck, the second root, its out-of-domain answer, the grinding witness
/// of the first query phase and the second sumcheck, the final polynomial,
/// the grinding witness of the final query phase and the final sumcheck),
/// then the opened rows, their salts and the siblings. A grinding witness is
/// its 8 little-endian bytes, where the transcript absorbs it.
pub(super) struct Layout {
    pub wire: Vec<u8>,
    pub rows: Vec<u8>,
    pub salts: Vec<u8>,
    pub siblings: Vec<u8>,
}

pub(super) fn layout(root: &[u8], point: &[F], proof: &salted::Proof) -> Result<Layout, String> {
    let mut all_rows = Vec::new();
    let mut all_salts = Vec::new();
    let mut all_siblings = Vec::new();
    let mut wire = Vec::with_capacity(4424);
    wire.extend_from_slice(root);
    wire.extend(encode(point));

    let [entity] = proof.reduction.claims.as_slice() else {
        return Err("expected one tensor claim".into());
    };
    if entity.successor.is_some() || entity.tensor.rows().len() != 192 {
        return Err("unexpected tensor layout".into());
    }
    wire.extend(words(entity.tensor.rows().iter().copied()));
    let opening = &proof.opening;
    // (queries, row width, folds) per tree, then the six terminal variables.
    let (schedule, tail, wire_size): (&[(usize, usize, usize)], usize, usize) =
        (&[(23, 32, 5), (17, 16, 4)], 6, 4424);
    if opening.rounds.len() + 1 != schedule.len() {
        return Err("wrong number of commitment trees".into());
    }
    for (i, &(count, width, folds)) in schedule.iter().enumerate() {
        let round = i.checked_sub(1).map(|j| &opening.rounds[j]);
        let (ood, sumcheck) = if let Some(round) = round {
            let Some([root]) = round.commitment.as_ref().map(|cap| cap.roots()) else {
                return Err("unexpected cap layout".into());
            };
            wire.extend_from_slice(root);
            (&round.ood_answers, &round.sumcheck)
        } else {
            (&opening.initial_ood_answers, &opening.initial_sumcheck)
        };
        if ood.len() != 1
            || sumcheck.polynomial_evaluations.len() != folds
            || !sumcheck.pow_witnesses.is_empty()
        {
            return Err("unexpected opening round layout".into());
        }
        wire.extend(encode(ood));
        if let Some(j) = i.checked_sub(1) {
            wire.extend(opening.rounds[j].pow_witness.to_bits().to_le_bytes());
        }
        wire.extend(encode(sumcheck.polynomial_evaluations.as_flattened()));

        let query = if i == opening.rounds.len() {
            &opening.final_openings
        } else {
            &opening.rounds[i].openings
        };
        let (rows, (salts, siblings)) = match query {
            QueryOpenings::Base(b)
                if i == 0 && b.rows.len() == count && b.rows.iter().all(|r| r.len() == width) =>
            {
                (words(b.rows.iter().flatten().copied()), &b.proof)
            }
            QueryOpenings::Extension(b)
                if i > 0 && b.rows.len() == count && b.rows.iter().all(|r| r.len() == width) =>
            {
                (
                    b.rows.iter().flat_map(|row| encode(row)).collect(),
                    &b.proof,
                )
            }
            _ => return Err("unexpected opened row layout".into()),
        };
        if salts.len() != count
            || salts
                .iter()
                .any(|row| row.len() != 1 || row[0].len() != salted::SALT)
        {
            return Err("unexpected salt layout".into());
        }
        all_rows.extend(rows);
        all_salts.extend(words(salts.iter().flatten().flatten().copied()));
        all_siblings.extend_from_slice(siblings.sibling_hashes.as_flattened());
    }

    let poly = opening
        .final_poly
        .as_ref()
        .ok_or("missing final polynomial")?;
    let last = opening
        .final_sumcheck
        .as_ref()
        .ok_or("missing final sumcheck")?;
    if poly.as_slice().len() != 1 << tail
        || last.polynomial_evaluations.len() != tail
        || !last.pow_witnesses.is_empty()
    {
        return Err("unexpected final round layout".into());
    }
    wire.extend(encode(poly.as_slice()));
    wire.extend(opening.final_pow_witness.to_bits().to_le_bytes());
    wire.extend(encode(last.polynomial_evaluations.as_flattened()));
    if wire.len() != wire_size {
        return Err(format!("unexpected opening length {}", wire.len()));
    }
    Ok(Layout {
        wire,
        rows: all_rows,
        salts: all_salts,
        siblings: all_siblings,
    })
}

/// The field elements an opening sends and the rows it opens: the layout
/// without its two roots, the claim point, salts and siblings.
#[cfg(test)]
pub(super) fn algebra(point: &[F], proof: &salted::Proof) -> Result<Vec<u8>, String> {
    let l = layout(&[0; 32], point, proof)?;
    Ok([&l.wire[536..2336], &l.wire[2368..4424], &l.rows].concat())
}

pub(super) fn frame(
    packet: &[u8],
    verified: &Verified,
    recorder: Recorder,
) -> Result<Frame, String> {
    let Layout {
        wire,
        rows,
        salts,
        siblings,
    } = layout(&packet[..32], &verified.point, &verified.opening)?;
    let trace = recorder.0.lock().map_err(|_| "poisoned record")?.clone();
    let mut ring = encode(&[verified.value]);
    ring.extend_from_slice(&wire[32..2072]);
    let advice = super::p3_native_ring::exit_advice(&ring, &trace, |msg| {
        p3_keccak::Keccak256Hash.hash_slice(msg)
    })
    .ok_or("invalid exit ring advice")?;
    let body = [
        &packet[..OUTER_BYTES],
        &wire[536..],
        &advice,
        &rows,
        &salts,
        &siblings,
    ]
    .concat();
    Ok(Frame { wire, body, trace })
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn export(
    dir: &Path,
    packet: &[u8],
    verified: &Verified,
    recorder: Recorder,
) -> Result<(), String> {
    let result = frame(packet, verified, recorder)?;
    write(dir, "body.bin", result.body)?;
    write(dir, "wire.bin", result.wire)?;
    write(dir, "value.bin", encode(&[verified.value]))?;
    write(dir, "trace.bin", result.trace)
}
