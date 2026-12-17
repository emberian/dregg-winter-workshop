//! Standalone PCS for the caller's 2^23-bit witness, packed LSB first into
//! consecutive Poly64 values. The caller supplies the evaluation point in
//! natural order, most significant coordinate first. There is no masking here.
//! A commitment to private witness bits requires separate hiding analysis.
use p3_binary_field::{BinaryChallenger, Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{
    BitCommitment, CommitmentParams, WeightedClaim, WeightedOpening, preset::keccak64,
};
use p3_challenger::HashChallenger;
#[cfg(not(p3_salted))]
use p3_keccak::Keccak256Hash;
use p3_multilinear_util::point::Point;
#[cfg(not(p3_salted))]
use p3_sumcheck::ring_switch::bits::{BitRingSwitch, BitRingSwitchClaims};
use p3_symmetric::CryptographicHasher;
use p3_whir::QueryOpenings;
use std::sync::{Arc, Mutex};

pub const WORDS: usize = 1 << 17;
pub const VARIABLES: usize = 23;
type C = BinaryChallenger<K, HashChallenger<u8, Record, 32>>;
#[cfg(p3_salted)]
use super::salted::{Data, Proof, Tree as Backend};
#[cfg(not(p3_salted))]
use keccak64::{Mmcs as Backend, OpeningProof as Proof, ProverData as Data};
type Pcs = BitCommitment<K, F, Backend, C>;
type Outcome<T> = Result<T, String>;
fn err(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

#[derive(Clone, Default)]
struct Record(
    Arc<Mutex<Vec<u8>>>,
    // Externally fixed public coins for the fixed-tape test below.
    #[cfg(test)] Arc<Mutex<Option<std::collections::VecDeque<[u8; 32]>>>>,
);
impl CryptographicHasher<u8, [u8; 32]> for Record {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, i: I) -> [u8; 32] {
        let msg: Vec<_> = i.into_iter().collect();
        #[cfg(not(p3_salted))]
        let digest = Keccak256Hash.hash_slice(&msg);
        #[cfg(p3_salted)]
        let digest = super::salted::digest::<2>(&msg);
        #[cfg(test)]
        let digest = match self.1.lock().unwrap().as_mut() {
            Some(tape) => tape.pop_front().expect("fixed tape exhausted"),
            None => digest,
        };
        let mut out = self.0.lock().unwrap();
        out.extend_from_slice(&(msg.len() as u32).to_le_bytes());
        out.extend_from_slice(&msg);
        out.extend_from_slice(&digest);
        digest
    }
}

pub struct Tree {
    pub root: [u8; 32],
    pub rows: Vec<u8>,
    #[cfg(p3_salted)]
    pub salts: Vec<u8>,
    pub siblings: Vec<u8>,
}
pub struct Opening {
    #[cfg(not(workshop_p3))]
    pub proof: Vec<u8>,
    #[cfg(not(workshop_p3))]
    pub json: Vec<u8>,
    pub trace: Vec<u8>,
    /// Root, 23 coordinates, 192 Poly64 tensor rows, three OOD answers,
    /// two intermediate roots, sumchecks and final polynomial in EVM order.
    pub wire: Vec<u8>,
    pub trees: [Tree; 3],
}

pub struct Committed {
    pcs: Pcs,
    rate: usize,
    root: [u8; 32],
    data: Data,
    context: Vec<u8>,
    challenger: C,
    record: Record,
}

fn instance(rate: usize, #[cfg(p3_salted)] seed: [u8; 32]) -> Outcome<Pcs> {
    if !matches!(rate, 5 | 8) {
        return Err("expected log inverse rate 5 or 8".into());
    }
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: rate,
        first_folding: 4,
        first_reduction: 2,
        folding: 4,
        commitment_ood: true,
    };
    #[cfg(p3_salted)]
    return Pcs::new(VARIABLES, &params, 1, super::salted::factory(seed)).map_err(err);
    #[cfg(not(p3_salted))]
    Pcs::new(VARIABLES, &params, 1, |cap| {
        keccak64::Mmcs::new(
            keccak64::Hash::new(Keccak256Hash),
            keccak64::Compress::new(Keccak256Hash),
            cap,
        )
    })
    .map_err(err)
}

fn claim(point: &[F], value: F) -> Outcome<WeightedClaim<F>> {
    if point.len() != VARIABLES {
        return Err("expected 23 coordinates".into());
    }
    Ok(WeightedClaim {
        opening: WeightedOpening::at_point(&Point::new(point.to_vec()), 6),
        value,
    })
}

fn cap(root: [u8; 32]) -> Outcome<keccak64::Commitment> {
    let mut bytes = [1; 33];
    bytes[1..].copy_from_slice(&root);
    postcard::from_bytes(&bytes).map_err(err)
}

fn decode(bytes: &[u8]) -> Outcome<Proof> {
    let (proof, rest) = postcard::take_from_bytes(bytes).map_err(err)?;
    if !rest.is_empty() || postcard::to_allocvec(&proof).map_err(err)? != bytes {
        return Err("non-canonical opening".into());
    }
    Ok(proof)
}

/// The caller binds the root and statement *before* its own gate/wiring rounds.
pub fn commit(
    words: &[u64],
    rate: usize,
    #[cfg(p3_salted)] seed: [u8; 32],
    #[cfg(p3_salted)] context: Vec<u8>,
) -> Outcome<Committed> {
    if words.len() != WORDS {
        return Err("expected 131072 Poly64 words".into());
    }
    #[cfg(not(p3_salted))]
    let context = Vec::new();
    let pcs = instance(
        rate,
        #[cfg(p3_salted)]
        seed,
    )?;
    let record = Record::default();
    let mut challenger = C::from_hasher(context.clone(), record.clone());
    let (cap, data) = pcs.commit(words.to_vec(), &mut challenger).map_err(err)?;
    let &[root] = cap.roots() else {
        return Err("unexpected Merkle cap".into());
    };
    Ok(Committed {
        pcs,
        rate,
        context,
        root,
        data,
        challenger,
        record,
    })
}

pub fn fields(a: &[F]) -> Vec<u8> {
    a.iter()
        .flat_map(|x| x.coefficients())
        .flat_map(|k| k.to_bits().to_le_bytes())
        .collect()
}

fn transcribe(
    root: [u8; 32],
    point: &[F],
    p: &Proof,
    rate: usize,
) -> Outcome<(Vec<u8>, [Tree; 3])> {
    let mut wire = Vec::with_capacity(3840);
    wire.extend(root);
    wire.extend(fields(point));
    let [entity] = p.reduction.claims.as_slice() else {
        return Err("claim count".into());
    };
    if entity.successor.is_some() || entity.tensor.rows().len() != 192 {
        return Err("tensor shape".into());
    }
    for k in entity.tensor.rows() {
        wire.extend(k.to_bits().to_le_bytes());
    }
    let o = &p.opening;
    let mut trees = Vec::new();
    if o.rounds.len() != 2 {
        return Err("WHIR rounds".into());
    }
    let counts = if rate == 5 {
        [43, 31, 22]
    } else {
        [27, 22, 17]
    };
    let mut previous = root;
    for (i, count) in counts.into_iter().enumerate() {
        let (ood, sc) = if i == 0 {
            (&o.initial_ood_answers, &o.initial_sumcheck)
        } else {
            let r = &o.rounds[i - 1];
            let &[next] = r.commitment.as_ref().ok_or("missing cap")?.roots() else {
                return Err("cap".into());
            };
            previous = next;
            wire.extend(next);
            (&r.ood_answers, &r.sumcheck)
        };
        if ood.len() != 1 || sc.polynomial_evaluations.len() != 4 || !sc.pow_witnesses.is_empty() {
            return Err("fold shape".into());
        }
        wire.extend(fields(ood));
        wire.extend(fields(sc.polynomial_evaluations.as_flattened()));
        let query = if i == 2 {
            &o.final_openings
        } else {
            &o.rounds[i].openings
        };
        let shape = |sizes: &[usize]| sizes.len() == count && sizes.iter().all(|&n| n == 16);
        let (rows, path) = match query {
            QueryOpenings::Base(b)
                if i == 0 && shape(&b.rows.iter().map(Vec::len).collect::<Vec<_>>()) =>
            {
                (
                    b.rows
                        .iter()
                        .flatten()
                        .flat_map(|k| k.to_bits().to_le_bytes())
                        .collect(),
                    &b.proof,
                )
            }
            QueryOpenings::Extension(b)
                if i > 0 && shape(&b.rows.iter().map(Vec::len).collect::<Vec<_>>()) =>
            {
                (b.rows.iter().flat_map(|a| fields(a)).collect(), &b.proof)
            }
            _ => return Err("wrong opening alphabet".into()),
        };
        #[cfg(p3_salted)]
        let (salts, path) = path;
        #[cfg(p3_salted)]
        if salts.len() != count
            || salts
                .iter()
                .any(|row| row.len() != 1 || row[0].len() != super::salted::SALT)
        {
            return Err("salt width".into());
        }
        let siblings = &path.sibling_hashes;
        trees.push(Tree {
            #[cfg(p3_salted)]
            salts: salts
                .iter()
                .flatten()
                .flatten()
                .flat_map(|x| x.to_bits().to_le_bytes())
                .collect(),
            root: previous,
            rows,
            siblings: siblings.as_flattened().to_vec(),
        });
    }
    let poly = o.final_poly.as_ref().ok_or("missing final polynomial")?;
    let sc = o.final_sumcheck.as_ref().ok_or("missing final sumcheck")?;
    if poly.as_slice().len() != 32
        || sc.polynomial_evaluations.len() != 5
        || !sc.pow_witnesses.is_empty()
    {
        return Err("final shape".into());
    }
    wire.extend(fields(poly.as_slice()));
    wire.extend(fields(sc.polynomial_evaluations.as_flattened()));
    if wire.len() != 3840 {
        return Err("wrong wire length".into());
    }
    Ok((wire, trees.try_into().map_err(|_| "tree count")?))
}

impl Committed {
    pub fn root(&self) -> [u8; 32] {
        self.root
    }
    pub fn open(mut self, point: &[F], value: F) -> Outcome<Opening> {
        let claim = claim(point, value)?;
        let opening = self
            .pcs
            .open(
                self.data,
                std::slice::from_ref(&claim),
                &[],
                &mut self.challenger,
            )
            .map_err(err)?;
        let proof = postcard::to_allocvec(&opening).map_err(err)?;
        let decoded = decode(&proof)?;
        let trace = checked(&self.pcs, self.root, claim, &decoded, self.context)?;
        if trace != *self.record.0.lock().unwrap() {
            return Err("different verifier transcript".into());
        }
        let (wire, trees) = transcribe(self.root, point, &decoded, self.rate)?;
        Ok(Opening {
            #[cfg(not(workshop_p3))]
            proof,
            #[cfg(not(workshop_p3))]
            json: serde_json::to_vec(&decoded).map_err(err)?,
            trace,
            wire,
            trees,
        })
    }
}

fn checked(
    pcs: &Pcs,
    root: [u8; 32],
    claim: WeightedClaim<F>,
    proof: &Proof,
    context: Vec<u8>,
) -> Outcome<Vec<u8>> {
    let root = cap(root)?;
    let transcript = Record::default();
    let mut ch = C::from_hasher(context, transcript.clone());
    pcs.observe(&root, &mut ch);
    pcs.verify(&root, &[claim], proof, &mut ch).map_err(err)?;
    let trace = transcript.0.lock().unwrap().clone();
    Ok(trace)
}

#[cfg(not(p3_salted))]
pub fn verify(root: [u8; 32], rate: usize, point: &[F], value: F, proof: &[u8]) -> Outcome<()> {
    checked(
        &instance(rate)?,
        root,
        claim(point, value)?,
        &decode(proof)?,
        Vec::new(),
    )?;
    Ok(())
}

/// Reference for the EVM deferred check only. Supply the 17 folding
/// challenges in transcript order. The layout itself binds suffix first.
#[cfg(not(p3_salted))]
pub fn ring_reference(
    root: [u8; 32],
    rate: usize,
    point: &[F],
    value: F,
    proof: &[u8],
    folds: &[F],
) -> Outcome<[F; 2]> {
    if folds.len() != 17 {
        return Err("expected 17 folds".into());
    }
    let mut ch = C::from_hasher(Vec::new(), Record::default());
    instance(rate)?.observe(&cap(root)?, &mut ch);
    let claim = claim(point, value)?;
    let reduction =
        BitRingSwitch::with_low_weights(&claim.opening.high, &claim.opening.low_weights)
            .map_err(err)?;
    let batch = BitRingSwitchClaims::new(vec![reduction]).map_err(err)?;
    let closing = batch
        .verify_deferred(&decode(proof)?.reduction, &[value], &mut ch)
        .map_err(err)?;
    let fold = Point::new(folds.iter().copied().rev().collect());
    Ok([
        closing.claimed_sum(),
        closing.weight_at(&fold).map_err(err)?,
    ])
}

#[cfg(workshop_p3)]
pub(super) fn verify_transfer(
    root: [u8; 32],
    point: &[F],
    value: F,
    proof: &Proof,
    context: Vec<u8>,
) -> Outcome<()> {
    // The seed is only consulted by the prover's commit operation.
    checked(
        &instance(super::RATE, [0; 32])?,
        root,
        claim(point, value)?,
        proof,
        context,
    )?;
    Ok(())
}

// The digests recorded after the first `skip`, in the order drawn.
#[cfg(test)]
pub(super) fn coins(trace: &[u8], skip: usize) -> Vec<[u8; 32]> {
    let mut out = Vec::new();
    let mut rest = trace;
    while !rest.is_empty() {
        let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        out.push(rest[4 + n..36 + n].try_into().unwrap());
        rest = &rest[36 + n..];
    }
    out.split_off(skip)
}

#[cfg(test)]
impl Committed {
    /// Number of public digests drawn so far.
    pub(super) fn drawn(&self) -> usize {
        coins(&self.record.0.lock().unwrap(), 0).len()
    }
    /// Replace every later public coin of this opening by the given digests.
    pub(super) fn fix_tape(&self, tape: &[[u8; 32]]) {
        *self.record.1.lock().unwrap() = Some(tape.iter().copied().collect());
    }
    /// The opening messages and rows with no self-verification. Under an
    /// externally fixed tape the packet is not a valid Fiat-Shamir proof.
    pub(super) fn open_fixed(mut self, point: &[F], value: F) -> Outcome<(Vec<u8>, [Tree; 3])> {
        let claim = claim(point, value)?;
        let opening = self
            .pcs
            .open(
                self.data,
                std::slice::from_ref(&claim),
                &[],
                &mut self.challenger,
            )
            .map_err(err)?;
        if self
            .record
            .1
            .lock()
            .unwrap()
            .as_ref()
            .is_some_and(|t| !t.is_empty())
        {
            return Err("unused fixed coins".into());
        }
        transcribe(self.root, point, &opening, self.rate)
    }
}

#[cfg(all(test, workshop_p3, p3_salted, p3_rate8))]
mod tests {
    use super::*;

    const O: F = F::new([K::new(0); 3]);
    fn eq(point: &[F]) -> Vec<F> {
        let mut v = vec![F::new([K::new(1), K::new(0), K::new(0)])];
        for &t in point {
            for j in 0..v.len() {
                let d = v[j] * t;
                v[j] += d;
                v.push(d);
            }
        }
        v
    }
    // Bit-table reading at a point given least significant coordinate first.
    fn read(table: &[u64], point: &[F]) -> F {
        let lo = eq(&point[..6]);
        table.iter().zip(eq(&point[6..])).fold(O, |s, (&word, h)| {
            let bits = (0..64)
                .filter(|b| word >> b & 1 == 1)
                .fold(O, |z, b| z + lo[b]);
            s + h * bits
        })
    }
    fn samples(seed: u64) -> impl FnMut() -> u64 {
        let mut s = seed;
        move || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        }
    }
    fn xor(parts: [&[u8]; 4]) -> Vec<u8> {
        (0..parts[0].len())
            .map(|i| parts.iter().fold(0, |x, p| x ^ p[i]))
            .collect()
    }

    /// At externally fixed public coins, every field element the stock
    /// Plonky3 opening sends and every row it opens is an XOR-affine function
    /// of the committed table. The fixed-tape distribution theorems take this
    /// as a hypothesis on their measurement maps. The three hash roots in the
    /// wire are excluded: they are not algebraic.
    #[test]
    fn fixed_tape_opening_is_affine_in_the_table() {
        let mut next = samples(0x9e3779b97f4a7c15);
        let a: Vec<u64> = (0..WORDS).map(|_| next()).collect();
        let b: Vec<u64> = (0..WORDS).map(|_| next()).collect();
        let both: Vec<u64> = a.iter().zip(&b).map(|(x, y)| x ^ y).collect();
        let zero = vec![0u64; WORDS];
        let low: Vec<F> = (0..VARIABLES)
            .map(|_| F::new([(); 3].map(|_| K::new(next()))))
            .collect();
        let high: Vec<F> = low.iter().rev().copied().collect();
        let context = b"fixed tape".to_vec();
        let commit = |table: &[u64], salt: u8| {
            commit(table, super::super::RATE, [salt; 32], context.clone()).unwrap()
        };
        // One honest run supplies the tape. It verifies under real hashing.
        let honest = commit(&a, 1);
        let before = honest.drawn();
        let first = honest.open(&high, read(&a, &low)).unwrap();
        let tape = coins(&first.trace, before);
        let fixed = |table: &[u64], salt: u8| {
            let c = commit(table, salt);
            c.fix_tape(&tape);
            c.open_fixed(&high, read(table, &low)).unwrap()
        };
        let runs = [fixed(&a, 2), fixed(&b, 3), fixed(&both, 4), fixed(&zero, 5)];
        // Poly64 scalars pass through as well, so the linear part is a
        // Poly64-linear map and a proper subspace has density at most 2^-64.
        let c = K::new(next() | 1);
        let scaled: Vec<u64> = a.iter().map(|&x| (K::new(x) * c).to_bits()).collect();
        let times = fixed(&scaled, 6);
        let word = |x: &[u8]| K::from_le_bytes(x.try_into().unwrap());
        // A Poly192 is three Poly64 limbs and a Poly64 scalar acts on each.
        let scales = |plain: &[u8], scaled: &[u8], origin: &[u8]| {
            let limbs = plain.chunks_exact(8).zip(scaled.chunks_exact(8));
            limbs
                .zip(origin.chunks_exact(8))
                .all(|((x, y), z)| word(y) + word(z) == c * (word(x) + word(z)))
        };
        for at in [584..2336, 2368..2584, 2616..3840] {
            let part = |run: &(Vec<u8>, [Tree; 3])| run.0[at.clone()].to_vec();
            assert!(scales(&part(&runs[0]), &part(&times), &part(&runs[3])));
        }
        for tree in 0..3 {
            let rows = |run: &(Vec<u8>, [Tree; 3])| run.1[tree].rows.clone();
            assert!(scales(&rows(&runs[0]), &rows(&times), &rows(&runs[3])));
        }
        // The honest wire is reproduced from the same table under its own tape.
        for at in [32..2336, 2368..2584, 2616..3840] {
            assert_eq!(runs[0].0[at.clone()], first.wire[at]);
        }
        let mut fields = 0;
        for at in [584..2336, 2368..2584, 2616..3840] {
            let sum = xor([0, 1, 2, 3].map(|i| &runs[i].0[at.clone()]));
            assert!(sum.iter().all(|&x| x == 0), "wire {at:?}");
            fields += at.len();
        }
        for tree in 0..3 {
            let sum = xor([0, 1, 2, 3].map(|i| runs[i].1[tree].rows.as_slice()));
            assert!(sum.iter().all(|&x| x == 0), "rows of tree {tree}");
            fields += sum.len();
        }
        // The check has teeth: the opening of a nonzero table is not constant.
        assert_ne!(runs[0].0[584..2336], runs[1].0[584..2336]);
        assert_ne!(runs[0].1[0].rows, runs[3].1[0].rows);
        eprintln!("{fields} algebraic bytes are XOR-affine in the table at one fixed tape");
    }
}

#[cfg(all(test, workshop_p3))]
pub(crate) fn opening_bits() -> f64 {
    instance(super::RATE, [0; 32])
        .unwrap()
        .pcs()
        .readings_security(1, false)
        .unwrap()
        .error()
        .bits()
}
