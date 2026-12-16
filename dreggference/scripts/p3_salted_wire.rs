//! DWWP3S02. Host-only deterministic transfer fixture, no wallet entropy.
mod p3_native_gate;
mod p3_native_trace;
mod p3_native_wire;

use p3_binary_field::{BinaryChallenger, Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{
    BitCommitment, BooleanWhirDeferredProof, CommitmentParams, WeightedClaim, WeightedOpening,
};
use p3_challenger::HashChallenger;
use p3_keccak::Keccak256Hash;
use p3_merkle_tree::{MerkleCap, MerkleTreeHidingMmcs, PrunedMerklePaths};
use p3_multilinear_util::{point::Point, poly::Poly};
use p3_native_trace::{GATES, Plan, TRACE_WORDS};
use p3_sumcheck::{
    SumcheckData,
    ring_switch::bits::{BitRingSwitchDeferredProof, ClaimElements},
};
use p3_symmetric::{CompressionFunctionFromHasher, CryptographicHasher, SerializingHasher};
use p3_whir::{QueryOpenings, SharedProofOpening, WhirProof, WhirRoundProof};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::{
    cell::RefCell,
    io::{Read, Write},
};

const MAX_PACKET: usize = 35_070 + 32 * (43 * 18 + 31 * 16 + 22 * 15);
const MAGIC: &[u8; 8] = b"DWWP3S02";
const PLAN: &[u8] = include_bytes!(env!("P3_SALTED_PLAN"));
const SETUP: &[u8] = b"Pool5/Poly64-192/Keccak256/23/104/5/4/2/4/ood1/pow0/salt4/43x18,31x16,22x15";
const ZERO: F = F::new([K::new(0); 3]);
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);
const MASK: usize = 65024;
const QUERIES: [usize; 3] = [43, 31, 22];
const DEPTH: [usize; 3] = [18, 16, 15];
type Digest = [u8; 32];
type Result<T> = std::result::Result<T, String>;
type Leaf = SerializingHasher<Tag<0>>;
type Node = CompressionFunctionFromHasher<Tag<1>, 2, 32>;
type H = MerkleTreeHidingMmcs<K, u8, Leaf, Node, StdRng, 2, 32, 4>;
type C = BinaryChallenger<K, HashChallenger<u8, Tag<2>, 32>>;
type Pcs = BitCommitment<K, F, H, C>;
type Proof = BooleanWhirDeferredProof<K, F, H>;
type Paths = (Vec<Vec<Vec<K>>>, PrunedMerklePaths<u8, 32>);
type Query = QueryOpenings<K, F, Paths>;

#[derive(Clone, Copy, Debug)]
struct Tag<const ROLE: u8>;
impl<const ROLE: u8> CryptographicHasher<u8, Digest> for Tag<ROLE> {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, i: I) -> Digest {
        Keccak256Hash.hash_iter(MAGIC.iter().copied().chain([ROLE]).chain(i))
    }
}
fn program() -> Digest {
    Tag::<3>.hash_iter(SETUP.iter().chain(PLAN).copied())
}
fn instance(seed: Digest) -> Pcs {
    let rng = RefCell::new(StdRng::from_seed(seed));
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: 5,
        first_folding: 4,
        first_reduction: 2,
        folding: 4,
        commitment_ood: true,
    };
    Pcs::new(23, &params, 1, |cap| {
        assert_eq!(cap, 0);
        H::new(
            Leaf::new(Tag),
            Node::new(Tag),
            cap,
            StdRng::from_rng(&mut *rng.borrow_mut()),
        )
    })
    .unwrap()
}
fn challenger(id: Digest, public: &[u8]) -> C {
    C::from_hasher([id.as_slice(), public].concat(), Tag)
}
fn fields(xs: &[F]) -> Vec<u8> {
    xs.iter()
        .flat_map(|x| x.coefficients())
        .flat_map(|k| k.to_bits().to_le_bytes())
        .collect()
}
fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect()
}
struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (x, rest) = self.0.split_first_chunk::<N>().ok_or("short frame")?;
        self.0 = rest;
        Ok(*x)
    }
    fn k(&mut self) -> Result<K> {
        Ok(K::from_le_bytes(self.take()?))
    }
    fn f(&mut self) -> Result<F> {
        Ok(F::new([self.k()?, self.k()?, self.k()?]))
    }
    fn fs(&mut self, n: usize) -> Result<Vec<F>> {
        (0..n).map(|_| self.f()).collect()
    }
    fn sc(&mut self, n: usize) -> Result<SumcheckData<K, F>> {
        Ok(SumcheckData {
            polynomial_evaluations: (0..n)
                .map(|_| Ok([self.f()?, self.f()?]))
                .collect::<Result<_>>()?,
            pow_witnesses: vec![],
        })
    }
    fn batch<T>(
        &mut self,
        i: usize,
        read: fn(&mut Self) -> Result<T>,
    ) -> Result<SharedProofOpening<T, Paths>> {
        let rows = (0..QUERIES[i])
            .map(|_| (0..16).map(|_| read(self)).collect())
            .collect::<Result<_>>()?;
        let salts = (0..QUERIES[i])
            .map(|_| Ok(vec![(0..4).map(|_| self.k()).collect::<Result<_>>()?]))
            .collect::<Result<_>>()?;
        let n = u16::from_le_bytes(self.take()?) as usize;
        if n > QUERIES[i] * DEPTH[i] {
            return Err("oversize frontier".into());
        }
        let sibling_hashes = (0..n).map(|_| self.take()).collect::<Result<_>>()?;
        Ok(SharedProofOpening {
            rows,
            proof: (salts, PrunedMerklePaths { sibling_hashes }),
        })
    }
    fn opening(&mut self) -> Result<Proof> {
        let rows = (0..192).map(|_| self.k()).collect::<Result<Vec<_>>>()?;
        let tensor = rows.try_into().map_err(|_| "tensor shape")?;
        let reduction = BitRingSwitchDeferredProof {
            claims: vec![ClaimElements {
                tensor,
                successor: None,
            }],
        };
        let initial_ood_answers = self.fs(1)?;
        let initial_sumcheck = self.sc(4)?;
        let mut rounds = Vec::new();
        for i in 0..2 {
            rounds.push(WhirRoundProof {
                commitment: Some(MerkleCap::new(vec![self.take()?])),
                ood_answers: self.fs(1)?,
                pow_witness: K::new(0),
                sumcheck: self.sc(4)?,
                openings: if i == 0 {
                    QueryOpenings::Base(self.batch(i, Self::k)?)
                } else {
                    QueryOpenings::Extension(self.batch(i, Self::f)?)
                },
            });
        }
        let final_poly = Some(Poly::new(self.fs(32)?));
        let final_sumcheck = Some(self.sc(5)?);
        let final_openings = QueryOpenings::Extension(self.batch(2, Self::f)?);
        if !self.0.is_empty() {
            return Err("trailing bytes".into());
        }
        Ok(Proof {
            reduction,
            opening: WhirProof {
                initial_ood_answers,
                initial_sumcheck,
                rounds,
                final_poly,
                final_pow_witness: K::new(0),
                final_openings,
                final_sumcheck,
            },
        })
    }
}

// Only the local prover serializes. A round-trip through the bounded reader
// must recover every field, including all omitted structural and PoW values.
fn write_batch(out: &mut Vec<u8>, q: &Query) {
    let (salts, paths) = match q {
        QueryOpenings::Base(b) => {
            for k in b.rows.iter().flatten() {
                out.extend(k.to_bits().to_le_bytes())
            }
            &b.proof
        }
        QueryOpenings::Extension(b) => {
            for row in &b.rows {
                out.extend(fields(row))
            }
            &b.proof
        }
    };
    for k in salts.iter().flatten().flatten() {
        out.extend(k.to_bits().to_le_bytes())
    }
    out.extend(
        u16::try_from(paths.sibling_hashes.len())
            .unwrap()
            .to_le_bytes(),
    );
    out.extend(paths.sibling_hashes.as_flattened());
}
fn encode(proof: &Proof) -> Vec<u8> {
    let mut out = vec![];
    for k in proof.reduction.claims[0].tensor.rows() {
        out.extend(k.to_bits().to_le_bytes())
    }
    let o = &proof.opening;
    out.extend(fields(&o.initial_ood_answers));
    out.extend(fields(
        o.initial_sumcheck.polynomial_evaluations.as_flattened(),
    ));
    for round in &o.rounds {
        out.extend(round.commitment.as_ref().unwrap().roots()[0]);
        out.extend(fields(&round.ood_answers));
        out.extend(fields(round.sumcheck.polynomial_evaluations.as_flattened()));
        write_batch(&mut out, &round.openings);
    }
    out.extend(fields(o.final_poly.as_ref().unwrap().as_slice()));
    out.extend(fields(
        o.final_sumcheck
            .as_ref()
            .unwrap()
            .polynomial_evaluations
            .as_flattened(),
    ));
    write_batch(&mut out, &o.final_openings);
    out
}

// The two outside sumchecks use the Direct Pool5 polynomial conventions.
// Their messages determine the one PCS claim. No point is sent on the wire.
struct Transcript {
    state: Digest,
    r: [F; 22],
    u: Vec<F>,
    v: Vec<F>,
    sum: F,
    scale: F,
}
impl Transcript {
    fn new(id: Digest, public: &[u8], root: Digest) -> Self {
        let mut t = Self {
            state: Tag::<4>.hash_slice(&[id.as_slice(), public, &root].concat()),
            r: [ZERO; 22],
            u: vec![],
            v: vec![],
            sum: ZERO,
            scale: ONE,
        };
        t.r = std::array::from_fn(|_| t.draw(&[]));
        t
    }
    fn draw(&mut self, msg: &[F]) -> F {
        self.state = Tag::<5>.hash_iter(self.state.into_iter().chain(fields(msg)));
        Reader(&self.state).f().unwrap()
    }
    fn round(&mut self, msg: &[F]) -> F {
        let t = self.draw(msg);
        let hi = msg[1..].iter().rev().fold(ZERO, |a, &x| a * t + x);
        let linear = msg[1..].iter().fold(self.sum, |a, &x| a + x);
        self.sum = msg[0] + t * (linear + t * hi);
        if self.u.len() < 22 {
            self.u.push(t)
        } else {
            self.v.push(t);
            self.scale *= t
        }
        t
    }
    fn project(&mut self, abc: &[F]) -> (F, F) {
        let eq = self
            .r
            .iter()
            .zip(&self.u)
            .fold(ONE, |a, (&x, &y)| a * (ONE + x + y));
        let masked = self.sum + eq * (abc[0] * abc[1] + abc[2]);
        let gamma = self.draw(abc);
        let eta = self.draw(&[]);
        self.sum = abc[0] + gamma * (abc[1] + gamma * abc[2]) + eta * masked;
        (gamma, eta)
    }
    fn claim(
        mut self,
        plan: &Plan,
        public: &[u64],
        gamma: F,
        eta: F,
        value: F,
    ) -> Result<WeightedClaim<F>> {
        if self.u[0] == ZERO || self.u[0] == ONE {
            return Err("gate challenge".into());
        }
        self.v.rotate_left(1);
        let (constant, weight) =
            p3_native_wire::evaluate(plan, public, &self.u, gamma, eta, &self.v);
        if self.sum + self.scale * constant != weight * value {
            return Err("wire terminal".into());
        }
        self.v.reverse();
        Ok(WeightedClaim {
            opening: WeightedOpening::at_point(&Point::new(self.v), 6),
            value,
        })
    }
}

fn prove(plan: &Plan, public: &[u8], witness: &[u8]) -> Result<Vec<u8>> {
    let mut trace = plan.build(&words(witness))?;
    let used = plan.used_words();
    assert!(used[MASK..MASK + 4 * 71].iter().all(|&x| !x));
    // Public deterministic negative example for wallet entropy. Never use real notes.
    let test_seed = [19; 32];
    let mut rng = StdRng::from_seed(Tag::<6>.hash_slice(&test_seed));
    for (i, x) in trace.iter_mut().enumerate() {
        if i >= GATES || !used[i] {
            *x = rng.next_u64()
        }
    }
    let statement = words(public);
    let gates = plan.gates(&trace, &statement)?;
    let masks: [F; 71] =
        std::array::from_fn(|i| F::new(std::array::from_fn(|j| K::new(trace[MASK + 4 * i + j]))));
    for i in 0..GATES {
        trace[i] ^= trace[GATES + i]
    }
    let id = program();
    let pcs = instance(Tag::<7>.hash_slice(&test_seed));
    let mut ch = challenger(id, public);
    let (cap, data) = pcs.commit(trace.clone(), &mut ch).unwrap();
    let root = cap.roots()[0];
    let mut out = [MAGIC.as_slice(), &id, &root].concat();
    let mut t = Transcript::new(id, public, root);
    let r = t.r;
    let abc = p3_native_gate::prove(&gates, &r, &masks, |msg| {
        out.extend(fields(msg));
        t.round(msg)
    })?;
    out.extend(fields(&abc));
    let (gamma, eta) = t.project(&abc);
    let value = p3_native_wire::prove(plan, &trace, &statement, &t.u.clone(), gamma, eta, |msg| {
        out.extend(fields(msg));
        t.round(msg)
    })?;
    out.extend(fields(&[value]));
    let claim = t.claim(plan, &statement, gamma, eta, value)?;
    let proof = pcs.open(data, &[claim], &[], &mut ch).unwrap();
    let canonical = postcard::to_allocvec(&proof).unwrap();
    let (decoded, rest): (Proof, _) = postcard::take_from_bytes(&canonical).unwrap();
    assert!(rest.is_empty());
    assert_eq!(postcard::to_allocvec(&decoded).unwrap(), canonical);
    let wire = encode(&decoded);
    let rebuilt = Reader(&wire).opening()?;
    assert_eq!(postcard::to_allocvec(&rebuilt).unwrap(), canonical);
    eprintln!(
        "opening {} postcard bytes -> {} wire bytes",
        canonical.len(),
        wire.len()
    );
    out.extend(wire);
    Ok(out)
}
fn verify(
    pcs: &Pcs,
    plan: &Plan,
    id: Digest,
    public: &[u8],
    packet: &[u8],
    mut ch: C,
) -> Result<()> {
    let mut r = Reader(packet);
    if &r.take::<8>()? != MAGIC || r.take::<32>()? != id {
        return Err("profile".into());
    }
    let root = r.take()?;
    let mut t = Transcript::new(id, public, root);
    for i in 0..22 {
        let _ = t.round(&r.fs(if i == 0 { 5 } else { 3 })?);
    }
    let (gamma, eta) = t.project(&r.fs(3)?);
    for i in 0..23 {
        let _ = t.round(&r.fs(if i == 0 { 1 } else { 2 })?);
    }
    let claim = t.claim(plan, &words(public), gamma, eta, r.f()?)?;
    let opening = r.opening()?;
    let cap = MerkleCap::new(vec![root]);
    pcs.observe(&cap, &mut ch);
    pcs.verify(&cap, &[claim], &opening, &mut ch)
        .map_err(|e| format!("PCS {e:?}"))
}
fn check(plan: &Plan, public: &[u8], packet: &[u8]) -> Result<()> {
    let pcs = instance([0; 32]); // verification never commits
    let id = program();
    let test = |p: &[u8]| verify(&pcs, plan, id, public, p, challenger(id, public));
    test(packet)?;
    let mut bad = packet.to_vec();
    let mut wrong_id = id;
    wrong_id[0] ^= 1;
    // Keep the entire outer transcript intact. Change only the PCS initialization.
    assert!(
        verify(&pcs, plan, id, public, packet, challenger(wrong_id, public))
            .unwrap_err()
            .starts_with("PCS ")
    );
    assert_eq!(
        verify(
            &pcs,
            plan,
            wrong_id,
            public,
            packet,
            challenger(wrong_id, public)
        )
        .unwrap_err(),
        "profile"
    );
    bad[8..40].copy_from_slice(&wrong_id);
    assert_eq!(test(&bad).unwrap_err(), "profile");
    // Even accepting a rewritten identifier cannot reuse the transcript.
    assert_eq!(
        verify(
            &pcs,
            plan,
            wrong_id,
            public,
            &bad,
            challenger(wrong_id, public)
        )
        .unwrap_err(),
        "wire terminal"
    );
    bad.copy_from_slice(packet);
    bad[..8].copy_from_slice(b"DWWP3N01");
    assert_eq!(test(&bad).unwrap_err(), "profile");
    bad.copy_from_slice(packet);
    let mut wrong = public.to_vec();
    wrong[0] ^= 1;
    assert_eq!(
        verify(&pcs, plan, id, &wrong, packet, challenger(id, &wrong)).unwrap_err(),
        "wire terminal"
    );
    for at in [40, 72, 72 + 1632 + 72, 72 + 1632 + 72 + 1080] {
        bad[at] ^= 1;
        assert!(test(&bad).is_err());
        bad[at] ^= 1;
    }
    let mut at = 72 + 1632 + 72 + 1080 + 24 + 1536 + 216;
    for i in 0..3 {
        at += if i == 2 { 1008 } else { 248 };
        let salts = at + QUERIES[i] * if i == 0 { 128 } else { 384 };
        let count = salts + QUERIES[i] * 32;
        let n = u16::from_le_bytes(packet[count..count + 2].try_into().unwrap()) as usize;
        eprintln!(
            "tree {i}: {} rows, {} salt bytes, {n} frontier hashes",
            QUERIES[i],
            QUERIES[i] * 32
        );
        for pos in [at, salts, count - 1, count + 2] {
            bad[pos] ^= 1;
            assert!(test(&bad).unwrap_err().starts_with("PCS "));
            bad[pos] ^= 1;
        }
        // Valid count encoding with one surplus digest. Keep all later frames intact.
        bad[count..count + 2].copy_from_slice(&((n + 1) as u16).to_le_bytes());
        bad.splice(count + 2 + 32 * n..count + 2 + 32 * n, [0; 32]);
        assert!(test(&bad).unwrap_err().starts_with("PCS "));
        bad = packet.to_vec();
        bad[count..count + 2].fill(255);
        assert_eq!(test(&bad).unwrap_err(), "oversize frontier");
        bad.copy_from_slice(packet);
        at = count + 2 + 32 * n;
    }
    assert_eq!(at, packet.len());
    assert!(test(&packet[..at - 1]).is_err());
    bad.push(0);
    assert_eq!(test(&bad).unwrap_err(), "trailing bytes");
    eprintln!(
        "DWWP3S02 payment verified; profile, statement, root, sumcheck, value, row, salt, path and length changes rejected"
    );
    Ok(())
}
fn main() -> Result<()> {
    let plan = Plan::parse(PLAN)?;
    let mut input = vec![];
    std::io::stdin()
        .take((352 + MAX_PACKET + 1) as u64)
        .read_to_end(&mut input)
        .unwrap();
    if !(352..=352 + MAX_PACKET).contains(&input.len()) {
        return Err("input size".into());
    }
    let (public, body) = input.split_at(352);
    match std::env::args().nth(1).as_deref() {
        Some("prove") if body.len() == TRACE_WORDS * 8 => {
            std::io::stdout()
                .write_all(&prove(&plan, public, body)?)
                .unwrap();
            Ok(())
        }
        Some("check") => check(&plan, public, body),
        _ => Err("expected fixture prove or check".into()),
    }
}
