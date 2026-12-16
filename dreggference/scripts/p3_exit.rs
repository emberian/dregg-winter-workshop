//! Local greenfield cash-out experiment. Synthetic secrets only.
//! The native receiver derives the entire relation from its own request.
#[allow(dead_code)]
mod p3_native_gate;
#[allow(dead_code)]
mod p3_native_trace;
#[allow(dead_code)]
mod p3_native_wire;
#[allow(dead_code)]
#[path = "p3_salted.rs"]
mod salted;

use p3_binary_field::{BinaryChallenger, Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{
    BitCommitment, CommitmentParams, WeightedClaim, WeightedOpening, preset::keccak64,
};
use p3_challenger::HashChallenger;
use p3_keccak::Keccak256Hash;
use p3_multilinear_util::point::Point;
use p3_native_trace::{Side, Term};

struct Permutation {
    rc: [u64; 24],
    rho: [u8; 25],
}
const KECCAK: Permutation = include!(env!("EXIT_KECCAK"));
use p3_native_wire as wire;
use p3_symmetric::CryptographicHasher;
use rand::{RngExt, SeedableRng, rngs::StdRng};
#[cfg(not(target_arch = "wasm32"))]
use std::{fs, path::Path, time::Instant};

const WORDS: usize = 1 << 14;
const MASK_AT: usize = 16000;
const ROUNDS: usize = 20;
const ZERO: F = F::new([K::new(0); 3]);
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);
const PROFILE: &[u8] = b"DWW/Exit1/19x24/quad16/Poly64-192/21/433/104/8/salt8";
type Hash = [u64; 4];
type PathNodes = [[Hash; 4]; 16];
type Challenger = BinaryChallenger<K, HashChallenger<u8, salted::Tag<2>, 32>>;
type Pcs = BitCommitment<K, F, salted::Tree, Challenger>;

// Statement: scope, root, nullifier, asset, amount, destination (padded to 24 bytes).
type Request = [u64; 21];
struct Opening {
    key: Hash,
    salt: Hash,
    index: u32,
    path: PathNodes,
}

fn bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_le_bytes()).collect()
}
fn keccak(words: &[u64]) -> Hash {
    let hash = Keccak256Hash.hash_slice(&bytes(words));
    std::array::from_fn(|i| u64::from_le_bytes(hash[i * 8..i * 8 + 8].try_into().unwrap()))
}
fn tag(label: &[u8; 8]) -> u64 {
    u64::from_le_bytes(*label)
}

// Independent public request construction using the library sponge.
fn fixture() -> (Request, Opening) {
    let sample = |i| keccak(&[tag(b"EXIT/KAT"), i]);
    let key = sample(1);
    let salt = sample(2);
    let index: u32 = 0xe41b_36c9;
    let scope = sample(3);
    let asset = sample(4);
    let amount = [739, 1];
    let owner = keccak(&[&[tag(b"EXIT/OWN")][..], &key].concat());
    let note = keccak(&[&[tag(b"EXIT/CMT")][..], &asset, &amount, &owner, &salt].concat());
    let nf = keccak(
        &[
            &[tag(b"EXIT/NUL")][..],
            &scope,
            &key,
            &note,
            &[index as u64],
        ]
        .concat(),
    );
    let mut root = note;
    let path = std::array::from_fn(|level| {
        let mut children: [Hash; 4] = std::array::from_fn(|j| sample((5 + 4 * level + j) as u64));
        children[((index >> (2 * level)) & 3) as usize] = root;
        root = keccak(children.as_flattened());
        children
    });
    let request = [scope.as_slice(), &root, &nf, &asset, &amount, &[17, 18, 19]]
        .concat()
        .try_into()
        .unwrap();
    (
        request,
        Opening {
            key,
            salt,
            index,
            path,
        },
    )
}

fn constant(x: u64) -> Side {
    Side {
        constant: x,
        terms: vec![],
    }
}
fn at(word: usize) -> Side {
    Side {
        constant: 0,
        terms: vec![Term {
            word,
            tag: 0,
            arg: 0,
        }],
    }
}
fn xor(mut a: Side, b: Side) -> Side {
    a.constant ^= b.constant;
    a.terms.extend(b.terms);
    a
}
fn eval(side: &Side, values: &[u64]) -> u64 {
    side.terms
        .iter()
        .fold(side.constant, |x, t| x ^ t.eval(values))
}

struct Circuit {
    values: Vec<u64>,
    gates: Vec<[Side; 3]>,
    proving: bool,
}

impl Circuit {
    fn input(&mut self, x: u64) -> Side {
        let i = self.values.len();
        self.values.push(x);
        at(i)
    }
    fn equal(&mut self, x: Side, y: Side) {
        self.gates.push([constant(u64::MAX), x, y]);
    }
    fn and(&mut self, x: Side, y: Side) -> Side {
        let z = self.input(eval(&x, &self.values) & eval(&y, &self.values));
        self.gates.push([x, y, z.clone()]);
        z
    }
    // One Keccak256 block. The four preimage lengths 40/120/112/128
    // distinguish the three tagged calls and the untagged internal node.
    fn hash(&mut self, plan: &Permutation, mut input: Vec<Side>) -> [Side; 4] {
        assert!(input.len() < 17);
        input.push(constant(1));
        input.resize(25, constant(0));
        input[16].constant |= 1 << 63;
        let mut base = self.values.len();
        for x in input {
            let here = self.input(eval(&x, &self.values));
            self.equal(here, x);
        }
        for rc in plan.rc {
            let linear: Vec<_> = (0..25)
                .map(|j| Side {
                    constant: 0,
                    terms: p3_native_trace::Plan::b_terms(&plan.rho, base, j).to_vec(),
                })
                .collect();
            for j in 0..25 {
                let row = 5 * (j / 5);
                let a = xor(constant(u64::MAX), linear[row + (j + 1) % 5].clone());
                let b = linear[row + (j + 2) % 5].clone();
                let c = xor(linear[j].clone(), constant(if j == 0 { rc } else { 0 }));
                let next = if self.proving {
                    (eval(&a, &self.values) & eval(&b, &self.values)) ^ eval(&c, &self.values)
                } else {
                    0
                };
                let stored = self.input(next);
                self.gates.push([a, b, xor(c, stored)]);
            }
            base += 25;
        }
        std::array::from_fn(|i| at(base + i))
    }
    fn build(plan: &Permutation, public: &Request, private: Option<&Opening>) -> Self {
        // Only values depend on private data. All memory positions, gates
        // and public coefficients are generated in the same order on replay.
        let mut cs = Self {
            values: vec![],
            gates: vec![],
            proving: private.is_some(),
        };
        let key = private.map_or([0; 4], |w| w.key).map(|x| cs.input(x));
        let salt = private.map_or([0; 4], |w| w.salt).map(|x| cs.input(x));
        let owner = cs.hash(
            plan,
            [vec![constant(tag(b"EXIT/OWN"))], key.to_vec()].concat(),
        );
        let mut preimage = vec![constant(tag(b"EXIT/CMT"))];
        preimage.extend(public[12..18].iter().copied().map(constant));
        preimage.extend(owner);
        preimage.extend(salt);
        let note = cs.hash(plan, preimage);
        let mut current = note.clone();
        let mut index = constant(0);
        for level in 0..16 {
            let masks: [Side; 2] = std::array::from_fn(|bit| {
                let i = level * 2 + bit;
                let digit = private.map_or(0, |w| (w.index >> i) & 1);
                let addr = cs.values.len();
                let mask = cs.input(0u64.wrapping_sub(digit as u64));
                cs.equal(
                    mask.clone(),
                    Side {
                        constant: 0,
                        terms: vec![Term {
                            word: addr,
                            tag: 3,
                            arg: 63,
                        }],
                    },
                );
                index = xor(index.clone(), cs.and(mask.clone(), constant(1u64 << i)));
                mask
            });
            let children = private
                .map_or([[0; 4]; 4], |w| w.path[level])
                .map(|child| child.map(|x| cs.input(x)));
            for lane in 0..4 {
                let mut pair = |i: usize| {
                    let left = children[i][lane].clone();
                    xor(
                        left.clone(),
                        cs.and(masks[0].clone(), xor(left, children[i + 1][lane].clone())),
                    )
                };
                let left = pair(0);
                let right = pair(2);
                cs.gates.push([
                    masks[1].clone(),
                    xor(left.clone(), right),
                    xor(left, current[lane].clone()),
                ]);
            }
            current = cs.hash(plan, children.into_iter().flatten().collect());
        }
        let mut preimage = vec![constant(tag(b"EXIT/NUL"))];
        preimage.extend(public[..4].iter().copied().map(constant));
        preimage.extend(key);
        preimage.extend(note);
        preimage.push(index);
        let nf = cs.hash(plan, preimage);
        for (x, &word) in current.into_iter().chain(nf).zip(&public[4..12]) {
            cs.equal(x, constant(word));
        }
        assert!(cs.values.len() <= MASK_AT && cs.gates.len() <= WORDS);
        cs
    }
    fn terms(&self, u: &[F], gamma: F, eta: F) -> [wire::Terms; 2] {
        let gates = wire::affine(u, gamma, |emit| {
            for (word, gate) in self.gates.iter().enumerate() {
                for (j, side) in gate.iter().enumerate() {
                    emit(word, j, side.constant, &side.terms);
                }
            }
        });
        [gates, wire::mask_terms(u, gamma, eta, MASK_AT)]
    }
}

fn pcs(seed: [u8; 32]) -> Pcs {
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: 8,
        first_folding: 4,
        first_reduction: 2,
        folding: 3,
        commitment_ood: true,
    };
    Pcs::new(21, &params, 1, salted::factory(seed)).unwrap()
}
fn claim(point: &[F], value: F) -> WeightedClaim<F> {
    WeightedClaim {
        opening: WeightedOpening::at_point(&Point::new(point.to_vec()), 6),
        value,
    }
}
fn field(raw: &[u8]) -> F {
    F::new(std::array::from_fn(|i| {
        K::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap())
    }))
}
fn encode(xs: &[F]) -> Vec<u8> {
    xs.iter()
        .flat_map(|x| {
            x.coefficients()
                .map(|k| k.to_bits())
                .into_iter()
                .flat_map(u64::to_le_bytes)
        })
        .collect()
}
fn context(public: &Request, plan: &Permutation) -> Vec<u8> {
    [PROFILE, &bytes(&plan.rc), &plan.rho, &bytes(public)].concat()
}
struct Tape {
    state: [u8; 32],
    rounds: Vec<u8>,
}
impl Tape {
    fn new(ctx: &[u8], root: &[u8; 32]) -> Self {
        Self {
            state: salted::digest::<4>(&[ctx, root].concat()),
            rounds: Vec::new(),
        }
    }
    fn draw(&mut self, msg: &[F]) -> F {
        let data = encode(msg);
        self.state = salted::digest::<5>(&[self.state.as_slice(), &data].concat());
        self.rounds.extend(data);
        field(&self.state)
    }
    fn replay(&mut self, raw: &mut &[u8], n: usize) -> (Vec<F>, F) {
        let (first, tail) = raw.split_at(n * 24);
        *raw = tail;
        let msg: Vec<_> = first.chunks_exact(24).map(field).collect();
        let t = self.draw(&msg);
        (msg, t)
    }
}
fn fold(sum: F, msg: &[F], t: F) -> F {
    let high = msg[1..].iter().rev().fold(ZERO, |s, &v| s * t + v);
    let linear = msg[1..].iter().fold(sum, |s, &v| s + v);
    msg[0] + t * (linear + t * high)
}

fn prove(
    plan: &Permutation,
    public: &Request,
    opening: &Opening,
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    let cs = Circuit::build(plan, public, Some(opening));
    let mut gates: Vec<_> = cs
        .gates
        .iter()
        .map(|row| std::array::from_fn(|j| eval(&row[j], &cs.values)))
        .collect();
    gates.resize(WORDS, [0; 3]);
    let mut rng = StdRng::from_seed(seed);
    let mut words = cs.values.clone();
    words.resize_with(2 * WORDS, || rng.random());
    let masks: Vec<_> = (0..5 + 3 * ROUNDS)
        .map(|i| F::new(std::array::from_fn(|j| K::new(words[MASK_AT + 4 * i + j]))))
        .collect();
    for i in 0..WORDS {
        words[i] ^= words[i + WORDS];
    }
    let ctx = context(public, plan);
    let mut ch = Challenger::from_hasher(ctx.clone(), salted::Tag);
    let pcs = pcs(rng.random());
    let (cap, data) = pcs
        .commit(words.clone(), &mut ch)
        .map_err(|e| format!("{e:?}"))?;
    let root = cap.roots()[0];
    let mut tape = Tape::new(&ctx, &root);
    let r: Vec<_> = (0..ROUNDS).map(|_| tape.draw(&[])).collect();
    let mut u = Vec::new();
    let abc = p3_native_gate::prove_rows(&gates, &r, &masks, |msg| {
        let t = tape.draw(msg);
        u.push(t);
        t
    })?;
    let gamma = tape.draw(&abc);
    let eta = tape.draw(&[]);
    let mut point = Vec::new();
    let y = wire::prove_terms(cs.terms(&u, gamma, eta), &words, |msg| {
        let t = tape.draw(msg);
        point.push(t);
        t
    })?;
    point.rotate_left(1);
    point.reverse();
    let proof = pcs
        .open(data, &[claim(&point, y)], &[], &mut ch)
        .map_err(|e| format!("{e:?}"))?;
    let tail = postcard::to_allocvec(&proof).unwrap();
    let mut packet = root.to_vec();
    packet.extend(tape.rounds);
    packet.extend(encode(&[y]));
    packet.extend(tail);
    Ok(packet)
}

// Verification takes no secret input or externally supplied challenges.
fn verify(plan: &Permutation, public: &Request, packet: &[u8]) -> Result<(), String> {
    const HEAD: usize = 32 + 24 * (5 + 19 * 3 + 3 + 1 + 20 * 2 + 1);
    if packet.len() <= HEAD
        || packet.len() > 200000
        || public[8..12] == [0; 4]
        || public[16..18] == [0; 2]
        || public[18..] == [0; 3]
        || public[20] >> 32 != 0
    {
        return Err("bad framing or public fields".into());
    }
    let root: [u8; 32] = packet[..32].try_into().unwrap();
    let ctx = context(public, plan);
    let mut tape = Tape::new(&ctx, &root);
    let mut raw = &packet[32..HEAD];
    let r: Vec<_> = (0..ROUNDS).map(|_| tape.draw(&[])).collect();
    let mut sum = ZERO;
    let mut eq = ONE;
    let mut u = Vec::new();
    for (i, coin) in r.into_iter().enumerate() {
        let (msg, t) = tape.replay(&mut raw, if i == 0 { 5 } else { 3 });
        sum = fold(sum, &msg, t);
        eq *= ONE + t + coin;
        u.push(t);
    }
    let (abc, gamma) = tape.replay(&mut raw, 3);
    let eta = tape.draw(&[]);
    let masked = sum + eq * (abc[0] * abc[1] + abc[2]);
    let mut base = abc[0] + gamma * (abc[1] + gamma * abc[2]) + eta * masked;
    let mut scale = ONE;
    let mut point = Vec::new();
    for i in 0..=ROUNDS {
        let (msg, t) = tape.replay(&mut raw, if i == 0 { 1 } else { 2 });
        base = fold(base, &msg, t);
        scale *= t;
        point.push(t);
    }
    point.rotate_left(1);
    let cs = Circuit::build(plan, public, None);
    let (constant, weight) = wire::terminal(&cs.terms(&u, gamma, eta), &point[..ROUNDS]);
    let y = field(raw);
    if base + scale * constant != weight * y {
        return Err("wire terminal".into());
    }
    point.reverse();
    let (opening, remaining): (salted::Proof, _) =
        postcard::take_from_bytes(&packet[HEAD..]).map_err(|_| "opening codec")?;
    if !remaining.is_empty() || postcard::to_allocvec(&opening).unwrap() != packet[HEAD..] {
        return Err("opening framing".into());
    }
    let cap = keccak64::Commitment::new(vec![root]);
    let mut ch = Challenger::from_hasher(ctx, salted::Tag);
    let verifier = pcs([0; 32]);
    verifier.observe(&cap, &mut ch);
    verifier
        .verify(&cap, &[claim(&point, y)], &opening, &mut ch)
        .map_err(|e| format!("opening: {e:?}"))
}
#[cfg(target_arch = "wasm32")]
mod browser {
    use super::*;
    use std::cell::RefCell;

    thread_local! {
        static ENTROPY: RefCell<[u8; 32]> = const { RefCell::new([0; 32]) };
        static PROOF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn entropy_ptr() -> *mut u8 {
        ENTROPY.with(|seed| seed.borrow_mut().as_mut_ptr())
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn issue() -> usize {
        let seed = ENTROPY.with(|cell| cell.take());
        assert_ne!(seed, [0; 32]);
        let plan = KECCAK;
        let (request, witness) = fixture();
        let packet = prove(&plan, &request, &witness, seed).unwrap();
        verify(&plan, &request, &packet).unwrap();
        let len = packet.len();
        PROOF.with(|proof| proof.replace(packet));
        len
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn proof_ptr() -> *const u8 {
        PROOF.with(|proof| proof.borrow().as_ptr())
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    let plan = KECCAK;
    match args[1].as_str() {
        "issue" => {
            let (request, witness) = fixture();
            let cs = Circuit::build(&plan, &request, Some(&witness));
            let mut wrong = Opening {
                path: witness.path,
                index: witness.index,
                key: witness.key,
                salt: witness.salt,
            };
            wrong.index ^= 1;
            assert!(prove(&plan, &request, &wrong, [12; 32]).is_err());
            wrong.index = witness.index;
            wrong.key[0] ^= 1;
            assert!(prove(&plan, &request, &wrong, [13; 32]).is_err());
            wrong.key = witness.key;
            wrong.path[7][0][2] ^= 1;
            assert!(prove(&plan, &request, &wrong, [14; 32]).is_err());
            println!("wrong position, key and path refused");
            let start = Instant::now();
            let proof = prove(&plan, &request, &witness, [23; 32]).unwrap();
            println!(
                "{} logical words, {} gate words, {} proof bytes, prove {:?}",
                cs.values.len(),
                cs.gates.len(),
                proof.len(),
                start.elapsed()
            );
            fs::write(dir.join("proof"), proof).unwrap();
            fs::write(dir.join("request"), bytes(&request)).unwrap();
        }
        "verify" => {
            let request = fs::read(dir.join("request")).unwrap();
            assert_eq!(request.len(), 168);
            let request: Request = std::array::from_fn(|i| {
                u64::from_le_bytes(request[i * 8..i * 8 + 8].try_into().unwrap())
            });
            let proof = fs::read(dir.join("proof")).unwrap();
            let start = Instant::now();
            verify(&plan, &request, &proof).unwrap();
            println!("cold verification {:?}", start.elapsed());
            for i in 0..request.len() {
                let mut changed = request;
                changed[i] ^= 1;
                assert!(verify(&plan, &changed, &proof).is_err());
            }
            for i in [
                0,
                32,
                32 + 62 * 24,
                32 + 65 * 24,
                32 + 106 * 24,
                proof.len() - 1,
            ] {
                let mut changed = proof.clone();
                changed[i] ^= 1;
                assert!(verify(&plan, &request, &changed).is_err());
            }
            let mut longer = proof.clone();
            longer.push(0);
            assert!(verify(&plan, &request, &longer).is_err());
            assert!(verify(&plan, &request, &proof[..proof.len() - 1]).is_err());
            println!("21 public-word changes, 6 proof changes and 2 length controls refused");
        }
        _ => panic!("expected issue or verify"),
    }
}
