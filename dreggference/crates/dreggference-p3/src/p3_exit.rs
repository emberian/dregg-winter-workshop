//! Local greenfield cash-out experiment. Synthetic secrets only.
//! The native receiver derives the entire relation from its own request.
#[cfg(exit_private)]
#[path = "p3_private_exit.rs"]
mod p3_private_exit;
#[cfg(exit_private)]
use p3_private_exit::{Opening, PROFILE, Request};
#[cfg_attr(exit_private, allow(dead_code))]
#[path = "p3_exit_wire.rs"]
mod p3_exit_wire;
#[cfg(not(workshop_p3))]
#[allow(dead_code)]
mod p3_native_gate;
#[cfg(not(workshop_p3))]
#[allow(dead_code)]
mod p3_native_ring;
#[cfg(not(workshop_p3))]
#[allow(dead_code)]
mod p3_native_trace;
#[cfg(not(workshop_p3))]
#[allow(dead_code)]
mod p3_native_wire;
#[allow(dead_code)]
#[cfg(not(workshop_p3))]
#[path = "p3_salted.rs"]
mod salted;

#[cfg(workshop_p3)]
use crate::p3_native::{p3_native_gate, p3_native_ring, p3_native_trace, p3_native_wire, salted};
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
#[cfg(exit_private)]
const KECCAK: Permutation = p3_private_exit::PERMUTATION;
#[cfg(not(exit_private))]
const KECCAK: Permutation = include!(env!("EXIT_KECCAK"));
use p3_native_wire as wire;
use p3_symmetric::CryptographicHasher;
use rand::{RngExt, SeedableRng, rngs::StdRng};
#[cfg(not(target_arch = "wasm32"))]
use std::{fs, path::Path, time::Instant};

const WORDS: usize = 1 << 14;
/// Committed words of one share: the logical words, then a half no gate
/// reads, which gives the screen before release its free blocks.
const TABLE: usize = 1 << 15;
#[cfg(not(exit_private))]
const KECCAK_LANES: usize = 25;
const STATE_STRIDE: usize = 32;
// The path has 16 ports, and the owner, note and nullifier occupy three
// of four ports in a second rectangle. Store final states separately.
const ORDINARY: usize = 480 * STATE_STRIDE;
const KEY_AT: usize = 16160;

#[cfg(not(exit_private))]
fn state_base(port: usize, round: usize) -> usize {
    let state = match (port, round) {
        (0..=15, 0..=23) => 16 * round + port,
        (0..=15, 24) => 480 + port,
        (16..=18, 0..=23) => 384 + 4 * round + port - 16,
        (16..=18, 24) => 508 + port - 16,
        _ => unreachable!(),
    };
    state * STATE_STRIDE
}
const OUTER_BYTES: usize = 32 + 24 * (5 + 19 * 3 + 3 + 1 + 20 * 2 + 1);
const MASK_AT: usize = 15872;
const ROUNDS: usize = 20;
const ZERO: F = F::new([K::new(0); 3]);
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);
#[cfg(not(exit_private))]
const PROFILE: &[u8] = b"DWW/Exit2/19x24/quad16/Poly64-192/22/64/104/8/salt8";
#[cfg(not(exit_private))]
type Hash = [u64; 4];
#[cfg(not(exit_private))]
type PathNodes = [[Hash; 4]; 16];
type Challenger<H = salted::Tag<2>> = BinaryChallenger<K, HashChallenger<u8, H, 32>>;
type Pcs<H = salted::Tag<2>> = BitCommitment<K, F, salted::Tree, Challenger<H>>;

// Statement: scope, root, nullifier, asset, amount, destination (padded to 24 bytes).
#[cfg(not(exit_private))]
type Request = [u64; 21];
#[cfg(not(exit_private))]
struct Opening {
    key: Hash,
    salt: Hash,
    index: u32,
    path: PathNodes,
}

fn bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_le_bytes()).collect()
}
#[cfg(not(exit_private))]
fn keccak(words: &[u64]) -> Hash {
    let hash = Keccak256Hash.hash_slice(&bytes(words));
    std::array::from_fn(|i| u64::from_le_bytes(hash[i * 8..i * 8 + 8].try_into().unwrap()))
}
#[cfg(not(exit_private))]
fn tag(label: &[u8; 8]) -> u64 {
    u64::from_le_bytes(*label)
}

// Independent public request construction using the library sponge.
#[cfg(not(exit_private))]
fn fixture() -> (Request, Opening) {
    let sample = |i| keccak(&[tag(b"EXIT/KAT"), i]);
    let key = sample(1);
    let salt = sample(2);
    let index: u32 = 5;
    // First CREATE from Anvil's fixture account. No RPC or deployment from this issuer.
    let vault = [
        0x5f, 0xbd, 0xb2, 0x31, 0x56, 0x78, 0xaf, 0xec, 0xb3, 0x67, 0xf0, 0x32, 0xd9, 0x3f, 0x64,
        0x2f, 0x64, 0x18, 0x0a, 0xa3,
    ];
    let scope_bytes = Keccak256Hash.hash_iter(
        b"EXIT/EVM"
            .iter()
            .copied()
            .chain(31337u64.to_le_bytes())
            .chain(vault),
    );
    let scope: Hash = std::array::from_fn(|i| {
        u64::from_le_bytes(scope_bytes[8 * i..8 * i + 8].try_into().unwrap())
    });
    let asset = [0; 4];
    let amount = [739, 0];
    let owner = keccak(&[&[tag(b"EXIT/OWN")][..], &key].concat());
    let commitment = |amount: [u64; 2], salt: Hash| {
        keccak(&[&[tag(b"EXIT/CMT")][..], &asset, &amount, &owner, &salt].concat())
    };
    let note = commitment(amount, salt);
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
    let mut empty = [0; 4];
    let path = std::array::from_fn(|level| {
        let children = match level {
            0 => [commitment([1, 0], sample(9)), root, empty, empty],
            1 => {
                let prior: [Hash; 4] =
                    std::array::from_fn(|i| commitment([1, 0], sample(5 + i as u64)));
                [keccak(prior.as_flattened()), root, empty, empty]
            }
            _ => [root, empty, empty, empty],
        };
        root = keccak(children.as_flattened());
        empty = keccak([empty; 4].as_flattened());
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
    #[cfg(not(exit_private))]
    proving: bool,
    #[cfg(not(exit_private))]
    cursor: usize,
}

#[cfg(not(exit_private))]
impl Circuit {
    fn input(&mut self, x: u64) -> Side {
        let i = self.cursor;
        self.values[i] = x;
        self.cursor += 1;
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
    fn hash(&mut self, plan: &Permutation, port: usize, mut input: Vec<Side>) -> [Side; 4] {
        assert!(input.len() < 17);
        input.push(constant(1));
        input.resize(25, constant(0));
        input[16].constant |= 1 << 63;
        let mut base = state_base(port, 0);
        for (lane, x) in input.into_iter().enumerate() {
            // The path children are the first sixteen input lanes themselves.
            if port < 16 && lane < 16 {
                assert_eq!(x.terms[0].word, base + lane);
                continue;
            }
            self.values[base + lane] = eval(&x, &self.values);
            self.equal(at(base + lane), x);
        }
        for (round, rc) in plan.rc.into_iter().enumerate() {
            let next_base = state_base(port, round + 1);
            let linear: Vec<_> = (0..KECCAK_LANES)
                .map(|j| Side {
                    constant: 0,
                    terms: p3_native_trace::Plan::b_terms(&plan.rho, base, j).to_vec(),
                })
                .collect();
            for j in 0..KECCAK_LANES {
                let row = 5 * (j / 5);
                let a = xor(constant(u64::MAX), linear[row + (j + 1) % 5].clone());
                let b = linear[row + (j + 2) % 5].clone();
                let c = xor(linear[j].clone(), constant(if j == 0 { rc } else { 0 }));
                let next = if self.proving {
                    (eval(&a, &self.values) & eval(&b, &self.values)) ^ eval(&c, &self.values)
                } else {
                    0
                };
                let next_word = next_base + j;
                self.values[next_word] = next;
                self.gates[base + j] = [a, b, xor(c, at(next_word))];
            }
            base = next_base;
        }
        std::array::from_fn(|i| at(base + i))
    }
    fn build(plan: &Permutation, public: &Request, private: Option<&Opening>) -> Self {
        // Only values depend on private data. All memory positions, gates
        // and public coefficients are generated in the same order on replay.
        let mut cs = Self {
            values: vec![0; WORDS],
            gates: vec![std::array::from_fn(|_| constant(0)); ORDINARY],
            proving: private.is_some(),
            cursor: KEY_AT,
        };
        let key = private.map_or([0; 4], |w| w.key).map(|x| cs.input(x));
        let salt = private.map_or([0; 4], |w| w.salt).map(|x| cs.input(x));
        let owner = cs.hash(
            plan,
            16,
            [vec![constant(tag(b"EXIT/OWN"))], key.to_vec()].concat(),
        );
        let mut preimage = vec![constant(tag(b"EXIT/CMT"))];
        preimage.extend(public[12..18].iter().copied().map(constant));
        preimage.extend(owner);
        preimage.extend(salt);
        let note = cs.hash(plan, 17, preimage);
        let header = cs.gates.split_off(ORDINARY);
        let mut current = note.clone();
        let mut index = constant(0);
        for level in 0..16 {
            // Level-local temporaries occupy the fourth (unused) port.
            let scratch = (387 + 4 * level) * STATE_STRIDE;
            cs.cursor = scratch;
            let masks: [Side; 2] = std::array::from_fn(|bit| {
                let i = level * 2 + bit;
                let digit = private.map_or(0, |w| (w.index >> i) & 1);
                let addr = cs.cursor;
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
            let children: [[Side; 4]; 4] = std::array::from_fn(|j| {
                std::array::from_fn(|k| {
                    let word = state_base(level, 0) + 4 * j + k;
                    cs.values[word] = private.map_or(0, |w| w.path[level][j][k]);
                    at(word)
                })
            });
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
            current = cs.hash(plan, level, children.into_iter().flatten().collect());
            assert_eq!(cs.cursor, scratch + 12);
            assert_eq!(cs.gates.len(), ORDINARY + 32 * level + 25);
            cs.gates.resize_with(ORDINARY + 32 * (level + 1), || {
                std::array::from_fn(|_| constant(0))
            });
        }
        cs.gates.extend(header);
        let mut preimage = vec![constant(tag(b"EXIT/NUL"))];
        preimage.extend(public[..4].iter().copied().map(constant));
        preimage.extend(key);
        preimage.extend(note);
        preimage.push(index);
        let nf = cs.hash(plan, 18, preimage);
        for (x, &word) in current.into_iter().chain(nf).zip(&public[4..12]) {
            cs.equal(x, constant(word));
        }
        assert_eq!(cs.gates.len(), ORDINARY + 512 + 83);
        cs
    }
}

impl Circuit {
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

// Two shares of `TABLE` words: 22 bit variables, 16 packed. WHIR folds 6,
// then 4, and sends the last 6 variables: two trees, 27 queries on 18-bit
// and 18 on 18-bit indices. The first fold group covers a 64-word block,
// which is the split the screen before release needs (P3ExitGraph.lean,
// "Layout and the screen before release").
fn pcs<H: CryptographicHasher<u8, [u8; 32]> + Send + Sync>(seed: [u8; 32]) -> Pcs<H> {
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: 8,
        first_folding: 6,
        first_reduction: 2,
        folding: 4,
        commitment_ood: true,
    };
    Pcs::new(22, &params, 1, salted::factory(seed)).unwrap()
}
/// The logical shares the wiring reads: the first `WORDS` of each share.
fn logical_shares(table: &[u64]) -> Vec<u64> {
    [&table[..WORDS], &table[TABLE..TABLE + WORDS]].concat()
}
/// The opening's claim point from the wiring point (least significant
/// coordinate first, share selector last): most significant first, with the
/// committed word variable the wiring does not read at 0.
fn claim_point(mut point: Vec<F>) -> Vec<F> {
    point.reverse();
    point.insert(1, ZERO);
    point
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

/// The logical words the gate sides read.
fn used(cs: &Circuit) -> Vec<bool> {
    let mut used = vec![false; WORDS];
    for side in cs.gates.iter().flatten() {
        for term in &side.terms {
            used[term.word] = true;
        }
    }
    used
}

/// The gate sides, statement-free: `emit(gate, side, terms)`.
#[cfg(workshop_p3)]
fn forms(cs: &Circuit, emit: &mut dyn FnMut(usize, usize, &[Term])) {
    for (i, gate) in cs.gates.iter().enumerate() {
        for (side, s) in gate.iter().enumerate() {
            emit(i, side, &s.terms);
        }
    }
}

/// The gate rows of a logical table, padded to the gate domain.
fn gate_rows(cs: &Circuit, logical: &[u64]) -> Vec<[u64; 3]> {
    let mut gates: Vec<_> = cs
        .gates
        .iter()
        .map(|row| std::array::from_fn(|j| eval(&row[j], logical)))
        .collect();
    gates.resize(WORDS, [0; 3]);
    gates
}

/// What the prover commits for one withdrawal: the gate rows, the gate
/// masks, the two XOR shares of the committed table (`TABLE` words each, the
/// logical words first), and the seed of the commitment's leaf salts.
struct Committed {
    cs: Circuit,
    gates: Vec<[u64; 3]>,
    masks: Vec<F>,
    words: Vec<u64>,
    salts: [u8; 32],
}

fn committed(
    plan: &Permutation,
    public: &Request,
    opening: &Opening,
    seed: [u8; 32],
) -> Result<Committed, String> {
    let cs = Circuit::build(plan, public, Some(opening));
    let gates = gate_rows(&cs, &cs.values);
    // The local private issuer can reject a mismatched witness before
    // committing. prove_rows also checks every gate after commitment.
    #[cfg(exit_private)]
    if gates.iter().any(|&[a, b, c]| a & b != c) {
        return Err("inconsistent exit witness".into());
    }
    // Bind the private stream to the request and the whole assignment. A
    // repeated entropy value then gives unrelated masks for any other input.
    let mut bound = b"DRG-EXIT-SEED-v02\0".to_vec();
    bound.extend_from_slice(&seed);
    bound.extend(bytes(public));
    bound.extend(bytes(&cs.values));
    let mut rng = StdRng::from_seed(Keccak256Hash.hash_slice(&bound));
    bound.fill(0);
    let mut words = cs.values.clone();
    // Randomize every unused coordinate, including the explicit masks.
    let used = used(&cs);
    assert!(!used[MASK_AT..MASK_AT + 4 * 65].contains(&true));
    for (x, live) in words.iter_mut().zip(used) {
        if !live {
            *x = rng.random();
        }
    }
    words.resize_with(2 * TABLE, || rng.random());
    let masks: Vec<_> = (0..5 + 3 * ROUNDS)
        .map(|i| F::new(std::array::from_fn(|j| K::new(words[MASK_AT + 4 * i + j]))))
        .collect();
    for i in 0..TABLE {
        words[i] ^= words[i + TABLE];
    }
    let salts = rng.random();
    Ok(Committed {
        cs,
        gates,
        masks,
        words,
        salts,
    })
}

/// The packet the prover would release, before its screen.
fn attempt(
    plan: &Permutation,
    public: &Request,
    opening: &Opening,
    seed: [u8; 32],
) -> Result<(Circuit, Vec<u8>), String> {
    let Committed {
        cs,
        gates,
        masks,
        words,
        salts,
    } = committed(plan, public, opening, seed)?;
    crate::clock::mark("witness and shares");
    let ctx = context(public, plan);
    let mut ch = Challenger::from_hasher(ctx.clone(), salted::Tag::<2>);
    let pcs = pcs(salts);
    let (cap, data) = pcs
        .commit(words.clone(), &mut ch)
        .map_err(|e| format!("{e:?}"))?;
    crate::clock::mark("commitment");
    let root = cap.roots()[0];
    let mut tape = Tape::new(&ctx, &root);
    let r: Vec<_> = (0..ROUNDS).map(|_| tape.draw(&[])).collect();
    let mut u = Vec::new();
    let abc = p3_native_gate::prove_rows(&gates, &r, &masks, |msg| {
        let t = tape.draw(msg);
        u.push(t);
        t
    })?;
    crate::clock::mark("gate prover");
    let gamma = tape.draw(&abc);
    let eta = tape.draw(&[]);
    let mut point = Vec::new();
    let y = wire::prove_terms(cs.terms(&u, gamma, eta), &logical_shares(&words), |msg| {
        let t = tape.draw(msg);
        point.push(t);
        t
    })?;
    crate::clock::mark("wiring prover");
    point.rotate_left(1);
    let point = claim_point(point);
    let proof = pcs
        .open(data, &[claim(&point, y)], &[], &mut ch)
        .map_err(|e| format!("{e:?}"))?;
    crate::clock::mark("opening");
    let tail = postcard::to_allocvec(&proof).unwrap();
    let mut packet = root.to_vec();
    packet.extend(tape.rounds);
    packet.extend(encode(&[y]));
    packet.extend(tail);
    Ok((cs, packet))
}

fn prove(
    plan: &Permutation,
    public: &Request,
    opening: &Opening,
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    #[cfg_attr(not(all(workshop_p3, p3_rank_check)), allow(unused_variables))]
    let (cs, packet) = attempt(plan, public, opening, seed)?;
    // The screen before release, as for S03: it reads only the public
    // transcript of this packet, replayed by the verifier. A refusal returns
    // an error and no packet; it never retries with the same seed.
    #[cfg(all(workshop_p3, p3_rank_check))]
    screen(plan, public, &cs, &packet)
        .map_err(|why| format!("mask rank check refused this packet: {why}"))?;
    Ok(packet)
}

/// The S03 rank screen at ExitP's shape (`p3_native_hiding::EXIT`): one fold
/// group of 6 below 1,024 high positions and three kernel vectors.
#[cfg(workshop_p3)]
fn screen(
    plan: &Permutation,
    public: &Request,
    cs: &Circuit,
    packet: &[u8],
) -> Result<crate::p3_native::p3_native_hiding::Report, String> {
    use crate::p3_native::p3_native_hiding as hiding;
    let recorder = p3_exit_wire::Recorder::default();
    crate::clock::mark("packet");
    let verified = verify(plan, public, packet, recorder.clone())?;
    let (draws, words) = p3_native_ring::extract(&recorder.recorded(), [27, 18], [6, 4], 6)
        .ok_or("unexpected opening transcript")?;
    let tape = hiding::exit_tape(verified.meta, &draws, &words).map_err(|e| format!("{e:?}"))?;
    crate::clock::mark("screen: verifier replay");
    let sides = |emit: &mut dyn FnMut(usize, usize, &[Term])| forms(cs, emit);
    hiding::rank(&hiding::EXIT, &sides, used(cs), &tape).map_err(|e| format!("{e:?}"))
}

// Verification takes no secret input or externally supplied challenges.
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
struct Verified {
    opening: salted::Proof,
    point: Vec<F>,
    value: F,
    /// Gate coins, gamma, eta and the wiring point with the share selector
    /// last: the coins the screen before release reads.
    #[cfg_attr(not(workshop_p3), allow(dead_code))]
    meta: Vec<F>,
}

fn verify<H: CryptographicHasher<u8, [u8; 32]> + Send + Sync>(
    plan: &Permutation,
    public: &Request,
    packet: &[u8],
    hash: H,
) -> Result<Verified, String> {
    if !(OUTER_BYTES + 1..=200000).contains(&packet.len()) {
        return Err("bad framing".into());
    }
    #[cfg(exit_private)]
    p3_private_exit::validate(public)?;
    #[cfg(not(exit_private))]
    if public[8..12] == [0; 4]
        || public[16..18] == [0; 2]
        || public[18..] == [0; 3]
        || public[20] >> 32 != 0
    {
        return Err("bad framing or public fields".into());
    }
    let root: [u8; 32] = packet[..32].try_into().unwrap();
    let ctx = context(public, plan);
    let mut tape = Tape::new(&ctx, &root);
    let mut raw = &packet[32..OUTER_BYTES];
    let r: Vec<_> = (0..ROUNDS).map(|_| tape.draw(&[])).collect();
    let mut sum = ZERO;
    let mut eq = ONE;
    let mut u = Vec::new();
    for (i, coin) in r.iter().copied().enumerate() {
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
    let meta = [&u[..], &[gamma, eta], &point].concat();
    let cs = Circuit::build(plan, public, None);
    let (constant, weight) = wire::terminal(&cs.terms(&u, gamma, eta), &point[..ROUNDS]);
    let y = field(raw);
    if base + scale * constant != weight * y {
        return Err("wire terminal".into());
    }
    let point = claim_point(point);
    let (opening, remaining): (salted::Proof, _) =
        postcard::take_from_bytes(&packet[OUTER_BYTES..]).map_err(|_| "opening codec")?;
    if !remaining.is_empty() || postcard::to_allocvec(&opening).unwrap() != packet[OUTER_BYTES..] {
        return Err("opening framing".into());
    }
    let cap = keccak64::Commitment::new(vec![root]);
    let mut ch = Challenger::from_hasher(ctx, hash);
    let verifier = pcs([0; 32]);
    verifier.observe(&cap, &mut ch);
    verifier
        .verify(&cap, &[claim(&point, y)], &opening, &mut ch)
        .map_err(|e| format!("opening: {e:?}"))?;
    Ok(Verified {
        opening,
        point,
        value: y,
        meta,
    })
}
#[cfg(all(target_arch = "wasm32", not(exit_private)))]
mod browser {
    use super::*;
    use std::cell::RefCell;

    thread_local! {
        static ENTROPY: RefCell<[u8; 32]> = const { RefCell::new([0; 32]) };
        static PROOF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
        static CALL: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
        static KEY: RefCell<Hash> = const { RefCell::new([0;4]) };
        // request || salt || index (u32) || 16 levels of four children
        static INPUT: RefCell<[u8; 2252]> = const { RefCell::new([0;2252]) };
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn entropy_ptr() -> *mut u8 {
        ENTROPY.with(|seed| seed.borrow_mut().as_mut_ptr())
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn issue() -> usize {
        let seed = ENTROPY.with(|cell| cell.take());
        assert_ne!(seed, [0; 32]);
        let (request, witness) = fixture();
        encode_call(request, witness, seed)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn input_ptr() -> *mut u8 {
        INPUT.with(|input| input.borrow_mut().as_mut_ptr())
    }

    fn words<const N: usize>(raw: &[u8]) -> [u64; N] {
        std::array::from_fn(|i| u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap()))
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn new_owner() {
        let secret = ENTROPY.with(|cell| cell.take());
        assert_ne!(secret, [0; 32]);
        let key: Hash = words(&secret);
        let owner = keccak(&[&[tag(b"EXIT/OWN")][..], &key].concat());
        KEY.with(|cell| cell.replace(key));
        INPUT.with(|cell| cell.borrow_mut()[..32].copy_from_slice(&bytes(&owner)));
    }

    // Reconstruct the selected note and derive its nullifier inside Wasm.
    // The receiver supplies scope, root, asset, payout and destination.
    #[unsafe(no_mangle)]
    pub extern "C" fn withdraw() -> usize {
        let key = KEY.with(|cell| cell.take());
        let seed = ENTROPY.with(|cell| cell.take());
        assert_ne!(key, [0; 4]);
        assert_ne!(seed, [0; 32]);
        let (request, opening) = INPUT.with(|cell| {
            let mut input = cell.borrow_mut();
            let mut public: Request = words(&input[..168]);
            let salt: Hash = words(&input[168..200]);
            let index = u32::from_le_bytes(input[200..204].try_into().unwrap());
            let path = std::array::from_fn(|i| {
                std::array::from_fn(|j| words(&input[204 + 128 * i + 32 * j..]))
            });
            let owner = keccak(&[&[tag(b"EXIT/OWN")][..], &key].concat());
            let note = keccak(&[&[tag(b"EXIT/CMT")][..], &public[12..18], &owner, &salt].concat());
            let nf = keccak(
                &[
                    &[tag(b"EXIT/NUL")][..],
                    &public[..4],
                    &key,
                    &note,
                    &[index as u64],
                ]
                .concat(),
            );
            public[8..12].copy_from_slice(&nf);
            input[64..96].copy_from_slice(&bytes(&nf));
            (
                public,
                Opening {
                    key,
                    salt,
                    index,
                    path,
                },
            )
        });
        encode_call(request, opening, seed)
    }

    fn encode_call(request: Request, opening: Opening, seed: [u8; 32]) -> usize {
        let packet = prove(&KECCAK, &request, &opening, seed).unwrap();
        let recorder = p3_exit_wire::Recorder::default();
        let verified = verify(&KECCAK, &request, &packet, recorder.clone()).unwrap();
        let frame = p3_exit_wire::frame(&packet, &verified, recorder).unwrap();
        CALL.with(|cell| cell.replace([bytes(&request), frame.body].concat()));
        let len = packet.len();
        PROOF.with(|proof| proof.replace(packet));
        len
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn call_ptr() -> *const u8 {
        CALL.with(|data| data.borrow().as_ptr())
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn call_size() -> usize {
        CALL.with(|data| data.borrow().len())
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn proof_ptr() -> *const u8 {
        PROOF.with(|proof| proof.borrow().as_ptr())
    }
}

#[cfg(all(exit_private, not(workshop_p3)))]
fn main() -> Result<(), String> {
    p3_private_exit::run()
}

#[cfg(all(not(target_arch = "wasm32"), not(exit_private)))]
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    let plan = KECCAK;
    match args[1].as_str() {
        "plan" => p3_exit_wire::plan(dir, &plan).unwrap(),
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
            let recorder = p3_exit_wire::Recorder::default();
            let verified = verify(&plan, &request, &proof, recorder.clone()).unwrap();
            println!("cold verification {:?}", start.elapsed());
            use p3_whir::QueryOpenings;
            let whir = &verified.opening.opening;
            let [round] = whir.rounds.as_slice() else {
                panic!("expected two trees")
            };
            let QueryOpenings::Base(base) = &round.openings else {
                panic!("base")
            };
            let QueryOpenings::Extension(ext) = &whir.final_openings else {
                panic!("extension")
            };
            println!(
                "two trees: {} base queries, {} extension queries, {} base symbols, {} extension symbols, {} terminal coefficients",
                base.rows.len(),
                ext.rows.len(),
                base.rows.iter().map(Vec::len).sum::<usize>(),
                ext.rows.iter().map(Vec::len).sum::<usize>(),
                whir.final_poly.as_ref().unwrap().as_slice().len()
            );
            p3_exit_wire::export(dir, &proof, &verified, recorder).unwrap();
            for i in 0..request.len() {
                let mut changed = request;
                changed[i] ^= 1;
                assert!(verify(&plan, &changed, &proof, salted::Tag::<2>).is_err());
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
                assert!(verify(&plan, &request, &changed, salted::Tag::<2>).is_err());
            }
            let mut longer = proof.clone();
            longer.push(0);
            assert!(verify(&plan, &request, &longer, salted::Tag::<2>).is_err());
            assert!(verify(&plan, &request, &proof[..proof.len() - 1], salted::Tag::<2>).is_err());
            println!("21 public-word changes, 6 proof changes and 2 length controls refused");
        }
        _ => panic!("expected plan, issue or verify"),
    }
}

#[cfg(workshop_p3)]
pub(crate) fn issue_exit(
    statement: &[u8; 352],
    opening: &Opening,
    entropy: [u8; 32],
) -> Result<Vec<u8>, String> {
    let public = request_words(statement);
    p3_private_exit::validate(&public)?;
    prove(&KECCAK, &public, opening, entropy)
}

#[cfg(workshop_p3)]
fn request_words(s: &[u8; 352]) -> Request {
    std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().unwrap()))
}

#[cfg(workshop_p3)]
pub(crate) fn check_exit(statement: &[u8; 352], packet: &[u8]) -> Result<(), String> {
    verify(&KECCAK, &request_words(statement), packet, salted::Tag::<2>).map(|_| ())
}

#[cfg(all(workshop_p3, not(target_arch = "wasm32")))]
pub fn run_exit_tool() -> Result<(), String> {
    p3_private_exit::run()
}

#[cfg(all(test, workshop_p3))]
pub(crate) fn opening_bits() -> f64 {
    pcs::<salted::Tag<2>>([0; 32])
        .pcs()
        .readings_security(1, false)
        .unwrap()
        .error()
        .bits()
}

/// The verifier's challenger hash calls on a packet, each as u32-LE length,
/// message and digest: public data only. The EVM transcript kernel's
/// protocol labels are read from these messages.
#[cfg(workshop_p3)]
pub(crate) fn transcript(statement: &[u8; 352], packet: &[u8]) -> Result<Vec<u8>, String> {
    let recorder = p3_exit_wire::Recorder::default();
    verify(&KECCAK, &request_words(statement), packet, recorder.clone())?;
    Ok(recorder.recorded())
}

#[cfg(workshop_p3)]
pub(crate) fn evm_body(statement: &[u8; 352], packet: &[u8]) -> Result<Vec<u8>, String> {
    let recorder = p3_exit_wire::Recorder::default();
    let checked = verify(&KECCAK, &request_words(statement), packet, recorder.clone())?;
    Ok(p3_exit_wire::frame(packet, &checked, recorder)?.body)
}

/// ExitP's real prover paths at one released withdrawal, for the two
/// measurements of its screen before release (`p3_native_hiding::measured`).
#[cfg(all(test, workshop_p3, p3_salted, p3_folded, p3_rank_check, p3_rate8))]
mod measured {
    use super::*;
    use crate::p3_native::p3_native_hiding::{
        self as hiding,
        measured::{self, Fixed, Paths, Round},
    };
    use p3_exit_wire::Recorder;

    struct Withdrawal {
        cs: Circuit,
        ctx: Vec<u8>,
        /// The opening's claim point, most significant coordinate first.
        point: Vec<F>,
        root: [u8; 32],
        /// The digests of the released packet's opening, as its verifier
        /// drew them.
        digests: Vec<[u8; 32]>,
    }

    impl Paths for Withdrawal {
        fn gates(&self, logical: &[u64], r: &[F], masks: &[F], round: Round) -> [F; 3] {
            p3_native_gate::prove_rows(&gate_rows(&self.cs, logical), r, masks, round).unwrap()
        }
        fn wire(&self, shares: &[u64], u: &[F], gamma: F, eta: F, round: Round) -> F {
            wire::prove_terms(self.cs.terms(u, gamma, eta), &logical_shares(shares), round)
                .unwrap()
        }
        fn terminal(&self, u: &[F], gamma: F, eta: F, point: &[F]) -> (F, F) {
            wire::terminal(&self.cs.terms(u, gamma, eta), point)
        }
        // Commit the shares under the prover's own challenger, then answer
        // the opening's hash calls with the released packet's digests.
        fn open(&self, shares: &[u64], value: F, salts: u8) -> Vec<u8> {
            let recorder = Recorder::default();
            let mut ch = Challenger::from_hasher(self.ctx.clone(), recorder.clone());
            let pcs = pcs::<Recorder>([salts; 32]);
            let (cap, data) = pcs.commit(shares.to_vec(), &mut ch).unwrap();
            assert_ne!(cap.roots()[0], self.root);
            recorder.fix(&self.digests[recorder.digests().len()..]);
            let proof = pcs
                .open(data, &[claim(&self.point, value)], &[], &mut ch)
                .unwrap();
            assert!(recorder.drained(), "unused fixed coins");
            p3_exit_wire::algebra(&self.point, &proof).unwrap()
        }
        fn forms(&self, emit: &mut dyn FnMut(usize, usize, &[Term])) {
            forms(&self.cs, emit)
        }
    }

    /// One real ExitP packet for the payment test's withdrawal, its public
    /// tape and the prover's committed table rebuilt from the same inputs.
    fn released(entropy: [u8; 32]) -> Fixed<Withdrawal> {
        let (statement, opening) = crate::exit_opening(&crate::p3_native::sample_exit()).unwrap();
        let public = request_words(&crate::encode(&statement));
        let plan = &KECCAK;
        let packet = prove(plan, &public, &opening, entropy).unwrap();
        let Committed { cs, words, .. } = committed(plan, &public, &opening, entropy).unwrap();
        let recorder = Recorder::default();
        let verified = verify(plan, &public, &packet, recorder.clone()).unwrap();
        let (draws, index) =
            p3_native_ring::extract(&recorder.recorded(), [27, 18], [6, 4], 6).unwrap();
        let tape = hiding::exit_tape(verified.meta.clone(), &draws, &index).unwrap();
        let root: [u8; 32] = packet[..32].try_into().unwrap();
        let ctx = context(&public, plan);
        let mut outer = Tape::new(&ctx, &root);
        let r = (0..ROUNDS).map(|_| outer.draw(&[])).collect();
        let mut witness = cs.values.clone();
        witness.resize(2 * TABLE, 0);
        let fixed = Fixed {
            shape: &hiding::EXIT,
            meta: verified.meta,
            r,
            tape,
            table: words,
            witness,
            used: used(&cs),
            fields: packet[32..OUTER_BYTES].chunks_exact(24).map(field).collect(),
            value: verified.value,
            algebra: p3_exit_wire::algebra(&verified.point, &verified.opening).unwrap(),
            paths: Withdrawal {
                cs,
                ctx,
                point: verified.point,
                root,
                digests: recorder.digests(),
            },
        };
        // The packet's own table at its own coins reproduces its opening.
        assert_eq!(
            fixed.paths.open(&fixed.table, fixed.value, 1),
            fixed.algebra
        );
        fixed
    }

    /// Where the screen's high side stands on the payment test's withdrawal:
    /// the rank of each row group on the screen's columns.
    #[test]
    fn exitp_high_ranks_at_a_fixed_seed() {
        let (statement, opening) = crate::exit_opening(&crate::p3_native::sample_exit()).unwrap();
        let public = request_words(&crate::encode(&statement));
        let (cs, packet) = attempt(&KECCAK, &public, &opening, [198; 32]).unwrap();
        let recorder = Recorder::default();
        let verified = verify(&KECCAK, &public, &packet, recorder.clone()).unwrap();
        let (draws, index) =
            p3_native_ring::extract(&recorder.recorded(), [27, 18], [6, 4], 6).unwrap();
        let tape = hiding::exit_tape(verified.meta, &draws, &index).unwrap();
        let ranks = hiding::high_ranks(&hiding::EXIT, used(&cs), &tape);
        let sides = |emit: &mut dyn FnMut(usize, usize, &[Term])| forms(&cs, emit);
        let screen = hiding::rank(&hiding::EXIT, &sides, used(&cs), &tape);
        eprintln!("ExitP high side: {ranks}; screen {screen:?}");
        // Every challenger message, for the labels and offsets of the EVM
        // transcript kernel (P3ExitTranscript.lean).
        let trace = recorder.recorded();
        let mut rest = &trace[..];
        let mut call = 0;
        while !rest.is_empty() {
            let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
            let hex: String = rest[4..4 + n].iter().map(|b| format!("{b:02x}")).collect();
            eprintln!("ExitP challenger call {call} ({n} bytes): {hex}");
            rest = &rest[36 + n..];
            call += 1;
        }
        assert!(screen.is_ok(), "the screen refuses the fixed-seed packet");
    }

    /// Where a withdrawal's proving time goes: the payment test's withdrawal
    /// proved and screened three times at one seed, with the time of each
    /// prover phase and each step of the screen before release.
    #[test]
    #[ignore = "a timing: run alone, pinned to one quiet core"]
    fn exitp_prover_phase_times() {
        let (statement, opening) = crate::exit_opening(&crate::p3_native::sample_exit()).unwrap();
        let public = request_words(&crate::encode(&statement));
        for run in 0..3 {
            crate::clock::phases();
            crate::clock::mark("start");
            let packet = prove(&KECCAK, &public, &opening, [198; 32]).unwrap();
            crate::clock::mark("screen: done");
            let phases = crate::clock::phases();
            let total: f64 = phases.iter().map(|p| p.1).sum();
            eprintln!("ExitP run {run}: {} bytes, {total:.1} ms", packet.len());
            for (name, ms) in phases {
                eprintln!("  {name:<32} {ms:>10.1} ms");
            }
        }
    }

    /// The screen over `shared_kernel` beside the deployed one at the
    /// payment test's withdrawal, 8 seeds: each one's report and time.
    #[test]
    #[ignore = "a measurement over 8 proofs"]
    fn exitp_shared_kernel_beside_the_deployed_one() {
        let (statement, opening) = crate::exit_opening(&crate::p3_native::sample_exit()).unwrap();
        let public = request_words(&crate::encode(&statement));
        let mut passed = [0; 2];
        for seed in 0..8u8 {
            let (cs, packet) = attempt(&KECCAK, &public, &opening, [seed; 32]).unwrap();
            let recorder = Recorder::default();
            let verified = verify(&KECCAK, &public, &packet, recorder.clone()).unwrap();
            let (draws, index) =
                p3_native_ring::extract(&recorder.recorded(), [27, 18], [6, 4], 6).unwrap();
            let tape = hiding::exit_tape(verified.meta, &draws, &index).unwrap();
            let sides = |emit: &mut dyn FnMut(usize, usize, &[Term])| forms(&cs, emit);
            for shared in [false, true] {
                crate::clock::phases();
                crate::clock::mark("start");
                let report = hiding::rank_with(&hiding::EXIT, &sides, used(&cs), &tape, shared);
                crate::clock::mark("screen: done");
                let total: f64 = crate::clock::phases().iter().map(|p| p.1).sum();
                eprintln!("ExitP seed {seed} shared {shared}: {report:?}, screen {total:.1} ms");
                passed[shared as usize] += report.is_ok() as usize;
            }
        }
        eprintln!("ExitP screens passed over 8 seeds: deployed {}, shared {}", passed[0], passed[1]);
    }

    /// The graph's free words for a first fold of 5 over 32-word cells: per
    /// cell, the words no gate side reads and no gate mask holds, and the
    /// rank of a 5-fold restricted to them at one packet's coins (the low
    /// side needs 3). Lists the cells short of either.
    #[test]
    fn exitp_cells_for_a_first_fold_of_5() {
        let (statement, _) = crate::exit_opening(&crate::p3_native::sample_exit()).unwrap();
        let public = request_words(&crate::encode(&statement));
        let cs = Circuit::build(&KECCAK, &public, None);
        let mut reserved = used(&cs);
        for i in 0..5 + 3 * ROUNDS {
            for j in 0..3 {
                reserved[MASK_AT + 4 * i + j] = true;
            }
        }
        let coins: Vec<F> = (1..=5u64)
            .map(|i| F::new([K::new(0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i)), K::new(i), K::new(!i)]))
            .collect();
        let ranks = hiding::low_ranks(&reserved, 5, &coins);
        let spare: Vec<usize> =
            reserved.chunks_exact(32).map(|c| c.iter().filter(|u| !**u).count()).collect();
        let mut histogram = std::collections::BTreeMap::new();
        for &n in &spare {
            *histogram.entry(n).or_insert(0) += 1;
        }
        let short: Vec<(usize, usize, usize)> = (0..spare.len())
            .filter(|&c| ranks[c] < 3)
            .map(|c| (c, spare[c], ranks[c]))
            .collect();
        let whole: Vec<usize> = (0..spare.len()).filter(|&c| spare[c] == 32).collect();
        eprintln!(
            "ExitP 32-word cells: free words per cell {histogram:?}; {} free words in all, {} beyond 3 per cell; whole free cells {whole:?}; cells with rank under 3 (cell, free, rank): {short:?}",
            spare.iter().sum::<usize>(),
            spare.iter().map(|&n| n.saturating_sub(3)).sum::<usize>()
        );
    }

    /// The opening's bits and proof shape at each schedule the table
    /// compares, `BitCommitment` at log inverse rate 8, target 104.
    #[test]
    fn exitp_opening_schedules() {
        for (vars, first, reduction, folding, grinding) in [
            (22, 6, 2, 4, 0),
            (21, 6, 2, 3, 0),
            (21, 5, 2, 4, 0),
            (21, 5, 2, 4, 12),
            (21, 5, 2, 4, 16),
            (21, 4, 2, 3, 0),
        ] {
            let params = CommitmentParams {
                security_bits: 104,
                query_grinding: grinding,
                log_inv_rate: 8,
                first_folding: first,
                first_reduction: reduction,
                folding,
                commitment_ood: true,
            };
            match Pcs::<salted::Tag<2>>::new(vars, &params, 1, salted::factory([0; 32])) {
                Ok(pcs) => {
                    let bits = pcs.pcs().readings_security(1, false).map(|s| s.error().bits());
                    let shape = pcs.pcs().proof_shape(1, false);
                    eprintln!(
                        "{vars} variables, folds ({first}, {folding}), reduction {reduction}, grinding {grinding}: {bits:?} bits; {shape:?}"
                    );
                }
                Err(e) => eprintln!("{vars} variables, folds ({first}, {folding}), grinding {grinding}: {e:?}"),
            }
        }
    }

    /// How often the screen before release refuses the payment test's
    /// withdrawal: proved at 64 seeds, each outcome counted by its reason.
    #[test]
    #[ignore = "64 proofs"]
    fn exitp_screen_outcomes_over_64_seeds() {
        let (statement, opening) = crate::exit_opening(&crate::p3_native::sample_exit()).unwrap();
        let public = request_words(&crate::encode(&statement));
        let mut outcomes: Vec<(String, usize)> = Vec::new();
        for seed in 0..64u8 {
            let outcome = match prove(&KECCAK, &public, &opening, [seed; 32]) {
                Ok(_) => "released".to_string(),
                Err(why) => why,
            };
            match outcomes.iter_mut().find(|(o, _)| *o == outcome) {
                Some((_, n)) => *n += 1,
                None => outcomes.push((outcome, 1)),
            }
        }
        eprintln!("ExitP screen over 64 seeds: {outcomes:?}");
        let released = outcomes.iter().find(|(o, _)| o == "released").map_or(0, |o| o.1);
        assert!(released >= 60, "{released} of 64 released");
    }

    #[test]
    fn exitp_opening_ignores_the_modeled_kernel() {
        measured::opening_ignores_the_modeled_kernel(&released([198; 32]), "ExitP");
    }

    #[test]
    fn exitp_sampled_views_are_real_prover_outputs() {
        measured::sampled_views_are_real_prover_outputs(&released([198; 32]), "ExitP");
    }
}
