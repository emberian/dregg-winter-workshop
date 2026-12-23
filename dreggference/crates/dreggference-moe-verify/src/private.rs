// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verdicts of a routed `MXFP4` network whose weights stay with the prover.
//!
//! A [`crate::receipt`] shows the activations, and those determine the weights. Here the network is a circuit and
//! everything between its input and its verdict is witness: the weights, their block scales, the router's
//! logits, which expert was taken, the activations. The verifier has a salted Keccak-256 commitment to the weights,
//! the input and the verdict, and a hiding proof (`dsig_slab::slab_circuit`). The circuit is Lean's,
//! `Dreggference.Moe.Private.circuit`, and so are the meaning of a proof (`circuit_sound`) and that one commitment
//! is to one set of weights (`same_weights`).
//!
//! The network is small and is not the one of [`crate::net`]: features that are set or not, one expert for a
//! request, one hidden layer `max(0, x)`, no normalization. All of an expert's weights are hashed for every verdict,
//! and so are the other experts'.

use dreggference_qwen_verify::claim::{keccak, InferenceClaim, Ruling, Withdrawal, Word};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_projection::mxfp4::{BIAS, BYTES, ELEMS, MAX_SHIFT, TWICE};
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitProof};
use dsig_slab::word_ops::{ShiftOp, WordSystem};

use crate::screen::features;

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
/// Binary places an activation loses, and its largest value (Lean `clip`).
const DROPPED: u32 = 17;
const LARGEST: i64 = i16::MAX as i64;
const LANES: usize = 16;

/// The widths are multiples of 32.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Network {
    pub experts: usize,
    pub features: usize,
    pub activations: usize,
}

/// Words of a matrix of `n` blocks: two of codes for each block, then the scales, eight to a word.
fn words(n: usize) -> usize {
    2 * n + n.div_ceil(8)
}

impl Network {
    fn router_blocks(&self) -> usize {
        self.experts * self.features / ELEMS
    }

    /// Of one expert: a row of features for each activation, then the row that reads them.
    fn expert_blocks(&self) -> usize {
        (self.activations * self.features + self.activations) / ELEMS
    }

    fn expert_at(&self, e: usize) -> usize {
        words(self.router_blocks()) + e * words(self.expert_blocks())
    }

    /// Weights in all.
    pub fn weights(&self) -> usize {
        (self.router_blocks() + self.experts * self.expert_blocks()) * ELEMS
    }
}

/// The weights as the circuit has them: the codes, and each scale as a shift above the format's unit.
pub struct Weights {
    network: Network,
    words: Vec<u64>,
}

impl Weights {
    /// `router` has a row for each expert. An expert has a row for each activation and then one over the activations. All are
    /// `MXFP4` blocks of 17 bytes, a row after the other.
    pub fn new(network: Network, router: &[u8], experts: &[Vec<u8>]) -> Result<Self, String> {
        let mut all = Vec::with_capacity(network.expert_at(network.experts));
        let mut matrix = |blocks: &[u8], n: usize| {
            if blocks.len() != n * BYTES {
                return Err("a matrix of another shape");
            }
            let mut scales = vec![0; n.div_ceil(8)];
            for (k, b) in blocks.chunks_exact(BYTES).enumerate() {
                let half = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("eight bytes"));
                all.extend([half(0), half(8)]);
                let zero = b[..BYTES - 1].iter().all(|c| c & 0x77 == 0);
                let shift = if zero { 0 } else { b[BYTES - 1].wrapping_sub(BIAS) };
                if shift > MAX_SHIFT {
                    return Err("a scale outside the unit's range");
                }
                scales[k / 8] |= u64::from(shift) << (8 * (k % 8));
            }
            all.extend(scales);
            Ok(())
        };
        if experts.len() != network.experts {
            return Err("the number of experts".into());
        }
        matrix(router, network.router_blocks())?;
        experts.iter().try_for_each(|e| matrix(e, network.expert_blocks()))?;
        Ok(Weights { network, words: all })
    }

    fn opening(&self, salt: &Word) -> Vec<u64> {
        salt.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes"))).chain(self.words.iter().copied()).collect()
    }

    /// What a verifier holds of the weights. The salt must be random and stay secret.
    pub fn commitment(&self, salt: &Word) -> Word {
        let bytes: Vec<u8> = self.opening(salt).iter().flat_map(|w| w.to_le_bytes()).collect();
        keccak(&[&bytes])
    }

    /// Block `k` of the matrix of `n` blocks at word `at`, times `x`.
    fn block(&self, at: usize, n: usize, k: usize, x: &[i64]) -> i64 {
        let m = &self.words[at..];
        let shift = m[2 * n + k / 8] >> (8 * (k % 8)) & 31;
        let code = |i: usize| (m[2 * k + i / LANES] >> (4 * (i % LANES)) & 15) as usize;
        x.iter().enumerate().map(|(i, x)| x * i64::from(TWICE[code(i)])).sum::<i64>() << shift
    }

    /// The blocks from `k` on, times `x`.
    fn row(&self, at: usize, n: usize, k: usize, x: &[i64]) -> i64 {
        x.chunks_exact(ELEMS).enumerate().map(|(j, x)| self.block(at, n, k + j, x)).sum()
    }

    /// The expert that is taken, and the verdict's logit.
    pub fn run(&self, x: &[bool]) -> (usize, i64) {
        let (n, x) = (&self.network, x.iter().map(|&x| i64::from(x)).collect::<Vec<_>>());
        let q = n.features / ELEMS;
        let logits: Vec<i64> = (0..n.experts).map(|e| self.row(0, n.router_blocks(), e * q, &x)).collect();
        let taken = (0..n.experts).max_by_key(|&e| (logits[e], std::cmp::Reverse(e))).expect("an expert");
        let (at, blocks) = (n.expert_at(taken), n.expert_blocks());
        let hidden: Vec<i64> = (0..n.activations).map(|i| (self.row(at, blocks, i * q, &x).max(0) >> DROPPED).min(LARGEST)).collect();
        (taken, self.row(at, blocks, n.activations * q, &hidden))
    }
}

/// The circuit of a [`Network`].
pub struct Circuit {
    network: Network,
    circuit: LoadedSlabCircuit,
}

impl Circuit {
    /// `slbc` is what `emit-moe-private` writes for the network. Which circuit it is, is the caller's to know: [`Self::digest`].
    pub fn new(network: Network, slbc: &[u8]) -> Result<Self, String> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|e| format!("{e:?}"))?;
        let divides = [network.features, network.activations].iter().all(|n| n % ELEMS == 0);
        if !divides || network.experts == 0 || circuit.pub_io_len() != 4 + network.features / LANES + 1 {
            return Err("the circuit is of another network".into());
        }
        Ok(Circuit { network, circuit })
    }

    pub fn digest(&self) -> &[u8; 50] {
        self.circuit.digest50()
    }

    pub fn rows(&self) -> usize {
        self.circuit.word_system().num_rows()
    }

    fn public(&self, commitment: &Word, x: &[bool], suspicious: bool) -> Result<Vec<u64>, String> {
        if x.len() != self.network.features {
            return Err("the number of features".into());
        }
        let word = |b: &[u8]| u64::from_le_bytes(b.try_into().expect("eight bytes"));
        let lanes = |x: &[bool]| x.iter().enumerate().map(|(i, &x)| (if x { 15 } else { 0 }) << (4 * i)).sum::<u64>();
        Ok(commitment.chunks_exact(8).map(word).chain(x.chunks_exact(LANES).map(lanes)).chain([1 + u64::from(suspicious)]).collect())
    }

    /// Every word of the trace: the public words and the opening, and the rest from the rows.
    fn trace(&self, public: &[u64], opening: &[u64]) -> Result<Vec<u64>, String> {
        let first = self.circuit.pub_io_words().iter().max().expect("public words") + 1;
        let given = self.circuit.pub_io_words().iter().copied().zip(public.iter().copied());
        solve(self.circuit.word_system(), given.chain((first..).zip(opening.iter().copied())))
    }

    /// Whether the weights' trace with this verdict satisfies the circuit: for tests, without a proof.
    pub fn satisfied(&self, weights: &Weights, salt: &Word, x: &[bool], suspicious: bool) -> Result<bool, String> {
        let public = self.public(&weights.commitment(salt), x, suspicious)?;
        Ok(self.circuit.check_witness(&public, &self.trace(&public, &weights.opening(salt))?).is_ok())
    }

    /// The verdict on `x`, whether it is suspicious, and its proof. The proof is for `context`.
    pub fn prove(&self, weights: &Weights, salt: &Word, x: &[bool], context: &[u8]) -> Result<(bool, Vec<u8>), String> {
        if weights.network != self.network || x.len() != self.network.features {
            return Err("weights of another network".into());
        }
        let suspicious = weights.run(x).1 > 0;
        let public = self.public(&weights.commitment(salt), x, suspicious)?;
        let trace = self.trace(&public, &weights.opening(salt))?;
        let mut rng = XofRng::from_os().map_err(|e| e.to_string())?;
        let proof = prove_slab_circuit(&self.circuit, &public, &trace, context, PROFILE, Destination::Offchain, &mut rng);
        Ok((suspicious, proof.map_err(|e| format!("{e:?}"))?.to_wire_bytes()))
    }

    /// Whether the committed weights call `x` what is claimed.
    pub fn verify(&self, commitment: &Word, x: &[bool], suspicious: bool, context: &[u8], proof: &[u8]) -> Result<(), String> {
        let proof = SlabCircuitProof::from_wire_bytes(proof).map_err(|e| format!("{e:?}"))?;
        let public = self.public(commitment, x, suspicious)?;
        verify_slab_circuit(&self.circuit, &public, context, PROFILE, Destination::Offchain, &proof).map_err(|e| format!("{e:?}"))
    }
}

/// The words that `given` and the rows determine. A row gives its one unknown word when that is a bare term of `c`, and beside it stands
/// only shifted left: then each of its bits follows from lower ones, as in an addition's carries.
fn solve(system: &WordSystem, given: impl Iterator<Item = (usize, u64)>) -> Result<Vec<u64>, String> {
    let (rows, n) = (system.num_rows(), system.word_count);
    let terms = |r: usize| (0..3).flat_map(move |side| system.row_terms(r, side).iter().map(move |t| (side, t.word_index(), t.shift_op())));
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); n];
    (0..rows).for_each(|r| terms(r).for_each(|(_, w, _)| readers[w].push(r)));
    let (mut words, mut known) = (vec![0u64; n], vec![false; n]);
    for (w, v) in given {
        if w >= n || known[w] {
            return Err("a given word".into());
        }
        (words[w], known[w]) = (v, true);
    }
    // Every row once, and again when a word it names is found.
    let mut turn: Vec<usize> = (0..rows).rev().collect();
    while let Some(r) = turn.pop() {
        let Some((_, x, _)) = terms(r).find(|t| !known[t.1]) else { continue };
        let mut bare = 0;
        let fits = terms(r).filter(|t| !known[t.1]).all(|(side, w, op)| {
            bare += u32::from(op == ShiftOp::Id);
            w == x && if op == ShiftOp::Id { side == 2 } else { matches!(op, ShiftOp::Sll(1..)) }
        });
        if !fits || bare != 1 {
            continue;
        }
        loop {
            let [a, b, c] = system.eval_flat_row(r, &words);
            let wrong = (a & b) ^ c;
            if wrong == 0 {
                break;
            }
            words[x] ^= wrong;
        }
        known[x] = true;
        turn.extend(readers[x].iter().rev());
    }
    match known.iter().filter(|&&k| !k).count() {
        0 => Ok(words),
        left => Err(format!("{left} words are not determined")),
    }
}

/// A screening service whose model is private: the gate pins the commitment.
pub struct PrivateScreen {
    circuit: Circuit,
    commitment: Word,
    model: Word,
    policy: Word,
}

impl PrivateScreen {
    pub fn new(circuit: Circuit, commitment: Word) -> Self {
        let model = keccak(&[b"dreggference/private-screen/model/v1", circuit.digest(), &commitment]);
        let policy = keccak(&[b"dreggference/private-screen/policy/v1;constant,new,old,tenth,-tenth,half,-half;positive=suspicious"]);
        PrivateScreen { circuit, commitment, model, policy }
    }

    pub fn claim(&self, w: &Withdrawal, ruling: Ruling) -> InferenceClaim {
        InferenceClaim {
            model: self.model,
            input: w.input_commitment(),
            output: keccak(&[&ruling.output()]),
            policy: self.policy,
            context: w.context(),
        }
    }

    /// The features, and what the proof absorbs beside them.
    fn question(&self, w: &Withdrawal) -> (Vec<bool>, Word) {
        let x = features(w, self.circuit.network.features).iter().map(|&x| x != 0).collect();
        (x, keccak(&[b"dreggference/private-screen/request/v1", &self.model, &self.policy, &w.input_commitment(), &w.context()]))
    }

    /// The ruling and its evidence: a byte for the ruling, then the proof.
    pub fn prove(&self, weights: &Weights, salt: &Word, w: &Withdrawal) -> Result<(Ruling, Vec<u8>), String> {
        if weights.commitment(salt) != self.commitment {
            return Err("other weights than the screen's".into());
        }
        let (x, context) = self.question(w);
        let (suspicious, proof) = self.circuit.prove(weights, salt, &x, &context)?;
        Ok((ruling(suspicious), [&[suspicious.into()], &proof[..]].concat()))
    }

    pub fn rule(&self, w: &Withdrawal, evidence: &[u8]) -> Result<Ruling, String> {
        let (suspicious, proof) = match evidence.split_first() {
            Some((&s @ (0 | 1), proof)) => (s == 1, proof),
            _ => return Err("evidence of another kind".into()),
        };
        let (x, context) = self.question(w);
        self.circuit.verify(&self.commitment, &x, suspicious, &context, proof)?;
        Ok(ruling(suspicious))
    }
}

fn ruling(suspicious: bool) -> Ruling {
    if suspicious { Ruling::Suspicious } else { Ruling::Clean }
}
