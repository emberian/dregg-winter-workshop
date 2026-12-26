// SPDX-License-Identifier: AGPL-3.0-or-later
//! Brains: minds that a keeper runs and proves (Lean `PanZk.Zkvm.SovereignMind`).
//!
//! A brain is a circuit whose public words are the prompt's ([`Given`]) and then those of the thought ([`read`]). Whoever makes the episode runs it ([`Brain::prove`]) and shows
//! the words that it gave with a proof; a receiver checks the proof ([`Brain::verify`]) and runs nothing. A circuit that Lean's `RvsdgSlab.ofRegion` makes has one answer to
//! a prompt (`circuit_thinks`), so the keeper has no say in it.
//!
//! [`Brain::letters`] is a network that reads the text of a letter (Lean `Net.region`). Its weights are from `examples/agent_mind_train.rs`.

use std::sync::{Arc, OnceLock};

use dsig_binfield::Destination;
use dsig_binfield::pcs::BinTarget;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent, verify_slab_circuit_transparent};

use super::{Act, Agent, Cut, Digest, Letter};
use crate::bushel_host::digest50;
use crate::soonvar::{PipelineMode, SoonPortHeader};

/// Letters of a cut, words of a letter, words of the memory, and acts of a thought, at most.
pub const LETTERS: usize = 8;
pub const WORDS: usize = 16;
const MEMORY: usize = 8;
const ACTS: usize = 8;
const ACT: usize = 10;
/// Words of a prompt and of a thought (Lean `inCount`, `readThought`).
pub const GIVEN: usize = 24 + LETTERS * (9 + WORDS);
const GIVES: usize = 1 + MEMORY + ACTS * ACT;
/// Bytes of a brain's circuit and of its run order, at most.
pub const MOST_BRAIN: usize = 1 << 20;
const TARGET: BinTarget = BinTarget::Everyday80;
const CONTEXT: &[u8] = b"SSQ/AGENT/BRAIN/v1";

/// What a keeper shows of a brain's thought: the words that it gave, and the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub words: Vec<u64>,
    pub proof: Vec<u8>,
}

/// A brain, by its circuit (`SLBC`) and the order in which a keeper computes the circuit's words (`SLRN`).
pub struct Brain {
    circuit: LoadedSlabCircuit,
    slbc: Vec<u8>,
    slrn: Vec<u8>,
    key: Digest,
}

impl std::fmt::Debug for Brain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Brain(")?;
        self.digest()[..8].iter().try_for_each(|b| write!(f, "{b:02x}"))?;
        f.write_str(")")
    }
}

impl PartialEq for Brain {
    fn eq(&self, o: &Self) -> bool {
        self.parts() == o.parts()
    }
}

pub(super) fn key_words(k: &Digest) -> impl Iterator<Item = u64> + '_ {
    k.chunks(8).map(|c| {
        let mut w = [0; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

fn key_of_words(w: &[u64]) -> Digest {
    let mut b = w.iter().flat_map(|w| w.to_le_bytes());
    std::array::from_fn(|_| b.next().unwrap_or(0))
}

fn padded(out: &mut Vec<u64>, l: &[u64], n: usize) {
    let end = out.len() + n;
    out.extend(l);
    out.resize(end, 0);
}

/// The words of a prompt (Lean `inWords`).
pub fn given(s: &Agent, cut: &Cut, seed: &Digest) -> Result<Vec<u64>, String> {
    if cut.letters.len() > LETTERS || cut.letters.iter().any(|l| l.words.len() > WORDS) {
        return Err("more than a brain can read".into());
    }
    // Reflex counters beyond the brain's eight input words stay in the agent until its next thought.
    let memory = &s.memory[..s.memory.len().min(MEMORY)];
    let mut w: Vec<u64> = key_words(seed).collect();
    w.extend([s.episode, cut.slot, s.spent, cut.budget, cut.places, cut.reward, u64::from(cut.woke), memory.len() as u64]);
    padded(&mut w, memory, MEMORY);
    w.push(cut.letters.len() as u64);
    let none = Letter { sender: [0; 50], words: vec![], fee: 0 };
    for l in cut.letters.iter().chain(std::iter::repeat(&none)).take(LETTERS) {
        w.extend(key_words(&l.sender));
        w.extend([l.fee, l.words.len() as u64]);
        padded(&mut w, &l.words, WORDS);
    }
    Ok(w)
}

/// The bytes of four words, the low ones first.
fn words4(w: [u64; 4]) -> [u8; 32] {
    let mut b = w.iter().flat_map(|w| w.to_le_bytes());
    std::array::from_fn(|_| b.next().unwrap_or(0))
}

/// The memory after and the acts that a brain's words are (Lean `readThought`, `readActAt`).
///
/// An act has a place of ten words: its number, a key, and two more. An act that needs more words goes on in the places after it, each of which begins with an `8`
/// and gives nine words: the words of a letter after the first place's count, the rest of a promise's header in two places, and the assets and amounts of a payment
/// in pairs. A place that begins with an `8` is itself no act.
pub fn read(words: &[u64]) -> (Vec<u64>, Vec<Act>) {
    let n = words.first().copied().unwrap_or(0);
    let memory = words.iter().skip(1)
        .take(MEMORY.min(usize::try_from(n).unwrap_or(MEMORY)))
        .copied().collect();
    let mut acts = Vec::new();
    decode_acts(words, |_, a| acts.push(a));
    (memory, acts)
}

fn decode_acts(words: &[u64], mut emit: impl FnMut(usize, Act)) {
    let acts = words.get(1 + MEMORY..).unwrap_or(&[]);
    let place = |i: usize| -> &[u64] { &acts[(ACT * i).min(acts.len())..(ACT * i + ACT).min(acts.len())] };
    let first = |p: &[u64]| p.first().copied().unwrap_or(0);
    // The words of the places from `i` on that go on from the act before them (Lean `collectContWords`).
    let more = |i: usize| -> Vec<u64> { (i..ACTS).map(place).take_while(|p| first(p) == 8).flat_map(|p| p.iter().skip(1).copied()).collect() };
    let act = |i: usize| {
        let p = place(i);
        let at = |j: usize| p.get(j).copied().unwrap_or(0);
        let (key, lamports, last) = (key_of_words(&p[p.len().min(1)..p.len().min(8)]), at(8), at(9));
        Some(match at(0) {
            1 => Act::Pay { to: key, lamports },
            2 => Act::Send { to: key, lamports },
            3 if i + 1 < ACTS && first(place(i + 1)) == 8 => {
                let n = usize::try_from(last).unwrap_or(usize::MAX).min(WORDS * 4);
                Act::Write { to: key, words: more(i + 1).into_iter().take(n).collect(), fee: lamports }
            }
            3 => Act::Write { to: key, words: vec![last], fee: lamports },
            4 => Act::Wake { after: last },
            5 => Act::Become { mind: key },
            6 if i + 2 < ACTS && first(place(i + 1)) == 8 && first(place(i + 2)) == 8 => {
                let (a, b) = (place(i + 1), place(i + 2));
                let (a, b) = (|j: usize| a.get(j).copied().unwrap_or(0), |j: usize| b.get(j).copied().unwrap_or(0));
                let mode = match last {
                    0 => PipelineMode::Arg,
                    1 => PipelineMode::CalleeTarget,
                    _ => return None,
                };
                Act::Soon(SoonPortHeader {
                    soon_id: lamports,
                    mode,
                    constraint_book_vk: key,
                    full_membrane_root: words4([a(3), a(4), a(5), a(6)]),
                    open_era: a(1),
                    expiry_era: a(2),
                    stapled_value_digest: words4([a(7), a(8), a(9), b(1)]),
                    lattice_bound_digest: words4([b(2), b(3), b(4), b(5)]),
                })
            }
            7 => Act::Ask { request: key, lamports },
            9 => {
                let (count, pairs) = (lamports.min(4) as usize, more(i + 1));
                if count == 0 || 2 * count > pairs.len() {
                    return None;
                }
                Act::PayVec { to: key, deltas: (0..count).map(|k| (pairs[2 * k], pairs[2 * k + 1])).collect() }
            }
            _ => return None,
        })
    };
    for i in 0..ACTS {
        if let Some(a) = act(i) {
            emit(i, a);
        }
    }
}

/// The places of a brain's words that hold an act. The network that reads letters has at each what it does about the letter there.
pub fn places(words: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    decode_acts(words, |i, _| out.push(i as u64));
    out
}

impl Brain {
    pub fn load(slbc: Vec<u8>, slrn: Vec<u8>) -> Result<Self, String> {
        if slbc.len() > MOST_BRAIN || slrn.len() > MOST_BRAIN {
            return Err("a brain larger than a receiver takes".into());
        }
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).map_err(|e| format!("a brain's circuit: {e:?}"))?;
        if circuit.pub_io_len() != GIVEN + GIVES {
            return Err("a circuit that is no brain: its public words are not a prompt's and a thought's".into());
        }
        let key = digest50(b"solana-squared.agent-brain/v2", &[circuit.digest50(), &slrn]);
        Ok(Brain { circuit, slbc, slrn, key })
    }

    /// The network that reads letters. A letter for it is a `1`, the lamports that it asks for, and its text ([`letter`]).
    pub fn letters() -> &'static Arc<Brain> {
        static B: OnceLock<Arc<Brain>> = OnceLock::new();
        B.get_or_init(|| {
            let (c, r) = (include_bytes!("../../../artifacts/agent_mind/letters.slbc"), include_bytes!("../../../artifacts/agent_mind/letters.slrn"));
            Arc::new(Brain::load(c.to_vec(), r.to_vec()).expect("the network that Lean emits"))
        })
    }

    /// The key that an agent has this brain by: a digest of the circuit and of its run order, so whoever has the key has what it takes to run the brain.
    pub fn digest(&self) -> Digest {
        self.key
    }

    pub fn parts(&self) -> (&[u8], &[u8]) {
        (&self.slbc, &self.slrn)
    }

    fn run(&self, given: &[u64]) -> Result<(Vec<u64>, Vec<u64>), String> {
        let w = self.circuit.run(&self.slrn, given).map_err(|e| format!("a brain's run: {e:?}"))?;
        let public = self.circuit.pub_io_words().iter().map(|i| w[*i]).collect();
        Ok((w, public))
    }

    /// What the brain gives on a prompt's words.
    pub fn think(&self, given: &[u64]) -> Result<Vec<u64>, String> {
        Ok(self.run(given)?.1.split_off(GIVEN))
    }

    pub fn prove(&self, given: &[u64]) -> Result<Shown, String> {
        let (w, public) = self.run(given)?;
        // Nothing here is hidden, and the proof is the same whoever makes it.
        let mut rng = XofRng::from_seed(*blake3::hash(&public.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>()).as_bytes());
        let proof = prove_slab_circuit_transparent(&self.circuit, &public, &w, CONTEXT, TARGET, Destination::Offchain, &mut rng).map_err(|e| format!("a brain's proof: {e:?}"))?;
        Ok(Shown { words: public[GIVEN..].to_vec(), proof: proof.to_bytes() })
    }

    pub fn verify(&self, given: &[u64], shown: &Shown) -> Result<(), String> {
        if given.len() != GIVEN || shown.words.len() != GIVES {
            return Err("not the words of a prompt and a thought".into());
        }
        let proof = SlabCircuitTransparentProof::from_bytes(&shown.proof).ok_or("not a proof")?;
        let public = [given, &shown.words].concat();
        verify_slab_circuit_transparent(&self.circuit, &public, CONTEXT, TARGET, Destination::Offchain, &proof).map_err(|e| format!("not what the brain gives: {e:?}"))
    }
}

/// The words of a letter that asks the network for `lamports`.
pub fn letter(lamports: u64, text: &str) -> Vec<u64> {
    let mut w = vec![1, lamports];
    w.extend(text.as_bytes().chunks(8).map(|c| {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(b)
    }));
    w.truncate(WORDS);
    w
}
