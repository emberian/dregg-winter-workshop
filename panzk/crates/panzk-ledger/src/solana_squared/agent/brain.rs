// SPDX-License-Identifier: AGPL-3.0-or-later
//! Brains: minds that a keeper runs and proves (Lean `PanZk.Zkvm.SovereignMind`).
//!
//! A brain is a circuit whose public words are the prompt's ([`Given`]) and then those of the thought ([`read`]). Whoever makes the episode runs it ([`Brain::prove`]) and shows
//! the words that it gave with a proof; a receiver checks the proof ([`Brain::verify`]) and runs nothing. A circuit that Lean's `RvsdgSlab.ofRegion` makes has one answer to
//! a prompt (`circuit_thinks`), so the keeper has no say in it.
//!
//! [`Brain::letters`] is a network that reads the text of a letter (Lean `Net.region`). Its weights are from `examples/agent_mind_train.rs`.

pub mod caps;

use std::sync::{Arc, OnceLock};

use dsig_binfield::{BinZkProfile, Destination};
use dsig_slab::rv_cfg::{RvCfgShape, RvCfgVerifyingKey};
use dsig_binfield::pcs::BinTarget;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent, verify_slab_circuit_transparent};

use super::brain_book::{self, HidingBrain};
use super::{Act, Agent, Cut, Digest, Key, Letter};
use crate::solana_squared::step::{Root, short};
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
/// What the first part of a brain with a `verifier.desc` begins with; the circuit's length is after it.
pub const HIDING: &[u8; 8] = b"SSQBHD01";
/// Bytes of a first part, at most: a circuit and a descriptor.
pub const MOST_PART: usize = 5 << 20;
const TARGET: BinTarget = BinTarget::Everyday80;
const CONTEXT: &[u8] = b"SSQ/AGENT/BRAIN/v1";

/// What a keeper shows of a brain's thought: the words that it gave, and the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub words: Vec<u64>,
    pub proof: Vec<u8>,
}

enum Engine {
    Words(LoadedSlabCircuit),
    Rv64 { vk: RvCfgVerifyingKey, shape: RvCfgShape, outputs: usize },
    /// One whose thought a batch's proof takes in ([`super::brain_book`]).
    Hiding(Box<HidingBrain>),
}

/// The two registered parts are SLBC/SLRN, RVCFGK01/SSQBRV01, or [`HIDING`] with an SLBC and its
/// `verifier.desc`/SLRN. The spend rules outside are the same for all. The first two use one prompt and
/// thought decoder, the last those of [`super::brain_book`].
pub struct Brain {
    engine: Engine,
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

/// What an episode asks a brain: the agent at `me` as it is, what was cut, and the draw with the seed that is made of all of it.
pub struct Prompt<'a> {
    pub me: &'a Key,
    pub agent: &'a Agent,
    pub cut: &'a Cut,
    pub draw: Root,
    pub seed: Digest,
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
        let part = |b: &[u8]| b.len() <= MOST_BRAIN;
        if slbc.starts_with(HIDING) {
            return Err("a hiding circuit needs its locally installed verifier".into());
        }
        if !part(&slbc) || !part(&slrn) {
            return Err("a brain larger than a receiver takes".into());
        }
        if slbc.starts_with(b"RVCFGK01") {
            return Self::load_rv64(slbc, slrn);
        }
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).map_err(|e| format!("a brain's circuit: {e:?}"))?;
        if circuit.pub_io_len() != GIVEN + GIVES {
            return Err("a circuit that is no brain: its public words are not a prompt's and a thought's".into());
        }
        let key = digest50(b"solana-squared.agent-brain/v2", &[circuit.digest50(), &slrn]);
        Ok(Brain { engine: Engine::Words(circuit), slbc, slrn, key })
    }

    /// The brain whose thoughts a batch's proof takes in.
    pub fn of(b: HidingBrain) -> Self {
        let n = u32::try_from(b.slbc.len()).expect("a circuit that was loaded");
        let slbc = [&HIDING[..], &n.to_le_bytes(), &b.slbc, &b.desc_bytes].concat();
        Brain { slbc, slrn: b.slrn.clone(), key: b.mind_key(), engine: Engine::Hiding(Box::new(b)) }
    }

    pub fn hiding(&self) -> Option<&HidingBrain> {
        if let Engine::Hiding(b) = &self.engine { Some(b) } else { None }
    }

    /// What the brain is shown of an episode.
    fn asked(&self, p: &Prompt<'_>) -> Result<Vec<u64>, String> {
        if self.hiding().is_some() { brain_book::in_words(&short(p.me), p.agent, p.cut, &p.draw) } else { given(p.agent, p.cut, &p.seed) }
    }

    /// The brain's thought of an episode, with its proof.
    pub fn prove_episode(&self, p: &Prompt<'_>) -> Result<Shown, String> {
        let given = self.asked(p)?;
        let Some(b) = self.hiding() else { return self.prove(&given) };
        b.prove(&given, &brain_book::context(&p.seed)).map(|(words, proof)| Shown { words, proof })
    }

    /// The memory and the acts that `shown` says the brain thought in an episode, if its proof shows it.
    pub fn thought(&self, p: &Prompt<'_>, shown: &Shown) -> Result<(Vec<u64>, Vec<Act>), String> {
        let given = self.asked(p)?;
        let Some(b) = self.hiding() else { return self.verify(&given, shown).map(|()| read(&shown.words)) };
        b.verify(&given, &shown.words, &brain_book::context(&p.seed), &shown.proof)?;
        Ok(brain_book::read_thought(&shown.words))
    }

    /// The places of its words that hold an act ([`places`]). A brain with a `verifier.desc` has two, which say nothing of letters.
    pub fn places(&self, words: &[u64]) -> Vec<u64> {
        if self.hiding().is_some() { vec![] } else { places(words) }
    }

    /// The network that reads letters. A letter for it is a `1`, the lamports that it asks for, and its text ([`letter`]).
    pub fn letters() -> &'static Arc<Brain> {
        static B: OnceLock<Arc<Brain>> = OnceLock::new();
        B.get_or_init(|| {
            let (c, r) = (include_bytes!("../../../../panzk-zkvm/artifacts/agent_mind/letters.slbc"), include_bytes!("../../../../panzk-zkvm/artifacts/agent_mind/letters.slrn"));
            Arc::new(Brain::load(c.to_vec(), r.to_vec()).expect("the network that Lean emits"))
        })
    }

    /// The mind key. For a hiding child this is the widened descriptor name.
    pub fn digest(&self) -> Digest {
        self.key
    }

    pub fn parts(&self) -> (&[u8], &[u8]) {
        (&self.slbc, &self.slrn)
    }

    fn run(&self, given: &[u64]) -> Result<(Vec<u64>, Vec<u64>), String> {
        let Engine::Words(circuit) = &self.engine else { return Err("an RV64 keeper must supply rv-cfg-wit via prove_rv64".into()) };
        let w = circuit.run(&self.slrn, given).map_err(|e| format!("a brain's run: {e:?}"))?;
        let public = circuit.pub_io_words().iter().map(|i| w[*i]).collect();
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
        let Engine::Words(circuit) = &self.engine else { return Err("expected a word brain".into()) };
        let proof = prove_slab_circuit_transparent(circuit, &public, &w, CONTEXT, TARGET, Destination::Offchain, &mut rng).map_err(|e| format!("a brain's proof: {e:?}"))?;
        Ok(Shown { words: public[GIVEN..].to_vec(), proof: proof.to_bytes() })
    }

    pub fn verify(&self, given: &[u64], shown: &Shown) -> Result<(), String> {
        if given.len() != GIVEN || shown.words.len() != GIVES {
            return Err("not the words of a prompt and a thought".into());
        }
        let circuit = match &self.engine {
            Engine::Words(circuit) => circuit,
            Engine::Hiding(_) => return Err("a thought that is checked with its episode".into()),
            Engine::Rv64 { vk, shape, outputs } => {
                if shown.words[*outputs..].iter().any(|&w| w != 0) {
                    return Err("nonzero thought padding".into());
                }
                let prompt = rv_bytes(given);
                return vk.verify_bound(&rv_bytes(&shown.words[..*outputs]), shape, BinZkProfile::Standard128,
                    (&prompt, prompt.len()), &shown.proof).map_err(|e| format!("RV64 thought: {e:?}"));
            }
        };
        let proof = SlabCircuitTransparentProof::from_bytes(&shown.proof).ok_or("not a proof")?;
        let public = [given, &shown.words].concat();
        verify_slab_circuit_transparent(circuit, &public, CONTEXT, TARGET, Destination::Offchain, &proof).map_err(|e| format!("not what the brain gives: {e:?}"))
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

fn rv_bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

impl Brain {
    /// Register the key and Mosaic metadata produced by rv-cfg-key on a reviewed ELF.
    /// The public room is a power of two per region, one for RAM, and a 4 KiB
    /// stack. The guest emits exactly `outputs` little-endian words of the thought.
    pub fn rv64(key: Vec<u8>, mosaic: &[u8], lanes: &[usize], memory: usize, outputs: usize) -> Result<Self, String> {
        if !(1..=GIVES).contains(&outputs) || lanes.len() > 4096 || mosaic.len() > MOST_BRAIN {
            return Err("invalid RV64 brain dimensions".into());
        }
        let mut policy = b"SSQBRV01".to_vec();
        policy.push(outputs as u8);
        policy.extend((lanes.len() as u32).to_le_bytes());
        for &n in std::iter::once(&memory).chain(lanes) {
            if !n.is_power_of_two() || n > 4096 {
                return Err("invalid RV64 room".into());
            }
            policy.push(n.trailing_zeros() as u8);
        }
        policy.extend(mosaic);
        Self::load(key, policy)
    }

    fn load_rv64(slbc: Vec<u8>, slrn: Vec<u8>) -> Result<Self, String> {
        let bad = "invalid RV64 brain policy";
        let b = slrn.strip_prefix(b"SSQBRV01").ok_or(bad)?;
        let outputs = usize::from(*b.first().ok_or(bad)?);
        let count = u32::from_le_bytes(b.get(1..5).ok_or(bad)?.try_into().unwrap()) as usize;
        if !(1..=GIVES).contains(&outputs) || !(1..=4096).contains(&count) {
            return Err(bad.into());
        }
        let logs = b.get(5..6 + count).ok_or(bad)?;
        if logs.iter().any(|&x| x > 12) {
            return Err(bad.into());
        }
        let vk = RvCfgVerifyingKey::from_bytes(&slbc, &b[6 + count..]).map_err(|e| format!("RV64 brain key: {e:?}"))?;
        let lanes: Vec<usize> = logs[1..].iter().map(|x| 1usize << x).collect();
        if vk.region_count() != count || lanes.iter().sum::<usize>() > 4096 {
            return Err(bad.into());
        }
        let shape = RvCfgShape {
            lanes,
            memory: 1 << logs[0],
            input: (GIVEN * 8).next_power_of_two(),
            pages: vk.pages((0x7ff00000 - 4096..0x7ff00000).step_by(8)).map_err(|e| format!("RV64 stack: {e:?}"))?,
        };
        let key = digest50(b"solana-squared.agent-rvcfg/v1", &[&vk.vk_digest(), &slrn]);
        Ok(Self { engine: Engine::Rv64 { vk, shape, outputs }, slbc, slrn, key })
    }

    /// Run rv-cfg-wit locally on the exact little-endian prompt returned by
    /// `Agent::rv64_prompt`. Only the returned `Shown` goes on the wire.
    pub fn prove_rv64(&self, prompt: &[u8], witness: &[u8]) -> Result<Shown, String> {
        let Engine::Rv64 { vk, shape, outputs } = &self.engine else { return Err("not an RV64 brain".into()) };
        if prompt.len() != 8 * GIVEN {
            return Err("wrong prompt length".into());
        }
        let mut rng = XofRng::from_os().map_err(|e| format!("RV64 entropy: {e:?}"))?;
        let (out, proof) = vk.prove_bound(witness, shape, BinZkProfile::Standard128, (prompt, prompt.len()), &mut rng)
            .map_err(|e| format!("RV64 brain proof: {e:?}"))?;
        if out.len() != 8 * outputs {
            return Err("wrong RV64 thought length".into());
        }
        let mut words: Vec<_> = out.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
        words.resize(GIVES, 0);
        Ok(Shown { words, proof })
    }
}

impl Agent {
    /// The input of a keeper's guest, derived again by every receiver in `Agent::episode`.
    pub fn rv64_prompt(&self, terms: &super::Terms, me: &super::Key, slot: u64, opening: &super::Opening, host: &super::Host) -> Result<Vec<u8>, String> {
        let super::Mind::Vk(key) = &self.mind else { return Err("a reflex".into()) };
        let brain = host.brain(key).ok_or("unknown brain")?;
        if !matches!(brain.engine, Engine::Rv64 { .. }) {
            return Err("not an RV64 brain".into());
        }
        let p = self.ready(terms, me, slot, opening, host)?;
        Ok(rv_bytes(&given(self, p.cut, &p.seed)?))
    }
}
