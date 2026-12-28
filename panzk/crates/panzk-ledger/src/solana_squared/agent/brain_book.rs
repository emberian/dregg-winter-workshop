// SPDX-License-Identifier: AGPL-3.0-or-later
//! The lane-18 agent program for a hiding child. The native receiver verifies
//! the proof on the circuit and the seed before reading either act. The VM
//! also checks the proof, the prompt and the resulting state.
//!
//! Only local installations supply verifier code. A proof for one test input
//! checks compatibility but cannot authenticate an arbitrary uploaded program.
//! The bit-causal check applies to installed circuits too, including the
//! two-asset rebalancer (Lean `Sovereign.BrainAbi.circuitBitCausal_unique`).

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::OnceLock;

use dsig_binfield::BinExt192;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, machine};

use super::book::{Heap, ROOM_DEPTH, ROOM_LETTERS, ROOM_WORDS};
use super::digest::{self, low};
use super::{Act, Agent, AgentLeg, Beacon, BeaconTree, Brain, Cut, Digest, Letter, Mind, Move, Opening, Terms};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::bounty_hunter::{Circuit as SlbcCircuit, Form, Order as SlrnOrder, Row as SlbcRow};
use crate::solana_squared::step::closing::Place;
use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof, hiding};
use crate::solana_squared::step::{Root, ZERO, h, short, wide};
use crate::verifier_machine::Descriptor;

/// Directory name of `SovereignBrainBook`'s proof shape under `artifacts/sem_vm/verifier/`.
pub const SHAPE: &str = "agent-brain";
/// Directory name of the default two-asset threshold-rebalancer brain's hiding descriptor.
pub const REBALANCER_SHAPE: &str = "agent-rebalancer";

/// Compact hiding-child brain ABI (Lean `PanZk.Zkvm.Sovereign.BrainAbi`).
pub const BRAIN_IN_WORDS: usize = 26;
pub const BRAIN_OUT_WORDS: usize = 18;
pub const BRAIN_PUB_WORDS: usize = BRAIN_IN_WORDS + BRAIN_OUT_WORDS;
pub const BRAIN_CTX_BYTES: usize = 32;
pub const BRAIN_MAX_MEMORY: usize = 2;

const FUEL: u64 = 1 << 32;
// Region IDs (Lean `SovereignBrainBook/Program.lean`)
pub const R_ENTRY: u64 = 9;
pub const R_MAIL: u64 = 12;
pub const R_FUND: u64 = 13;
pub const R_CUT: u64 = 14;
pub const R_CRANK: u64 = 15;
pub const R_PASS: u64 = 16;
pub const R_COLLECT: u64 = 17;
pub const R_LAPSE: u64 = 18;

// Fixed heap cell offsets (Lean `SovereignBrainBook/Program.lean`)
const C_T: usize = 0;
const C_TX: usize = 14;
const C_AT: usize = 16;
const C_ME: usize = 18;
const C_INST: usize = 20;
const C_OLD: usize = 22;
const C_NEW: usize = 42;
const C_ARG: usize = 62;
const C_X: usize = 64;
const C_DRAW: usize = 72;
const C_BRAIN_DESC: usize = 76;
const C_BRAIN_PTR: usize = 78;
const C_OBS_SENDER: usize = 80;
const C_OBS_WORDS: usize = 82;
const C_ASSET_ARG: usize = 84;
const C_ASSET_ARG2: usize = 86;
const C_OLD_VAULTS: usize = 88;
const C_OLD_ADUES: usize = 90;
const C_CUT_ASPENT: usize = 92;
const C_CUT_ABUDGETS: usize = 94;
const C_NEW_VAULTS: usize = 96;
const C_ADUES_ARG: usize = 98;
const C_FREE: usize = 100;

/// Lean `BrainAbi.inWords` (26 words). Refuses `s.memory.len() > 2` (never silently drops memory).
pub fn in_words(me: &Root, s: &Agent, c: &Cut, draw: &Root) -> Result<Vec<u64>, String> {
    if s.memory.len() > BRAIN_MAX_MEMORY {
        return Err(format!("agent memory length {} exceeds hiding-brain ABI maximum {}", s.memory.len(), BRAIN_MAX_MEMORY));
    }
    let pre_state = digest::of_words(&s.memory);
    let obs_root = h(digest::letters(&c.letters), *draw);
    let (obs_sender, ow0, ow1, ow2) = match c.letters.first() {
        None => (ZERO, 0, 0, 0),
        Some(l) => (low(&l.sender), l.words.first().copied().unwrap_or(0), l.words.get(1).copied().unwrap_or(0), l.words.get(2).copied().unwrap_or(0)),
    };
    let m0 = s.memory.first().copied().unwrap_or(0);
    let m1 = s.memory.get(1).copied().unwrap_or(0);
    let mut out = Vec::with_capacity(BRAIN_IN_WORDS);
    out.extend_from_slice(me);
    out.extend_from_slice(&pre_state);
    out.extend_from_slice(&[s.episode, c.slot, c.budget, s.spent]);
    out.extend_from_slice(&obs_root);
    out.push(c.letters.len() as u64);
    out.extend_from_slice(&obs_sender);
    out.extend_from_slice(&[ow0, ow1, ow2, m0, m1]);
    debug_assert_eq!(out.len(), BRAIN_IN_WORDS);
    Ok(out)
}

fn dg_of_slice(out: &[u64], off: usize) -> Root {
    [
        out.get(off).copied().unwrap_or(0),
        out.get(off + 1).copied().unwrap_or(0),
        out.get(off + 2).copied().unwrap_or(0),
        out.get(off + 3).copied().unwrap_or(0),
    ]
}

/// Lean `BrainAbi.readThought` (18 output words -> `(memory, acts)`).
pub fn read_thought(out: &[u64]) -> (Vec<u64>, Vec<Act>) {
    let mlen = usize::try_from(out.first().copied().unwrap_or(0)).unwrap_or(BRAIN_MAX_MEMORY).min(BRAIN_MAX_MEMORY);
    let memory: Vec<u64> = [out.get(1).copied().unwrap_or(0), out.get(2).copied().unwrap_or(0)][..mlen].to_vec();
    let mut acts = Vec::new();
    let kind = out.get(3).copied().unwrap_or(0);
    let target = wide(&dg_of_slice(out, 4));
    let amount = out.get(8).copied().unwrap_or(0);
    match kind {
        1 => acts.push(Act::Pay { to: target, lamports: amount }),
        2 => acts.push(Act::Send { to: target, lamports: amount }),
        4 => acts.push(Act::Wake { after: amount }),
        5 => acts.push(Act::Become { mind: target }),
        7 => acts.push(Act::Ask { request: target, lamports: amount }),
        _ => {}
    }
    let pv_to = wide(&dg_of_slice(out, 9));
    let pv_count = out.get(13).copied().unwrap_or(0);
    let a0 = out.get(14).copied().unwrap_or(0);
    let n0 = out.get(15).copied().unwrap_or(0);
    let a1 = out.get(16).copied().unwrap_or(0);
    let n1 = out.get(17).copied().unwrap_or(0);
    match pv_count {
        1 => acts.push(Act::PayVec { to: pv_to, deltas: vec![(a0, n0)] }),
        2 => acts.push(Act::PayVec { to: pv_to, deltas: vec![(a0, n0), (a1, n1)] }),
        _ => {}
    }
    (memory, acts)
}

// --- Bit-causal functional uniqueness checker (mirrors Lean `isBitCausalRow` / `bitCausalRow_unique`) ---

fn lin_bit_causal(known: &BTreeSet<u32>, u: u32, f: &Form, want_diag: bool) -> bool {
    for i in 0..64usize {
        let mut diag_odd = false;
        for &(w, op) in &f.terms {
            if w == u {
                match op.src_bit(i) {
                    None => {}
                    Some(j) => {
                        if j > i || (!want_diag && j == i) {
                            return false;
                        }
                        if j == i {
                            diag_odd = !diag_odd;
                        }
                    }
                }
            } else if !known.contains(&w) {
                return false;
            }
        }
        if want_diag && !diag_odd {
            return false;
        }
    }
    true
}

fn is_bit_causal_row(known: &BTreeSet<u32>, u: u32, row: &SlbcRow) -> bool {
    lin_bit_causal(known, u, &row.0[0], false)
        && lin_bit_causal(known, u, &row.0[1], false)
        && lin_bit_causal(known, u, &row.0[2], true)
}

/// Verify that a pure-word 44-public-word `.slbc` + `.slrn` brain circuit uniquely determines all
/// 18 output words as a function of the 26 input words (Lean `bitCausalRow_unique` -> `OneThought`).
/// Refuses any circuit with `mul`/`shout` coprocessors or any unconstrained output wire.
pub fn check_circuit_unique_outputs(slbc: &[u8], slrn: &[u8]) -> Result<(), String> {
    let loaded = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|e| format!("invalid brain SLBC: {e:?}"))?;
    if loaded.pub_io_len() != BRAIN_PUB_WORDS {
        return Err(format!("brain SLBC must expose {BRAIN_PUB_WORDS} public words (26 in + 18 out), got {}", loaded.pub_io_len()));
    }
    // Check hiding-machine compatibility (word rows & public wiring only; zero mul/shout/arx/call).
    hiding::files(&loaded, BRAIN_CTX_BYTES).map_err(|e| format!("brain SLBC unsupported by hiding verifier: {e:?}"))?;
    let circ = SlbcCircuit::decode(slbc).map_err(|e| format!("brain SLBC decode: {e:?}"))?;
    let _order = SlrnOrder::decode(slrn).map_err(|e| format!("brain SLRN decode: {e:?}"))?;
    if circ.public.len() != BRAIN_PUB_WORDS || !circ.public.iter().map(|i| *i as usize).eq(loaded.pub_io_words().iter().copied()) {
        return Err("inconsistent public wiring for the brain circuit".into());
    }
    if !circ.muls.is_empty() {
        return Err("hiding-machine brain circuits cannot contain mul coprocessor rows".into());
    }
    // Also confirm `slrn` executes cleanly on a zero input vector.
    let _ = loaded.run(slrn, &[0u64; BRAIN_IN_WORDS]).map_err(|e| format!("brain SLRN execution failed: {e:?}"))?;

    let mut known: BTreeSet<u32> = circ.public[..BRAIN_IN_WORDS].iter().copied().collect();
    loop {
        let mut progress = false;
        for row in &circ.rows {
            // Find unknown wires referenced in this row.
            let mut unknown: Option<u32> = None;
            let mut multiple = false;
            for form in &row.0 {
                for &(w, _) in &form.terms {
                    if !known.contains(&w) {
                        match unknown {
                            None => unknown = Some(w),
                            Some(prev) if prev == w => {}
                            Some(_) => {
                                multiple = true;
                                break;
                            }
                        }
                    }
                }
                if multiple {
                    break;
                }
            }
            if !multiple {
                if let Some(u) = unknown {
                    if is_bit_causal_row(&known, u, row) {
                        known.insert(u);
                        progress = true;
                    }
                }
            }
        }
        if !progress {
            break;
        }
    }
    for (idx, &out_w) in circ.public[BRAIN_IN_WORDS..BRAIN_PUB_WORDS].iter().enumerate() {
        if !known.contains(&out_w) {
            return Err(format!(
                "brain SLBC output word {} (wire {out_w}) is not functionally determined by the {BRAIN_IN_WORDS} inputs (OneThought violated)",
                idx
            ));
        }
    }
    Ok(())
}

// --- Hiding-slab `Mind::Vk` brain handle ---

/// A registered hiding-slab `Mind::Vk` policy brain (`SLBC`, `SLRN`, `verifier.desc`).
#[derive(Clone)]
pub struct HidingBrain {
    pub(super) slbc: Vec<u8>,
    pub(super) slrn: Vec<u8>,
    pub(super) desc_bytes: Vec<u8>,
    circuit: LoadedSlabCircuit,
    descriptor: Descriptor,
    verifier: std::sync::Arc<SemVmProgram>,
}

impl std::fmt::Debug for HidingBrain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HidingBrain")
            .field("pin", &self.pin())
            .field("desc_words", &self.descriptor.words().len())
            .finish()
    }
}

impl HidingBrain {
    /// Check the installed pair with a real proof. A standalone region-zero
    /// call has no carry. Only region 9 of the state book takes the pre-root
    /// and the four terms words and returns a state plus seventeen outputs.
    fn load(dir: &Path, slbc: Vec<u8>, slrn: Vec<u8>, desc_bytes: Vec<u8>) -> Result<Self, String> {
        check_circuit_unique_outputs(&slbc, &slrn)?;
        let bytes = std::fs::read(dir.join("verifier.sembook")).map_err(|e| format!("agent verifier: {e}"))?;
        let verifier = SemVmProgram::from_lean_book_bytes(&bytes).map_err(|e| format!("agent verifier: {e:?}"))?;
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).map_err(|e| format!("brain SLBC: {e:?}"))?;
        let descriptor = Descriptor::from_bytes(&desc_bytes).map_err(|e| format!("brain verifier.desc: {e:?}"))?;
        let pin = descriptor.digest();
        if pin == ZERO {
            return Err("brain descriptor digest cannot be zero".into());
        }
        let brain = Self { slbc, slrn, desc_bytes, circuit, descriptor, verifier: std::sync::Arc::new(verifier) };
        let (given, context) = ([0u64; BRAIN_IN_WORDS], [0u8; BRAIN_CTX_BYTES]);
        let (words, proof) = brain.prove(&given, &context)?;
        brain.verify(&given, &words, &context, &proof).map_err(|e| format!("brain verifier.desc does not verify this circuit: {e}"))?;
        Ok(brain)
    }

    /// The 4-word `Descriptor` pin committed in `Agent.blocks[3] = Mind.dg (.vk (wide pin))`.
    pub fn pin(&self) -> Root {
        self.descriptor.digest()
    }

    /// The 50-byte `Mind::Vk` key (`wide(&pin)` with high 144 bits = 0, matching Lean `hi = 0`).
    pub fn mind_key(&self) -> Digest {
        wide(&self.pin())
    }

    /// The words that the brain gives on `given`, and their proof bound to `context`. The proof is the same whoever makes it.
    pub(super) fn prove(&self, given: &[u64], context: &[u8; BRAIN_CTX_BYTES]) -> Result<(Vec<u64>, Vec<u8>), String> {
        let witness = self.circuit.run(&self.slrn, given).map_err(|e| format!("a brain's run: {e:?}"))?;
        let public: Vec<u64> = self.circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
        if public.len() != BRAIN_PUB_WORDS || public[..BRAIN_IN_WORDS] != *given {
            return Err("a brain that does not take the prompt's words".into());
        }
        let said: Vec<u8> = public.iter().flat_map(|w| w.to_le_bytes()).chain(*context).collect();
        let mut rng = XofRng::from_seed(*blake3::hash(&said).as_bytes());
        let proof = machine::prove(&self.circuit, &public, &witness, context, &mut rng).map_err(|e| format!("a brain's proof: {e:?}"))?;
        Ok((public[BRAIN_IN_WORDS..].to_vec(), proof.to_bytes()))
    }

    /// What the machine reads of a proof that the brain gives `words` on `given`.
    fn streams(&self, given: &[u64], words: &[u64], context: &[u8; BRAIN_CTX_BYTES], proof: &[u8]) -> Result<[Vec<u64>; 4], String> {
        if given.len() != BRAIN_IN_WORDS || words.len() != BRAIN_OUT_WORDS {
            return Err("not the words of a prompt and a thought".into());
        }
        let proof = SlabCircuitProof::<BinExt192>::decode(proof).ok_or("not a proof")?;
        hiding::streams(&self.circuit, &[given, words].concat(), context, &proof).map_err(|e| format!("not a proof of this brain: {e:?}"))
    }

    /// Whether `proof` shows that the brain gives `words` on `given`: the machine that the book has as its first regions takes it.
    pub(super) fn verify(&self, given: &[u64], words: &[u64], context: &[u8; BRAIN_CTX_BYTES], proof: &[u8]) -> Result<(), String> {
        let block = self.descriptor.main_block(&self.streams(given, words, context, proof)?).map_err(|e| format!("not a proof of this brain: {e:?}"))?;
        let e = self.verifier.execute(0, 0, 0, FUEL, ZERO, block.clone()).map_err(|e| format!("not what the brain gives: {e:?}"))?;
        let context = context.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")));
        let said: Vec<u64> = self.pin().into_iter().chain(given.iter().copied()).chain(words.iter().copied()).chain(context).collect();
        let at = usize::try_from(e.statement.ret0).ok().and_then(|n| n.checked_mul(2)).ok_or("not a place")?;
        if e.statement.outcome != SemOutcome::Ok || at.checked_add(said.len()).and_then(|end| block.get(at..end)) != Some(&said[..]) {
            return Err("not what the brain gives".into());
        }
        Ok(())
    }

    /// The same rebalancer in a packaged node. The run order and circuit
    /// are emitted by Lean at build time, the descriptor is from the local
    /// verifier directory shipped with the node.
    pub fn installed(dir: &Path) -> Result<Self, String> {
        let circuit = include_bytes!("../../../../panzk-zkvm/artifacts/agent_mind/rebalancer.slbc");
        let order = include_bytes!("../../../../panzk-zkvm/artifacts/agent_mind/rebalancer.slrn");
        let desc = std::fs::read(dir.join(REBALANCER_SHAPE).join("verifier.desc")).map_err(|e| e.to_string())?;
        Self::load(dir, circuit.to_vec(), order.to_vec(), desc)
    }

    /// Load the shipped Lean-compiled default two-asset threshold rebalancer brain (`Rebalancer.defaultCfg`).
    pub fn load_rebalancer(artifacts_dir: &Path) -> Result<Self, String> {
        let slbc = std::fs::read(artifacts_dir.join("agent_mind/rebalancer.slbc"))
            .map_err(|e| format!("rebalancer.slbc: {e}"))?;
        let slrn = std::fs::read(artifacts_dir.join("agent_mind/rebalancer.slrn"))
            .map_err(|e| format!("rebalancer.slrn: {e}"))?;
        let desc = std::fs::read(artifacts_dir.join("sem_vm/verifier").join(REBALANCER_SHAPE).join("verifier.desc"))
            .map_err(|e| format!("agent-rebalancer/verifier.desc: {e}"))?;
        Self::load(&artifacts_dir.join("sem_vm/verifier"), slbc, slrn, desc)
    }

    /// Load the shipped alternate rebalancer brain (`Rebalancer.altCfg`, distinct pin for wrong-brain tests).
    pub fn load_rebalancer_alt(artifacts_dir: &Path) -> Result<Self, String> {
        let slbc = std::fs::read(artifacts_dir.join("agent_mind/rebalancer_alt.slbc"))
            .map_err(|e| format!("rebalancer_alt.slbc: {e}"))?;
        let slrn = std::fs::read(artifacts_dir.join("agent_mind/rebalancer_alt.slrn"))
            .map_err(|e| format!("rebalancer_alt.slrn: {e}"))?;
        let desc = std::fs::read(artifacts_dir.join("sem_vm/verifier/agent-rebalancer-alt/verifier.desc"))
            .map_err(|e| format!("agent-rebalancer-alt/verifier.desc: {e}"))?;
        Self::load(&artifacts_dir.join("sem_vm/verifier"), slbc, slrn, desc)
    }
}

// --- `SovereignBrainBook` execution & proving ---

/// Load `solana_squared_agent_brain.semstate` emitted by `sovereign-brain-emit`.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(
            include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_agent_brain.semstate"),
        )
        .expect("solana_squared_agent_brain.semstate loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        assert_eq!(b.regions().len(), 27);
        b
    })
}

/// Fixed room for `SovereignBrainBook` (`27` regions: `0..8` `TransparentMachine` + `9..26` agent brain).
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let mut r = crate::solana_squared::step::fold::root_room();
        r.activations.truncate(9);
        r.activations[7] = r.activations[7].max(4_096);
        r.activations.extend([
            1,   // 9: brain_entry
            256, // 10: brain_path (up to 8 roots * depth 24)
            16,  // 11: brain_beacon
            1, 1, 1, 1, 1, 1, 1, // 12..18: mail, fund, cut, crank, pass, collect, lapse
            16,  // 19: brain_letters
            64,  // 20: brain_words
            64,  // 21: brain_without
            32,  // 22: brain_caps
            64,  // 23: brain_amounts
            16,  // 24: brain_vaults_cut
            16,  // 25: brain_vaults_debit
            64,  // 26: brain_adues
        ]);
        r.hash_ops = r.hash_ops.max(4_096);
        r
    })
}

/// Whether the book has what an agent under these terms with this brain does. The brain is in the same `(SLBC, SLRN, verifier.desc)` form as the agent's mind names it.
pub fn provable(t: &Terms, mind: &Mind, brain: Option<&Brain>) -> Result<(), String> {
    if !t.fits() || !t.suits(mind) {
        return Err("the agent's terms or mind do not fit".into());
    }
    if t.asks.is_some() {
        return Err("an agent whose moves are shown by proofs has terms with no price for a brain: no program shows BrainAsks (Move::Improve)".into());
    }
    if !t.soon_vks.is_empty() {
        return Err("an agent whose moves are shown by proofs makes no promises: its terms name no key of one".into());
    }
    if t.room > ROOM_LETTERS as u64 || t.words > ROOM_WORDS as u64 || t.beacon.depth > ROOM_DEPTH {
        return Err(format!("an agent whose moves are shown by proofs fits the proof room (room <= {ROOM_LETTERS}, words <= {ROOM_WORDS}, beacon depth <= {ROOM_DEPTH})"));
    }
    if t.asset_caps.iter().any(|cap| cap.reserve >= super::LIMIT || cap.epoch_cap >= super::LIMIT) {
        return Err("an asset cap or reserve exceeds the book's amount range".into());
    }
    let Mind::Vk(key) = mind else { return Err("a reflex has no brain".into()) };
    let b = brain.filter(|b| b.digest() == *key).ok_or("a brain that the network does not have")?;
    b.hiding().map(|_| ()).ok_or_else(|| "a brain whose thoughts a batch's proof takes in comes with its verifier.desc".into())
}

/// The region of a move of an agent with a brain (Lean `SovereignBrainBook/Program.lean`).
fn region(m: &Move) -> Option<u64> {
    Some(match m {
        Move::Mail(_) => R_MAIL,
        Move::Fund { .. } => R_FUND,
        Move::Cut => R_CUT,
        Move::Crank { .. } => R_CRANK,
        Move::Pass => R_PASS,
        Move::Collect { .. } => R_COLLECT,
        Move::Lapse { .. } => R_LAPSE,
        _ => return None,
    })
}

/// The vaults, the payments of other assets, and amounts of assets, as the book reads them.
fn vaults(s: &Agent) -> Vec<Root> {
    s.asset_vaults.iter().map(|v| [v.asset, v.treasury, v.spent, 0]).collect()
}
fn amounts(l: &[(u64, u64)]) -> Vec<Root> {
    l.iter().map(|&(a, n)| [a, n, 0, 0]).collect()
}

/// A move of an agent with a brain, as the book has it. Of a crank `brain` is the brain that the agent thinks with, which the thought's proof is read by.
impl AgentLeg {
    /// The words that the book reads, where the agent is `after` the move and gains `gain`.
    pub(super) fn brain_arena(&self, p: &Place, after: &Agent, gain: i128, brain: Option<&Brain>) -> Result<Vec<u64>, String> {
        let (t, s, me) = (&self.terms, &self.before, wide(&p.key));
        let region = region(&self.action).ok_or("a move that no program shows")?;
        let asks = self.action.asks(&me, s, self.number)?;
        let mut heap = Heap::of(C_FREE);
        heap.at(C_T, &t.blocks());
        heap.at(C_TX, &[p.tx]);
        heap.at(C_AT, &[[p.nonce, p.slot, region, gain as i64 as u64]]);
        heap.at(C_ME, &[p.key]);
        heap.at(C_INST, &[p.inst]);
        heap.at(C_OLD, &s.blocks());
        heap.at(C_NEW, &after.blocks());
        match &self.action {
            Move::Mail(l) => {
                let words = heap.words(&l.words);
                heap.at(C_ARG, &[[words, l.words.len() as u64, self.number, 0]]);
                heap.at(C_X, &l.blocks());
            }
            Move::Cut => {
                let c = after.cut.as_ref().ok_or("a cut that is not there")?;
                let (rows, dues) = (vaults(s), s.asset_dues.iter().map(digest::asset_due).collect::<Vec<_>>());
                let (rows_at, dues_at) = (heap.blocks(&rows), heap.blocks(&dues));
                self.brain_assets(&mut heap, after, c);
                heap.at(C_ASSET_ARG2, &[[0, 0, rows_at, rows.len() as u64]]);
                heap.at(C_ADUES_ARG, &[[dues_at, dues.len() as u64, 0, 0]]);
            }
            Move::Crank { opening, shown, .. } => self.brain_episode(&mut heap, &me, after, opening, shown.as_ref(), brain)?,
            Move::Pass => heap.at(C_X, &s.cut.as_ref().ok_or("no episode is under way")?.blocks()),
            Move::Collect { place } | Move::Lapse { place } => {
                let d = usize::try_from(*place).ok().and_then(|i| s.dues.get(i)).ok_or("no payment at this place")?;
                let list = heap.blocks(&s.dues.iter().map(super::Due::dg).collect::<Vec<_>>());
                heap.at(C_ARG, &[[list, s.dues.len() as u64, *place, self.number]]);
                heap.at(C_X, &d.blocks());
                if matches!(self.action, Move::Collect { .. }) {
                    heap.at(C_DRAW, &[asks.salt]);
                }
            }
            _ => {}
        }
        Ok(heap.done())
    }

    /// The digests of the agent's other assets before and after, and those of the cut `c`.
    fn brain_assets(&self, heap: &mut Heap, after: &Agent, c: &Cut) {
        let s = &self.before;
        heap.at(C_OLD_VAULTS, &[digest::asset_vaults(&s.asset_vaults)]);
        heap.at(C_OLD_ADUES, &[digest::asset_dues(&s.asset_dues)]);
        heap.at(C_NEW_VAULTS, &[digest::asset_vaults(&after.asset_vaults)]);
        heap.at(C_CUT_ASPENT, &[digest::amounts(&c.asset_spent)]);
        heap.at(C_CUT_ABUDGETS, &[digest::amounts(&c.asset_budgets)]);
    }

    fn brain_episode(&self, heap: &mut Heap, me: &super::Key, after: &Agent, opening: &Opening, shown: Option<&super::Shown>, brain: Option<&Brain>) -> Result<(), String> {
        let (t, s) = (&self.terms, &self.before);
        let c = s.cut.as_ref().ok_or("no episode is under way")?;
        let Mind::Vk(key) = &s.mind else { return Err("a reflex has no brain".into()) };
        let shown = shown.ok_or("an episode of a brain needs a proof of its thought")?;
        let brain = brain.and_then(Brain::hiding).ok_or("a crank without the agent's brain")?;
        let draw = t.beacon.draw(c.slot + 1, opening)?;
        let context = context(&s.seed(t, me, c, &draw));
        let streams = brain.streams(&in_words(&short(me), s, c, &draw)?, &shown.words, &context, &shown.proof)?;
        heap.at(C_X, &c.blocks());
        heap.at(C_DRAW, &[draw]);
        let ways: Vec<u64> = opening.0.iter().map(|x| heap.blocks(&x.path)).collect();
        let rows: Vec<Root> = t.beacon.roots.iter().zip(&opening.0).zip(&ways).flat_map(|((r, x), at)| [*r, x.secret, [*at, 0, 0, 0]]).collect();
        let beacon = heap.blocks(&rows);
        let mut rows = Vec::with_capacity(4 * c.letters.len());
        for l in &c.letters {
            let words = heap.words(&l.words);
            rows.extend(l.blocks());
            rows.push([words, l.words.len() as u64, 0, 0]);
        }
        let letters = heap.blocks(&rows);
        heap.at(C_ARG, &[[letters, c.letters.len() as u64, beacon, t.beacon.roots.len() as u64]]);
        let word = |i: usize| c.letters.first().and_then(|l| l.words.get(i)).copied().unwrap_or(0);
        heap.at(C_OBS_SENDER, &[c.letters.first().map_or(ZERO, |l| low(&l.sender))]);
        heap.at(C_OBS_WORDS, &[[c.letters.len() as u64, word(0), word(1), word(2)]]);
        let caps: Vec<Root> = t.asset_caps.iter().map(|a| [a.asset, a.reserve, a.epoch_cap, 0]).collect();
        let list = |heap: &mut Heap, rows: &[Root]| [heap.blocks(rows), rows.len() as u64];
        let ([a, an], [b, bn]) = (list(heap, &caps), list(heap, &amounts(&c.asset_spent)));
        let ([d, dn], [e, en]) = (list(heap, &amounts(&c.asset_budgets)), list(heap, &vaults(s)));
        heap.at(C_ASSET_ARG, &[[a, an, b, bn]]);
        heap.at(C_ASSET_ARG2, &[[d, dn, e, en]]);
        self.brain_assets(heap, after, c);
        // The machine's block is the last.
        let block = brain.descriptor.append_main_block(heap.all(), &streams).map_err(|e| format!("a thought's proof: {e:?}"))?;
        let memory = |i: usize| s.memory.get(i).copied().unwrap_or(0);
        heap.at(C_BRAIN_DESC, &[low(key)]);
        heap.at(C_BRAIN_PTR, &[[block, memory(0), memory(1), s.memory.len() as u64]]);
        Ok(())
    }

    /// Run the book on this move, which states the agent `after` it and the lamports `gain`.
    pub(super) fn brain_execute(&self, p: &Place, after: &Agent, gain: i128, arena: Vec<u64>) -> Result<SemExecution, String> {
        let e = book().execute_with_args(R_ENTRY, 0, 0, &self.terms.root(), FUEL, self.before.root(), arena).map_err(|e| format!("{e:?}"))?;
        let mut outs = vec![region(&self.action).ok_or("a move that no program shows")?, gain as i64 as u64, 0];
        outs.extend(p.outs());
        if e.statement.outcome != SemOutcome::Ok || e.statement.settled_root != after.root() || e.statement.outs != outs {
            return Err("the program does not take this move".into());
        }
        Ok(e)
    }

    /// Run the book on this move, as the leg at `p`, within the room that a proof is made in.
    pub(super) fn brain_run(&self, p: &Place, brain: Option<&std::sync::Arc<Brain>>) -> Result<SemExecution, String> {
        if region(&self.action).is_none() {
            return Err("no brain book region for this move".into());
        }
        if matches!(self.action, Move::Crank { .. }) {
            provable(&self.terms, &self.before.mind, brain.map(AsRef::as_ref))?;
        }
        if self.action.asks(&wide(&p.key), &self.before, self.number)?.tx() != p.tx {
            return Err("a move of another transaction".into());
        }
        let host = super::Host { brains: brain.into_iter().map(|b| (b.digest(), b.clone())).collect(), ..super::Host::default() };
        let (after, gain) = self.before.step(&self.terms, &wide(&p.key), p.slot, &host, &self.action)?;
        let arena = self.brain_arena(p, &after, gain, brain.map(|b| &**b))?;
        let e = self.brain_execute(p, &after, gain, arena)?;
        let counts = SemTileCounts::of(&e);
        if counts.fits(room()) { Ok(e) } else { Err(format!("an episode longer than its proof has room for: {counts:?}")) }
    }
}

/// The 32 bytes that a thought's proof is bound to: the episode's seed.
pub(super) fn context(seed: &Digest) -> [u8; BRAIN_CTX_BYTES] {
    std::array::from_fn(|i| seed[i])
}

/// A crank of the shipped brain, whose proof gives the shape of all proofs of the book. The leg, its place and the brain.
pub(super) fn sample(artifacts: &Path) -> Result<(AgentLeg, Place, std::sync::Arc<Brain>), String> {
    let brain = std::sync::Arc::new(Brain::of(HidingBrain::load_rebalancer(artifacts)?));
    let tree = BeaconTree::new([1, 2, 3, 4], 4, 0);
    let cap = |asset, reserve, epoch_cap| super::AssetCap { asset, reserve, epoch_cap };
    let terms = Terms {
        least: 5_000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![cap(7, 100, 500), cap(8, 200, 600)], soon_vks: vec![], asks: None, beacon: Beacon { depth: 4, roots: vec![tree.root()] },
    };
    let (me, alice) = ([0xa9e47, 1, 2, 3], wide(&[0xa11ce, 4, 5, 6]));
    let vault = |asset, treasury| super::AssetVault { asset, treasury, spent: 0 };
    let mut s = Agent { treasury: 2_000_000, asset_vaults: vec![vault(7, 1_000), vault(8, 1_200)], ..Agent::new(Mind::Vk(brain.digest())) };
    let host = super::Host { brains: [(brain.digest(), brain.clone())].into(), ..super::Host::default() };
    s = s.step(&terms, &wide(&me), 2, &host, &Move::Mail(Letter { sender: alice, words: vec![1, 187_420_000, 100_000], fee: 5_000 }))?.0;
    s = s.step(&terms, &wide(&me), 3, &host, &Move::Cut)?.0;
    let opening = Opening(vec![tree.open(4).ok_or("no secret")?]);
    let shown = s.prove(&terms, &wide(&me), 5, &opening, &host)?;
    let leg = AgentLeg { terms, before: s, action: Move::Crank { keeper: alice, opening, shown }, number: 0, receiver: None };
    let tx = leg.action.asks(&wide(&me), &leg.before, leg.number)?.tx();
    Ok((leg, Place { tx, nonce: 3, slot: 5, key: me, inst: [2; 4] }, brain))
}

/// Record `verifier/agent-brain/{header,cursors,calls,shape,runs}.txt` for `panzk-verifier-emit`.
pub fn shape_files(artifacts: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let (leg, place, brain) = sample(artifacts)?;
    let proof = LastWireProof::of(book(), leg.brain_run(&place, Some(&brain))?, LastOpening::ROOM, room(), [0; 32]).map_err(|e| format!("{e:?}"))?;
    proof.files().map_err(|e| format!("{e:?}"))
}

#[cfg(test)]
#[path = "brain_book_tests.rs"]
mod tests;
