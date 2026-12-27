// SPDX-License-Identifier: AGPL-3.0-or-later
//! A gate account: it holds the lamports of one withdrawal and releases them on a verdict its own key proves. The verdict is a threshold rule:
//! three hidden units with weights written by hand over the amount, the vault's balance, whether the recipient is new and a hash of its address, the same for every gate,
//! with one lock and one review for all ([`LOCK`], [`REVIEW`]). [`qwen_gate`](super::qwen_gate) is the gate with a language model and terms of its own.
//!
//! It is an account of the kernel's ledger alone. A step ledger, which every network of `solana-squared-node` is, refuses its proofs, since its
//! circuits read the payee from a Solana message that a step ledger's transaction does not have
//! (Lean `PanZk.Zkvm.InferenceGateCell`, `InferenceGateCircuit`, `InferenceGateComplete`).
//!
//! The account's commitment is the digest of a [`Cell`]. Its key ([`key_digest`]) is three circuits that Lean emits and proves
//! to admit only moves of the ERC-8551 gate machine: [`Move::Settle`] runs the gate's network on the withdrawal and pays or
//! holds, [`Move::Fallback`] starts the review of a withdrawal nobody settled by its deadline, and [`Move::Release`] pays one
//! whose review is over. Anyone may make a leg; no signature is asked for.
//!
//! **The payee.** A circuit that pays rebuilds the Solana message that transfers the withdrawal's amount from this account to
//! the withdrawal's recipient, and its digest must be the transaction's. The kernel carries out the same message, so a leg
//! that pays anybody else has no proof.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::{digest50_framed, digest50_to_words};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit};
use dsig_solana_wire::prover::{HostRow, encode_vk_payload, eval_host_row, host_rows};
use dsig_solana_wire::wprg::VkView;

use super::evidence::Address;
use super::{Delta, Digest, LegStatement, NATIVE, solana_key};
use crate::bushel_host::digest50;

/// Slots a held withdrawal waits (Lean `lamportGate`).
pub const LOCK: u64 = 32;
/// Slots of review that a late fallback leaves.
pub const REVIEW: u64 = 16;

const PENDING: u64 = 1;
const SETTLED: u64 = 2;
const FALLEN: u64 = 3;

/// Words of the cell that a prover brings: all but the review's end, the status and the release flag.
const CELL_INPUTS: usize = 9;

/// A withdrawal at a gate (Lean `Cell`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pub recipient: Address,
    pub amount: u64,
    /// Lamports of the vault behind the gate when this was queued.
    pub balance: u64,
    /// The recipient was not paid before.
    pub is_new: bool,
    pub queued_at: u64,
    pub deadline: u64,
    pub unlock_at: u64,
    pub status: u64,
    pub released: bool,
}

impl Cell {
    /// A withdrawal that waits for its verdict until `deadline`.
    pub fn pending(recipient: Address, amount: u64, balance: u64, is_new: bool, queued_at: u64, deadline: u64) -> Self {
        Cell { recipient, amount, balance, is_new, queued_at, deadline, unlock_at: 0, status: PENDING, released: false }
    }

    fn words(&self) -> [u64; 12] {
        let r = words4(&self.recipient);
        let new = if self.is_new { u64::MAX } else { 0 };
        [r[0], r[1], r[2], r[3], self.amount, self.balance, new, self.queued_at, self.deadline, self.unlock_at, self.status, self.released as u64]
    }

    /// Lean `Cell.digest`.
    pub fn commitment(&self) -> Digest {
        let bytes: Vec<u8> = self.words().iter().flat_map(|w| w.to_le_bytes()).collect();
        digest50_framed(b"dregg.gate-cell/v1", &[&bytes])
    }

    fn paid(&self, status: u64) -> Self {
        Cell { status, released: true, ..self.clone() }
    }
}

fn words4(b: &Address) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// What a leg of a gate does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Move {
    /// In time: the gate's network decides.
    Settle,
    /// Past the deadline: to review.
    Fallback,
    /// After a review: pay.
    Release,
}

struct Circuit {
    slab: LoadedSlabCircuit,
    rows: Vec<HostRow>,
    words: usize,
}

fn circuit(m: Move) -> &'static Circuit {
    static CIRCUITS: OnceLock<[Circuit; 3]> = OnceLock::new();
    let load = |slbc: &[u8], wprg: &[u8]| {
        let slab = LoadedSlabCircuit::from_slbc_bytes(slbc).expect("an emitted circuit loads");
        let (vk, _) = encode_vk_payload(wprg, &[], &[]);
        Circuit { words: slab.num_words(), slab, rows: host_rows(&VkView::parse(&vk).expect("an emitted circuit parses")) }
    };
    &CIRCUITS.get_or_init(|| {
        [
            load(include_bytes!("../../../panzk-zkvm/artifacts/gate_settle.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/gate_settle.wprg")),
            load(include_bytes!("../../../panzk-zkvm/artifacts/gate_fallback.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/gate_fallback.wprg")),
            load(include_bytes!("../../../panzk-zkvm/artifacts/gate_release.slbc"), include_bytes!("../../../panzk-zkvm/artifacts/gate_release.wprg")),
        ]
    })[m as usize]
}

/// The digest of a gate's key: its three circuits.
pub fn key_digest() -> Digest {
    let [s, f, r] = [Move::Settle, Move::Fallback, Move::Release].map(|m| circuit(m).slab.digest50());
    digest50(b"solana-squared.vk.gate/v1", &[s, f, r])
}

/// A leg of a gate.
#[derive(Clone, Debug)]
pub struct GateProof {
    pub action: Move,
    /// Lamports the leg pays.
    pub paid: u64,
    pub proof: SlabCircuitProof,
}

/// Lean `deltasOf`.
pub fn deltas_of(paid: u64) -> Vec<Delta> {
    if paid == 0 { Vec::new() } else { vec![Delta { asset: NATIVE, delta: -(paid as i64) }] }
}

/// Lean `Shape` and `publicOf`: the public words of a leg that pays `paid`.
fn publics(st: &LegStatement, paid: u64) -> Result<Vec<u64>, String> {
    let gate: Address = st.key[..32].try_into().expect("32 bytes");
    if solana_key(&gate) != st.key {
        return Err("a gate at no Solana address".into());
    }
    if paid >= 1 << 48 || st.slot >= 1 << 62 || st.deltas != deltas_of(paid) {
        return Err("the leg does not move what its proof pays".into());
    }
    let mut p = Vec::with_capacity(27);
    [&st.tx, &st.before, &st.after].iter().for_each(|d| p.extend(digest50_to_words(d)));
    p.extend(words4(&gate));
    p.extend([st.slot, paid]);
    Ok(p)
}

/// The witness: each row in order defines the newest word it reads, or checks the words before it. Other words no row
/// defines are `advice`, in order. `None` when a check fails.
fn run(c: &Circuit, inputs: &[u64], advice: &[u64]) -> Option<Vec<u64>> {
    let mut known = vec![false; c.words];
    known[..inputs.len()].fill(true);
    let mut target = vec![None; c.rows.len()];
    let mut free = Vec::new();
    for ((_, sides), t) in c.rows.iter().zip(&mut target) {
        let mut new: Vec<usize> = sides.iter().flatten().map(|x| x.0).filter(|&w| !known[w]).collect();
        new.sort_unstable();
        new.dedup();
        new.iter().for_each(|&w| known[w] = true);
        *t = new.pop();
        free.extend(new);
    }
    free.sort_unstable();
    if free.len() != advice.len() || known.contains(&false) {
        return None;
    }
    let mut w = vec![0; c.words];
    w[..inputs.len()].copy_from_slice(inputs);
    free.iter().zip(advice).for_each(|(&i, &a)| w[i] = a);
    let value = |row: &HostRow, w: &[u64]| {
        let [a, b, c] = eval_host_row(row, w);
        (a & b) ^ c
    };
    for (row, t) in c.rows.iter().zip(&target) {
        if let Some(t) = *t {
            // A sum's bit depends on lower bits of itself.
            let mut v = 0;
            for bit in 0..64 {
                w[t] = v;
                v |= (value(row, &w) >> bit & 1) << bit;
            }
            w[t] = v;
        }
        if value(row, &w) != 0 {
            return None;
        }
    }
    Some(w)
}

/// What the gate's network says of a pending withdrawal: whether it is paid.
pub fn screens_clean(cell: &Cell, slot: u64) -> bool {
    // The network's verdict decides the cell after, so one of the two statements has a witness.
    let st = |after: &Cell, paid: u64| LegStatement {
        tx: [0; 50],
        key: [0; 50],
        nonce: 0,
        slot,
        before: cell.commitment(),
        after: after.commitment(),
        deltas: deltas_of(paid),
    };
    witness(&st(&held(cell, slot), 0), Move::Settle, cell, &[]).is_none()
}

fn held(cell: &Cell, slot: u64) -> Cell {
    Cell { status: SETTLED, unlock_at: slot + LOCK, ..cell.clone() }
}

/// The cell a move leaves, and what it pays, by the gate machine.
pub fn moved(cell: &Cell, action: Move, slot: u64) -> (Cell, u64) {
    match action {
        Move::Settle if screens_clean(cell, slot) => (cell.paid(SETTLED), cell.amount),
        Move::Settle => (held(cell, slot), 0),
        Move::Fallback => {
            let unlock_at = (cell.queued_at + LOCK).max(slot + REVIEW);
            (Cell { status: FALLEN, unlock_at, ..cell.clone() }, 0)
        }
        Move::Release => (cell.paid(cell.status), cell.amount),
    }
}

fn witness(st: &LegStatement, action: Move, cell: &Cell, message: &[u8]) -> Option<(Vec<u64>, Vec<u64>)> {
    let paid = st.deltas.iter().map(|d| -d.delta).sum::<i64>() as u64;
    let public = publics(st, paid).ok()?;
    let mut inputs = public.clone();
    inputs.extend(&cell.words()[..CELL_INPUTS]);
    // The payer and the lifetime of the message `payMessage`, wherever it is one.
    let part = |at: usize| message.get(at..at + 32).map_or([0; 4], |b| words4(b.try_into().expect("32 bytes")));
    let mut advice = Vec::new();
    if action == Move::Release {
        advice.extend([cell.status, cell.unlock_at]);
    }
    if action != Move::Fallback {
        advice.extend(part(4));
        advice.extend(part(4 + 4 * 32));
    }
    Some((public, run(circuit(action), &inputs, &advice)?))
}

/// Prove that `action` takes the account from `cell` as `st` says, in the transaction `message`. `None` when it does not: it is
/// early or late, the verdict is another, or the transaction pays somebody else.
pub fn prove(st: &LegStatement, action: Move, cell: &Cell, message: &[u8], profile: BinZkProfile, seed: [u8; 32]) -> Option<GateProof> {
    let (public, w) = witness(st, action, cell, message)?;
    let mut rng = XofRng::bound(seed, b"solana-squared/gate/v1", &[&st.digest()], &[&w]);
    let proof = prove_slab_circuit(&circuit(action).slab, &public, &w, &st.digest(), profile, Destination::Offchain, &mut rng).ok()?;
    Some(GateProof { action, paid: public[26], proof })
}

/// Check a leg of an account under [`key_digest`].
pub fn verify(st: &LegStatement, p: &GateProof, profile: BinZkProfile) -> Result<(), String> {
    let public = publics(st, p.paid)?;
    crate::checked::slab(&circuit(p.action).slab, &public, &st.digest(), profile, &p.proof)
}
