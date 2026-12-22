//! Tree-Segmented Parallel-Proved `TurboSHAKE12` (`Keccak-p[1600, 12]`) Post-Quantum Verifiable
//! Delay Function (`IteratedTurboShake12`).
//!
//! Lean: `Dsig.Crypto.PqSequentialBeacon` (one output an input, openings, rounds, the gates over it).
//!
//! # Architecture & Wall-Clock Proving Pipeline
//!
//! 1. **Sequential Unbiasable Wall-Clock Chain (`y = IteratedTurboShake12(x, domain, T)`):**
//!    Derives `domain_tag = TurboSHAKE256("DRG/PQVDF/DOM/v1" || le64(len) || domain)` (`32` bytes) and iterates
//!    `T` strictly sequential 12-round sponge steps (`s_0 = x`):
//!    `s_{t+1} = trunc_256(Keccak-p[1600, 12](pad_{136, 0x1F}(s_t || domain_tag)))`.
//!    Every step diffuses all 1600 state bits and re-injects `domain_tag`, preventing cross-domain
//!    cycle or precomputation shortcuts while keeping register-resident zero-allocation evaluation.
//!
//! 2. **On-the-Fly Stream Checkpoints & Parallel Multi-Core Verification:**
//!    As the single sequential thread runs `0..T`, it emits `K` stream checkpoints
//!    `s_0, s_{T/K}, s_{2T/K}, ..., s_T` on the fly (`L = T / K` steps per chunk) and commits all
//!    `K` chunk transitions `(j, s_{j*L}, s_{(j+1)*L})` into a binary `TurboSHAKE256` checkpoint
//!    Merkle tree (`tree_root`). Multi-core verifiers replay all `K` chunks concurrently in
//!    `O(T / num_cores)` wall-clock time ([`verify_parallel`]), and individual intermediate
//!    checkpoints admit `O(log K)` Merkle authentication openings.
//!
//! 3. **Streaming Parallel `ZkSlab` (`ZKU1` `Qrom128`) Succinct Proving (`<= 1` Chunk Lag):**
//!    When `L = T / K >= 2` is a power of two, [`prove_streaming_succinct_slab_os`] streams each
//!    completed chunk's `L` step states over a bounded channel to background worker threads while
//!    the sequential thread continues evaluating the next chunk (it pauses only when the workers
//!    are a full queue of chunks behind, which keeps memory independent of `T`). Each worker proves its
//!    `L`-step sequential chain via [`KeccakInPlaceCo`] (`Variant::TurboShake12`) + [`Wiring`]
//!    (`1` `StridedCopy` chaining `Output_i[0..256] == Input_{i+1}[0..256]`, `21` strided
//!    `FixedWordSlice`s pinning `domain_tag`, RFC 9861 `0x1F ... 0x80` padding, and zero capacity
//!    across all `L` lanes, plus `8` boundary words pinning `s_{j*L}` and `s_{(j+1)*L}`) inside
//!    one hiding [`ZkSlabProver`] (`BinZkProfile::Standard128` -> `BinTarget::Qrom128` `ZKU1`)
//!    opening. [`verify_succinct_slab`] verifies all `K` chunk proofs in parallel without
//!    re-evaluating the `T` sequential hashes.
//!
//! Every verifier entry point takes a step bound (a default constant, or a caller-chosen one in the
//! `*_with_limit` variants) and refuses a proof that claims more steps before doing any work.

use std::sync::mpsc;

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::keccak::{State, TurboShake256, keccak_p12};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::Variant;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::keccak_in_place::{KeccakInPlaceCo, KeccakInPlaceProof, PermHost, PermPort};
use dsig_slab::wiring::{FixedWordSlice, StridedCopy, Wiring, WiringProof};
use dsig_slab::{Layout, SegId, ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};

/// RFC 9861 `TurboSHAKE256` domain separator byte (`0x1F`).
pub const TURBOSHAKE_PAD_BYTE: u8 = 0x1F;

/// `u64` words per in-place VDF lane (`0..25` = `Input`, `32..57` = `Output`, total `64` words = `2^12` bits).
const LANE_WORDS: usize = 64;

/// Bit variables per VDF lane (`64 * 64 = 4096 = 2^12` bits).
const LANE_STRIDE_VARS: usize = 12;

/// Bit width of one VDF lane (`4096` bits).
const LANE_STRIDE_BITS: usize = LANE_WORDS * 64;

/// Word offset of `Output` state inside each 64-word lane.
const OUT_WORD_OFFSET: usize = 32;

/// Largest accepted chunk count `K`. Provers refuse to emit, and verifiers refuse to read, a proof
/// with more chunks, which bounds the checkpoint array and the checkpoint Merkle tree.
pub const MAX_CHUNKS: usize = 1 << 20;

/// Step bound enforced by [`verify_parallel`]. Replaying a checkpoint proof costs one
/// `Keccak-p[1600, 12]` call per step, so this caps the work a submitted proof can demand. Use
/// [`verify_parallel_with_limit`] to choose a different bound.
pub const DEFAULT_MAX_VERIFY_STEPS: u64 = 1 << 24;

/// Step bound enforced by [`verify_succinct_slab`]. The succinct verifier rebuilds each chunk's
/// wiring constraints, which takes about `168` bytes per step, so this caps the memory a submitted
/// proof can demand at roughly `176 MiB`. Use [`verify_succinct_slab_with_limit`] to choose a
/// different bound.
pub const DEFAULT_MAX_SUCCINCT_VERIFY_STEPS: u64 = 1 << 20;

/// Largest `log2` chunk length the succinct path accepts: a chunk occupies one slab segment of
/// `log2(L) + 12` bit variables and a segment holds at most `40`.
const MAX_SUCCINCT_LANE_VARS: usize = 40 - LANE_STRIDE_VARS;

/// Completed chunks that may wait for a proving worker. The sequential evaluator blocks once this
/// many are queued, so the step tables held in memory stay bounded by
/// `(PROVER_WORK_QUEUE_DEPTH + workers + 1)` chunks of `512 * L` bytes each.
const PROVER_WORK_QUEUE_DEPTH: usize = 4;

/// Errors returned by `TurboSHAKE12` VDF evaluation, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqVdfError {
    /// `total_steps == 0`, `num_chunks == 0`, `num_chunks > MAX_CHUNKS`,
    /// `total_steps % num_chunks != 0`, or a chunk length that is not a power of two in
    /// `2..=2^28` for `ZkSlab`/`BinPcs` proving.
    InvalidParameters,
    /// The proof claims more steps than the verifier is willing to check.
    StepLimitExceeded { total_steps: u64, max_verify_steps: u64 },
    /// A background proving worker stopped before every chunk result was reported.
    ProverWorkerLost,
    /// Operating-system CSPRNG (`/dev/urandom`) read failed.
    Entropy,
    /// Checkpoint array length, initial `x`, final `y`, or inter-chunk continuity mismatch.
    BoundaryOrContinuityMismatch,
    /// Binary `TurboSHAKE256` checkpoint Merkle root or opening path mismatch.
    CheckpointTreeMismatch,
    /// Direct parallel replay of chunk `chunk_idx` refuted the claimed `s_{(chunk_idx+1)*L}`.
    ChunkTransitionInvalid { chunk_idx: usize },
    /// Succinct `ZkSlab` + `BinPcs` + `KeccakInPlaceCo` proof for chunk `chunk_idx` failed.
    SuccinctSlabProofInvalid { chunk_idx: usize },
}

/// Derive canonical 32-byte VDF domain tag `TurboSHAKE256("DRG/PQVDF/DOM/v1" || le64(len) || domain)`.
pub fn derive_vdf_domain_tag(domain: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_PAD_BYTE);
    h.absorb(b"DRG/PQVDF/DOM/v1");
    h.absorb_u64(domain.len() as u64);
    h.absorb(domain);
    h.digest32()
}

#[inline(always)]
fn bytes32_to_words(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

#[inline(always)]
fn words_to_bytes32(w: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &lane) in w.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&lane.to_le_bytes());
    }
    out
}

/// Build the exact 1600-bit pre-permutation `TurboSHAKE256` state for `s_t || domain_tag`
/// (`64` bytes absorbed, `0x1F` at byte `64` = lane `8` low byte, `0x80` at byte `135` = lane `16` MSB).
#[inline(always)]
pub const fn vdf_step_input_state(s_words: &[u64; 4], domain_words: &[u64; 4]) -> State {
    let mut st = [0u64; 25];
    st[0] = s_words[0];
    st[1] = s_words[1];
    st[2] = s_words[2];
    st[3] = s_words[3];
    st[4] = domain_words[0];
    st[5] = domain_words[1];
    st[6] = domain_words[2];
    st[7] = domain_words[3];
    st[8] = TURBOSHAKE_PAD_BYTE as u64;
    st[16] = 0x8000_0000_0000_0000;
    st
}

/// One register-resident sequential `TurboSHAKE12` step on `[u64; 4]` words.
#[inline(always)]
pub fn vdf_step_words(s_words: &[u64; 4], domain_words: &[u64; 4]) -> [u64; 4] {
    let mut st = vdf_step_input_state(s_words, domain_words);
    keccak_p12(&mut st);
    [st[0], st[1], st[2], st[3]]
}

/// One sequential `TurboSHAKE12` VDF step on 32-byte digests (byte-identical to RFC 9861
/// `TurboShake256::new(0x1F).absorb(s_t).absorb(domain_tag).digest32()`).
#[inline]
pub fn turbo_shake12_step(s_t: &[u8; 32], domain_tag: &[u8; 32]) -> [u8; 32] {
    let sw = bytes32_to_words(s_t);
    let dw = bytes32_to_words(domain_tag);
    words_to_bytes32(&vdf_step_words(&sw, &dw))
}

/// Evaluate `IteratedTurboShake12(x, domain, total_steps)` sequentially without checkpoints.
pub fn eval_iterated_turboshake12(
    x: [u8; 32],
    domain: &[u8],
    total_steps: u64,
) -> [u8; 32] {
    let domain_tag = derive_vdf_domain_tag(domain);
    let dw = bytes32_to_words(&domain_tag);
    let mut cur = bytes32_to_words(&x);
    for _ in 0..total_steps {
        cur = vdf_step_words(&cur, &dw);
    }
    words_to_bytes32(&cur)
}

/// Tree-segmented checkpoint envelope emitted on the fly by the sequential `TurboSHAKE12` evaluator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqVdfCheckpointProof {
    pub input: [u8; 32],
    pub output: [u8; 32],
    pub domain_tag: [u8; 32],
    pub total_steps: u64,
    pub num_chunks: usize,
    /// `K + 1` stream checkpoints `[s_0, s_{T/K}, s_{2T/K}, ..., s_T]`.
    pub checkpoints: Vec<[u8; 32]>,
    /// Binary `TurboSHAKE256` Merkle root committing all `K` chunk transitions `(j, s_{j*L}, s_{(j+1)*L})`.
    pub tree_root: [u8; 32],
}

/// Logarithmic Merkle authentication path proving chunk `chunk_idx` transition `(start, end)` under
/// `tree_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointMerkleOpening {
    pub chunk_idx: usize,
    pub start: [u8; 32],
    pub end: [u8; 32],
    pub siblings: Vec<[u8; 32]>,
}

/// Succinct `ZKU1` coset `BinPcs` (`Qrom128`) + `ZkSlab` + `KeccakInPlaceCo` (`Variant::TurboShake12`)
/// proof for a single `L`-step sequential chunk `(chunk_idx, start -> end)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqVdfSlabChunkProof {
    pub chunk_idx: usize,
    pub start: [u8; 32],
    pub end: [u8; 32],
    pub keccak_proof: HiddenProof<KeccakInPlaceProof>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkUniformOpening,
}

/// Complete tree-segmented parallel-proved succinct `ZkSlab`/`BinPcs` VDF proof (`O(K polylog(T/K))`
/// sublinear verification without re-running the `T` sequential hashes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqVdfSuccinctSlabProof {
    pub input: [u8; 32],
    pub output: [u8; 32],
    pub domain_tag: [u8; 32],
    pub total_steps: u64,
    pub num_chunks: usize,
    pub checkpoints: Vec<[u8; 32]>,
    pub tree_root: [u8; 32],
    pub chunk_proofs: Vec<PqVdfSlabChunkProof>,
}

/// Sequential evaluator that invokes `on_chunk_ready(chunk_idx, chunk_start, chunk_end)` **on the
/// fly** as soon as each chunk of `total_steps / num_chunks` sequential steps finishes.
pub fn prove_streaming_with_callback(
    x: [u8; 32],
    domain: &[u8],
    total_steps: u64,
    num_chunks: usize,
    mut on_chunk_ready: impl FnMut(usize, [u8; 32], [u8; 32]),
) -> Result<PqVdfCheckpointProof, PqVdfError> {
    let chunk_steps = checked_chunk_steps(total_steps, num_chunks)?;
    let domain_tag = derive_vdf_domain_tag(domain);
    let dw = bytes32_to_words(&domain_tag);

    let mut checkpoints = Vec::with_capacity(num_chunks + 1);
    checkpoints.push(x);

    let mut cur = bytes32_to_words(&x);
    let mut start_bytes = x;
    for chunk_idx in 0..num_chunks {
        for _ in 0..chunk_steps {
            cur = vdf_step_words(&cur, &dw);
        }
        let end_bytes = words_to_bytes32(&cur);
        checkpoints.push(end_bytes);
        on_chunk_ready(chunk_idx, start_bytes, end_bytes);
        start_bytes = end_bytes;
    }

    let output = words_to_bytes32(&cur);
    let tree_root = compute_checkpoint_tree_root(&domain_tag, chunk_steps, &checkpoints);

    Ok(PqVdfCheckpointProof {
        input: x,
        output,
        domain_tag,
        total_steps,
        num_chunks,
        checkpoints,
        tree_root,
    })
}

/// Sequential evaluator emitting `K + 1` checkpoints and their binary `TurboSHAKE256` Merkle root.
pub fn prove_streaming_checkpoints(
    x: [u8; 32],
    domain: &[u8],
    total_steps: u64,
    num_chunks: usize,
) -> Result<PqVdfCheckpointProof, PqVdfError> {
    prove_streaming_with_callback(x, domain, total_steps, num_chunks, |_, _, _| {})
}

/// Check the chunking parameters shared by every prover and verifier entry point and return the
/// chunk length `L = total_steps / num_chunks`.
fn checked_chunk_steps(total_steps: u64, num_chunks: usize) -> Result<u64, PqVdfError> {
    if total_steps == 0 || num_chunks == 0 || num_chunks > MAX_CHUNKS {
        return Err(PqVdfError::InvalidParameters);
    }
    // `num_chunks <= MAX_CHUNKS`, so the conversion is exact.
    let chunks = num_chunks as u64;
    if !total_steps.is_multiple_of(chunks) {
        return Err(PqVdfError::InvalidParameters);
    }
    Ok(total_steps / chunks)
}

/// Check that a chunk length is one the succinct `ZkSlab` path can lay out (a power of two in
/// `2..=2^28`) and return it as a `usize`.
fn checked_succinct_chunk_steps(chunk_steps: u64) -> Result<usize, PqVdfError> {
    let steps = usize::try_from(chunk_steps).map_err(|_| PqVdfError::InvalidParameters)?;
    if steps < 2
        || !steps.is_power_of_two()
        || steps.trailing_zeros() as usize > MAX_SUCCINCT_LANE_VARS
    {
        return Err(PqVdfError::InvalidParameters);
    }
    Ok(steps)
}

fn check_step_limit(total_steps: u64, max_verify_steps: u64) -> Result<(), PqVdfError> {
    if total_steps > max_verify_steps {
        return Err(PqVdfError::StepLimitExceeded { total_steps, max_verify_steps });
    }
    Ok(())
}

/// Check that `checkpoints` holds exactly `num_chunks + 1` entries, the first equal to `input` and
/// the last equal to `output`.
fn check_checkpoint_boundaries(
    num_chunks: usize,
    checkpoints: &[[u8; 32]],
    input: &[u8; 32],
    output: &[u8; 32],
) -> Result<(), PqVdfError> {
    if num_chunks.checked_add(1) != Some(checkpoints.len()) {
        return Err(PqVdfError::BoundaryOrContinuityMismatch);
    }
    match (checkpoints.first(), checkpoints.last()) {
        (Some(first), Some(last)) if first == input && last == output => Ok(()),
        _ => Err(PqVdfError::BoundaryOrContinuityMismatch),
    }
}

/// Verify [`PqVdfCheckpointProof`] in parallel across available CPU cores (`O(T / num_cores)`
/// wall-clock), checking domain binding, boundary pins, inter-chunk continuity, checkpoint Merkle
/// root, and every chunk's `T / K` sequential `TurboSHAKE12` transitions.
///
/// Rejects a proof claiming more than [`DEFAULT_MAX_VERIFY_STEPS`] steps; see
/// [`verify_parallel_with_limit`].
pub fn verify_parallel(
    proof: &PqVdfCheckpointProof,
    domain: &[u8],
) -> Result<(), PqVdfError> {
    verify_parallel_with_limit(proof, domain, DEFAULT_MAX_VERIFY_STEPS)
}

/// [`verify_parallel`] with a caller-chosen step bound. Verification replays every step, so its
/// cost is `proof.total_steps` permutation calls; a proof with `total_steps > max_verify_steps` is
/// rejected with [`PqVdfError::StepLimitExceeded`] before anything is hashed.
pub fn verify_parallel_with_limit(
    proof: &PqVdfCheckpointProof,
    domain: &[u8],
    max_verify_steps: u64,
) -> Result<(), PqVdfError> {
    check_step_limit(proof.total_steps, max_verify_steps)?;
    let chunk_steps = checked_chunk_steps(proof.total_steps, proof.num_chunks)?;
    let expected_domain_tag = derive_vdf_domain_tag(domain);
    if proof.domain_tag != expected_domain_tag {
        return Err(PqVdfError::BoundaryOrContinuityMismatch);
    }
    check_checkpoint_boundaries(proof.num_chunks, &proof.checkpoints, &proof.input, &proof.output)?;

    let expected_root =
        compute_checkpoint_tree_root(&proof.domain_tag, chunk_steps, &proof.checkpoints);
    if proof.tree_root != expected_root {
        return Err(PqVdfError::CheckpointTreeMismatch);
    }

    let dw = bytes32_to_words(&proof.domain_tag);
    let chunk_results: Vec<bool> = dsig_field::par::map_range(proof.num_chunks, 1, |chunk_idx| {
        let mut cur = bytes32_to_words(&proof.checkpoints[chunk_idx]);
        for _ in 0..chunk_steps {
            cur = vdf_step_words(&cur, &dw);
        }
        words_to_bytes32(&cur) == proof.checkpoints[chunk_idx + 1]
    });

    for (chunk_idx, ok) in chunk_results.into_iter().enumerate() {
        if !ok {
            return Err(PqVdfError::ChunkTransitionInvalid { chunk_idx });
        }
    }
    Ok(())
}

/// Open a compact `O(log K)` binary `TurboSHAKE256` Merkle path for chunk `chunk_idx` inside
/// `proof`.
pub fn open_checkpoint_transition(
    proof: &PqVdfCheckpointProof,
    chunk_idx: usize,
) -> Result<CheckpointMerkleOpening, PqVdfError> {
    let chunk_steps = checked_chunk_steps(proof.total_steps, proof.num_chunks)?;
    if chunk_idx >= proof.num_chunks
        || proof.num_chunks.checked_add(1) != Some(proof.checkpoints.len())
    {
        return Err(PqVdfError::InvalidParameters);
    }
    // `K` leaves are padded to a power of two, so every layer below the root has even length and
    // holds the sibling of each of its nodes.
    let layers = build_checkpoint_tree_layers(&proof.domain_tag, chunk_steps, &proof.checkpoints);
    let mut idx = chunk_idx;
    let mut siblings = Vec::with_capacity(layers.len().saturating_sub(1));
    for layer in layers.iter().take(layers.len().saturating_sub(1)) {
        siblings.push(layer[idx ^ 1]);
        idx >>= 1;
    }
    Ok(CheckpointMerkleOpening {
        chunk_idx,
        start: proof.checkpoints[chunk_idx],
        end: proof.checkpoints[chunk_idx + 1],
        siblings,
    })
}

/// Verify an `O(log K)` [`CheckpointMerkleOpening`] against the `tree_root` of a proof of `num_chunks` chunks of
/// `chunk_steps` steps. The count is the caller's: it fixes the tree's depth, and the leaves that fill the tree up are
/// nobody's chunks (Lean `opening_sound`).
pub fn verify_checkpoint_opening(
    tree_root: &[u8; 32],
    domain_tag: &[u8; 32],
    chunk_steps: u64,
    num_chunks: usize,
    opening: &CheckpointMerkleOpening,
) -> bool {
    if num_chunks > MAX_CHUNKS || opening.chunk_idx >= num_chunks {
        return false;
    }
    let expected_depth = num_chunks.next_power_of_two().trailing_zeros() as usize;
    if opening.siblings.len() != expected_depth {
        return false;
    }
    let mut cur = hash_checkpoint_leaf(
        domain_tag,
        chunk_steps,
        opening.chunk_idx,
        &opening.start,
        &opening.end,
    );
    let mut idx = opening.chunk_idx;
    for sib in &opening.siblings {
        cur = if (idx & 1) == 0 {
            hash_checkpoint_internal(&cur, sib)
        } else {
            hash_checkpoint_internal(sib, &cur)
        };
        idx >>= 1;
    }
    cur == *tree_root
}

/// Streaming sequential evaluator + concurrent background `ZkSlab` (`ZKU1` `Qrom128`) STARK prover:
/// as soon as chunk `j` (`L = total_steps / num_chunks` sequential steps, `L >= 2` a power of two)
/// completes on the sequential thread, it is dispatched over a bounded `mpsc` channel to background
/// prover threads while the sequential thread continues evaluating chunk `j + 1`.
///
/// At most `4` completed chunks wait for a worker (`PROVER_WORK_QUEUE_DEPTH`). When the workers fall
/// that far behind, the sequential thread pauses until one takes a chunk, so memory stays bounded
/// by a fixed number of `512 * L`-byte step tables instead of growing with `total_steps`. The
/// first chunk that fails to prove ends the run with its error.
pub fn prove_streaming_succinct_slab_os(
    x: [u8; 32],
    domain: &[u8],
    total_steps: u64,
    num_chunks: usize,
) -> Result<PqVdfSuccinctSlabProof, PqVdfError> {
    let chunk_steps_u64 = checked_chunk_steps(total_steps, num_chunks)?;
    let chunk_steps = checked_succinct_chunk_steps(chunk_steps_u64)?;
    let table_len = chunk_steps
        .checked_mul(LANE_WORDS)
        .ok_or(PqVdfError::InvalidParameters)?;

    // Draw independent per-chunk prover CSPRNG seeds from `/dev/urandom`.
    let mut master_rng = XofRng::from_os().map_err(|_| PqVdfError::Entropy)?;
    let chunk_seeds: Vec<[u8; 32]> = (0..num_chunks)
        .map(|_| {
            let mut s = [0u8; 32];
            master_rng.fill(&mut s);
            s
        })
        .collect();

    let domain_tag = derive_vdf_domain_tag(domain);
    let dw = bytes32_to_words(&domain_tag);

    let worker_count = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, num_chunks);

    let mut checkpoints = Vec::with_capacity(num_chunks + 1);
    checkpoints.push(x);

    let mut collected: Vec<Option<PqVdfSlabChunkProof>> = (0..num_chunks).map(|_| None).collect();

    std::thread::scope(|scope| -> Result<(), PqVdfError> {
        type WorkItem = (usize, [u8; 32], [u8; 32], Vec<u64>, [u8; 32]);
        let (work_tx, work_rx) = mpsc::sync_channel::<WorkItem>(PROVER_WORK_QUEUE_DEPTH);
        // The mutex only shares the single consuming end among the workers: an idle worker holds
        // it while it waits for the next chunk and releases it before proving. The sequential
        // thread never takes it, so a full queue cannot block against it.
        let work_rx = std::sync::Arc::new(std::sync::Mutex::new(work_rx));
        let (res_tx, res_rx) = mpsc::channel::<Result<PqVdfSlabChunkProof, PqVdfError>>();

        for _ in 0..worker_count {
            let rx = std::sync::Arc::clone(&work_rx);
            let tx = res_tx.clone();
            scope.spawn(move || {
                loop {
                    let item = {
                        let Ok(guard) = rx.lock() else {
                            break;
                        };
                        guard.recv()
                    };
                    let Ok((chunk_idx, start_b, end_b, table_words, rng_seed)) = item else {
                        break;
                    };
                    let res = prove_single_slab_chunk(
                        &domain_tag,
                        chunk_idx,
                        chunk_steps,
                        &start_b,
                        &end_b,
                        &table_words,
                        rng_seed,
                    );
                    // Nobody is collecting results once the sequential thread has returned.
                    if tx.send(res).is_err() {
                        break;
                    }
                }
            });
        }
        // Only the workers keep the two channel ends they use. If every worker stops, the work
        // queue closes and a pending `send` returns instead of waiting on a full queue.
        drop(work_rx);
        drop(res_tx);

        let mut received = 0usize;

        // Strictly sequential wall-clock evaluation thread streaming completed chunks immediately!
        let mut cur = bytes32_to_words(&x);
        for (chunk_idx, &seed_j) in chunk_seeds.iter().enumerate() {
            let start_bytes = words_to_bytes32(&cur);
            let mut table_words = vec![0u64; table_len];
            for u in 0..chunk_steps {
                let in_st = vdf_step_input_state(&cur, &dw);
                let mut out_st = in_st;
                keccak_p12(&mut out_st);
                cur = [out_st[0], out_st[1], out_st[2], out_st[3]];
                let base = u * LANE_WORDS;
                table_words[base..base + 25].copy_from_slice(&in_st);
                table_words[base + OUT_WORD_OFFSET..base + OUT_WORD_OFFSET + 25]
                    .copy_from_slice(&out_st);
            }
            let end_bytes = words_to_bytes32(&cur);
            checkpoints.push(end_bytes);
            work_tx
                .send((chunk_idx, start_bytes, end_bytes, table_words, seed_j))
                .map_err(|_| PqVdfError::ProverWorkerLost)?;
            // Take the results that are already in, so a failed chunk stops the evaluation here.
            while let Ok(res) = res_rx.try_recv() {
                let chunk_proof = res?;
                let idx = chunk_proof.chunk_idx;
                collected[idx] = Some(chunk_proof);
                received += 1;
            }
        }
        drop(work_tx);

        while received < num_chunks {
            let chunk_proof = res_rx.recv().map_err(|_| PqVdfError::ProverWorkerLost)??;
            let idx = chunk_proof.chunk_idx;
            collected[idx] = Some(chunk_proof);
            received += 1;
        }
        Ok(())
    })?;

    let chunk_proofs: Vec<PqVdfSlabChunkProof> = collected
        .into_iter()
        .enumerate()
        .map(|(i, opt)| opt.ok_or(PqVdfError::SuccinctSlabProofInvalid { chunk_idx: i }))
        .collect::<Result<Vec<_>, _>>()?;

    let output = checkpoints[num_chunks];
    let tree_root = compute_checkpoint_tree_root(&domain_tag, chunk_steps_u64, &checkpoints);

    Ok(PqVdfSuccinctSlabProof {
        input: x,
        output,
        domain_tag,
        total_steps,
        num_chunks,
        checkpoints,
        tree_root,
        chunk_proofs,
    })
}

/// Sublinear `O(K polylog(T/K))` parallel verification of [`PqVdfSuccinctSlabProof`]: checks
/// boundary/continuity invariants, binary checkpoint Merkle root, and all `K` hiding `ZkSlab`
/// (`ZKU1` `Qrom128`) + `KeccakInPlaceCo` (`Variant::TurboShake12`) chunk proofs without
/// re-running the sequential hash chain.
///
/// Rejects a proof claiming more than [`DEFAULT_MAX_SUCCINCT_VERIFY_STEPS`] steps; see
/// [`verify_succinct_slab_with_limit`].
pub fn verify_succinct_slab(
    proof: &PqVdfSuccinctSlabProof,
    domain: &[u8],
) -> Result<(), PqVdfError> {
    verify_succinct_slab_with_limit(proof, domain, DEFAULT_MAX_SUCCINCT_VERIFY_STEPS)
}

/// [`verify_succinct_slab`] with a caller-chosen step bound. Each chunk's wiring constraints are
/// rebuilt from the claimed chunk length before its proof is checked, so the verifier's memory and
/// setup time grow with `proof.total_steps`; a proof with `total_steps > max_verify_steps` is
/// rejected with [`PqVdfError::StepLimitExceeded`] before anything is hashed or allocated.
pub fn verify_succinct_slab_with_limit(
    proof: &PqVdfSuccinctSlabProof,
    domain: &[u8],
    max_verify_steps: u64,
) -> Result<(), PqVdfError> {
    check_step_limit(proof.total_steps, max_verify_steps)?;
    let chunk_steps_u64 = checked_chunk_steps(proof.total_steps, proof.num_chunks)?;
    let chunk_steps = checked_succinct_chunk_steps(chunk_steps_u64)?;

    let expected_domain_tag = derive_vdf_domain_tag(domain);
    if proof.domain_tag != expected_domain_tag || proof.chunk_proofs.len() != proof.num_chunks {
        return Err(PqVdfError::BoundaryOrContinuityMismatch);
    }
    check_checkpoint_boundaries(proof.num_chunks, &proof.checkpoints, &proof.input, &proof.output)?;

    let expected_root =
        compute_checkpoint_tree_root(&proof.domain_tag, chunk_steps_u64, &proof.checkpoints);
    if proof.tree_root != expected_root {
        return Err(PqVdfError::CheckpointTreeMismatch);
    }

    for (j, cp) in proof.chunk_proofs.iter().enumerate() {
        if cp.chunk_idx != j
            || cp.start != proof.checkpoints[j]
            || cp.end != proof.checkpoints[j + 1]
        {
            return Err(PqVdfError::BoundaryOrContinuityMismatch);
        }
    }

    let verdicts: Vec<bool> = dsig_field::par::map_range(proof.num_chunks, 1, |j| {
        verify_single_slab_chunk(&proof.domain_tag, chunk_steps, &proof.chunk_proofs[j]).is_ok()
    });

    for (chunk_idx, ok) in verdicts.into_iter().enumerate() {
        if !ok {
            return Err(PqVdfError::SuccinctSlabProofInvalid { chunk_idx });
        }
    }
    Ok(())
}

// ===============================================================================================
// Internal Checkpoint Merkle Tree & Hiding ZkSlab Chunk Circuit Builders
// ===============================================================================================

fn hash_checkpoint_leaf(
    domain_tag: &[u8; 32],
    chunk_steps: u64,
    chunk_idx: usize,
    start: &[u8; 32],
    end: &[u8; 32],
) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_PAD_BYTE);
    h.absorb(b"DRG/PQVDF/LEAF/v1");
    h.absorb(domain_tag);
    h.absorb_u64(chunk_steps);
    h.absorb_u64(chunk_idx as u64);
    h.absorb(start);
    h.absorb(end);
    h.digest32()
}

fn hash_checkpoint_internal(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_PAD_BYTE);
    h.absorb(b"DRG/PQVDF/NODE/v1");
    h.absorb(left);
    h.absorb(right);
    h.digest32()
}

fn build_checkpoint_tree_layers(
    domain_tag: &[u8; 32],
    chunk_steps: u64,
    checkpoints: &[[u8; 32]],
) -> Vec<Vec<[u8; 32]>> {
    // One leaf per adjacent checkpoint pair, padded with zero leaves to a power of two (a single
    // zero leaf when there are fewer than two checkpoints).
    let mut cur_layer: Vec<[u8; 32]> = checkpoints
        .windows(2)
        .enumerate()
        .map(|(j, pair)| hash_checkpoint_leaf(domain_tag, chunk_steps, j, &pair[0], &pair[1]))
        .collect();
    let padded = cur_layer.len().next_power_of_two();
    cur_layer.resize(padded, [0u8; 32]);

    let mut layers = vec![cur_layer];
    while layers.last().expect("non-empty").len() > 1 {
        let prev = layers.last().expect("non-empty");
        let next: Vec<[u8; 32]> = prev
            .chunks_exact(2)
            .map(|pair| hash_checkpoint_internal(&pair[0], &pair[1]))
            .collect();
        layers.push(next);
    }
    layers
}

fn compute_checkpoint_tree_root(
    domain_tag: &[u8; 32],
    chunk_steps: u64,
    checkpoints: &[[u8; 32]],
) -> [u8; 32] {
    let layers = build_checkpoint_tree_layers(domain_tag, chunk_steps, checkpoints);
    layers.last().expect("root layer")[0]
}

fn build_vdf_chunk_zk_slab_plan(
    domain_tag: &[u8; 32],
    chunk_idx: usize,
    chunk_steps: usize,
    start: &[u8; 32],
    end: &[u8; 32],
) -> Result<(Layout, KeccakInPlaceCo, Wiring, Vec<Vec<Vec<usize>>>, Vec<u8>), PqVdfError> {
    let lane_vars = chunk_steps.trailing_zeros() as usize;
    let layout = Layout::new(&[("vdf_turboshake12", lane_vars + LANE_STRIDE_VARS)])
        .map_err(|_| PqVdfError::InvalidParameters)?;
    let seg = SegId(0);
    let port = PermPort {
        in_words: (0..25).collect(),
        out_words: (OUT_WORD_OFFSET..OUT_WORD_OFFSET + 25).collect(),
    };
    let keccak_co = KeccakInPlaceCo::new(
        &layout,
        Variant::TurboShake12,
        vec![PermHost {
            seg,
            lane_vars,
            stride_vars: LANE_STRIDE_VARS,
            ports: vec![port],
        }],
    )
    .map_err(|_| PqVdfError::InvalidParameters)?;

    let start_w = bytes32_to_words(start);
    let end_w = bytes32_to_words(end);
    let dom_w = bytes32_to_words(domain_tag);

    let last_output_word_base = (chunk_steps - 1) * LANE_WORDS + OUT_WORD_OFFSET;
    let mut fixed_words = Vec::with_capacity(8);
    for l in 0..4usize {
        fixed_words.push((l, start_w[l]));
        fixed_words.push((last_output_word_base + l, end_w[l]));
    }

    // Pin the entire 1600-bit RFC 9861 `TurboSHAKE256` non-state suffix (`words 4..25` of every
    // lane: `domain_tag` at `4..8`, `0x1F` at `8`, `0` at `9..16`, `0x8000_0000_0000_0000` at `16`,
    // and `0`-capacity at `17..25`).
    let template = vdf_step_input_state(&[0u64; 4], &dom_w);
    let fixed_word_slices: Vec<FixedWordSlice> = (4..25usize)
        .map(|w_idx| FixedWordSlice {
            start_bit: w_idx * 64,
            stride_words: LANE_WORDS,
            values: vec![template[w_idx]; chunk_steps],
        })
        .collect();

    // Chain `Output_u[words 32..36] == Input_{u+1}[words 0..4]` across `u in 0..(chunk_steps - 1)`.
    let strided_copies = vec![StridedCopy {
        src_bit: OUT_WORD_OFFSET * 64,
        src_stride: LANE_STRIDE_BITS,
        dst_bit: LANE_STRIDE_BITS,
        dst_stride: LANE_STRIDE_BITS,
        count: chunk_steps - 1,
        bit_width: 256,
    }];

    let wiring = Wiring {
        fixed_words,
        fixed_word_slices,
        strided_copies,
        ..Wiring::default()
    };

    let shapes = vec![
        keccak_co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];

    let mut stmt = Vec::with_capacity(128);
    stmt.extend_from_slice(b"DRG/PQVDF/ZKSLAB-CHUNK/v1");
    stmt.extend_from_slice(domain_tag);
    stmt.extend_from_slice(&(chunk_idx as u64).to_le_bytes());
    stmt.extend_from_slice(&(chunk_steps as u64).to_le_bytes());
    stmt.extend_from_slice(start);
    stmt.extend_from_slice(end);

    Ok((layout, keccak_co, wiring, shapes, stmt))
}

fn prove_single_slab_chunk(
    domain_tag: &[u8; 32],
    chunk_idx: usize,
    chunk_steps: usize,
    start: &[u8; 32],
    end: &[u8; 32],
    table_words: &[u64],
    rng_seed: [u8; 32],
) -> Result<PqVdfSlabChunkProof, PqVdfError> {
    let (layout, keccak_co, wiring, shapes, stmt) =
        build_vdf_chunk_zk_slab_plan(domain_tag, chunk_idx, chunk_steps, start, end)?;
    let mut rng = XofRng::from_seed(rng_seed);

    for _attempt in 0..16usize {
        let mut tr = BinTranscript::new(b"DRG/PQVDF/ZKSLAB-TR/v1");
        let mut prover = ZkSlabProver::commit_uniform(
            layout.clone(),
            table_words,
            &shapes,
            &stmt,
            BinZkProfile::Standard128,
            &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
            &mut rng,
            &mut tr,
        )
        .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
        let keccak_proof = prover
            .run_hidden(&keccak_co, &mut rng, &mut tr)
            .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
        let wiring_proof = prover
            .run_hidden(&wiring, &mut rng, &mut tr)
            .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
        match prover.open_uniform(&mut tr) {
            Ok(opening) => {
                return Ok(PqVdfSlabChunkProof {
                    chunk_idx,
                    start: *start,
                    end: *end,
                    keccak_proof,
                    wiring_proof,
                    opening,
                });
            }
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(_) => return Err(PqVdfError::SuccinctSlabProofInvalid { chunk_idx }),
        }
    }
    Err(PqVdfError::SuccinctSlabProofInvalid { chunk_idx })
}

fn verify_single_slab_chunk(
    domain_tag: &[u8; 32],
    chunk_steps: usize,
    cp: &PqVdfSlabChunkProof,
) -> Result<(), PqVdfError> {
    let chunk_idx = cp.chunk_idx;
    let (layout, keccak_co, wiring, shapes, stmt) =
        build_vdf_chunk_zk_slab_plan(domain_tag, chunk_idx, chunk_steps, &cp.start, &cp.end)?;
    let mut tr = BinTranscript::new(b"DRG/PQVDF/ZKSLAB-TR/v1");
    let mut verifier = ZkSlabVerifier::new_uniform(
        layout,
        &shapes,
        &cp.opening,
        &stmt,
        BinZkProfile::Standard128,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut tr,
    )
    .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
    verifier
        .run_hidden(&keccak_co, &cp.keccak_proof, &mut tr)
        .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
    verifier
        .run_hidden(&wiring, &cp.wiring_proof, &mut tr)
        .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
    verifier
        .finish_uniform(&cp.opening, &mut tr)
        .map_err(|_| PqVdfError::SuccinctSlabProofInvalid { chunk_idx })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinExt;

    #[test]
    fn turboshake12_step_matches_rfc9861_sponge_and_streaming_checkpoints_verify() {
        let x = [0x42u8; 32];
        let domain = b"dregg/beacon/epoch-2027";
        let domain_tag = derive_vdf_domain_tag(domain);

        // Single step must match canonical RFC 9861 `TurboShake256::new(0x1F)` byte-for-byte!
        let step_fast = turbo_shake12_step(&x, &domain_tag);
        let mut sponge = TurboShake256::new(TURBOSHAKE_PAD_BYTE);
        sponge.absorb(&x);
        sponge.absorb(&domain_tag);
        assert_eq!(step_fast, sponge.digest32());

        // Streaming evaluation with on-the-fly callbacks matches uncheckpointed sequential chain.
        let mut streamed_events = Vec::new();
        let proof = prove_streaming_with_callback(x, domain, 256, 8, |idx, s_in, s_out| {
            streamed_events.push((idx, s_in, s_out));
        })
        .expect("streaming proof");
        assert_eq!(streamed_events.len(), 8);
        assert_eq!(proof.output, eval_iterated_turboshake12(x, domain, 256));

        verify_parallel(&proof, domain).expect("parallel verification passes");

        // Verify logarithmic Merkle openings for every chunk.
        for j in 0..8usize {
            let op = open_checkpoint_transition(&proof, j).expect("merkle open");
            assert!(verify_checkpoint_opening(
                &proof.tree_root,
                &proof.domain_tag,
                32,
                8,
                &op
            ));
            let mut tampered_op = op;
            tampered_op.end[0] ^= 0x01;
            assert!(!verify_checkpoint_opening(
                &proof.tree_root,
                &proof.domain_tag,
                32,
                8,
                &tampered_op
            ));
        }
    }

    /// The leaves that fill the tree of five chunks up to eight are nobody's, and the count is the verifier's.
    #[test]
    fn openings_are_of_the_proofs_own_chunks() {
        let proof = prove_streaming_checkpoints([7; 32], b"openings", 20, 5).unwrap();
        let ok = |k, op: &CheckpointMerkleOpening| verify_checkpoint_opening(&proof.tree_root, &proof.domain_tag, 4, k, op);
        for j in 0..5 {
            let op = open_checkpoint_transition(&proof, j).unwrap();
            assert!(ok(5, &op) && !ok(4, &op) && !ok(16, &op));
            assert!(!ok(8, &CheckpointMerkleOpening { chunk_idx: j + 5, ..op.clone() }));
            assert!(!ok(5, &CheckpointMerkleOpening { chunk_idx: j + 5, ..op }));
        }
    }

    /// Lean checks the same strings (`PqSequentialBeacon.lean`, "The bytes of Rust").
    #[test]
    fn beacon_is_leans() {
        let proof = prove_streaming_checkpoints([7; 32], b"lean", 6, 3).unwrap();
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        assert_eq!(hex(&proof.domain_tag), "55b152bb3336739f13b6923c414a776a79dd90122e0be89b59619c087fe7399e");
        assert_eq!(hex(&proof.output), "51fb1d5e8b99a40cb9e15e7eea2410d0aafcdbc9eb3296537ba37dda345c1114");
        assert_eq!(hex(&proof.tree_root), "78c4768d6fd4ff211eda8b98bc399f98362c09e00f40f2ca68e33fdaef0f70be");
    }

    #[test]
    fn checkpoint_tamper_domain_mismatch_and_output_corruption_rejected() {
        let x = [0x19u8; 32];
        let domain = b"dregg/temporal-clock/slot-9001";
        let proof = prove_streaming_checkpoints(x, domain, 128, 4).expect("proof");

        // 1. Wrong domain rejected.
        assert_eq!(
            verify_parallel(&proof, b"dregg/temporal-clock/slot-9002"),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );

        // 2. Tampered intermediate checkpoint rejected (even if tree_root is recomputed by attacker!).
        let mut tampered_mid = proof.clone();
        tampered_mid.checkpoints[2][7] ^= 0x80;
        assert_eq!(
            verify_parallel(&tampered_mid, domain),
            Err(PqVdfError::CheckpointTreeMismatch)
        );
        tampered_mid.tree_root =
            compute_checkpoint_tree_root(&tampered_mid.domain_tag, 32, &tampered_mid.checkpoints);
        assert_eq!(
            verify_parallel(&tampered_mid, domain),
            Err(PqVdfError::ChunkTransitionInvalid { chunk_idx: 1 })
        );

        // 3. Tampered final output rejected.
        let mut tampered_out = proof;
        tampered_out.output[31] ^= 0x01;
        assert_eq!(
            verify_parallel(&tampered_out, domain),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );
    }

    #[test]
    fn streaming_parallel_succinct_zkslab_qrom128_vdf_roundtrip_and_tamper_rejection() {
        let x = [0x7Au8; 32];
        let domain = b"dregg/succinct-zkslab-vdf/v1";
        // `T = 16` steps partitioned into `K = 4` chunks of `L = 4` sequential steps each.
        let succinct =
            prove_streaming_succinct_slab_os(x, domain, 16, 4).expect("streaming ZkSlab VDF proof");
        assert_eq!(succinct.output, eval_iterated_turboshake12(x, domain, 16));

        verify_succinct_slab(&succinct, domain).expect("succinct ZkSlab+BinPcs Qrom128 verify");

        // Tamper 1: Corrupt a BinPcs opening coefficient on chunk 2 -> pinpoints `chunk_idx: 2`!
        let mut bad_pcs = succinct.clone();
        bad_pcs.chunk_proofs[2].opening.pcs.final_coeffs[0] ^= BinExt::ONE;
        assert_eq!(
            verify_succinct_slab(&bad_pcs, domain),
            Err(PqVdfError::SuccinctSlabProofInvalid { chunk_idx: 2 })
        );

        // Tamper 2: Recompute tree root over a forged intermediate checkpoint without valid Slab proof!
        let mut forged_ckpt = succinct.clone();
        forged_ckpt.checkpoints[1][0] ^= 0x01;
        forged_ckpt.chunk_proofs[0].end = forged_ckpt.checkpoints[1];
        forged_ckpt.chunk_proofs[1].start = forged_ckpt.checkpoints[1];
        forged_ckpt.tree_root =
            compute_checkpoint_tree_root(&forged_ckpt.domain_tag, 4, &forged_ckpt.checkpoints);
        assert_eq!(
            verify_succinct_slab(&forged_ckpt, domain),
            Err(PqVdfError::SuccinctSlabProofInvalid { chunk_idx: 0 })
        );

        // Tamper 3: Wrong domain rejected.
        assert_eq!(
            verify_succinct_slab(&succinct, b"dregg/succinct-zkslab-vdf/wrong"),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );
    }

    /// A checkpoint proof with caller-chosen shape fields, bound to `domain`.
    fn shaped_checkpoint_proof(
        domain: &[u8],
        total_steps: u64,
        num_chunks: usize,
        checkpoints: Vec<[u8; 32]>,
    ) -> PqVdfCheckpointProof {
        PqVdfCheckpointProof {
            input: [0u8; 32],
            output: [0u8; 32],
            domain_tag: derive_vdf_domain_tag(domain),
            total_steps,
            num_chunks,
            checkpoints,
            tree_root: [0u8; 32],
        }
    }

    #[test]
    fn max_total_steps_with_empty_checkpoints_is_rejected() {
        let domain = b"dregg/shape/empty-checkpoints";

        // Default bound: refused on the step count alone.
        let wrapping = shaped_checkpoint_proof(domain, u64::MAX, usize::MAX, Vec::new());
        assert_eq!(
            verify_parallel(&wrapping, domain),
            Err(PqVdfError::StepLimitExceeded {
                total_steps: u64::MAX,
                max_verify_steps: DEFAULT_MAX_VERIFY_STEPS,
            })
        );
        // With the step bound lifted, `num_chunks + 1` would wrap to the empty length.
        assert_eq!(
            verify_parallel_with_limit(&wrapping, domain, u64::MAX),
            Err(PqVdfError::InvalidParameters)
        );
        assert_eq!(
            open_checkpoint_transition(&wrapping, 0),
            Err(PqVdfError::InvalidParameters)
        );

        // Admissible chunk count, still no checkpoints.
        let empty = shaped_checkpoint_proof(domain, u64::MAX, 1, Vec::new());
        assert_eq!(
            verify_parallel_with_limit(&empty, domain, u64::MAX),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );
        assert_eq!(
            open_checkpoint_transition(&empty, 0),
            Err(PqVdfError::InvalidParameters)
        );
        let small_empty = shaped_checkpoint_proof(domain, 4, 4, Vec::new());
        assert_eq!(
            verify_parallel(&small_empty, domain),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );
    }

    #[test]
    fn chunk_count_above_maximum_is_rejected() {
        let domain = b"dregg/shape/chunk-count";
        let too_many = MAX_CHUNKS + 1;

        // One step per chunk, so the step count is within the default bound.
        let short = shaped_checkpoint_proof(domain, too_many as u64, too_many, vec![[0u8; 32]; 2]);
        assert_eq!(verify_parallel(&short, domain), Err(PqVdfError::InvalidParameters));
        assert_eq!(
            open_checkpoint_transition(&short, 1),
            Err(PqVdfError::InvalidParameters)
        );

        // A chunk count that divides the step count and is far larger than the checkpoint array.
        let huge_chunks = 1usize << 30;
        let huge = shaped_checkpoint_proof(domain, 1u64 << 31, huge_chunks, vec![[0u8; 32]; 1]);
        assert_eq!(
            verify_parallel_with_limit(&huge, domain, u64::MAX),
            Err(PqVdfError::InvalidParameters)
        );

        // At the maximum the count is admissible and the checkpoint length is what fails.
        let at_max = shaped_checkpoint_proof(domain, MAX_CHUNKS as u64, MAX_CHUNKS, vec![[0u8; 32]; 2]);
        assert_eq!(
            verify_parallel(&at_max, domain),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );

        // Provers refuse the same shapes.
        assert_eq!(
            prove_streaming_checkpoints([0u8; 32], domain, too_many as u64, too_many),
            Err(PqVdfError::InvalidParameters)
        );
        assert_eq!(
            prove_streaming_succinct_slab_os([0u8; 32], domain, u64::MAX, usize::MAX),
            Err(PqVdfError::InvalidParameters)
        );
    }

    #[test]
    fn verify_parallel_with_limit_accepts_at_the_limit_and_rejects_above_it() {
        let x = [0x33u8; 32];
        let domain = b"dregg/step-limit";
        let proof = prove_streaming_checkpoints(x, domain, 64, 4).expect("proof");

        assert_eq!(verify_parallel_with_limit(&proof, domain, 64), Ok(()));
        assert_eq!(verify_parallel(&proof, domain), Ok(()));
        assert_eq!(
            verify_parallel_with_limit(&proof, domain, 63),
            Err(PqVdfError::StepLimitExceeded { total_steps: 64, max_verify_steps: 63 })
        );
        // The bound is checked before the domain, so a wrong domain does not change the verdict.
        assert_eq!(
            verify_parallel_with_limit(&proof, b"dregg/step-limit/other", 63),
            Err(PqVdfError::StepLimitExceeded { total_steps: 64, max_verify_steps: 63 })
        );
    }

    #[test]
    fn succinct_verifier_rejects_oversized_and_malformed_shapes() {
        let domain = b"dregg/shape/succinct";
        let shaped = |total_steps: u64, num_chunks: usize, checkpoints: Vec<[u8; 32]>| {
            PqVdfSuccinctSlabProof {
                input: [0u8; 32],
                output: [0u8; 32],
                domain_tag: derive_vdf_domain_tag(domain),
                total_steps,
                num_chunks,
                checkpoints,
                tree_root: [0u8; 32],
                chunk_proofs: Vec::new(),
            }
        };

        let wrapping = shaped(u64::MAX, usize::MAX, Vec::new());
        assert_eq!(
            verify_succinct_slab(&wrapping, domain),
            Err(PqVdfError::StepLimitExceeded {
                total_steps: u64::MAX,
                max_verify_steps: DEFAULT_MAX_SUCCINCT_VERIFY_STEPS,
            })
        );
        assert_eq!(
            verify_succinct_slab_with_limit(&wrapping, domain, u64::MAX),
            Err(PqVdfError::InvalidParameters)
        );

        // A single chunk of `2^40` steps is longer than one slab segment can hold.
        let long_chunk = shaped(1u64 << 40, 1, vec![[0u8; 32]; 2]);
        assert_eq!(
            verify_succinct_slab_with_limit(&long_chunk, domain, u64::MAX),
            Err(PqVdfError::InvalidParameters)
        );

        // No chunk proofs and no checkpoints for a well-formed step count.
        let empty = shaped(16, 4, Vec::new());
        assert_eq!(
            verify_succinct_slab(&empty, domain),
            Err(PqVdfError::BoundaryOrContinuityMismatch)
        );
        assert_eq!(
            verify_succinct_slab_with_limit(&empty, domain, 15),
            Err(PqVdfError::StepLimitExceeded { total_steps: 16, max_verify_steps: 15 })
        );
    }
}
