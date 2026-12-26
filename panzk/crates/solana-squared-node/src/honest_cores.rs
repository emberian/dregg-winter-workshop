// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compiled Lean honest voter, committee `SignsOnce` WAL, and one-time-key wallet transition
//! guards (`panzk/lean/PanZk/Zkvm/HonestCoresC.lean`, linked by `build.rs`;
//! `PanZk.Zkvm.HonestCoresCSound` proves every export equal to `PanZk.Zkvm.SignsOnce.write`,
//! monotone finality `Voter`, `HolderRecord`, and `PanZk.Zkvm.SolanaSquared.Book.planned`).
//!
//! The compiled code reads the words of an input and appends words to an output. This module
//! supplies those two operations (`hc_word`, `hc_push`) over a [`Cx`] whose address every call
//! passes, so the code keeps no global state, and writes the inputs in the encodings the Lean
//! module's docstring fixes.

use panzk_zkvm::solana_squared::step::{Plan, Root};

unsafe extern "C" {
    fn hc_signs_once_decide(cx: u64, t: u64) -> u64;
    fn hc_voter_decide(cx: u64, t: u64) -> u64;
    fn hc_holder_record_decide(cx: u64, t: u64) -> u64;
    fn hc_holder_plan(cx: u64, t: u64) -> u64;
}

/// One evaluation: the input's words and the output words pushed so far.
struct Cx<'a> {
    input: &'a [u64],
    out: Vec<u64>,
    in_order: bool,
}

/// Word `i` of the input, zero past its end.
///
/// # Safety
/// `cx` is the address [`run`] passed for the duration of its call into the compiled code.
#[unsafe(no_mangle)]
unsafe extern "C" fn hc_word(cx: u64, i: u64) -> u64 {
    let c = unsafe { &*(cx as usize as *const Cx<'_>) };
    usize::try_from(i).ok().and_then(|idx| c.input.get(idx)).copied().unwrap_or(0)
}

/// Append `w` to the output, whose length the token `t` is; returns the new length.
///
/// # Safety
/// As [`hc_word`].
#[unsafe(no_mangle)]
unsafe extern "C" fn hc_push(cx: u64, t: u64, w: u64) -> u64 {
    let c = unsafe { &mut *(cx as usize as *mut Cx<'_>) };
    c.in_order &= t == c.out.len() as u64;
    c.out.push(w);
    c.out.len() as u64
}

fn run(export: unsafe extern "C" fn(u64, u64) -> u64, input: &[u64]) -> Vec<u64> {
    let mut c = Cx { input, out: Vec::with_capacity(4), in_order: true };
    let t = unsafe { export(&raw mut c as usize as u64, 0) };
    assert!(c.in_order && t == c.out.len() as u64, "compiled honest core pushed out of token order");
    c.out
}

/// Decision returned by compiled Lean `SignsOnce`, `Voter`, and `HolderRecord` guards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HonestDecision {
    /// Conflicting message at the same place, or height/number below the monotonic floor.
    Refuse,
    /// Exact idempotent replay of an already-durable record at this place.
    Replay,
    /// Fresh place at or above the floor: persist to the durable WAL before signing/releasing.
    WriteThenSign,
}

impl HonestDecision {
    fn from_word(w: u64) -> Self {
        match w {
            1 => Self::Replay,
            2 => Self::WriteThenSign,
            _ => Self::Refuse,
        }
    }
}

/// Pack any byte slice into a domain-separated 4-word (`256`-bit) BLAKE3 digest for compiled Lean
/// `Dg` equality comparison.
pub fn digest_words4(domain: &str, payload: &[u8]) -> [u64; 4] {
    let mut hasher = blake3::Hasher::new_derive_key(domain);
    hasher.update(payload);
    let bytes = *hasher.finalize().as_bytes();
    core::array::from_fn(|k| u64::from_le_bytes(*bytes[8 * k..].first_chunk().expect("8 bytes")))
}

/// Pack a 32-byte digest directly into 4 little-endian `u64` words.
pub fn bytes32_to_words4(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|k| u64::from_le_bytes(*bytes[8 * k..].first_chunk().expect("8 bytes")))
}

/// Compiled Lean `hc_signs_once_decide` (`PanZk.Zkvm.SignsOnce.write` with compaction `floor` over
/// `(run, height, round)` places).
pub fn signs_once_decide(
    floor: u64,
    run_id: u64,
    height: u64,
    round: u64,
    digest: &[u64; 4],
    records: &[(u64, u64, u64, [u64; 4])],
) -> HonestDecision {
    let mut input = Vec::with_capacity(9 + 7 * records.len());
    input.extend([floor, run_id, height, round]);
    input.extend_from_slice(digest);
    input.push(records.len() as u64);
    for (r_run, r_height, r_round, r_dg) in records {
        input.extend([*r_run, *r_height, *r_round]);
        input.extend_from_slice(r_dg);
    }
    let out = run(hc_signs_once_decide, &input);
    HonestDecision::from_word(out[0])
}

/// Compiled Lean `hc_voter_decide` (`Voter::sign` monotone statement-number WAL guard).
pub fn voter_decide(
    last: Option<(u64, &[u64; 4])>,
    cand_number: u64,
    cand_digest: &[u64; 4],
) -> HonestDecision {
    let mut input = [0u64; 11];
    if let Some((last_num, last_dg)) = last {
        input[0] = 1;
        input[1] = last_num;
        input[2..6].copy_from_slice(last_dg);
    }
    input[6] = cand_number;
    input[7..11].copy_from_slice(cand_digest);
    let out = run(hc_voter_decide, &input);
    HonestDecision::from_word(out[0])
}

/// Compiled Lean `hc_holder_record_decide` (`HolderRecord`: `SignsOnce.write Signed.place` over
/// `(instance, nonce)` one-time-key places).
pub fn holder_record_decide(
    inst: &Root,
    nonce: u64,
    msg: &Root,
    records: &[(Root, u64, Root)],
) -> HonestDecision {
    let mut input = Vec::with_capacity(10 + 9 * records.len());
    input.extend_from_slice(inst);
    input.push(nonce);
    input.extend_from_slice(msg);
    input.push(records.len() as u64);
    for (r_inst, r_nonce, r_msg) in records {
        input.extend_from_slice(r_inst);
        input.push(*r_nonce);
        input.extend_from_slice(r_msg);
    }
    let out = run(hc_holder_record_decide, &input);
    HonestDecision::from_word(out[0])
}

/// Compiled Lean `hc_holder_plan` (`PanZk.Zkvm.SolanaSquared.Book.planned`).
pub fn holder_plan(now: u64, signed: Option<&[u64]>, choice: u32, draw: u64) -> Option<Plan> {
    let list = signed.unwrap_or_default();
    let mut input = Vec::with_capacity(5 + list.len());
    input.extend([
        now,
        u64::from(choice),
        draw,
        u64::from(signed.is_some()),
        list.len() as u64,
    ]);
    input.extend_from_slice(list);
    let out = run(hc_holder_plan, &input);
    assert_eq!(out.len(), 4, "hc_holder_plan pushes 4 words");
    if out[0] == 0 {
        None
    } else if out[1] == 0 {
        Some(Plan { change: None, leg: out[3] })
    } else {
        Some(Plan { change: Some(out[2]), leg: out[3] })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::step::plan as rust_plan;

    #[test]
    fn compiled_signs_once_enforces_floor_replay_and_conflict_refusal() {
        let d_a = [11, 22, 33, 44];
        let d_b = [99, 22, 33, 44];
        assert_eq!(signs_once_decide(3, 0, 7, 0, &d_a, &[]), HonestDecision::WriteThenSign);
        let recs = [(0, 7, 0, d_a)];
        assert_eq!(signs_once_decide(3, 0, 7, 0, &d_a, &recs), HonestDecision::Replay);
        assert_eq!(signs_once_decide(3, 0, 7, 0, &d_b, &recs), HonestDecision::Refuse);
        assert_eq!(signs_once_decide(3, 0, 2, 0, &d_a, &recs), HonestDecision::Refuse);
        assert_eq!(signs_once_decide(3, 0, 7, 1, &d_b, &recs), HonestDecision::WriteThenSign);
    }

    #[test]
    fn compiled_voter_decide_enforces_monotone_height_and_replay() {
        let d1 = [1, 2, 3, 4];
        let d2 = [5, 6, 7, 8];
        assert_eq!(voter_decide(None, 10, &d1), HonestDecision::WriteThenSign);
        assert_eq!(voter_decide(Some((10, &d1)), 10, &d1), HonestDecision::Replay);
        assert_eq!(voter_decide(Some((10, &d1)), 10, &d2), HonestDecision::Refuse);
        assert_eq!(voter_decide(Some((10, &d1)), 9, &d1), HonestDecision::Refuse);
        assert_eq!(voter_decide(Some((10, &d1)), 11, &d2), HonestDecision::WriteThenSign);
    }

    #[test]
    fn compiled_holder_record_decide_prevents_one_time_key_reuse() {
        let inst_a = [7, 7, 7, 7];
        let inst_b = [8, 8, 8, 8];
        let msg_1 = [10, 20, 30, 40];
        let msg_2 = [50, 60, 70, 80];
        let recs = [(inst_a, 5, msg_1)];
        assert_eq!(holder_record_decide(&inst_a, 5, &msg_1, &recs), HonestDecision::Replay);
        assert_eq!(holder_record_decide(&inst_a, 5, &msg_2, &recs), HonestDecision::Refuse);
        assert_eq!(holder_record_decide(&inst_a, 6, &msg_2, &recs), HonestDecision::WriteThenSign);
        assert_eq!(holder_record_decide(&inst_b, 5, &msg_2, &recs), HonestDecision::WriteThenSign);
    }

    #[test]
    fn compiled_holder_plan_matches_reference_across_boundaries() {
        let histories: &[Option<&[u64]>] = &[
            None,
            Some(&[]),
            Some(&[0, 1, 2, 5]),
            Some(&[766]),
            Some(&[768]),
            Some(&[1007]),
            Some(&[0, 767, 1024, 1030]),
        ];
        let nonces = [0, 1, 6, 767, 768, 1006, 1007, 1022, 1023, 1024, 2047, u64::MAX - 500, u64::MAX];
        for &now in &nonces {
            for &had in histories {
                for choice in [0, 1, 15, 16] {
                    for draw in [0, 42, 255, 999] {
                        assert_eq!(
                            holder_plan(now, had, choice, draw),
                            rust_plan(now, had, choice, draw),
                            "mismatch at now={now}, had={had:?}, choice={choice}, draw={draw}"
                        );
                    }
                }
            }
        }
    }
}
