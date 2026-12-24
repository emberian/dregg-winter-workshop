// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the bench calls. An answer that is bytes is left in [`ANSWER`], read with `answer_ptr` and `answer_len`.

use std::cell::RefCell;

use crate::device::{WebGpu, with_webgpu};
use crate::workload::{PROFILES, Table, check, intent, job, prove};

thread_local! {
    static ANSWER: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static TABLE: RefCell<Option<Table>> = const { RefCell::new(None) };
}

/// `least_code` zero is no GPU.
fn on<R>(least_code: usize, f: impl FnOnce() -> R) -> R {
    if least_code == 0 { f() } else { with_webgpu(WebGpu { least_code, least_products: 1 << 22 }, f) }
}

/// Keep `r`'s bytes, or its error's text: 0 or 1.
fn answer(r: Result<Vec<u8>, String>) -> u32 {
    let (status, bytes) = r.map_or_else(|e| (1, e.into_bytes()), |b| (0, b));
    ANSWER.set(bytes);
    status
}

#[unsafe(no_mangle)]
extern "C" fn answer_ptr() -> *const u8 {
    ANSWER.with_borrow(|a| a.as_ptr())
}

#[unsafe(no_mangle)]
extern "C" fn answer_len() -> usize {
    ANSWER.with_borrow(Vec::len)
}

/// A table of `2^word_vars` words to commit to.
#[unsafe(no_mangle)]
extern "C" fn table(word_vars: usize) {
    TABLE.set(Some(Table::new(word_vars)));
}

/// Commit to the table: its root.
#[unsafe(no_mangle)]
extern "C" fn commit_table(least_code: usize) -> u32 {
    let root = TABLE.with_borrow_mut(|t| on(least_code, || t.as_mut().map(Table::commit)));
    answer(root.ok_or("no table".into()))
}

/// Open the last commitment at a point and check the proof: the proof.
#[unsafe(no_mangle)]
extern "C" fn open_table(least_code: usize) -> u32 {
    answer(TABLE.with_borrow(|t| on(least_code, || t.as_ref().ok_or("no table".to_string())?.open())))
}

/// Prove a swap intent at a profile: the spend.
#[unsafe(no_mangle)]
extern "C" fn spend(profile: usize, seed: u32, least_code: usize) -> u32 {
    let mut s = [9; 32];
    s[..4].copy_from_slice(&seed.to_le_bytes());
    answer(on(least_code, || prove(&intent(), PROFILES[profile], s)))
}

/// Check the spend that was last proved, on the CPU, as whoever receives it does. The answer stays when it is good.
#[unsafe(no_mangle)]
extern "C" fn check_spend(profile: usize) -> u32 {
    match ANSWER.with_borrow(|p| check(&intent(), PROFILES[profile], p)) {
        Ok(()) => 0,
        Err(e) => answer(Err(e)),
    }
}

/// The wallet's job of the spend, for the page's own prover (`scripts/provers-check.mjs`).
#[unsafe(no_mangle)]
extern "C" fn spend_job(profile: usize, l1: u32) -> u32 {
    answer(Ok(job(PROFILES[profile], l1 != 0)))
}
