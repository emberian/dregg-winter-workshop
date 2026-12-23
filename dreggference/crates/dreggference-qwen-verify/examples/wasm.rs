// SPDX-License-Identifier: AGPL-3.0-or-later
//! The verifier as a WebAssembly module with a bare C interface, for `scripts/verify.mjs`.
//! `verify` reads `model_root (170) || evidence` and answers 1 (clean), 2 (suspicious) or 0.

#[path = "../tests/demo.rs"]
mod demo;

use dreggference_qwen_verify::{claim::Screen, WeightModelRoot24L};
use std::sync::Mutex;

const ROOT_BYTES: usize = 170;

/// The screen of the last call; its public tables serve every later one.
static SCREEN: Mutex<Option<Screen>> = Mutex::new(None);

#[no_mangle]
pub extern "C" fn reserve(len: usize) -> *mut u8 {
    Box::leak(vec![0u8; len].into_boxed_slice()).as_mut_ptr()
}

/// # Safety
/// `ptr` and `len` are those of one `reserve` call; the buffer is freed here.
#[no_mangle]
pub unsafe extern "C" fn verify(ptr: *mut u8, len: usize, drain: bool) -> u32 {
    let input = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)) };
    let Some((root, evidence)) = input.split_at_checked(ROOT_BYTES) else {
        return 0;
    };
    let Ok(root) = WeightModelRoot24L::from_bytes(root) else {
        return 0;
    };
    let w = if drain {
        demo::drain()
    } else {
        demo::ordinary()
    };
    let Ok(mut cached) = SCREEN.lock() else {
        return 0;
    };
    let screen = match cached.take() {
        Some(s) => s.for_model(root),
        None => Screen::new(root),
    };
    cached
        .insert(screen)
        .rule(&w, evidence)
        .map_or(0, |r| r.output()[0] as u32)
}
