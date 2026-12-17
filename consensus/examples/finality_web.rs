//! One disposable instance per check. Evidence is supplied separately
//! from the verifier and its enrolled trust roots.
#![cfg(target_arch = "wasm32")]
use checkpoint_relay::{bank, ethereum, paid};

#[link(wasm_import_module = "desk")]
unsafe extern "C" {
    fn read(dst: *mut u8, len: usize) -> usize;
    fn report(data: *const u8, len: usize);
}

#[no_mangle]
pub extern "C" fn check(mode: u32, size: usize) -> u32 {
    let limit = match mode {
        0 => ethereum::UPDATE_LIMIT + 4096,
        1 => ethereum::UPDATE_LIMIT,
        2 => 8 << 20,
        _ => return 0,
    };
    if size == 0 || size > limit {
        return 0;
    }
    let mut raw = vec![0; size];
    // SAFETY: The synchronous host copies exactly size bytes into raw.
    if unsafe { read(raw.as_mut_ptr(), size) } != size {
        return 0;
    }
    let result = match mode {
        0 => ethereum::browser(&raw),
        1 => paid::browser(&raw),
        _ => bank::browser(&raw),
    };
    let code = u32::from(result.is_ok());
    let json = result
        .unwrap_or_else(|e| serde_json::json!({ "error": e }))
        .to_string();
    // SAFETY: The host reads the string before returning and retains no pointer.
    unsafe { report(json.as_ptr(), json.len()) };
    code
}
