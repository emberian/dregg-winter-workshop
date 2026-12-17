//! A disposable browser worker checks one buyer-authenticated file.
//! The independent SHA-256 pin is checked by the Worker before calling us.
use dsig_calltree::notice;
use std::cell::RefCell;

thread_local! {
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn reserve(size: usize) -> *mut u8 {
    if size <= notice::HEADER_BYTES || size > notice::MAX_NOTICE_BYTES {
        return std::ptr::null_mut();
    }
    INPUT.with_borrow_mut(|bytes| {
        bytes.resize(size, 0);
        bytes.as_mut_ptr()
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn verify_notice_details() -> i32 {
    INPUT.with_borrow_mut(|bytes| {
        let Ok(verified) = notice::verify(bytes) else {
            return -1;
        };
        // Return only authenticated values. The worker owns the original
        // immutable File, so the first 32 bytes of scratch can be reused.
        bytes[0..4].copy_from_slice(&(verified.proof_bytes as u32).to_le_bytes());
        bytes[4..8].copy_from_slice(&(verified.redacted_spans as u32).to_le_bytes());
        bytes[8..16].copy_from_slice(&verified.manifest.cap.to_le_bytes());
        bytes[16..32].copy_from_slice(&verified.call_id);
        0
    })
}
