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
pub extern "C" fn verify_notice() -> i32 {
    INPUT.with_borrow(|bytes| i32::from(notice::verify(bytes).is_err()))
}
