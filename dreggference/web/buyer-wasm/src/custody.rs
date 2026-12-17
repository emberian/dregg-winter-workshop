//! Two blocking writes to the buyer's private store. These imports never
//! share the transport's send path. A successful return means the host has
//! durably stored the complete record, including its independent query pin.

#[link(wasm_import_module = "dpw")]
extern "C" {
    #[link_name = "save_query"]
    fn persist_query(bytes: *const u8, size: usize) -> i32;
    #[link_name = "save_reply"]
    fn persist_reply(bytes: *const u8, size: usize) -> i32;
}

fn persist(
    bytes: &[u8],
    limit: usize,
    write: unsafe extern "C" fn(*const u8, usize) -> i32,
) -> Result<(), String> {
    if bytes.is_empty() || bytes.len() > limit {
        return Err("Invalid private continuation size".into());
    }
    // SAFETY: the host borrows this slice during this call only. It copies
    // the record before any asynchronous work and does not reenter Wasm.
    if unsafe { write(bytes.as_ptr(), bytes.len()) } != 0 {
        return Err("Could not commit the private continuation".into());
    }
    Ok(())
}

pub(crate) fn save_query(bytes: &[u8]) -> Result<(), String> {
    persist(bytes, 4096, persist_query)
}

pub(crate) fn save_reply(bytes: &[u8]) -> Result<(), String> {
    persist(bytes, 2 << 20, persist_reply)
}
