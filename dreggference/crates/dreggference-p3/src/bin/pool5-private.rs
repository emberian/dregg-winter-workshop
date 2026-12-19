//! Rehearsal helper. Only the public request and proof reach either verifier.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
fn main() -> Result<(), String> {
    if std::env::args().nth(1).as_deref() == Some("verify-transfer") {
        let dir = std::path::PathBuf::from(std::env::args_os().nth(2).ok_or("expected DIR")?);
        let read = |file: &str| std::fs::read(dir.join(file)).map_err(|e| e.to_string());
        let request = read("request")?
            .try_into()
            .map_err(|_| "expected 352 bytes")?;
        return dreggference_p3::verify_transfer_bytes(&request, &read("proof")?);
    }
    dreggference_p3::run_exit_tool()
}
