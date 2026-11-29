// Records the rustc flags cargo resolved for this build (from RUSTFLAGS, CARGO_ENCODED_RUSTFLAGS or
// .cargo/config.toml alike) so that `buildinfo` reports what the binaries were really compiled with.
fn main() {
    println!("cargo:rerun-if-env-changed=CARGO_ENCODED_RUSTFLAGS");
    let flags = std::env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    let joined = flags.split('\x1f').filter(|f| !f.is_empty()).collect::<Vec<_>>().join(" ");
    println!("cargo:rustc-env=HFHSS_RESOLVED_RUSTFLAGS={joined}");
}
