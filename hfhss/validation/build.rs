// Records how this crate is compiled so that `buildinfo` reports it: the rustc arguments cargo resolved (from
// RUSTFLAGS, CARGO_BUILD_RUSTFLAGS or .cargo/config.toml, kept as argv with 0x1f separators so an argument
// containing spaces cannot fake a later flag), the profile's opt-level and debug setting, and `rustc -V` of the
// compiler cargo is invoking.
fn main() {
    for var in ["CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "RUSTC"] {
        println!("cargo:rerun-if-env-changed={var}");
    }
    let flags = std::env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    assert!(!flags.contains('\n'), "newline in rustflags");
    println!("cargo:rustc-env=HFHSS_RESOLVED_RUSTFLAGS={flags}");
    println!("cargo:rustc-env=HFHSS_OPT_LEVEL={}", std::env::var("OPT_LEVEL").unwrap_or_default());
    println!("cargo:rustc-env=HFHSS_PROFILE_DEBUG={}", std::env::var("DEBUG").unwrap_or_default());
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let version = std::process::Command::new(rustc).arg("-V").output().expect("rustc -V");
    println!("cargo:rustc-env=HFHSS_RUSTC_VERSION={}", String::from_utf8_lossy(&version.stdout).trim());
}
