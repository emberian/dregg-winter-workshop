//! On the zkVM targets, link every guest with link.x (code at 0x00200800) and without
//! relaxation, so the instruction stream is the one the compiler emitted.
fn main() {
    println!("cargo:rerun-if-changed=link.x");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("zkvm") {
        let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        println!("cargo:rustc-link-arg-bins=-T{dir}/link.x");
        println!("cargo:rustc-link-arg-bins=--no-relax");
    }
}
