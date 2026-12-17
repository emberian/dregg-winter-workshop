//! Link every guest with link.x (code at 0x00200800, no relaxation, so the instruction
//! stream is the one the compiler emitted).
fn main() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rerun-if-changed=link.x");
    println!("cargo:rustc-link-arg-bins=-T{dir}/link.x");
    println!("cargo:rustc-link-arg-bins=--no-relax");
}
