// Emit deterministic empty subtrees. No program, account or sender input.
// Runtime sha256 equality selects each constant by offset, length and data.
use blake3::{hazmat::HasherExt, Hasher};
fn main() {
    println!("contract ZeroBook is ImageBook {{ constructor(address engine) ImageBook(engine) {{");
    for (start, width) in [(1, 1), (2, 1), (2, 2), (4, 1), (4, 4), (16, 4)]
        .into_iter()
        .chain((8..128).step_by(8).map(|s| (s, 8)))
    {
        let size = width * 1024;
        let cv = Hasher::new()
            .set_input_offset(start * 1024)
            .update(&vec![0; size])
            .finalize_non_root();
        let value = blake3::Hash::from_bytes(cv).to_hex();
        println!("subtrees[id({start},{width},sha256(new bytes({size})))]=hex\"{value}\";");
    }
    println!("}} }}");
}
