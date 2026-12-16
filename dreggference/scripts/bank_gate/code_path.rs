// Offline preparation. Receiver selects the canonical zero-balance image
// digest. Only the sender needs to extract this particular sibling path.
use blake3::{hazmat::HasherExt, Hasher};
use std::io::{Read, Write};

fn main() {
    let mut bytes = vec![];
    std::io::stdin().read_to_end(&mut bytes).unwrap();
    assert!(bytes.len() > 1024 && bytes[..8] == [0; 8]);
    let mut out = std::io::stdout().lock();
    out.write_all(blake3::hash(&bytes).as_bytes()).unwrap();
    let mut start = 1024;
    while start < bytes.len() {
        let mut h = Hasher::new();
        h.set_input_offset(start as u64);
        h.update(&bytes[start..bytes.len().min(2 * start)]);
        out.write_all(&h.finalize_non_root()).unwrap();
        start *= 2;
    }
}
