// Compare only public material from two *local, trusted* benchmark runs.
// Neither secret probes nor key-dependent pack contents should match.
use dark_pouw::stream_reinspire::BsgsSketchRecord;
use std::{env, fs::File, io::Read, path::Path};
fn read(dir: &Path, i: usize) -> BsgsSketchRecord {
    let mut file = File::open(dir.join(format!("layer-{i}"))).unwrap();
    let mut header = [0; 8];
    file.read_exact(&mut header).unwrap();
    let len = u64::from_le_bytes(header) as usize;
    assert!(len <= 32 << 20);
    let mut bytes = vec![0; len];
    file.read_exact(&mut bytes).unwrap();
    let r = BsgsSketchRecord::decode(&bytes).unwrap();
    assert_eq!(r.layer.layer, i as u64);
    r
}
fn main() {
    let paths: Vec<_> = env::args_os().skip(1).collect();
    assert_eq!(paths.len(), 2);
    let mut count = 0;
    for i in 0..256 {
        let a = read(Path::new(&paths[0]), i);
        let b = read(Path::new(&paths[1]), i);
        assert!(
            a.layer == b.layer && a.mask == b.mask,
            "public mismatch at matrix {i}"
        );
        count += a.layer.out_blocks * a.layer.config.n;
    }
    println!("Matched {count} public coefficients and 256 layer descriptors");
}
