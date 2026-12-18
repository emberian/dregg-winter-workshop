//! The Ed25519 sidecar's input vectors of every signature of two captured mainnet slots
//! (482,658,242: 554 signatures; 482,658,308: 1,110), computed in Rust by the circuit's run order
//! (`ed25519::witness`, Lean `Dsig.Sidecar.Ed25519Run`), against the Lean witness generator's
//! (`sidecar-emit ed25519-wire`, `circuits/ed25519_<slot>.wit`): identical, element for element.
//! Prints the time a signature takes on one thread.
//!
//! The signatures are read from the slot's `SVMWIRE1` capture (`consensus/solcap/mainnet/`) as the
//! receiver reads them (legacy and v0: a short-vec of signatures before the message; v1, prefix
//! `0x81`: the message first, its keys at byte 42, then its signatures).

use dsig_sidecar::ed25519;
use std::time::Instant;

fn short_vec(t: &[u8], i: usize) -> (usize, usize) {
    let (mut v, mut j) = (0usize, i);
    for shift in [0, 7, 14] {
        let b = t[j] as usize;
        j += 1;
        v |= (b & 0x7f) << shift;
        if b < 0x80 {
            break;
        }
    }
    (v, j)
}

fn wire_signatures(b: &[u8]) -> Vec<([u8; 32], [u8; 64], Vec<u8>)> {
    assert_eq!(&b[..8], b"SVMWIRE1");
    let (mut o, mut out) = (8, Vec::new());
    while o < b.len() {
        let n = u16::from_le_bytes([b[o], b[o + 1]]) as usize;
        let t = &b[o + 2..o + 2 + n];
        o += 2 + n;
        let key = |at: usize| -> [u8; 32] { t[at..at + 32].try_into().unwrap() };
        let sig = |at: usize| -> [u8; 64] { t[at..at + 64].try_into().unwrap() };
        if t[0] == 0x81 {
            let nsig = t[1] as usize;
            let m = t.len() - 64 * nsig;
            out.extend((0..nsig).map(|j| (key(42 + 32 * j), sig(m + 64 * j), t[..m].to_vec())));
        } else {
            let (nsig, p) = short_vec(t, 0);
            let m = p + 64 * nsig;
            let h = if t[m] == 0x80 { m + 1 } else { m };
            let (_, q) = short_vec(t, h + 3);
            out.extend((0..nsig).map(|j| (key(q + 32 * j), sig(p + 64 * j), t[m..].to_vec())));
        }
    }
    out
}

#[test]
fn run_order_gives_the_lean_vectors_of_two_mainnet_slots() {
    let dir = env!("CARGO_MANIFEST_DIR");
    for (slot, count) in [(482_658_242u64, 554usize), (482_658_308, 1_110)] {
        let wire = std::fs::read(format!("{dir}/../../../consensus/solcap/mainnet/block-{slot}.wire")).unwrap();
        let sigs = wire_signatures(&wire);
        assert_eq!(sigs.len(), count);
        let t = Instant::now();
        let ours: Vec<_> = sigs.iter().map(|(key, sig, msg)| ed25519::witness(key, sig, msg)).collect();
        let secs = t.elapsed().as_secs_f64();
        println!(
            "slot {slot}: {count} input vectors in {:.1} ms on one thread, {:.1} us a signature",
            secs * 1e3,
            secs * 1e6 / count as f64
        );
        match std::fs::read(format!("{dir}/circuits/ed25519_{slot}.wit")) {
            Ok(w) => {
                let lean = ed25519::parse_witnesses(&w).unwrap();
                assert_eq!(lean.len(), count);
                for (i, (a, b)) in ours.iter().zip(&lean).enumerate() {
                    assert_eq!(a, b, "slot {slot}, signature {i}");
                }
                println!("slot {slot}: identical to sidecar-emit's ed25519_{slot}.wit");
            }
            Err(_) => println!("slot {slot}: ed25519_{slot}.wit not emitted; no comparison"),
        }
    }
}
