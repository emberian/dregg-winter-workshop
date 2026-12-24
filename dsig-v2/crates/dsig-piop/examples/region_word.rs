//! Prove and verify one region's word descriptor, as emitted by
//! `lake exe emit-region-words` (`lean/scripts/regiondescriptor/EmitRegion.lean`), and print the time of each step.
//!
//! Usage: `cargo run --release -p dsig-piop --example region_word -- <dir> <name>`, where
//! `<dir>/<name>.dsig.cbor` is the descriptor and `<dir>/<name>.cols` holds its pin, its public
//! columns (`p <table> <column> <values>`) and the committed columns of the honest witness
//! (`c <table> <column> <values>`), values comma-separated.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, prove_zk, verify_zk_closed};

const PROTOCOL: &[u8] = b"dsig-region-word";

fn hex32(s: &str) -> [u8; 32] {
    assert_eq!(s.len(), 64, "a pin is 32 bytes of hex");
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex pin");
    }
    out
}

fn values(s: &str) -> Vec<Fp> {
    s.split(',')
        .map(|v| Fp::from_canonical(v.parse().expect("a number")).expect("a canonical value"))
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (dir, name) = match args.as_slice() {
        [_, dir, name] => (dir.as_str(), name.as_str()),
        _ => panic!("usage: region_word <dir> <name>"),
    };
    let mut cbor_name = String::from(name);
    cbor_name.push_str(".dsig.");
    cbor_name.push_str("cbor");
    let cbor_path = std::path::Path::new(dir).join(cbor_name);
    let mut cols_name = String::from(name);
    cols_name.push_str(".cols");
    let cols_path = std::path::Path::new(dir).join(cols_name);
    let cols = std::fs::read_to_string(&cols_path).expect("the columns file");
    let mut lines = cols.lines();
    let pin = hex32(lines.next().and_then(|l| l.strip_prefix("pin ")).expect("a pin line"));
    let cbor = std::fs::read(&cbor_path).expect("the descriptor file");

    let t0 = Instant::now();
    let desc = PiopDescriptor::from_canonical_dcbor(&cbor, &pin).expect("the descriptor loads");
    let load = t0.elapsed();

    let t0 = Instant::now();
    let mut w = Witness::new(&desc);
    let mut public = PublicInputs::new(&desc);
    for line in lines {
        let mut f = line.splitn(4, ' ');
        let (tag, table, column, vals) = (f.next(), f.next(), f.next(), f.next());
        let (Some(tag), Some(table), Some(column), Some(vals)) = (tag, table, column, vals) else {
            panic!("a malformed line: {line}");
        };
        let vs = values(vals);
        match tag {
            "p" => {
                w.set(table, column, vs.clone()).expect("a public column of the descriptor");
                public.set(table, column, vs).expect("a public column of the descriptor");
            }
            "c" => w.set(table, column, vs).expect("a committed column of the descriptor"),
            _ => panic!("an unknown tag: {line}"),
        }
    }
    let assemble = t0.elapsed();

    let rows: Vec<String> = desc
        .tables()
        .iter()
        .map(|t| {
            let mut s = String::from(t.name());
            s.push(':');
            s.push_str(&t.rows().to_string());
            s
        })
        .collect();

    let t0 = Instant::now();
    let mut rng = XofRng::from_seed([7; 32]);
    let (proof, obligations) =
        prove_zk(&w, &mut rng, &mut Transcript::new(PROTOCOL)).expect("every column is assigned");
    let prove = t0.elapsed();
    assert!(obligations.is_empty(), "a word descriptor has no Keccak calls");

    let t0 = Instant::now();
    verify_zk_closed(&public, &proof, &mut Transcript::new(PROTOCOL)).expect("the proof verifies");
    let verify = t0.elapsed();

    println!(
        "{name}: tables {} cbor_bytes {} load_ms {:.1} assemble_ms {:.1} prove_ms {:.1} verify_ms {:.1}",
        rows.join(" "),
        cbor.len(),
        load.as_secs_f64() * 1e3,
        assemble.as_secs_f64() * 1e3,
        prove.as_secs_f64() * 1e3,
        verify.as_secs_f64() * 1e3
    );
}
