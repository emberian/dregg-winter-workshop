//! The Lean-emitted SHA-256 circuit, without proving: its shape, its values against FIPS
//! 180-4, and what one row of the adder is for.

use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use panzk_xorand::{Circuit, Lin, SHA256, sha256_inputs, sha256_output_words};

fn random_block(rng: &mut XofRng) -> [u8; 64] {
    let mut b = [0u8; 64];
    rng.fill(&mut b);
    b
}

#[test]
fn shape() {
    let c = Circuit::parse(SHA256).unwrap();
    assert_eq!(c.inputs(), 768);
    assert_eq!(c.rows().len(), 23_296);
    assert_eq!(c.wires(), 24_064);
    assert_eq!(c.segment_vars(), 15);
    assert_eq!(c.outputs().len(), 256);
    assert!((0..256).all(|j| c.output_wire(j).is_some()), "every output is one committed wire");
}

#[test]
fn computes_the_compression() {
    let c = Circuit::parse(SHA256).unwrap();
    let mut rng = XofRng::from_seed([3; 32]);
    let mut h = H0;
    for _ in 0..8 {
        let block = random_block(&mut rng);
        let w = c.eval(&sha256_inputs(&h, &block));
        assert!(c.sat(&w));
        let mut want = h;
        compress(&mut want, &block);
        assert_eq!(sha256_output_words(&c.output_bits(&w)), want);
        h = want;
    }
}

#[test]
fn parse_rejects_a_row_that_reads_ahead() {
    let mut lines: Vec<String> = SHA256.lines().map(str::to_owned).collect();
    // Row 0 (wire 768) reading wire 768 itself.
    lines[1] = "768 | 0 768 | 1 | 0".into();
    let text = lines.join("\n") + "\n";
    assert!(matches!(Circuit::parse(&text), Err(panzk_xorand::XorAndError::Shape { row: 0 })));
}

/// Tooth for the carry chain. Replace the `A` form of one carry row (bit 1 of the first
/// addition, `z_1 = (y_0 + z_0)(x_0 + z_0) + ...`) by `0`: the adder loses the carry out of
/// bit 0. The mutated circuit's own honest assignment satisfies every mutated row but gives a
/// wrong hash; the real circuit rejects that assignment at exactly the mutated row.
#[test]
fn rejects_an_incorrect_sha256_carry_row() {
    let c = Circuit::parse(SHA256).unwrap();
    let k = (0..c.rows().len())
        .find(|&k| {
            let r = &c.rows()[k];
            !r.a.ws.is_empty() && !r.b.ws.is_empty() && r.c.ws.len() >= 5
        })
        .expect("a carry row");
    let mut lines: Vec<String> = SHA256.lines().map(str::to_owned).collect();
    let fields: Vec<&str> = lines[k + 1].split('|').collect();
    lines[k + 1] = format!("{}| 0 |{}|{}", fields[0], fields[2], fields[3]);
    let weak = Circuit::parse(&(lines.join("\n") + "\n")).unwrap();
    assert_eq!(weak.rows()[k].a, Lin { c: false, ws: vec![] });

    let mut rng = XofRng::from_seed([4; 32]);
    let mut found = false;
    for _ in 0..16 {
        let block = random_block(&mut rng);
        let w = weak.eval(&sha256_inputs(&H0, &block));
        assert!(weak.sat(&w));
        let mut want = H0;
        compress(&mut want, &block);
        if sha256_output_words(&weak.output_bits(&w)) != want {
            assert!(!c.sat(&w));
            assert!(c.rows().iter().enumerate().all(|(j, r)| j == k || r.holds(&w)) && !c.rows()[k].holds(&w));
            found = true;
            break;
        }
    }
    assert!(found, "dropping the carry changes some hash");
}

/// A header whose counts exceed the text's lines is refused before anything is allocated.
#[test]
fn parse_refuses_counts_beyond_the_text() {
    for header in ["xorand inputs 0 rows 1073741823 outputs 0\n", "xorand inputs 0 rows 0 outputs 4000000000\n"] {
        assert!(matches!(Circuit::parse(header), Err(panzk_xorand::XorAndError::Parse { line: 0, what: "counts" })));
    }
}

#[test]
fn typed_rows_preserve_the_gate_digest_and_wire_checks() {
    let text = "xorand inputs 2 rows 1 outputs 1\n2 | 0 1 | 0 0 | 1\n0 2";
    let parsed = Circuit::parse(text).unwrap();
    let typed = Circuit::from_rows(2, parsed.rows().to_vec(), parsed.outputs().to_vec()).unwrap();
    assert_eq!(typed, parsed);
    assert_ne!(typed, Circuit::parse(&format!("{text}\n")).unwrap());
    let mut rows = typed.rows().to_vec();
    rows[0].b = Lin::wire(2);
    assert!(Circuit::from_rows(2, rows, Vec::new()).is_err());
    assert!(Circuit::from_rows(2, Vec::new(), vec![Lin::wire(2)]).is_err());
}
