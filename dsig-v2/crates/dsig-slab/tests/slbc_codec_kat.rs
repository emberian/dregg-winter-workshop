//! Cross-implementation KAT of the `SLBC` loader against Lean.
//!
//! `descriptors/slbc_codec_kat.txt` is written by Lean (`Dsig.Compiler.SlabCircuitKat.slbcKatText`).
//! For each circuit it holds the bytes of `encodeSlabCircuitSlbc`, the verdict of Lean's
//! `decodeSlabCircuitSlbc` on every one-byte mutation (masks `0x01`, `0x80`) and every strict
//! prefix of those bytes, and `(public words, witness)` vectors with the truth of
//! `SlabCircuit.Sat`, decided in Lean.
//!
//! Checked here, for [`LoadedSlabCircuit`]:
//! * it loads the Lean bytes, with the digest `TurboSHAKE256(bytes, DOMAIN_GATE_TABLE)`;
//! * `check_witness` agrees with Lean's `Sat` on every vector;
//! * it accepts no mutation or prefix that Lean's decoder rejects. The converse is not required:
//!   the loader also enforces `SlabCircuit.WF` and its own limits, which the decoder does not.
//!
//! The loader has no encoder, so the bytes are not re-encoded here; that the bytes are the
//! encoding of the circuit Lean decodes from them is `decodeSlabCircuitSlbc_encode`.
//!
//! The two pinned `dsig-sheetpan` receipt descriptors are loaded as well and checked against
//! the shape `Dsig.Spine.SheetpanReceiptSlabEmit` states for them.

use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_GATE_TABLE, turboshake256};
use dsig_slab::slab_circuit::LoadedSlabCircuit;

const KAT: &str = include_str!("descriptors/slbc_codec_kat.txt");
/// `TurboSHAKE256(KAT, DOMAIN_GATE_TABLE, 32)`. The file is tracked, so its bytes are held to those Lean wrote.
const KAT_PIN: &str = "490cb9bb2f9df6494df9f9e07c3e1839ca01c726c9e6e37c82b7c40afe0d2bdc";
const RECEIPT_SLOT_SLBC: &[u8] = include_bytes!("../../dsig-sheetpan/descriptors/sheetpan_receipt_slot.slbc");
const RECEIPT_STEP_SLBC: &[u8] = include_bytes!("../../dsig-sheetpan/descriptors/sheetpan_bushel_receipt_step.slbc");

struct Vector {
    sat: bool,
    pub_io: Vec<u64>,
    witness: Vec<u64>,
}

struct Case {
    name: String,
    slbc: Vec<u8>,
    flip01: Vec<bool>,
    flip80: Vec<bool>,
    cut: Vec<bool>,
    vectors: Vec<Vector>,
}

fn hex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2), "odd hex length");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex digit")).collect()
}

fn bits(s: &str) -> Vec<bool> {
    s.bytes()
        .map(|b| match b {
            b'0' => false,
            b'1' => true,
            _ => panic!("verdict is 0 or 1"),
        })
        .collect()
}

fn words(s: &str) -> Vec<u64> {
    if s == "-" {
        return Vec::new();
    }
    s.split(',').map(|w| w.parse().expect("decimal word")).collect()
}

fn parse_kat() -> Vec<Case> {
    let mut lines = KAT.lines();
    assert_eq!(lines.next(), Some("slbc-kat v1"));
    let mut cases = Vec::new();
    let mut open: Option<Case> = None;
    for line in lines {
        let (key, rest) = line.split_once(' ').unwrap_or((line, ""));
        match (key, open.as_mut()) {
            ("case", None) => {
                open = Some(Case {
                    name: rest.to_string(),
                    slbc: Vec::new(),
                    flip01: Vec::new(),
                    flip80: Vec::new(),
                    cut: Vec::new(),
                    vectors: Vec::new(),
                });
            }
            ("slbc", Some(case)) => case.slbc = hex(rest),
            ("flip01", Some(case)) => case.flip01 = bits(rest),
            ("flip80", Some(case)) => case.flip80 = bits(rest),
            ("cut", Some(case)) => case.cut = bits(rest),
            ("vec", Some(case)) => {
                let fields: Vec<&str> = rest.split(' ').collect();
                assert_eq!(fields.len(), 3, "vec SAT PUB WITNESS");
                case.vectors.push(Vector { sat: bits(fields[0])[0], pub_io: words(fields[1]), witness: words(fields[2]) });
            }
            ("end", Some(_)) => cases.push(open.take().expect("open case")),
            _ => panic!("unexpected KAT line: {line}"),
        }
    }
    assert!(open.is_none(), "unterminated case");
    cases
}

#[test]
fn loader_agrees_with_lean_on_the_codec_vectors() {
    let mut pin = [0u8; 32];
    turboshake256(KAT.as_bytes(), DOMAIN_GATE_TABLE, &mut pin);
    assert_eq!(pin.as_slice(), hex(KAT_PIN), "the vectors are not the ones pinned here");
    let cases = parse_kat();
    assert_eq!(
        cases.iter().map(|c| c.name.as_str()).collect::<Vec<_>>(),
        ["codec_sample", "codec_sample_blocked", "kat_block"]
    );
    let (mut accepted_vectors, mut rejected_vectors) = (0usize, 0usize);
    for case in &cases {
        let name = &case.name;
        let n = case.slbc.len();
        assert_eq!((case.flip01.len(), case.flip80.len(), case.cut.len()), (n, n, n), "{name}: one verdict per byte");

        let circuit = LoadedSlabCircuit::from_slbc_bytes(&case.slbc).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let mut digest = [0u8; DIGEST_BYTES];
        turboshake256(&case.slbc, DOMAIN_GATE_TABLE, &mut digest);
        assert_eq!(circuit.digest50(), &digest, "{name}: digest");

        assert!(!case.vectors.is_empty(), "{name}: no vectors");
        for (i, v) in case.vectors.iter().enumerate() {
            assert_eq!((v.pub_io.len(), v.witness.len()), (circuit.pub_io_len(), circuit.num_words()), "{name} vec {i}");
            let verdict = circuit.check_witness(&v.pub_io, &v.witness);
            assert_eq!(verdict.is_ok(), v.sat, "{name} vec {i}: Lean Sat is {}, check_witness gave {verdict:?}", v.sat);
            if v.sat {
                accepted_vectors += 1;
            } else {
                rejected_vectors += 1;
            }
        }

        // No input the Lean decoder rejects is loaded.
        let mut stricter = 0usize;
        for (mask, lean) in [(0x01u8, &case.flip01), (0x80u8, &case.flip80)] {
            for (i, &lean_accepts) in lean.iter().enumerate() {
                let mut mutated = case.slbc.clone();
                mutated[i] ^= mask;
                let loaded = LoadedSlabCircuit::from_slbc_bytes(&mutated).is_ok();
                assert!(lean_accepts || !loaded, "{name}: byte {i} ^ {mask:#04x} loads but Lean rejects it");
                stricter += usize::from(lean_accepts && !loaded);
            }
        }
        for (len, &lean_accepts) in case.cut.iter().enumerate() {
            let loaded = LoadedSlabCircuit::from_slbc_bytes(&case.slbc[..len]).is_ok();
            assert!(lean_accepts || !loaded, "{name}: prefix of {len} bytes loads but Lean rejects it");
        }
        let mut trailing = case.slbc.clone();
        trailing.push(0);
        assert!(LoadedSlabCircuit::from_slbc_bytes(&trailing).is_err(), "{name}: trailing byte");
        println!("[slbc-kat] {name}: {n} bytes, {} vectors, loader stricter than Lean on {stricter} mutations", case.vectors.len());
    }
    // Both verdicts are exercised, for a v1 and for a v2 circuit.
    assert!(accepted_vectors >= 2 && rejected_vectors >= 2);
}

#[test]
fn pinned_sheetpan_receipt_descriptors_have_the_shape_lean_states() {
    // `sheetpanReceiptSlotCircuit`: 64 words, 22 AND rows, nothing else.
    let slot = LoadedSlabCircuit::from_slbc_bytes(RECEIPT_SLOT_SLBC).expect("slot descriptor loads");
    assert_eq!((slot.num_words(), slot.pub_io_len()), (64, 0));
    let system = slot.pure_and_system().expect("slot descriptor is AND rows only");
    assert_eq!((system.word_count, system.num_rows()), (64, 22));

    // The block that stands for no receipt: nullifier `1` above `0`, with the ripple-carry
    // words of `1 + !0`, and every other word zero.
    let mut filler = [0u64; 64];
    filler[7] = 1;
    for carry in &mut filler[28..34] {
        *carry = 1;
    }
    assert_eq!(slot.check_witness(&[], &filler), Ok(()));
    assert!(system.eval_check(&filler));
    // The same block with its nullifier equal to the previous one.
    let mut equal = filler;
    equal[7] = 0;
    assert!(slot.check_witness(&[], &equal).is_err());
    // A deadline before the anchor era, and a balance that does not add up.
    let mut late = filler;
    late[14] = 1;
    assert!(slot.check_witness(&[], &late).is_err());
    let mut unbalanced = filler;
    unbalanced[19] = 1;
    assert!(slot.check_witness(&[], &unbalanced).is_err());

    // `sheetpanReceiptBatchCircuit 4`: `68 + 1063 * 4` words, 26 public.
    let step = LoadedSlabCircuit::from_slbc_bytes(RECEIPT_STEP_SLBC).expect("step descriptor loads");
    assert_eq!((step.num_words(), step.pub_io_len()), (68 + 1063 * 4, 26));

    // The loader is total on mutated descriptors.
    for i in 0..RECEIPT_SLOT_SLBC.len() {
        let mut mutated = RECEIPT_SLOT_SLBC.to_vec();
        mutated[i] ^= 0x80;
        let _ = LoadedSlabCircuit::from_slbc_bytes(&mutated);
    }
}
