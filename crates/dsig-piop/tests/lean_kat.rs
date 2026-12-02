//! Cross-language known-answer vectors: every line of `tests/kat/lean_kat.txt` was computed by
//! the Lean definitions (`Fp61`, `turboShake256List`, `Dcbor`, `checkSatBool`) and is recomputed
//! here by the Rust implementations. `lake exe dsig-emit --check` proves the file is current.

mod common;

use common::{DESCRIPTORS, load, pin, run};
use dsig_field::Fp;
use dsig_field::keccak::turboshake256;
use dsig_piop::Witness;
use dsig_field::dcbor::{self, Cbor};

const KAT: &str = include_str!("kat/lean_kat.txt");

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    assert!(s.len().is_multiple_of(2), "odd hex: {s}");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn csv(s: &str) -> Vec<u64> {
    s.split(',').map(|x| x.parse().unwrap()).collect()
}

fn records(tag: &str) -> Vec<Vec<&'static str>> {
    let out: Vec<Vec<&str>> = KAT
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| l.split(' ').collect::<Vec<_>>())
        .filter(|f| f[0] == tag)
        .map(|f| f[1..].to_vec())
        .collect();
    assert!(!out.is_empty(), "no `{tag}` vectors in the Lean KAT file");
    out
}

#[test]
fn fp61_matches_lean() {
    let rows = records("fp61");
    assert_eq!(rows.len(), 144);
    for f in rows {
        let v: Vec<u64> = f.iter().map(|x| x.parse().unwrap()).collect();
        let (a, b) = (Fp::from_canonical(v[0]).unwrap(), Fp::from_canonical(v[1]).unwrap());
        assert_eq!((a + b).value(), v[2], "{a:?} + {b:?}");
        assert_eq!((a - b).value(), v[3], "{a:?} - {b:?}");
        assert_eq!((a * b).value(), v[4], "{a:?} * {b:?}");
        assert_eq!((-a).value(), v[5], "-{a:?}");
        assert_eq!(a.inverse().value(), v[6], "{a:?}^-1");
    }
    for f in records("fp61_reduce") {
        let (n, r): (u64, u64) = (f[0].parse().unwrap(), f[1].parse().unwrap());
        assert_eq!(Fp::new(n).value(), r, "reduce {n}");
        assert_eq!(Fp::from_canonical(n), None, "{n} is not canonical");
    }
}

#[test]
fn turboshake256_matches_lean() {
    let rows = records("tshake");
    assert!(rows.len() >= 24);
    for f in rows {
        let (domain, out_len): (u8, usize) = (f[0].parse().unwrap(), f[1].parse().unwrap());
        let mut out = vec![0u8; out_len];
        turboshake256(&hex(f[2]), domain, &mut out);
        assert_eq!(out, hex(f[3]), "domain {domain:#x}, {} message bytes", hex(f[2]).len());
    }
}

fn parse_tokens(toks: &mut core::slice::Iter<'_, &str>) -> Cbor {
    let t = toks.next().expect("truncated dCBOR token stream");
    let (tag, rest) = t.split_at(1);
    match tag {
        "u" => Cbor::Uint(rest.parse().unwrap()),
        "n" => Cbor::Nint(rest.parse().unwrap()),
        "b" => Cbor::Bytes(hex(rest)),
        "t" => Cbor::Text(hex(rest)),
        "a" => Cbor::Array((0..rest.parse::<usize>().unwrap()).map(|_| parse_tokens(toks)).collect()),
        "m" => Cbor::Map(
            (0..rest.parse::<usize>().unwrap())
                .map(|_| {
                    let k = parse_tokens(toks);
                    (k, parse_tokens(toks))
                })
                .collect(),
        ),
        _ => panic!("unknown dCBOR token {t}"),
    }
}

#[test]
fn dcbor_matches_lean() {
    for f in records("dcbor_enc") {
        let bytes = hex(f[0]);
        let mut toks = f[1..].iter();
        let value = parse_tokens(&mut toks);
        assert!(toks.next().is_none());
        let mut out = Vec::new();
        dcbor::encode(&value, &mut out);
        assert_eq!(out, bytes, "encode {value:?}");
        assert_eq!(dcbor::decode(&bytes), Some(value));
    }
    let (mut accepted, mut rejected) = (0, 0);
    for f in records("dcbor_dec") {
        let bytes = hex(f[0]);
        let lean_accepts = match f[1] {
            "ok" => true,
            "none" => false,
            other => panic!("bad verdict {other}"),
        };
        assert_eq!(dcbor::decode(&bytes).is_some(), lean_accepts, "decode {bytes:x?}");
        if lean_accepts {
            accepted += 1;
        } else {
            rejected += 1;
        }
    }
    assert!(accepted >= 10 && rejected >= 20, "{accepted} accepted, {rejected} rejected");
}

#[test]
fn descriptor_pins_and_bytes_match_lean() {
    let rows = records("pin");
    assert_eq!(rows.len(), DESCRIPTORS.len());
    for f in rows {
        let (name, len): (&str, usize) = (f[0], f[1].parse().unwrap());
        let &(_, cbor, pin_hex) = DESCRIPTORS.iter().find(|d| d.0 == name).unwrap_or_else(|| panic!("{name}"));
        assert_eq!(cbor.len(), len, "{name}: byte length");
        assert_eq!(pin_hex, f[2], "{name}: pinned constant");
        let mut digest = [0u8; 32];
        turboshake256(cbor, 0x21, &mut digest);
        assert_eq!(digest, pin(f[2]), "{name}: digest of the checked-in bytes");
        load(cbor, pin_hex);
    }
}

#[test]
fn descriptor_satisfaction_matches_lean() {
    let mut lines = KAT.lines().filter(|l| !l.starts_with('#'));
    let (mut accepted, mut rejected) = (0, 0);
    while let Some(line) = lines.next() {
        let f: Vec<&str> = line.split(' ').collect();
        if f[0] != "sat" {
            continue;
        }
        let (name, case, lean_sat) = (f[1], f[2], f[3] == "1");
        let &(_, cbor, pin_hex) = DESCRIPTORS.iter().find(|d| d.0 == name).unwrap();
        let desc = load(cbor, pin_hex);
        let mut w = Witness::new(&desc);
        let mut assigned = 0;
        for col in lines.by_ref() {
            if col == "end" {
                break;
            }
            let c: Vec<&str> = col.split(' ').collect();
            assert_eq!(c[0], "col");
            let values = csv(c[4]).into_iter().map(|v| Fp::from_canonical(v).unwrap()).collect();
            w.set(c[2], c[3], values).unwrap_or_else(|e| panic!("{name}/{case} {}.{}: {e:?}", c[2], c[3]));
            assigned += 1;
        }
        let assignable: usize = desc
            .tables()
            .iter()
            .map(|t| t.columns().iter().filter(|c| c.kind() != dsig_piop::ir::ColumnKind::Preprocessed).count())
            .sum();
        assert_eq!(assigned, assignable, "{name}/{case}: Lean and Rust disagree on the assignable columns");
        assert_eq!(run(&w).is_ok(), lean_sat, "{name}/{case}: Lean checkSatBool = {lean_sat}");
        if lean_sat {
            accepted += 1;
        } else {
            rejected += 1;
        }
    }
    assert!(accepted >= 1 && rejected >= 4, "{accepted} accepted, {rejected} rejected");
}
