//! Loader rejection tests over canonical RFC 8949 §4.2 `.dsig.cbor` descriptors.
//! Every schema case mutates a decoded [`Cbor`] AST, re-sorts map keys into canonical dCBOR, and
//! loads through [`PiopDescriptor::from_canonical_dcbor`] with the mutated bytes' own `0x21` pin.

use super::*;
use crate::ir::BusKind;

const BOX_CBOR: &[u8] = include_bytes!("../../../descriptors/kripke_box.dsig.cbor");
const BOX_PIN: &str = "9540a6678bbd964571065357a0be73839b06670224df29445938a29ca2e5bb9b";
const MU_CBOR: &[u8] = include_bytes!("../../../descriptors/kripke_mu.dsig.cbor");
const MU_PIN: &str = "61185ef805266d422291a7393db3faadd25c56e28ffea44eab5346453480e647";
const KECCAK_CBOR: &[u8] = include_bytes!("../../../descriptors/keccak_calls.dsig.cbor");
const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";

fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

fn txt(s: &str) -> Cbor {
    Cbor::Text(s.as_bytes().to_vec())
}

fn canon_cbor(c: Cbor) -> Cbor {
    match c {
        Cbor::Array(xs) => Cbor::Array(xs.into_iter().map(canon_cbor).collect()),
        Cbor::Map(kvs) => {
            let mut pairs: Vec<(Vec<u8>, Cbor, Cbor)> = kvs
                .into_iter()
                .map(|(k, v)| {
                    let kc = canon_cbor(k);
                    let vc = canon_cbor(v);
                    let mut kb = Vec::new();
                    dcbor::encode(&kc, &mut kb);
                    (kb, kc, vc)
                })
                .collect();
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            Cbor::Map(pairs.into_iter().map(|(_, k, v)| (k, v)).collect())
        }
        other => other,
    }
}

fn mutate_cbor(base: &[u8], f: impl FnOnce(&mut Cbor)) -> Result<PiopDescriptor, DescriptorError> {
    let mut tree = dcbor::decode(base).expect("valid cbor");
    f(&mut tree);
    let tree = canon_cbor(tree);
    let mut bytes = Vec::new();
    dcbor::encode(&tree, &mut bytes);
    PiopDescriptor::from_canonical_dcbor(&bytes, &digest(&bytes))
}

fn map_get<'a>(c: &'a Cbor, key: &str) -> &'a Cbor {
    let Cbor::Map(kvs) = c else { panic!("expected Map") };
    &kvs.iter().find(|(k, _)| *k == txt(key)).unwrap_or_else(|| panic!("missing {key}")).1
}

fn map_mut<'a>(c: &'a mut Cbor, key: &str) -> &'a mut Cbor {
    let Cbor::Map(kvs) = c else { panic!("expected Map") };
    &mut kvs.iter_mut().find(|(k, _)| *k == txt(key)).unwrap_or_else(|| panic!("missing {key}")).1
}

fn arr_mut(c: &mut Cbor) -> &mut Vec<Cbor> {
    let Cbor::Array(xs) = c else { panic!("expected Array") };
    xs
}

fn schema_error(r: Result<PiopDescriptor, DescriptorError>, needle: &str) {
    match r {
        Err(DescriptorError::Schema(msg)) => assert!(msg.contains(needle), "{msg:?} lacks {needle:?}"),
        other => panic!("expected schema error containing {needle:?}, got {other:?}"),
    }
}

#[test]
fn pins_match_and_fixtures_load() {
    let d = PiopDescriptor::from_canonical_dcbor(BOX_CBOR, &pin(BOX_PIN)).unwrap();
    assert_eq!(d.tables().len(), 3);
    let names: Vec<&str> = d.buses().iter().map(|b| b.name()).collect();
    assert_eq!(names, ["box_degree", "dst_val_p", "edge_in_rel", "dia_witness_edge", "dia_witness_val_q"]);
    let successor = d.poly_gates().iter().find(|g| g.name() == "box_successor").unwrap();
    assert_eq!(successor.expr().degree(), 3);
    let mu = PiopDescriptor::from_canonical_dcbor(MU_CBOR, &pin(MU_PIN)).unwrap();
    let before = &mu.before_bounds()[0];
    assert_eq!((before.name(), before.range_bits()), ("descent", 4));
    assert_eq!(mu.buses()[before.bus()].kind(), BusKind::Before);
    let k = PiopDescriptor::from_canonical_dcbor(KECCAK_CBOR, &pin(KECCAK_PIN)).unwrap();
    assert_eq!(k.keccak_gkr_calls().len(), 2);
}

#[test]
fn oversized_bytes_rejected_before_the_pin() {
    // A pin that matches the oversized bytes does not help: the length is checked first.
    let big = vec![0u8; MAX_BYTES + 1];
    let p = digest_domain(&big, DCBOR_PIN_DOMAIN);
    assert_eq!(PiopDescriptor::from_canonical_dcbor(&big, &p).err(), Some(DescriptorError::TooLarge));
    // At the bound the length check passes and the next check (canonical dCBOR) decides.
    let edge = vec![0u8; MAX_BYTES];
    let p = digest_domain(&edge, DCBOR_PIN_DOMAIN);
    assert_eq!(PiopDescriptor::from_canonical_dcbor(&edge, &p).err(), Some(DescriptorError::NonCanonical));
}

#[test]
fn pin_is_checked_before_parsing() {
    let mut wrong = pin(BOX_PIN);
    wrong[31] ^= 1;
    assert_eq!(PiopDescriptor::from_canonical_dcbor(BOX_CBOR, &wrong).unwrap_err(), DescriptorError::PinMismatch);
    assert_eq!(PiopDescriptor::from_canonical_dcbor(&[0xff, 0x00], &pin(BOX_PIN)).unwrap_err(), DescriptorError::PinMismatch);
}

#[test]
fn non_canonical_bytes_rejected_even_with_matching_pin() {
    // Trailing byte after valid dCBOR.
    let mut trailing = BOX_CBOR.to_vec();
    trailing.push(0x00);
    assert_eq!(PiopDescriptor::from_canonical_dcbor(&trailing, &digest(&trailing)).unwrap_err(), DescriptorError::NonCanonical);
    // Overlong integer encoding (`0x18 0x01` instead of `0x01`).
    let overlong = [0xa1, 0x61, b'v', 0x18, 0x01];
    assert_eq!(PiopDescriptor::from_canonical_dcbor(&overlong, &digest(&overlong)).unwrap_err(), DescriptorError::NonCanonical);
    // Unsorted map keys (`"b"` before `"a"`).
    let unsorted = [0xa2, 0x61, b'b', 0x01, 0x61, b'a', 0x02];
    assert_eq!(PiopDescriptor::from_canonical_dcbor(&unsorted, &digest(&unsorted)).unwrap_err(), DescriptorError::NonCanonical);
}

#[test]
fn schema_violations_rejected() {
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(c, "version") = Cbor::Uint(2)), "only version 1");
    schema_error(mutate_cbor(BOX_CBOR, |c| { let Cbor::Map(m) = c else { panic!() }; m.push((txt("zzz"), Cbor::Uint(0))); }), "expected exactly the keys");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[0], "multiplicity") = txt("nope")), "no column \"nope\"");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[0], "source") = txt("nope")), "unknown table");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "tables"))[1], "name") = txt("edge")), "duplicate name \"edge\"");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[1], "name") = txt("box_degree")), "duplicate name");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "tables"))[0], "log_rows") = Cbor::Uint(0)), "expected 1..=24");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "tables"))[0], "name") = txt("World")), "names are");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(&mut arr_mut(map_mut(c, "tables"))[0], "columns"))[1], "kind") = txt("secret")), "expected committed");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[0], "selector") = Cbor::Array(vec![txt("const"), Cbor::Uint(2287828610704211969)])), ">= p");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "poly_gates"))[0], "expr") = Cbor::Array(vec![txt("div"), txt("a")])), "unknown operator");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "poly_gates"))[0], "expr") = Cbor::Array(vec![txt("pow"), Cbor::Array(vec![txt("col"), txt("box")]), Cbor::Uint(17)])), "pow exponent");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "poly_gates"))[0], "expr") = Cbor::Array(vec![txt("pow"), Cbor::Array(vec![txt("col"), txt("box")]), Cbor::Uint(9)])), "gate degree 9");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "poly_gates"))[0], "expr") = Cbor::Array(vec![txt("const"), Cbor::Uint(0)])), "gate degree 0");
    schema_error(mutate_cbor(BOX_CBOR, |c| { arr_mut(map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[1], "target_tuple")).pop(); }), "same tuple arity");
    schema_error(mutate_cbor(BOX_CBOR, |c| { arr_mut(map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[1], "source_tuple")).clear(); }), "tuple arity");
}

/// Set both tuples of `logup_pulls[1]` of the Kripke box descriptor to `n` copies of their first entry.
fn widen_pull_tuples(n: usize) -> Result<PiopDescriptor, DescriptorError> {
    mutate_cbor(BOX_CBOR, |c| {
        let pull = &mut arr_mut(map_mut(c, "logup_pulls"))[1];
        for key in ["source_tuple", "target_tuple"] {
            let tup = arr_mut(map_mut(pull, key));
            let first = tup[0].clone();
            *tup = vec![first; n];
        }
    })
}

#[test]
fn tuple_of_128_entries_loads_and_129_is_rejected() {
    let d = widen_pull_tuples(128).expect("arity 128 loads");
    assert_eq!(d.buses().iter().map(|b| b.terms()[0].tuple().len()).max(), Some(128));
    schema_error(widen_pull_tuples(129), "tuple arity must be 1..=128");
}

/// The Kripke box descriptor with `n` extra source terms on `logup_pulls[1]`, each a copy of the
/// pull's own source term passed through `f`.
fn with_extra_sources(n: usize, f: impl Fn(&mut Cbor)) -> Result<PiopDescriptor, DescriptorError> {
    mutate_cbor(BOX_CBOR, |c| {
        let pull = &mut arr_mut(map_mut(c, "logup_pulls"))[1];
        let mut term = Cbor::Map(vec![
            (txt("table"), map_get(pull, "source").clone()),
            (txt("tuple"), map_get(pull, "source_tuple").clone()),
            (txt("selector"), map_get(pull, "selector").clone()),
        ]);
        f(&mut term);
        let Cbor::Map(kvs) = pull else { panic!() };
        kvs.push((txt("extra_sources"), Cbor::Array(vec![term; n])));
    })
}

#[test]
fn extra_sources_join_the_pull_bus_between_source_and_target() {
    let base = PiopDescriptor::from_canonical_dcbor(BOX_CBOR, &pin(BOX_PIN)).unwrap();
    let d = with_extra_sources(2, |_| {}).expect("two extra sources load");
    let (b0, b) = (&base.buses()[1], &d.buses()[1]);
    assert_eq!((b.kind(), b.terms().len()), (BusKind::Logup, 4));
    // The extra terms repeat the source term; the target term stays last.
    for k in 1..3 {
        assert_eq!(b.terms()[k].table(), b0.terms()[0].table());
        assert_eq!(b.terms()[k].tuple().len(), b0.terms()[0].tuple().len());
    }
    assert_eq!(b.terms()[3].table(), b0.terms()[1].table());
    // A pull may have 4096 source terms, not 4097.
    assert_eq!(with_extra_sources(4095, |_| {}).unwrap().buses()[1].terms().len(), 4097);
    schema_error(with_extra_sources(4096, |_| {}), "at most 4096 source terms");
}

#[test]
fn extra_source_violations_rejected() {
    schema_error(with_extra_sources(0, |_| {}), "an empty list is encoded by omitting the key");
    schema_error(with_extra_sources(1, |t| *map_mut(t, "table") = txt("nope")), "extra_sources[0].table: unknown table");
    schema_error(with_extra_sources(1, |t| *map_mut(t, "selector") = Cbor::Array(vec![txt("const"), Cbor::Uint(2)])), "source-side numerator");
    schema_error(with_extra_sources(1, |t| { arr_mut(map_mut(t, "tuple")).pop(); }), "same tuple arity");
    schema_error(with_extra_sources(1, |t| { let Cbor::Map(kvs) = t else { panic!() }; kvs.pop(); }), "expected exactly the keys");
}

#[test]
fn before_and_keccak_violations_rejected() {
    schema_error(mutate_cbor(MU_CBOR, |c| *map_mut(map_mut(&mut arr_mut(map_mut(c, "before_bounds"))[0], "range"), "column") = txt("m")), "preprocessed index column");
    schema_error(mutate_cbor(KECCAK_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "keccak_gkr_calls"))[1], "midpoint") = Cbor::Map(vec![(txt("column"), txt("bit")), (txt("table"), txt("kmid"))])), "no midpoint");
    schema_error(mutate_cbor(KECCAK_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "keccak_gkr_calls"))[0], "variant") = txt("keccak12")), "expected \"turboshake12\"");
    schema_error(mutate_cbor(KECCAK_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "tables"))[1], "log_rows") = Cbor::Uint(10)), "log_rows >= 11");
}

#[test]
fn source_numerators_and_keccak_booleanity_enforced() {
    schema_error(mutate_cbor(MU_CBOR, |c| { arr_mut(map_mut(c, "poly_gates")).retain(|g| *map_get(g, "name") != txt("isup_bool")); }), "booleanity gate");
    schema_error(mutate_cbor(BOX_CBOR, |c| *map_mut(&mut arr_mut(map_mut(c, "logup_pulls"))[0], "selector") = Cbor::Array(vec![txt("const"), Cbor::Uint(2)])), "source-side numerator");
    schema_error(mutate_cbor(KECCAK_CBOR, |c| { arr_mut(map_mut(c, "poly_gates")).retain(|g| *map_get(g, "name") != txt("kin_bool")); }), "keccak_gkr_calls[0].input");
}

#[test]
fn numerator_cancellation_attack_verifies_without_the_check() {
    use crate::{IdealOracle, Witness, prove, verify};
    use dsig_field::Transcript;
    let mut tree = dcbor::decode(MU_CBOR).unwrap();
    arr_mut(map_mut(&mut tree, "poly_gates")).retain(|g| *map_get(g, "name") != txt("isup_bool"));
    let tree = canon_cbor(tree);
    let mut raw = Vec::new();
    dcbor::encode(&tree, &mut raw);
    assert!(matches!(PiopDescriptor::from_canonical_dcbor(&raw, &digest(&raw)), Err(DescriptorError::Schema(_))));
    let val = cbor_to_value(tree).unwrap();
    let desc = build_with(&val, digest(&raw), false).unwrap();

    let edges: [(u64, u64); 10] = [(0, 1), (1, 2), (2, 3), (4, 0), (5, 6), (6, 5), (7, 10), (11, 12), (12, 13), (8, 8)];
    let (mut x, mut isup, mut sup, mut tau) = ([0u64; 16], [0u64; 16], [0u64; 16], [0u64; 16]);
    for (w, s, t) in [(2, 3, 1), (1, 2, 2), (0, 1, 3), (7, 10, 1), (5, 6, 1), (6, 5, 0)] {
        (x[w], isup[w], sup[w], tau[w]) = (1, 1, s, t);
    }
    (x[3], x[10]) = (1, 1);
    (isup[4], sup[4], tau[4]) = (u64::MAX, 0, 2);
    let (mut p, mut claim) = ([0u64; 16], [0u64; 16]);
    (p[3], p[10], claim[5]) = (1, 1, 1);
    let sel = |w: usize| if isup[w] == u64::MAX { -Fp::ONE } else { Fp::new(isup[w]) };
    let (mut m_w, mut m_rel, mut m_range) = ([Fp::ZERO; 16], [Fp::ZERO; 16], [Fp::ZERO; 16]);
    for w in 0..16 {
        if isup[w] != 0 {
            m_w[sup[w] as usize] += sel(w);
            m_rel[edges.iter().position(|e| *e == (w as u64, sup[w])).unwrap()] += sel(w);
            let gap = tau[w] as i64 - tau[sup[w] as usize] as i64 - 1;
            if (0..16).contains(&gap) {
                m_range[gap as usize] += sel(w);
            }
        }
    }
    let f = |v: &[u64]| v.iter().map(|a| Fp::new(*a)).collect::<Vec<_>>();
    let pad = |v: Vec<u64>| [v, vec![0; 16]].concat()[..16].to_vec();
    let mut w = Witness::new(&desc);
    for (c, v) in [
        ("p", f(&p)), ("claim", f(&claim)), ("x", f(&x)), ("isup", (0..16).map(sel).collect()),
        ("sup", f(&sup)), ("sup_tau", (0..16).map(|i| Fp::new(if isup[i] != 0 { tau[sup[i] as usize] } else { 0 })).collect()),
        ("tau", f(&tau)), ("m_w", m_w.to_vec()),
    ] {
        w.set("world", c, v).unwrap();
    }
    w.set("rel", "src", f(&pad(edges.iter().map(|e| e.0).collect()))).unwrap();
    w.set("rel", "dst", f(&pad(edges.iter().map(|e| e.1).collect()))).unwrap();
    w.set("rel", "live", f(&pad(vec![1; 10]))).unwrap();
    w.set("rel", "m", m_rel.to_vec()).unwrap();
    w.set("range", "m", m_range.to_vec()).unwrap();
    let mut oracle = IdealOracle::new();
    let (proof, _) = prove(&w, &mut oracle, &mut Transcript::new(b"attack")).unwrap();
    let claims = verify(&w.public_inputs(), &proof, &mut Transcript::new(b"attack")).unwrap();
    oracle.discharge(&claims).unwrap();
}

const PHASE2_CBOR: &[u8] = include_bytes!("../../../descriptors/phase2_parity.dsig.cbor");
const PHASE2_PIN: &str = "c19202713963161dfa82c17664288829301057ff4d3cb51535a20353aacac03f";

fn col(t: &str, c: &str) -> Cbor {
    Cbor::Map(vec![(txt("table"), txt(t)), (txt("column"), txt(c))])
}

/// The second phase (`Dsig.Ir.validateSecondPhase`): the fixture loads with its columns marked,
/// and every violation of the schema is refused.
#[test]
fn second_phase_loads_and_violations_rejected() {
    let d = PiopDescriptor::from_canonical_dcbor(PHASE2_CBOR, &pin(PHASE2_PIN)).unwrap();
    let sp = d.second_phase().expect("a second phase");
    assert_eq!(sp.challenge(), "mac");
    assert_eq!(sp.columns(), &[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1)]);
    assert!(!d.is_second_phase(0, 0) && d.is_second_phase(0, 5) && d.is_second_phase(1, 1));
    fn cols(c: &mut Cbor) -> &mut Vec<Cbor> {
        arr_mut(map_mut(map_mut(c, "second_phase"), "columns"))
    }
    schema_error(mutate_cbor(PHASE2_CBOR, |c| cols(c).clear()), "encoded by omitting the key");
    schema_error(mutate_cbor(PHASE2_CBOR, |c| cols(c).push(col("bits", "v"))), "committed or public");
    schema_error(mutate_cbor(PHASE2_CBOR, |c| cols(c).swap(0, 1)), "in table and column order");
    schema_error(mutate_cbor(PHASE2_CBOR, |c| cols(c).push(col("bits", "mult"))), "in table and column order");
    schema_error(mutate_cbor(PHASE2_CBOR, |c| cols(c).push(col("bits", "nope"))), "no column \"nope\"");
    schema_error(mutate_cbor(PHASE2_CBOR, |c| *map_mut(map_mut(c, "second_phase"), "challenge") = txt("Mac")), "names are");
    schema_error(mutate_cbor(PHASE2_CBOR, |c| { let Cbor::Map(m) = map_mut(c, "second_phase") else { panic!() }; m.push((txt("extra"), Cbor::Uint(0))); }), "expected exactly the keys");
    // A Keccak bit column cannot wait for the challenge.
    schema_error(
        mutate_cbor(KECCAK_CBOR, |c| {
            let input = map_get(&arr_mut(map_mut(c, "keccak_gkr_calls"))[0], "input").clone();
            let Cbor::Map(m) = c else { panic!() };
            m.push((txt("second_phase"), Cbor::Map(vec![(txt("challenge"), txt("mac")), (txt("columns"), Cbor::Array(vec![input]))])));
        }),
        "Keccak bit column",
    );
    // Without the key the same descriptor has no second phase.
    let without = mutate_cbor(PHASE2_CBOR, |c| {
        let Cbor::Map(m) = c else { panic!() };
        m.retain(|(k, _)| *k != txt("second_phase"));
    })
    .unwrap();
    assert!(without.second_phase().is_none() && !without.is_second_phase(0, 5));
}

#[test]
fn indexed_schedule_keeps_first_occurrences_at_max_eval_terms() {
    let desc = mutate_cbor(PHASE2_CBOR, |tree| {
        let mut terms = Vec::with_capacity(MAX_EVAL_TERMS);
        for i in 0..MAX_EVAL_TERMS {
            let poly = Cbor::Map(vec![
                (txt("table"), txt("bits")),
                (txt("exponent"), txt("v")),
                (txt("weight"), txt("v")),
                (txt("value"), Cbor::Array(vec![txt("const"), Cbor::Uint(i as u64)])),
            ]);
            terms.push(Cbor::Map(vec![
                (txt("coeff"), Cbor::Uint(1)),
                (txt("shift"), Cbor::Uint(0)),
                (txt("factor"), Cbor::Bytes(Vec::new())),
                (txt("poly"), poly),
            ]));
        }
        let check = |name: &str, terms| Cbor::Map(vec![(txt("name"), txt(name)), (txt("terms"), Cbor::Array(terms))]);
        let forward = check("forward", terms.clone());
        terms.reverse();
        let Cbor::Map(root) = tree else { panic!() };
        root.push((txt("eval_checks"), Cbor::Array(vec![forward, check("backward", terms)])));
    }).unwrap();
    let plan = crate::protocol::Schedule::new(&desc);
    let [et] = plan.evals.as_slice() else { panic!("one eval table") };
    assert_eq!(et.groups.len(), MAX_EVAL_TERMS);
    assert!(et.refs.is_empty());
    for (i, group) in et.groups.iter().enumerate() {
        assert_eq!(group.as_slice(), [(0, i), (1, MAX_EVAL_TERMS - 1 - i)]);
    }
}

/// A synthetic 4-table two-phase schema (non-P-256 geometry: `[2, 2, 3, 2]` rows, a 20-column
/// collapsed table carrying a public column, a degree-3 gate, and a 5-term bus group) runs
/// end-to-end through the schema-general unified hiding PIOP (`supports_unified_linked`),
/// round-trips canonically, and rejects public-input tampering on the collapsed table.
#[test]
fn unified_piop_is_schema_general_across_non_p256_two_phase_circuits() {
    run_unified_schema(false);
    run_unified_schema(true);
}

fn run_unified_schema(with_evals: bool) {
    use crate::witness::{Phase2Public, PublicInputs, Witness};
    use crate::zk::{ZkPiopProof, commit_zk, verify_zk2_closed};
    use dsig_field::rng::XofRng;
    use dsig_field::{Ext5, Transcript};

    let desc = mutate_cbor(PHASE2_CBOR, |tree| {
        let mut wide_cols: Vec<Cbor> = (0..20)
            .map(|i| Cbor::Map(vec![(txt("kind"), txt("committed")), (txt("name"), txt(&format!("c{i}")))]))
            .collect();
        wide_cols.push(Cbor::Map(vec![(txt("kind"), txt("public")), (txt("name"), txt("pub_x"))]));
        if with_evals {
            wide_cols.push(Cbor::Map(vec![
                (txt("kind"), txt("preprocessed")),
                (txt("name"), txt("idx")),
                (txt("values"), txt("index")),
            ]));
        }
        arr_mut(map_mut(tree, "tables")).push(Cbor::Map(vec![
            (txt("columns"), Cbor::Array(wide_cols)),
            (txt("log_rows"), Cbor::Uint(3)),
            (txt("name"), txt("wide")),
        ]));
        let mut tbl_cols = vec![Cbor::Map(vec![
            (txt("kind"), txt("preprocessed")),
            (txt("name"), txt("val")),
            (txt("values"), txt("index")),
        ])];
        for b in 0..5 {
            tbl_cols.push(Cbor::Map(vec![
                (txt("kind"), txt("committed")),
                (txt("name"), txt(&format!("m{b}"))),
            ]));
        }
        arr_mut(map_mut(tree, "tables")).push(Cbor::Map(vec![
            (txt("columns"), Cbor::Array(tbl_cols)),
            (txt("log_rows"), Cbor::Uint(2)),
            (txt("name"), txt("tbl")),
        ]));
        let col_e = |n: &str| Cbor::Array(vec![txt("col"), txt(n)]);
        if with_evals {
            // Interleave a collapsed table (3*c0 + 7*c0 = pub_x) with a
            // direct one (2*val = val + val). Both use column index zero.
            let term = |table: &str, index: &str, coeff, value| Cbor::Map(vec![
                (txt("coeff"), Cbor::Uint(coeff)),
                (txt("shift"), Cbor::Uint(0)),
                (txt("factor"), Cbor::Bytes(Vec::new())),
                (txt("poly"), Cbor::Map(vec![
                    (txt("table"), txt(table)),
                    (txt("exponent"), txt(index)),
                    (txt("weight"), txt(index)),
                    (txt("value"), value),
                ])),
            ]);
            let minus_one = (-Fp::ONE).value();
            let terms = vec![
                term("wide", "idx", 3, col_e("c0")),
                term("tbl", "val", 2, col_e("val")),
                term("wide", "idx", minus_one, col_e("pub_x")),
                term("tbl", "val", minus_one, Cbor::Array(vec![txt("add"), col_e("val"), col_e("val")])),
                term("wide", "idx", 7, col_e("c0")),
            ];
            let Cbor::Map(root) = tree else { panic!() };
            root.push((txt("eval_checks"), Cbor::Array(vec![Cbor::Map(vec![
                (txt("name"), txt("mixed")),
                (txt("terms"), Cbor::Array(terms)),
            ])])));
        }
        let gate_expr = Cbor::Array(vec![
            txt("sub"),
            Cbor::Array(vec![
                txt("add"),
                Cbor::Array(vec![txt("mul"), col_e("c0"), col_e("c1"), col_e("c2")]),
                col_e("pub_x"),
            ]),
            col_e("c3"),
        ]);
        arr_mut(map_mut(tree, "poly_gates")).push(Cbor::Map(vec![
            (txt("expr"), gate_expr),
            (txt("name"), txt("wide_cubic")),
            (txt("table"), txt("wide")),
        ]));
        for b in 0..5 {
            arr_mut(map_mut(tree, "logup_pulls")).push(Cbor::Map(vec![
                (txt("multiplicity"), txt(&format!("m{b}"))),
                (txt("name"), txt(&format!("wide_pull_{b}"))),
                (txt("selector"), Cbor::Array(vec![txt("const"), Cbor::Uint(1)])),
                (txt("source"), txt("wide")),
                (txt("source_tuple"), Cbor::Array(vec![col_e(&format!("c{}", 4 + b))])),
                (txt("target"), txt("tbl")),
                (txt("target_tuple"), Cbor::Array(vec![col_e("val")])),
            ]));
        }
    })
    .expect("load synthetic unified schema");

    assert!(desc.supports_unified_linked(), "synthetic non-P-256 schema must be unified-eligible");
    assert_eq!(desc.tables().len(), 4);
    if with_evals {
        let plan = crate::protocol::Schedule::new(&desc);
        assert_eq!(plan.evals.len(), 2);
        assert_eq!(plan.evals[0].table, 2);
        assert_eq!(plan.evals[0].groups, [vec![(0, 0), (0, 4)], vec![(0, 2)]]);
        assert_eq!(plan.evals[0].refs, [0, 20]);
        assert_eq!(plan.evals[1].table, 3);
        assert_eq!(plan.evals[1].groups, [vec![(0, 1)], vec![(0, 3)]]);
        assert_eq!(plan.evals[1].refs, [0]);
    }

    let fps = |vs: &[u64]| vs.iter().map(|&x| Fp::new(x)).collect::<Vec<_>>();
    let x0 = [1u64, 0, 1, 1];
    let x1 = [1u64, 1, 0, 1];
    let coeffs = |c: Ext5| -> [Vec<u64>; 3] {
        let mut s = c.0[0].value();
        let mut bits = |n| {
            (0..n)
                .map(|_| {
                    let b = s & 1;
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
                    b
                })
                .collect::<Vec<_>>()
        };
        [bits(4), bits(4), bits(4)]
    };

    let mut w = Witness::new(&desc);
    w.set("link", "x0", fps(&x0)).unwrap();
    w.set("link", "x1", fps(&x1)).unwrap();
    let c0 = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let c1 = [2u64, 3, 1, 2, 3, 1, 2, 3];
    let c2 = [3u64, 1, 2, 3, 1, 2, 3, 1];
    let pub_x = [10u64, 20, 30, 40, 50, 60, 70, 80];
    let c3: Vec<u64> = (0..8).map(|i| c0[i] * c1[i] * c2[i] + pub_x[i]).collect();
    w.set("wide", "c0", fps(&c0)).unwrap();
    w.set("wide", "c1", fps(&c1)).unwrap();
    w.set("wide", "c2", fps(&c2)).unwrap();
    w.set("wide", "c3", fps(&c3)).unwrap();
    w.set("wide", "pub_x", fps(&pub_x)).unwrap();
    for b in 0..5usize {
        let vals: Vec<u64> = (0..8).map(|r| ((r + b) % 4) as u64).collect();
        let mut mult = [0u64; 4];
        for &v in &vals {
            mult[v as usize] += 1;
        }
        w.set("wide", &format!("c{}", 4 + b), fps(&vals)).unwrap();
        w.set("tbl", &format!("m{b}"), fps(&mult)).unwrap();
    }
    for i in 9..20 {
        let vals: Vec<u64> = (0..8).map(|r| (i * 10 + r) as u64).collect();
        w.set("wide", &format!("c{i}"), fps(&vals)).unwrap();
    }

    let proto = b"dsig-piop/test-unified-general";
    let ext = b"synthetic-binary-commit";
    let mut rng = XofRng::from_seed([0x5Au8; 32]);
    let mut t = Transcript::new(proto);
    let p2 = commit_zk(&w, &mut rng, &mut t).expect("commit").draw_phase2(ext, &mut t);
    let k = coeffs(p2.challenge());
    let mut q = Vec::with_capacity(4);
    let mut m = Vec::with_capacity(4);
    let mut mult = vec![0u64; 2];
    for i in 0..4 {
        let s = k[0][i] * x0[i] + k[1][i] * x1[i] + k[2][i];
        q.push(s / 2);
        m.push(s % 2);
        mult[(s / 2) as usize] += 1;
    }
    for (col_n, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("q", &q), ("m", &m)] {
        w.set("link", col_n, fps(v)).unwrap();
    }
    w.set("bits", "mult", fps(&mult)).unwrap();
    let (proof, _) = p2.finish(&w, &mut rng, &mut t).expect("finish");

    let u = proof.unified.as_ref().expect("unified payload");
    let col_p = u.collapse.as_ref().expect("collapse payload");
    assert!(col_p.main_sum.is_some() && col_p.outer_main.is_some() && col_p.outer_bus.is_some());
    assert_eq!(col_p.inner_chunks.len(), 2, "20 cols split into 16 + 4 subcubes");
    assert_eq!(col_p.chunk_sums.len(), 1);

    let wire = proof.to_bytes();
    // Complete fixed-seed wires from the original owned-cell prover.
    let expected = if with_evals {
        "5393564d5468ca00abe968fca512456b4f124418ebdac66674775e1c2482e3e5"
    } else {
        "34d0a09d4a185d8e41b8fcc17fef7ea982d8e270266e7d1624d20fec3b917865"
    };
    assert_eq!(digest(&wire), pin(expected), "linked proof changed, evals={with_evals}");
    let decoded = ZkPiopProof::from_bytes(&wire).expect("decode unified proof");
    assert_eq!(decoded.to_bytes(), wire);

    let mut public = PublicInputs::new(&desc);
    public.set("wide", "pub_x", fps(&pub_x)).unwrap();
    let mut set_p2 = |c: Ext5, p: &mut Phase2Public<'_>| {
        let k = coeffs(c);
        for (col_n, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("m", &m)] {
            p.set("link", col_n, fps(v))?;
        }
        Ok(())
    };
    verify_zk2_closed(&public, &decoded, ext, &mut set_p2, &mut Transcript::new(proto))
        .expect("honest non-P-256 unified proof verifies");

    let mut bad_pub_x = pub_x;
    bad_pub_x[0] += 1;
    let mut bad_public = PublicInputs::new(&desc);
    bad_public.set("wide", "pub_x", fps(&bad_pub_x)).unwrap();
    let mut set_p2_bad = |c: Ext5, p: &mut Phase2Public<'_>| {
        let k = coeffs(c);
        for (col_n, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("m", &m)] {
            p.set("link", col_n, fps(v))?;
        }
        Ok(())
    };
    assert!(
        verify_zk2_closed(&bad_public, &decoded, ext, &mut set_p2_bad, &mut Transcript::new(proto)).is_err(),
        "tampered public input on collapsed table must be rejected"
    );
}
