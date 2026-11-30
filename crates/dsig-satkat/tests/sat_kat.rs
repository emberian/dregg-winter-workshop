//! Every line of `kat/sat.txt` is Lean's `checkSatBool` verdict (`lean/SatCheck.lean`) on a column
//! file `satkat-write` rendered. Here each case is regenerated, its file hashed against the line,
//! and the Rust interpreter run on it; the verdicts must agree. A mutated case must also be
//! accepted once the constraints Lean names as failing are dropped from the descriptor.

use dsig_satkat::{Breaks, KatLine, PIN_DOMAIN, WITNESS_HASH_DOMAIN, entry, hex, interpret, parse_kat, registry, turboshake32, weakened};

const KAT: &str = include_str!("../kat/sat.txt");

fn lines() -> Vec<KatLine<'static>> {
    parse_kat(KAT)
}

fn check(name: &str) {
    let e = entry(name);
    let desc = (e.descriptor)();
    assert_eq!(&turboshake32(e.cbor, PIN_DOMAIN), desc.pin(), "{name}: compiled-in bytes are not the loaded descriptor's");
    let kat = lines();
    let cases = (e.cases)();
    let ours: Vec<&KatLine> = kat.iter().filter(|l| l.descriptor == name).collect();
    assert_eq!(ours.len(), cases.len(), "{name}: {} KAT lines for {} cases", ours.len(), cases.len());
    let mut constraint_teeth = 0;
    for c in &cases {
        let line = ours.iter().find(|l| l.case == c.name).unwrap_or_else(|| panic!("{name}/{}: no KAT line", c.name));
        let id = format!("{name}/{}", c.name);
        assert_eq!(line.pin, hex(desc.pin()), "{id}: Lean decoded different descriptor bytes");
        let text = c.cols.render();
        assert_eq!(line.witness_hash, hex(&turboshake32(text.as_bytes(), WITNESS_HASH_DOMAIN)), "{id}: regenerated witness differs from the one Lean checked");
        let v = interpret(&c.cols.witness());
        assert_eq!(v.sat, line.sat, "{id}: Rust interpreter says {}, Lean checkSatBool says {}", v.sat, line.sat);
        match c.breaks {
            Breaks::Nothing => {
                assert!(line.sat && line.fails.is_empty(), "{id}: honest witness rejected by Lean ({:?})", line.fails);
                assert!(v.keccak, "{id}: honest witness fails the Keccak relation");
            }
            Breaks::Keccak(call) => {
                assert!(desc.keccak_gkr_calls().iter().any(|k| k.name() == call), "{id}: no Keccak call {call}");
                assert!(line.sat, "{id}: Lean rejects a witness whose only defect is the Keccak relation");
                assert!(!v.keccak, "{id}: the ideal Keccak relation accepts the mutated witness");
            }
            Breaks::Constraint(want) => {
                assert!(!line.sat, "{id}: Lean accepts the mutated witness");
                assert!(line.fails.contains(&want), "{id}: Lean does not list {want} among {:?}", line.fails);
                // A Keccak call needs its input and midpoint bits gated boolean; dropping such a
                // gate drops the call too (the Rust `sat` verdict does not read it anyway).
                let keccak: Vec<String> = desc.keccak_gkr_calls().iter().map(|k| format!("keccak:{}", k.name())).collect();
                let weak = weakened(e.cbor, &line.fails).or_else(|_| {
                    let mut all = line.fails.clone();
                    all.extend(keccak.iter().map(String::as_str));
                    weakened(e.cbor, &all)
                });
                let weak = weak.unwrap_or_else(|err| panic!("{id}: weakened descriptor refused: {err:?}"));
                assert!(interpret(&c.cols.witness_for(&weak)).sat, "{id}: still rejected without {:?}: Lean missed a failing constraint", line.fails);
                constraint_teeth += 1;
            }
        }
    }
    assert!(cases.iter().any(|c| c.breaks == Breaks::Nothing), "{name}: no honest case");
    assert!(constraint_teeth >= 2, "{name}: {constraint_teeth} constraint-breaking cases, need 2");
}

#[test]
fn every_line_is_a_registered_case() {
    let reg = registry();
    for l in lines() {
        let e = reg.iter().find(|e| e.name == l.descriptor).unwrap_or_else(|| panic!("KAT line for unregistered {}", l.descriptor));
        if !e.heavy {
            assert!((e.cases)().iter().any(|c| c.name == l.case), "stale KAT line {}/{}", l.descriptor, l.case);
        }
    }
}

macro_rules! kat_tests {
    ($($t:ident),* $(,)?) => { $( #[test] fn $t() { check(stringify!($t)); } )* };
}

kat_tests!(dfa_routing, umem_rw, kripke_box, kripke_mu, detvpa_json, treeaut_bool, keccak_calls);
