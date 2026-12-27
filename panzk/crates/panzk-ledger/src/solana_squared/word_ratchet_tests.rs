// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::bounty::{KernelContract, KernelMove, KernelTerms, Paid};
use super::super::bounty_hunter::supercompile_slbc_slrn;
use super::*;

/// `x = a * p + b * p` on the words `a b p lo hi lo hi x` (Lean `ReflectiveSkewRatchet.separate`), with its order.
fn two_lots() -> [Vec<u8>; 2] {
    let u = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    let form = |ts: &[(u32, bool)]| {
        let terms = ts.iter().flat_map(|(w, d)| [&w.to_le_bytes()[..], if *d { &[1, 1] } else { &[0, 0] }].concat());
        [vec![0; 8], u(&[ts.len() as u32]), terms.collect()].concat()
    };
    let bare = |w: u32| form(&[(w, false)]);
    let sum = [form(&[(5, true), (7, true)]), form(&[(3, true), (7, true)]), form(&[(3, true), (5, true), (3, false), (5, false), (7, true), (7, false)])].concat();
    let muls: Vec<u8> = [0, 2, 3, 4, 1, 2, 5, 6].into_iter().flat_map(bare).collect();
    let slbc = [b"SLBC".to_vec(), u(&[1, 8, 4, 1, 2, 0, 0]), u(&[0, 1, 2, 7]), sum, muls].concat();
    let slrn = [b"SLRN".to_vec(), u(&[1, 3, 0, 0, 1, 1, 2, 2, 3, 5, 3, 4, 0, 5, 5, 6, 1, 12, 7, 0])].concat();
    [slbc, slrn]
}

/// The gates that Lean's theorem is about, in the numbering of [`two_lots`] and of what the search makes of it.
#[test]
fn the_two_circuits_are_the_ones_of_the_theorem() {
    let [slbc, slrn] = two_lots();
    let up = supercompile_slbc_slrn(&slbc, &slrn, &Weights::default()).unwrap().expect("one product for two");
    let (old, new) = (listed((&slbc, &slrn)).unwrap(), listed((&up.slbc, &up.slrn)).unwrap());
    assert_eq!(old, Listed { words: 8, public: vec![0, 1, 2, 7], gates: vec![Gate::Mul { a: 0, b: 2, lo: 3, hi: 4 }, Gate::Mul { a: 1, b: 2, lo: 5, hi: 6 }, Gate::Add { a: 3, b: 5, s: 7 }] });
    assert_eq!(new, Listed { words: 6, public: vec![0, 1, 2, 5], gates: vec![Gate::Add { a: 0, b: 1, s: 3 }, Gate::Mul { a: 2, b: 3, lo: 5, hi: 4 }] });
    // The goal without a finder is the one whose hash Lean wrote beside the environment's root.
    let bare = term_hash(&Statement::get().unwrap().goal(&old, &new, 3).unwrap(), &BTreeSet::new());
    let hex: String = bare.iter().map(|b| format!("{b:02x}")).collect();
    assert!(crate::zolean_statement::GENESIS.lines().any(|l| l == format!("goal word_ratchet - two_lots {hex}")), "{hex}");
    // Another finder, another number of given words or the way back is another goal.
    let g = |a, b, n, f: u8| goal(a, b, n, &[f; 32]).unwrap();
    let (a, b) = ((&slbc[..], &slrn[..]), (&up.slbc[..], &up.slrn[..]));
    let all: BTreeSet<_> = [g(a, b, 3, 1), g(a, b, 3, 2), g(a, b, 2, 1), g(b, a, 3, 1)].into();
    assert_eq!(all.len(), 4);
}

/// The kernel runs the steps to the goal that the receiver asks of this finder, and of another.
#[test]
fn the_kernel_takes_the_steps_for_each_finder() {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts"));
    let [slbc, slrn] = two_lots();
    let up = supercompile_slbc_slrn(&slbc, &slrn, &Weights::default()).unwrap().unwrap();
    for finder in [[0x99; 32], [0x98; 32], [0; 32], [0xff; 32]] {
        let (wit, env) = two_lots_steps(dir, &finder).unwrap();
        let (run, proved) = wit.execute(&env).unwrap();
        assert_eq!(run.statement.outcome, crate::sem_vm::SemOutcome::Ok);
        assert_eq!(proved, goal((&slbc, &slrn), (&up.slbc, &up.slrn), 3, &finder).unwrap());
        println!("{} levels, {} expressions, {} facts", wit.levels.len(), wit.exprs.len(), wit.facts.len());
    }
}

/// Lean `Proofs.two_lots`, as a bounty takes it: the certificate shows that the new circuit does the same and no reason, and is of one finder.
#[test]
#[ignore = "makes a kernel certificate: minutes, and some ten gigabytes"]
fn a_bounty_pays_the_finder_that_a_kernel_certificate_names() {
    use super::super::bounty::{KernelLeg, KernelPayout};
    use super::super::step::{claims::key_of, tx_of, wide};
    use super::super::{Delta, LegStatement, NATIVE};
    use dsig_solana_wire::ledger_run::Crossing;
    use std::io::{Read, Write};
    use std::process::{Command, Stdio};
    use std::time::Instant;

    const CHILD: &str = "SSQ_LOTS_RECEIVER";
    let [slbc, slrn] = two_lots();
    let weights = Weights { mul: 8, and: 1, shifted: 1, shout: 4 };
    let t = KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 3, weights, max_steps: 8, max_nodes: 64, number: 0 };
    let up = supercompile_slbc_slrn(&slbc, &slrn, &t.weights).unwrap().unwrap();
    let (finder, thief) = ([0x99; 32], [0x98; 32]);
    let c = KernelContract { slbc, slrn, principal: 1_000, bounty: 10_000 };
    let expected = KernelContract { slbc: up.slbc.clone(), slrn: up.slrn.clone(), principal: 1_000, bounty: 9_200 };
    assert_eq!([c.weight(&t).unwrap(), expected.weight(&t).unwrap()], [24, 16]);
    assert_eq!([&c, &expected].map(|k| listed((&k.slbc, &k.slrn)).unwrap().words), [8, 6]);

    if std::env::var_os(CHILD).is_none() {
        let export = std::env::var_os("PRAOD_EXPORT").map(std::path::PathBuf::from);
        let dir = export.as_deref().unwrap_or(Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts")));
        let cache = if export.is_some() { None } else { crate::zolean::kept::dir() };
        let start = Instant::now();
        let (certificate, took) = prove_two_lots(dir, cache.as_deref(), (&c.slbc, &c.slrn), (&up.slbc, &up.slrn), &finder).unwrap();
        let prepare_us = start.elapsed().as_micros();
        if export.is_some() {
            assert!(took.is_some());
        }
        let prove_us = took.map_or_else(|| "cached".to_owned(), |t| t.as_micros().to_string());
        eprintln!("LOTS_FACTORY proof_bytes={} prove_us={prove_us} prepare_us={prepare_us}", certificate.len());
        // The prover verifies its output. A fresh process must do the ledger check independently.
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "solana_squared::word_ratchet::tests::a_bounty_pays_the_finder_that_a_kernel_certificate_names",
                "--ignored", "--nocapture", "--test-threads=1"])
            .env(CHILD, "1").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(&certificate).unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(result.status.success() && String::from_utf8_lossy(&result.stdout).contains("LOTS_RECEIVER_CHECKED"));
        return;
    }

    let mut certificate = Vec::new();
    std::io::stdin().read_to_end(&mut certificate).unwrap();
    assert!(!certificate.starts_with(b"SLPASS"));
    let improve = |finder, certificate| KernelMove::Improve { slbc: up.slbc.clone(), slrn: up.slrn.clone(), certificate, finder };
    let salt = [7, 8, 9, 10];
    let key = key_of(&[0x55; 32]);
    let tx = |to| wide(&tx_of(&salt, &[Crossing::value(key_of(to), 800)], std::iter::once(key)));
    let st = LegStatement {
        tx: tx(&finder), key: wide(&key), nonce: 0, slot: 1, before: c.commitment(&t).unwrap(),
        after: expected.commitment(&t).unwrap(), deltas: vec![Delta { asset: NATIVE, delta: -800 }],
    };
    let leg = KernelLeg { terms: t.clone(), before: c.clone(), action: improve(finder, certificate.clone()), salt, payout: KernelPayout::Above, signature: None };
    let signed = st.digest();
    let start = Instant::now();
    leg.check(&|d| *d, &st, &signed).unwrap();
    let verify_us = start.elapsed().as_micros();
    assert!(crate::zolean::ZoleanCert::from_bytes(&certificate).is_some());
    let (next, gain, paid) = c.after(&t, &leg.action).unwrap();
    assert_eq!(next, expected);
    assert_eq!((gain, paid), (-800, Paid::Finder(finder, 800)));
    let redirected = LegStatement { tx: tx(&thief), ..st };
    assert!(leg.check(&|d| *d, &redirected, &redirected.digest()).unwrap_err().contains("credit the finder"));
    eprintln!("LOTS_LEDGER words=8,6 weights=24,16 prize=800 proof_bytes={} verify_us={verify_us}", certificate.len());
    // The same bytes under another name prove another statement, and so do they of another pair of circuits. A changed byte is no proof.
    assert!(c.after(&t, &improve(thief, certificate.clone())).unwrap_err().contains("by this finder"));
    assert!(next.after(&t, &improve(finder, certificate.clone())).unwrap_err().contains("no cheaper"));
    let mut broken = certificate;
    let at = broken.len() / 2;
    broken[at] ^= 1;
    assert!(c.after(&t, &improve(finder, broken)).is_err());
    println!("LOTS_RECEIVER_CHECKED");
}
