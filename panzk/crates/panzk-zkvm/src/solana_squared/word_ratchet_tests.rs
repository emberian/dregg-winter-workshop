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
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts"));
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
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts"));
    let [slbc, slrn] = two_lots();
    let t = KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 3, weights: Weights::default(), max_steps: 8, max_nodes: 64, number: 0 };
    let up = supercompile_slbc_slrn(&slbc, &slrn, &t.weights).unwrap().unwrap();
    let (finder, thief) = ([0x99; 32], [0x98; 32]);
    let (certificate, took) = prove_two_lots(dir, crate::zolean::kept::dir().as_deref(), (&slbc, &slrn), (&up.slbc, &up.slrn), &finder).unwrap();
    println!("a certificate of {} bytes, made in {took:.1?}", certificate.len());
    let c = KernelContract { slbc, slrn, principal: 1_000, bounty: 10_000 };
    let improve = |finder, certificate: Vec<u8>| KernelMove::Improve { slbc: up.slbc.clone(), slrn: up.slrn.clone(), certificate, finder };

    let begun = std::time::Instant::now();
    let (next, gain, paid) = c.after(&t, &improve(finder, certificate.clone())).unwrap();
    println!("checked in {:.1?}", begun.elapsed());
    let saved = u64::try_from(c.weight(&t).unwrap() - next.weight(&t).unwrap()).unwrap();
    assert_eq!((gain, paid), (-i128::from(100 * saved), Paid::Finder(finder, 100 * saved)));
    assert_eq!((next.principal, next.bounty, &next.slbc), (1_000, 10_000 - 100 * saved, &up.slbc));
    // The same bytes under another name prove another statement, and so do they of another pair of circuits. A changed byte is no proof.
    assert!(c.after(&t, &improve(thief, certificate.clone())).unwrap_err().contains("by this finder"));
    assert!(next.after(&t, &improve(finder, certificate.clone())).unwrap_err().contains("no cheaper"));
    let mut broken = certificate;
    let at = broken.len() / 2;
    broken[at] ^= 1;
    assert!(c.after(&t, &improve(finder, broken)).is_err());
}
