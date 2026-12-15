//! Native benchmark driver for the prepublication screen. Nothing here runs on-chain.
mod p3_native_hiding;
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_native_hiding::{Error, p3_native_trace::Plan, prepublication, rank, transcript};
use std::{
    io::{self, Read},
    path::Path,
    time::Instant,
};
const ZERO: F = F::new([K::new(0); 3]);

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let plan = std::fs::read(args.next().ok_or("plan missing")?).map_err(|e| e.to_string())?;
    let rate = args
        .next()
        .ok_or("rate missing")?
        .parse::<usize>()
        .map_err(|e| e.to_string())?;
    let folded = args.next().ok_or("folded missing")? == "1";
    for path in args {
        let read = |key: &str| {
            std::fs::read(Path::new(&path).join(format!("{key}.bin"))).map_err(|e| e.to_string())
        };
        let (program, stmt, proof) = (read("program")?, read("public")?, read("proof")?);
        let check = |s: &[u8], b: &[u8]| prepublication(&plan, &program, s, b, rate, folded);
        let start = Instant::now();
        let report = check(&stmt, &proof).map_err(|e| format!("{path}: {e:?}"))?;
        println!(
            "{path} {:?} high={} binary={} column={} positions={}",
            start.elapsed(),
            report.high_rank,
            report.wire_rank,
            report.vector,
            report.high_positions
        );
        assert_eq!(
            check(&stmt, &proof[..proof.len() - 1]).unwrap_err(),
            Error::Length
        );
        assert_eq!(check(&stmt[..351], &proof).unwrap_err(), Error::Length);
        assert_eq!(
            prepublication(&plan, &[0; 32], &stmt, &proof, rate, folded).unwrap_err(),
            Error::Binding
        );

        let parse = |bytes: &[u8]| transcript(&plan, &program, &stmt, bytes, rate, folded);
        let (m, draws, indices, q0, q1) = parse(&proof).unwrap();
        if std::env::var_os("P3_COMPARE_TRANSCRIPT").is_some() {
            let mut tape = Vec::new();
            io::stdin().read_to_end(&mut tape).unwrap();
            let bytes = |v: &F| {
                v.coefficients()
                    .into_iter()
                    .flat_map(|x| x.to_bits().to_le_bytes())
            };
            let expected: Vec<u8> = m
                .iter()
                .flat_map(bytes)
                .chain((rate as u32).to_le_bytes())
                .chain(draws.iter().flat_map(bytes))
                .chain(indices.iter().flat_map(|x| x.to_be_bytes()))
                .collect();
            assert_eq!(tape, expected);
            println!("Python and Rust public challenge tapes match");
        }
        for at in [32, 1736, 1760, 2815, 2840] {
            let mut changed = proof.clone();
            changed[at] ^= 1;
            if let Ok((mm, dd, ii, _, _)) = parse(&changed) {
                assert!(m != mm || draws != dd || indices != ii);
            }
        }
        if std::env::var_os("P3_NEGATIVE_RANK").is_some() {
            let p = Plan::parse(&plan).unwrap();
            let mut bad = m.clone();
            bad[0] = ZERO;
            assert_eq!(
                rank(&p, &bad, &draws, &indices, q0, q1).unwrap_err(),
                Error::GateChallenge
            );
            let mut bad = m.clone();
            bad[24 + 14..].fill(ZERO);
            assert_eq!(
                rank(&p, &bad, &draws, &indices, q0, q1).unwrap_err(),
                Error::HighRank
            );
            let mut bad = draws.clone();
            bad[11..15].fill(ZERO);
            bad[17..21].fill(ZERO);
            assert_eq!(
                rank(&p, &m, &bad, &indices, q0, q1).unwrap_err(),
                Error::LowRank
            );
            println!("Boolean gate, degenerate high selector and collapsed low folds refused");
        }
    }
    Ok(())
}
