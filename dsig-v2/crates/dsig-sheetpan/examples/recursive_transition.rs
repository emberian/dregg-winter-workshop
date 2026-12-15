//! Verify or extend a receipt for a registered Lean WPRG. State arguments
//! are four comma-separated u64s. Text witnesses have one lane per line,
//! with decimal words separated by whitespace. Omitted trailing words are zero.
use dsig_field::rng::XofRng;
use dsig_sheetpan::transition::{State, Transition};
use std::{env, fs, io::Write, process::ExitCode, time::Instant};

const USAGE: &str = "recursive_transition PROGRAM LANES capacity
recursive_transition PROGRAM LANES GENESIS COUNT END verify RECEIPT
recursive_transition PROGRAM LANES GENESIS COUNT END prove WITNESS OUT [PRIOR]";

fn state(text: &str) -> Result<State, String> {
    text.split(',')
        .map(str::parse)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| USAGE.to_owned())?
        .try_into()
        .map_err(|_| USAGE.to_owned())
}

fn witness(text: &str, lanes: usize, width: usize) -> Result<Vec<Vec<u64>>, String> {
    let mut rows = Vec::with_capacity(lanes);
    for line in text.lines() {
        if rows.len() >= lanes || line.trim().is_empty() {
            return Err("unexpected witness row".into());
        }
        let mut lane = vec![0; width];
        for (i, word) in line.split_whitespace().enumerate() {
            *lane.get_mut(i).ok_or("too many witness words")? = word
                .parse()
                .map_err(|_| "expected unsigned decimal witness word")?;
        }
        rows.push(lane);
    }
    if rows.len() != lanes {
        return Err(format!("expected {lanes} witness rows"));
    }
    Ok(rows)
}

fn run() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if let [path, lanes, command] = args.as_slice() {
        if command == "capacity" {
            let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            let app = Transition::from_lean_wprg(&bytes, lanes.parse().map_err(|_| USAGE)?)
                .map_err(|e| format!("key: {e:?}"))?;
            println!("{:#?}", app.capacity());
            return Ok(());
        }
    }
    let [path, lanes, initial, count, end, command, rest @ ..] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let lanes = lanes.parse::<usize>().map_err(|_| USAGE)?;
    let count = count.parse::<u64>().map_err(|_| USAGE)?;
    let initial = state(initial)?;
    let end = state(end)?;
    let read = |path: &str| fs::read(path).map_err(|e| format!("{path}: {e}"));
    let now = Instant::now();
    let program =
        Transition::from_lean_wprg(&read(path)?, lanes).map_err(|e| format!("key: {e:?}"))?;
    let setup = now.elapsed();
    let bytes = match (command.as_str(), rest) {
        ("verify", [receipt]) => read(receipt)?,
        ("prove", [rows, out, prior @ ..]) if prior.len() <= 1 => {
            let text = fs::read_to_string(rows).map_err(|e| format!("{rows}: {e}"))?;
            let rows = witness(&text, lanes, program.lane_words())?;
            let ports = program.ports();
            let first = ports.input.map(|i| rows[0][i]);
            if ports.output.map(|i| rows[lanes - 1][i]) != end {
                return Err("witness does not end at requested state".into());
            }
            let prev = match prior {
                [] if count == lanes as u64 => None,
                [file] if count > lanes as u64 => Some(
                    program
                        .verify(&read(file)?, initial, count - lanes as u64, first)
                        .map_err(|e| format!("predecessor: {e:?}"))?,
                ),
                _ => return Err("provide a predecessor exactly when extending a prefix".into()),
            };
            if fs::exists(out).map_err(|e| e.to_string())? {
                return Err(format!("output already exists: {out}"));
            }
            let mut seed = [0; 32];
            XofRng::from_os()
                .map_err(|e| e.to_string())?
                .fill(&mut seed);
            let start = Instant::now();
            let bytes = program
                .append_wide(initial, prev.as_ref(), &rows, seed)
                .map_err(|e| format!("append: {e:?}"))?;
            println!("prove={:?}", start.elapsed());
            bytes
        }
        _ => return Err(USAGE.into()),
    };
    let check = Instant::now();
    program
        .verify(&bytes, initial, count, end)
        .map_err(|e| format!("verify: {e:?}"))?;
    println!(
        "verified {count} transitions {initial:?} -> {end:?} bytes={} key={setup:?} verify={:?}",
        bytes.len(),
        check.elapsed()
    );
    if command == "prove" {
        let out = &rest[1];
        let mut file = fs::File::create_new(out).map_err(|e| format!("{out}: {e}"))?;
        file.write_all(&bytes)
            .and_then(|_| file.sync_all())
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
