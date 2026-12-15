//! One invocation per producer or verifier. Public inputs are four comma-separated u64s.
use dsig_field::rng::XofRng;
use dsig_sheetpan::counter::Counter;
use std::{env, fs, io::Write, process::ExitCode, time::Instant};

const USAGE: &str = "recursive_counter start INITIAL OUT | append INITIAL PREVIOUS_COUNT RECEIPT OUT | verify INITIAL COUNT FINAL RECEIPT";

fn state(s: &str) -> Result<[u64; 4], String> {
    s.split(',')
        .map(str::parse)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| USAGE.to_owned())?
        .try_into()
        .map_err(|_| USAGE.to_owned())
}

fn endpoint(mut start: [u64; 4], steps: u64) -> Result<[u64; 4], String> {
    start[0] = start[0].checked_add(steps).ok_or("counter overflow")?;
    Ok(start)
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let (initial, count, expected, input, output) = match args.as_slice() {
        [cmd, initial, out] if cmd == "start" => (state(initial)?, 0, None, None, Some(out)),
        [cmd, initial, count, path, out] if cmd == "append" => (
            state(initial)?,
            count.parse().map_err(|_| USAGE)?,
            None,
            Some(path),
            Some(out),
        ),
        [cmd, initial, count, last, path] if cmd == "verify" => (
            state(initial)?,
            count.parse().map_err(|_| USAGE)?,
            Some(state(last)?),
            Some(path),
            None,
        ),
        _ => return Err(USAGE.into()),
    };
    let setup = Instant::now();
    let counter = Counter::new().map_err(|e| format!("key {e:?}"))?;
    let setup = setup.elapsed();
    let prior = if let Some(path) = input {
        let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let last = expected.unwrap_or(endpoint(initial, count)?);
        let start = Instant::now();
        let checked = counter
            .verify(&bytes, initial, count, last)
            .map_err(|e| format!("receipt {e:?}"))?;
        println!(
            "verified count={count} state={last:?} bytes={} key={setup:?} verify={:?}",
            bytes.len(),
            start.elapsed()
        );
        Some(checked)
    } else {
        None
    };
    if let Some(out) = output {
        let mut seed = [0; 32];
        XofRng::from_os()
            .map_err(|e| e.to_string())?
            .fill(&mut seed);
        let start = Instant::now();
        let bytes = counter
            .append(initial, prior.as_ref(), seed)
            .map_err(|e| format!("append {e:?}"))?;
        let prove = start.elapsed();
        let last = endpoint(initial, count + 1)?;
        counter
            .verify(&bytes, initial, count + 1, last)
            .map_err(|e| format!("new receipt {e:?}"))?;
        let mut file = fs::File::create_new(out).map_err(|e| format!("{out}: {e}"))?;
        file.write_all(&bytes)
            .and_then(|_| file.sync_all())
            .map_err(|e| e.to_string())?;
        println!(
            "produced count={} state={last:?} bytes={} prove={prove:?}",
            count + 1,
            bytes.len()
        );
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
