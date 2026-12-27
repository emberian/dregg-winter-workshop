// SPDX-License-Identifier: AGPL-3.0-or-later
//! The prover of wired tables, on files.
//!
//! * `last-proof-wired prove PLAN DIR`: from `DIR/lastproof.rows` and `DIR/streams.bin`, the statement and the proof, to `DIR/lastproof.statement`
//!   and `DIR/lastproof.proof`; says how long each part took.
//! * `last-proof-wired prove-gpu PLAN DIR` (feature `vulkan`): the same proof, with device time and traffic reported separately.
//! * `last-proof-wired fill DIR`: only the circuit's run on the streams, or what is wrong with it; and how many cells of the table it fills
//!   do not satisfy the hashing's equations, and how many of the lanes' columns are not the lanes' bits.
//! * `last-proof-wired sample K USED DIR [hashed | lanes]`: the circuit the tests and timings prove, with `USED` gates of `2^K` rows, as those two files; `hashed`, the one
//!   whose streams are hashed in its rows; `lanes`, the one whose transcript takes the opening's lanes.

use dsig_lastproof::circuit::{Circuit, read_streams, sample, sample_hashed, sample_lanes, streams_bytes};
use dsig_lastproof::hashing::defect;
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired::{Key, prove_in, statement_bytes};
use rayon::prelude::*;
use std::path::Path;
use std::time::Instant;

dsig_field::huge_pages_allocator!();

fn read(path: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}
fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    std::fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

fn run(args: &[&str]) -> Result<(), String> {
    if let ["sample", k, used, dir, hashed @ ..] = args {
        let number = |s: &str| s.parse::<usize>().map_err(|e| format!("{s}: {e}"));
        let of = match hashed {
            [] => sample,
            ["hashed"] => sample_hashed,
            ["lanes"] => sample_lanes,
            _ => return Err("sample K USED DIR [hashed | lanes]".into()),
        };
        let (circuit, streams) = of(number(k)?, number(used)?);
        write(&Path::new(dir).join("lastproof.rows"), &circuit.bytes())?;
        return write(&Path::new(dir).join("streams.bin"), &streams_bytes(&streams));
    }
    if let ["fill", dir] = args {
        let dir = Path::new(dir);
        let circuit = Circuit::read(&read(&dir.join("lastproof.rows"))?)?;
        let (table, statement) = circuit.fill(&read_streams(&read(&dir.join("streams.bin"))?)?)?;
        let used = table.iter().filter(|d| **d != 0).count();
        println!("{} gates of 2^{} rows hold; {used} of {} cells are not zero; the statement {statement:x?}", circuit.gates.len(), circuit.k, table.len());
        // The first two rows hash nothing.
        let wrong: usize = (2..1usize << circuit.k).into_par_iter().map(|r| (0..2048).filter(|c| defect(&table, r, c % 32, c / 32) != [0; 2]).count()).sum();
        let h = &circuit.hashing;
        println!("{} rows that hash from {} on, {} calls of the transcript and {} messages of the trees: {wrong} cells with an equation that does not hold", h.rows, h.base, h.calls.len(), h.sponges.len());
        let cell = |r: usize, b: usize, u: usize| table[(r << 11) + b + 32 * u];
        let columns = circuit.lanes.map(|(_, right)| {
            let cells = (0..64).flat_map(|i| (0..64).flat_map(move |u| (0..3).map(move |e| (i, u, e))));
            cells.filter(|(i, u, e)| cell(h.base as usize + i, *e, *u) != cell(right as usize + u, *e, *i)).count()
        });
        match columns {
            Some(wrong) => println!("the lanes' columns: {wrong} cells that are not the lanes' bits"),
            None => println!("no lanes"),
        }
        return if wrong == 0 && columns.unwrap_or(0) == 0 { Ok(()) } else { Err("the table is not the hashing's".into()) };
    }
    let [mode @ ("prove" | "prove-gpu"), plan, dir] = args else {
        return Err("usage: last-proof-wired prove|prove-gpu PLAN DIR | fill DIR | sample K USED DIR [hashed | lanes]".into());
    };
    #[cfg(feature = "vulkan")]
    let device = if *mode == "prove-gpu" {
        let t = Instant::now();
        let dev = dsig_vulkan::Device::open_lastproof().map_err(|e| e.to_string())?;
        println!("{} open {:.3} ms", dev.info().name, t.elapsed().as_secs_f64() * 1000.0);
        Some(dev)
    } else { None };
    #[cfg(not(feature = "vulkan"))]
    if *mode == "prove-gpu" { return Err("prove-gpu needs the vulkan feature".into()); }
    let dir = Path::new(dir);
    let plan = String::from_utf8(read(Path::new(plan))?).ok().and_then(|t| Plan::read(&t)).ok_or("not a plan")?;
    let start = Instant::now();
    let part = |name: &str, seconds: f64| println!("{seconds:8.3} s  {name}");
    let key = Key::new(plan, Circuit::read(&read(&dir.join("lastproof.rows"))?)?)?;
    part("the circuit's code and tree, once for a circuit", start.elapsed().as_secs_f64());
    let streams = read_streams(&read(&dir.join("streams.bin"))?)?;
    let start = Instant::now();
    let (table, statement) = key.circuit.fill(&streams)?;
    part("the rows' values and the table", start.elapsed().as_secs_f64());
    let cpu = || prove_in(&key, &table, &statement, &mut |name, seconds| part(name, seconds), &|drawn| drawn.sort());
    #[cfg(not(feature = "vulkan"))]
    let proof = cpu();
    #[cfg(feature = "vulkan")]
    let proof = if let Some(dev) = &device {
        let t = Instant::now();
        let proof = dsig_lastproof::wired::prove_gpu_in(dev, &key, &table, &statement, &mut |name, seconds| part(name, seconds))
            .map_err(|e| e.to_string())?;
        let elapsed = t.elapsed();
        let stats = dev.transfer_stats();
        println!("prove_gpu {elapsed:.6?}, peak {} B device buffers, upload {} B, download {} B in {} jobs",
            dev.meter().vram_peak, stats.upload_bytes, stats.download_bytes, stats.jobs);
        proof
    } else { cpu() };
    println!(
        "{:8.3} s  in all, {} threads; {} B of proof for {} gates and {} rows that hash of 2^{}",
        start.elapsed().as_secs_f64(),
        rayon::current_num_threads(),
        proof.len(),
        key.circuit.gates.len(),
        key.circuit.hashing.rows,
        key.plan.k
    );
    write(&dir.join("lastproof.statement"), &statement_bytes(&statement))?;
    write(&dir.join("lastproof.proof"), &proof)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = run(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
