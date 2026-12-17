//! Writes what the Lean emitter of a parent's verifier regions reads about a transparent child:
//! the transcript layout of leaf 0 of the registered q22 RAM fixture, proved transparently with
//! fixed seeds and recorded while the native verifier runs. `dump <out_dir>` writes
//! `header.txt`, `cursors.txt`, `calls.txt` and `shape.txt`; `dump -` prints them to standard
//! output instead, each after a line `=== <file name>`; every run's recorded shape goes to standard
//! error as `run-shape <run> <family> <words>`. The committed copies are in
//! `artifacts/sem_vm/transparent_q22/`, and
//! the `transparent_fixture_files_match` test (tests/transparent_child.rs) compares them with the recorder.
use panzk_zkvm::transparent_child::q22_leaf_child;
use std::{env, fs, path::Path, time::Instant};

fn main() {
    let mut args = env::args().skip(1);
    let role = args.next().expect("dump");
    assert_eq!(role, "dump", "the one subcommand is dump <out_dir or ->");
    let out = args.next().expect("output directory, or - for standard output");
    assert!(args.next().is_none());

    let now = Instant::now();
    let child = q22_leaf_child().expect("transparent q22 leaf proof");
    let proved = now.elapsed();
    let trace = child.record().expect("native verification");
    assert!(trace.replay(), "the recorded streams are one duplex run");
    let files = child.fixture_files(&trace).expect("fixture files");

    if out == "-" {
        for (name, text) in &files {
            print!("=== {name}\n{text}");
        }
    } else {
        fs::create_dir_all(&out).expect("output directory");
        for (name, text) in &files {
            fs::write(Path::new(&out).join(name), text).expect("fixture file");
        }
    }
    // The recorder's `<run> <family> <words>` of every run, the lines the hand-kept `runs.txt`
    // must repeat for the families it names.
    for (run, family, words) in &trace.run_shapes {
        let words: Vec<String> = words.iter().map(u64::to_string).collect();
        eprintln!("run-shape {run} {family} {}", words.join(" "));
    }
    eprintln!(
        "{} files: {} runs, {} absorbed words, {} squeeze blocks, {} calls (proved in {proved:.2?})",
        files.len(),
        trace.runs.len(),
        trace.absorbed.len(),
        trace.squeezed.len(),
        trace.calls.len()
    );
}
