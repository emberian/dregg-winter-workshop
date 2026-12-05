//! `cargo run -p dsig-certs --example regex_spec -- PATTERN LOG_ROWS > spec.nfa` writes the
//! `dsig-emit nfa` spec of the search automaton of a byte regex; then
//! `lean/.lake/build/bin/dsig-emit nfa spec.nfa out.dsig.cbor` compiles it and prints the pin
//! that `NfaAbsenceCircuit::from_user` takes.

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (Some(pattern), Some(log_rows)) = (args.get(1), args.get(2).and_then(|s| s.parse().ok())) else {
        eprintln!("usage: regex_spec PATTERN LOG_ROWS");
        std::process::exit(2);
    };
    let (nfa, classes) = dsig_certs::regex::compile_search(pattern).unwrap_or_else(|e| {
        eprintln!("regex_spec: {e:?}");
        std::process::exit(1)
    });
    eprintln!("states={} classes={} edges={}", nfa.num_states(), classes.count(), nfa.num_edges());
    print!("{}", nfa.to_spec(log_rows));
}
