//! Static shapes of the checked-in books, including actual endpoint
//! registrations. Pass paths from git ls-files '*.sembook'. No proof runs.
use dsig_sheetpan::transition::prefix::{Ports, Program};
use panzk_zkvm::sem_vm::{HashSpongeKind, SemEffect, SemVmProgram};
use panzk_zkvm::word_ivc::sem::EndpointIvc;
use std::{env, fs};

fn main() {
    println!(
        "file\tbook\tregion\tentry\thash\troot\twords\trows\tflat_fit\tread\talloc\thash64\taligned\tcall\tadjacent\trow0\tlookup\tintmul\tfield\ttwist\tcarry\tregistered\tp12_registered\tword_key"
    );
    let mut failures = 0;
    for name in env::args().skip(1) {
        let raw = fs::read(&name).unwrap();
        let p = match SemVmProgram::from_lean_book_bytes(&raw) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("{name} {e:?}");
                failures += 1;
                continue;
            }
        };
        // A changed sponge requires a different receiver registration.
        let changed = (p.hash_kind() != HashSpongeKind::TurboShake12)
            .then(|| p.clone().with_hash_kind(HashSpongeKind::TurboShake12));
        for (i, r) in p.regions().iter().enumerate() {
            let mut counts = [0; 11];
            for e in &r.effects {
                use SemEffect::*;
                let index = match e {
                    Read(_) => 0,
                    Alloc { .. } => 1,
                    Hash(_) => 2,
                    HashAl { .. } => 3,
                    Call(c) if c.adj => 5,
                    Call(c) if c.row0.is_some() => 6,
                    Call(_) => 4,
                    Look(_) | TableRead(_) => 7,
                    Mul(_) => 8,
                    Field { .. } => 9,
                    TwistRd { .. } | TwistWr { .. } => 10,
                };
                counts[index] += 1;
            }
            // Price only the emitted word equations and their IO as a cycle
            // Step program. Neither the effect replies nor the call graph
            // are constrained here.
            let word_key = if r.system.blocks.is_empty() {
                let ports = Ports {
                    state_in: vec![r.en_word, r.arg0_word, r.arg1_word, r.fuel_in_word],
                    state_out: vec![
                        r.region_id_word,
                        r.ret0_word,
                        r.fuel_out_word,
                        r.status_word,
                    ],
                    public: vec![],
                    fixed: vec![],
                };
                match Program::new(r.system.clone(), ports, &[]) {
                    Ok(_) => "fit",
                    Err(dsig_sheetpan::StepError::BadStatement(reason)) => reason,
                    Err(_) => "invalid",
                }
            } else {
                "geometry"
            };
            let registered = EndpointIvc::register(&p, &[i], 1).is_ok();
            let p12 = changed.as_ref().map_or(registered, |alt| {
                EndpointIvc::register(alt, &[i], 1).is_ok()
            });
            print!(
                "{}\t{}\t{}\t{}\t{:?}\t{:?}\t{}\t{}\t{}",
                name,
                p.name(),
                r.name,
                i,
                p.hash_kind(),
                p.root_mode(),
                r.system.word_count,
                r.system.num_rows(),
                u8::from(word_key == "fit")
            );
            for c in counts {
                print!("\t{c}");
            }
            println!(
                "\t{}\t{}\t{}\t{word_key}",
                r.carry_words().len(),
                registered as u8,
                p12 as u8
            );
        }
    }
    assert_eq!(failures, 0, "could not decode all supplied books");
}
