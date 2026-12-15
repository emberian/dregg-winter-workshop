//! Verify the experimental five-step counter receipt against local books.
//! The recursive book still relies on host-side child checks at production.
use panzk_zkvm::{
    dag_pcd::DagPcdSecurityBudget, fixed_point_recursion::FixedPointVerifier, sem_vm::SemVmProgram,
};
use std::{env, fs, process::ExitCode};

fn run() -> Result<(), String> {
    let path = env::args_os()
        .nth(1)
        .ok_or("expected binary receipt path")?;
    let bytes = fs::read(path).map_err(|e| e.to_string())?;
    let leaf = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../artifacts/sem_vm/fp_counter_step.sembook"
    ))
    .map_err(|e| format!("{e:?}"))?;
    let verifier = FixedPointVerifier::new(&leaf).map_err(|e| format!("{e:?}"))?;
    let root = verifier
        .verify_chain_receipt(
            &bytes,
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            5,
            [0, 17, 23, 41],
            [5, 17, 23, 41],
        )
        .map_err(|e| format!("{e:?}"))?;
    let inner = root.zk_proof.to_bytes();
    if !bytes.ends_with(&inner)
        || verifier.encode_receipt(&root).as_deref() != Some(bytes.as_slice())
    {
        return Err("noncanonical encoding".into());
    }
    println!(
        "Accepted experimental counter 0 -> 5, receipt {} B, inner SemVM proof {} B. Child checks still run on the producing host.",
        bytes.len(),
        inner.len()
    );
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
