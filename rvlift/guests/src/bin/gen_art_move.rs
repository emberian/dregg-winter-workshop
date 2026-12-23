#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::{art::*, *};
// That the prover holds a piece: the private input is the spend key and the guardian root of a payment address of the
// pool, and the piece's blind. Written: the holder's tag, as the collection has it. Who moves the piece where is what
// the proof is bound to beside it.

fn run() -> usize {
    let mut input = [0u64; 12];
    if read(&mut input) != 12 { return 1; }
    let four = |k: usize| [input[k], input[k + 1], input[k + 2], input[k + 3]];
    write_digest(&holder(&owner_root(&four(0), &four(4)), &four(8)));
    0
}
entry!(run);
