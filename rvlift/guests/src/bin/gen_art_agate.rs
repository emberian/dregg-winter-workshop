#![cfg_attr(target_os = "zkvm", no_std, no_main)]
// SPDX-License-Identifier: AGPL-3.0-or-later
use rvguests::{art::*, *};
// A piece of the studio by the process Agate (rvguests::art). The private input is the seed's 32 bytes and the settings;
// nothing of it is written. What is written are the five digests of `art::minted`.

fn run() -> usize {
    let mut input = [0u64; SECRET_WORDS];
    if read(&mut input) != SECRET_WORDS { return 1; }
    let Some(digests) = minted(Kind::Agate, &input) else { return 2 };
    for d in &digests { write_digest(d); }
    0
}
entry!(run);
