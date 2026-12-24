#![cfg_attr(target_os = "zkvm", no_std, no_main)]
// SPDX-License-Identifier: AGPL-3.0-or-later
use rvguests::{art::*, *};
// A piece of generative art shown whole, its process kept: the private input is the seed's 32 bytes and the rule
// word, as for `gen_art_nft`, and what is written is the picture itself, the 336 words of `rvguests::art`'s canvas
// (32 colours, then five planes of 64 rows of 64 pixels). So the public words of a proof are the picture's bytes, and
// `RvLift.Arx.registered_received` is of the picture with no hash between: on some seed and rules this program halts
// with code 0 having written exactly these pixels.

fn run() -> usize {
    let mut input = [0u64; SECRET_WORDS];
    if read(&mut input) != SECRET_WORDS { return 1; }
    let [a, b, c, d, rule] = input;
    if rule & RULE_ZERO != 0 { return 2; }
    let p = piece(&Secret { seed: [a, b, c, d], rule });
    write_digest_tail(&p.canvas, 8 * CANVAS_WORDS);
    0
}
entry!(run);
