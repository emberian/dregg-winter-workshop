#![cfg_attr(target_os = "zkvm", no_std, no_main)]
// SPDX-License-Identifier: AGPL-3.0-or-later
use rvguests::{art::*, *};
// A piece of generative art shown whole, its process kept: the private input is the seed's 32 bytes and the
// settings, as for `gen_art_bloom`, and what is written is the picture itself, the 336 words of `rvguests::art`'s canvas
// (32 colours, then a quarter of 128 x 128 pixels as five planes; the rest is its mirror image). So the public words of a proof are the picture's bytes, and
// `RvLift.Arx.registered_received` is of the picture with no hash between: on some seed and settings this program halts
// with code 0 having written exactly these pixels.

fn run() -> usize {
    let mut input = [0u64; SECRET_WORDS];
    if read(&mut input) != SECRET_WORDS { return 1; }
    let [a, b, c, d, settings] = input;
    if settings & SETTINGS_ZERO != 0 { return 2; }
    let p = piece(Kind::Bloom, &Secret { seed: [a, b, c, d], settings });
    write_digest_tail(&p.canvas, 8 * CANVAS_WORDS);
    0
}
entry!(run);
