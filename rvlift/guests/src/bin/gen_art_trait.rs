#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::{art::*, *};
// One trait of a piece, without the piece: the private input is a trait word and its salt, then which trait and two
// bounds. Written: the traits' commitment (the third digest of a piece's program), the trait's number, and the bounds,
// between which the trait is, both included. The other traits and the picture are not, and where in between is not.

fn run() -> usize {
    let mut input = [0u64; 8];
    if read(&mut input) != 8 { return 1; }
    let [traits, s0, s1, s2, s3, which, least, most] = input;
    if which > 3 || least > 255 || most > 255 { return 2; }
    let value = (traits >> (8 * which)) & 0xff;
    if value < least || value > most { return 3; }
    write_digest(&trait_commit(traits, &[s0, s1, s2, s3]));
    write_digest_tail(&[which | (least << 8) | (most << 16)], 3);
    0
}
entry!(run);
