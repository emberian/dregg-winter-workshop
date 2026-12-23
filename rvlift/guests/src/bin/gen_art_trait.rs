#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::{art::*, *};
// One trait of a piece, without the piece: the private input is a trait word and its salt, then which trait and a
// bound. Written: the traits' commitment (the third digest of gen_art_nft), the trait's number, and the bound, which
// the trait is at least. The trait's value, the other traits and the picture are not.

fn run() -> usize {
    let mut input = [0u64; 7];
    if read(&mut input) != 7 { return 1; }
    let [traits, s0, s1, s2, s3, which, bound] = input;
    if which > 3 || bound > 255 { return 2; }
    let value = (traits >> (8 * which)) & 0xff;
    if value < bound { return 3; }
    write_digest(&trait_commit(traits, &[s0, s1, s2, s3]));
    write_digest_tail(&[which | (bound << 8)], 2);
    0
}
entry!(run);
