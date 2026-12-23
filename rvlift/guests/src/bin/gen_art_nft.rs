#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::{art::*, *};
// A piece of generative art from a secret seed and a secret rule table (rvguests::art). The private input is the
// seed's 32 bytes and the rule word; nothing of it is written. Five digests of 50 bytes are:
//   the picture, the process (the same secret twice gives the same one: a collection takes it once),
//   the traits, the picture encrypted under its content key, and that key.
// Whoever has the picture checks it against the first; a holder given the key by its commitment decrypts the fourth
// and knows it is the picture this program made. The run's control path is one for every secret.

fn run() -> usize {
    let mut input = [0u64; SECRET_WORDS];
    if read(&mut input) != SECRET_WORDS { return 1; }
    let [a, b, c, d, rule] = input;
    // one process, one rule word
    if rule & RULE_ZERO != 0 { return 2; }
    let mut p = piece(&Secret { seed: [a, b, c, d], rule });
    write_digest(&art_commit(&p.canvas));
    write_digest(&p.unique);
    write_digest(&trait_commit(p.traits, &p.trait_salt));
    cipher(&p.content_key, &mut p.canvas);
    write_digest(&cipher_commit(&p.canvas));
    write_digest(&key_commit(&p.content_key));
    0
}
entry!(run);
