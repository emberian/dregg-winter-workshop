// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sizes and times of a detection flag, printed for the naming paper. Ignored: ask by name, with `--nocapture`.

use std::{hint::black_box, time::Instant};

use dsig_realcrypto::pq_multikey_fmd::{FmdTag, MultiKeyFmdSecret, SHIELDED_PAY_GAMMAS};
use rand::{SeedableRng, rngs::StdRng};

#[test]
#[ignore = "prints the paper's costs"]
fn detection_flag() {
    const N: usize = 1_000;
    println!("COST threads: 1, debug assertions {}", cfg!(debug_assertions));
    let mut rng = StdRng::from_seed([24; 32]);
    let secret = MultiKeyFmdSecret::from_rng(&mut rng, &SHIELDED_PAY_GAMMAS).unwrap();
    let public = secret.public_key();
    let keys = secret.detection_keys();
    let payment = [7; 32];
    let t = Instant::now();
    let flags: Vec<_> = (0..N).map(|_| FmdTag::flag_for(&public, &payment, &mut rng)).collect();
    println!("COST detection.make_flag = {:.3} us, mean of {N}", t.elapsed().as_secs_f64() * 1e6 / N as f64);
    let t = Instant::now();
    let hits = flags.iter().filter(|f| black_box(keys[0].test_for(f, &payment))).count();
    println!("COST detection.test_one_server = {:.3} us, mean of {N}", t.elapsed().as_secs_f64() * 1e6 / N as f64);
    assert_eq!(hits, N);
    println!("COST detection.flag = {} bytes", flags[0].to_bytes().len());
    println!("COST detection.public_key = {} bytes", public.to_bytes().len());
    println!("COST detection.server_key = {} bytes", keys[0].to_bytes().len());
}
