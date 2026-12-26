// SPDX-License-Identifier: AGPL-3.0-or-later
//! Size and times of a guardian recovery proof, printed for the naming paper. Ignored: ask by name, with `--nocapture`.

mod common;

use std::time::Instant;

use common::{Authorities, Device, charter};
use wallet_authority::{Gate, Keys, anonymous_recovery::{Enrollment, GuardianBook, Pqtr16Proof}};

fn timed<T>(name: &str, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let out = f();
    println!("COST {name} = {:.3} ms", t.elapsed().as_secs_f64() * 1e3);
    out
}

/// Two of three guardians answer; the tree pads the three to eight schedules.
#[test]
#[ignore = "prints the paper's costs"]
fn recovery_proof() {
    let threads = std::thread::available_parallelism().map_or(0, |n| n.get());
    let rayon = std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "unset".into());
    println!("COST threads: available {threads}, RAYON_NUM_THREADS {rayon}, debug assertions {}", cfg!(debug_assertions));
    let clocks = [1, 2].map(Authorities::clock);
    let witnesses = [50, 51, 52].map(Device::new);
    let mut charter = charter(&witnesses.each_ref(), &clocks.each_ref(), &[]);
    let enrollment = Enrollment::new(&charter, &Gate::threshold(2, 3).unwrap()).unwrap();
    // A guardian is sent the wallet's home and one digest, commits under that home and releases by it.
    let invitation = enrollment.invitation();
    let mut guardians: [GuardianBook; 8] = std::array::from_fn(|i| {
        GuardianBook::new(pqtr_sched::Master::from_secret([11 + i as u8; 32].into()), 11 + i as u32)
    });
    let commitments: [_; 8] = std::array::from_fn(|i| guardians[i].enroll(&invitation).unwrap());
    let tree = enrollment.finish(&mut charter, commitments).unwrap();
    let request = 1;
    let releases = [0u8, 2].map(|i| (i, guardians[usize::from(i)].release(&invitation.home, request).unwrap()));
    println!("COST recovery.one_guardian_release = {} bytes", releases[0].1.encode().unwrap().len());
    // The proof is for the new devices of the request it opens.
    let keys = Keys::thresholds(vec![Device::new(60).authority()], [1; 3]).unwrap();
    let prove = || Pqtr16Proof::prove(&charter, 0, request, &keys, &tree, &releases).unwrap();
    timed("recovery.prove_first_with_circuit_load", prove);
    let proof = timed("recovery.prove", prove);
    timed("recovery.verify", || proof.verify(&charter, 0, request, &keys).unwrap());
    timed("recovery.verify_again", || proof.verify(&charter, 0, request, &keys).unwrap());
    println!("COST recovery.proof = {} bytes", proof.proof.len());
}
