// SPDX-License-Identifier: AGPL-3.0-or-later
//! A fixed-seed full custody room for LastProof measurements. `record DIR`
//! writes a fresh opening and the shape for ssq-lastproof-emit. `gkr FILE`
//! measures only the permutation reduction, using the full boundary tables
//! exported by dsig-lastproof's native example to discharge its claims.

use std::path::Path;
use panzk_zkvm::solana_squared::step::{closed::custody_room::ROOM, last_wire::LastOpening};

fn record(dir: &Path) {
    let custody = ROOM.full().unwrap();
    let frame = custody.statement().to_words();
    let (p, _) = custody.prove_last_wire(LastOpening::ROOM, &ROOM.counts().unwrap(), [0; 32]).unwrap();
    p.verify().unwrap();
    let streams = p.streams().unwrap();
    println!("verified custody, streams {:?}, {} permutations", streams.each_ref().map(Vec::len), p.permutations().unwrap().total());
    let mut bytes = vec![];
    for stream in streams {
        bytes.extend((stream.len() as u32).to_le_bytes());
        bytes.extend(stream.into_iter().flat_map(u64::to_le_bytes));
    }
    std::fs::create_dir(dir).unwrap();
    for (name, content) in p.files().unwrap() {
        std::fs::write(dir.join(name), content).unwrap();
    }
    std::fs::write(dir.join("streams.bin"), bytes).unwrap();
    std::fs::write(dir.join("frame.bin"), frame.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>()).unwrap();
}

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode, path] if mode == "record" => record(Path::new(path)),
        [mode, path] if mode == "gkr" => {
            let data = std::fs::read(path).unwrap();
            // One post-absorb state followed by its output, 25 LE words each.
            assert!(!data.is_empty() && data.len() % 400 == 0);
            let pairs = data.chunks_exact(400).map(|b| {
                std::array::from_fn(|s| std::array::from_fn(|i| {
                    let off = 200 * s + 8 * i;
                    u64::from_le_bytes(b[off..off + 8].try_into().unwrap())
                }))
            }).collect();
            gkr(pairs);
        }
        _ => panic!("lastproof_custody record DIR | gkr BOUNDARIES"),
    }
}

fn gkr(batch: Vec<[[u64; 25]; 2]>) {
    use dsig_binfield::{BinExt192, BinTranscript, poly::mle_eval_bits};
    use dsig_keccak_gkr::{Boundary, Variant, boundary_words, prove_in, verify_in};
    use sha2::{Digest, Sha256};
    use std::time::Instant;

    let n = batch.len().next_power_of_two();
    let mut inputs: Vec<_> = batch.iter().map(|pair| pair[0]).collect();
    let mut outputs: Vec<_> = batch.iter().map(|pair| pair[1]).collect();
    inputs.resize(n, [0; 25]);
    let mut pad = [0; 25];
    for rc in dsig_field::keccak::RC12 {
        dsig_field::keccak::round(&mut pad, rc);
    }
    outputs.resize(n, pad);
    let ins = boundary_words(&inputs);
    let outs = boundary_words(&outputs);
    let mut hash = Sha256::new();
    for w in ins.iter().chain(&outs) {
        hash.update(w.to_le_bytes());
    }
    let statement = hash.finalize();
    let tr = || BinTranscript::new(b"LPROWS04-GKR-profile");
    let kind = Variant::TurboShake12;
    let start = Instant::now();
    let (states, proof) = prove_in::<BinExt192>(kind, &statement, &inputs, &mut tr());
    let prover = start.elapsed();
    assert_eq!(states.outputs, outputs);
    let start = Instant::now();
    let claims = verify_in(kind, n, &statement, &proof, &mut tr()).unwrap();
    let verify = start.elapsed();
    let start = Instant::now();
    assert_eq!(claims.len(), 2);
    for claim in claims {
        let table = match claim.table {
            Boundary::Input => &ins,
            Boundary::Output => &outs,
            Boundary::Midpoint => unreachable!(),
        };
        assert_eq!(mle_eval_bits(table, &claim.point), claim.value);
    }
    println!("Keccak GKR {} padded to {n}, {} B, prove {prover:?}, verify {verify:?}, two direct MLEs {:?} (no PCS)",
        batch.len(), proof.to_bytes().len(), start.elapsed());
}
