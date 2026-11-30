//! panzk's XOR-AND SHA-256 compression circuit as a BQS: the statement "some block compresses,
//! from the IV, to this state" holds for the honest block and nothing nearby.
use panzk_xorand::{sha256, sha256_inputs};
use witness_enc::sha256::IV;
use witness_enc::xorand::{build, Statement};

fn compress(block: &[u8; 64]) -> [u32; 8] {
    let mut st = IV;
    sha2::compress256(&mut st, &[*block].map(Into::into));
    st
}

fn statement(target: &[u32; 8]) -> Statement<'static> {
    let c = sha256();
    let mut inputs = vec![None; c.inputs()];
    for (i, word) in IV.iter().enumerate() {
        for j in 0..32 {
            inputs[32 * i + j] = Some((word >> j) & 1 == 1);
        }
    }
    // The circuit's outputs are the compression's eight words, bit j of word i at 32 i + j.
    assert_eq!(c.outputs().len(), 256);
    let outputs = (0..256).map(|k| Some((target[k / 32] >> (k % 32)) & 1 == 1)).collect();
    Statement { circuit: c, inputs, outputs }
}

fn block(seed: u8) -> [u8; 64] {
    std::array::from_fn(|i| (i as u8).wrapping_mul(31).wrapping_add(seed))
}

fn witness(b: &[u8; 64]) -> Vec<bool> {
    sha256_inputs(&IV, b)[256..].to_vec()
}

#[test]
fn honest_block_satisfies_and_agrees_with_sha2() {
    for seed in [0u8, 77, 200] {
        let b = block(seed);
        let target = compress(&b);
        let (s, w) = build(&statement(&target), Some(&witness(&b))).unwrap();
        s.validate().unwrap();
        s.check(&w.unwrap()).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
    }
}

#[test]
fn honest_block_is_refused_under_a_flipped_output_bit() {
    let b = block(3);
    let mut target = compress(&b);
    target[5] ^= 1 << 17;
    let (s, w) = build(&statement(&target), Some(&witness(&b))).unwrap();
    assert!(s.check(&w.unwrap()).is_err());
}

#[test]
fn every_single_unknown_flip_breaks_a_constraint() {
    let b = block(9);
    let (s, w) = build(&statement(&compress(&b)), Some(&witness(&b))).unwrap();
    eprintln!("panzk SHA-256 compression as BQS: N = {}, n_c = {}, F_max = {}", s.unknowns, s.constraints.len(), s.fmax());
    assert_eq!(s.free_single_flips(&w.unwrap()).unwrap(), Vec::<usize>::new());
}

/// The Rust translation is the Lean definition `WitnessEnc.toBqs`, whose soundness
/// `toBqs_sound` proves: run the Lean emitter (`lean/Emit.lean`, built with `lake build
/// witnessenc-emit`) on panzk's SHA-256 artifact and compare every constraint.
#[test]
#[ignore = "needs WE_LEAN_EMIT, the path of the built witnessenc-emit executable"]
fn agrees_with_the_lean_translation() {
    use ark_ff::{BigInteger, PrimeField};
    let exe = std::env::var("WE_LEAN_EMIT").expect("set WE_LEAN_EMIT to the witnessenc-emit executable");
    let dir = std::env::temp_dir().join(format!("we-xorand-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let art = dir.join("sha256.xorand");
    std::fs::write(&art, panzk_xorand::SHA256).unwrap();
    let target = compress(&block(9));
    let mut cmd = std::process::Command::new(exe);
    cmd.arg(&art);
    for w in IV.iter().chain(target.iter()) {
        cmd.arg(w.to_string());
    }
    let out = cmd.output().unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(out.status.success(), "emitter failed: {}", String::from_utf8_lossy(&out.stderr));
    let lean = String::from_utf8(out.stdout).unwrap();
    let (s, _) = build(&statement(&target), None).unwrap();
    let form = |f: &witness_enc::bqs::Form| {
        if f.is_empty() {
            "-".to_string()
        } else {
            f.iter()
                .map(|(i, c)| format!("{i}:{}", num_bigint::BigUint::from_bytes_le(&c.into_bigint().to_bytes_le())))
                .collect::<Vec<_>>()
                .join(" ")
        }
    };
    let mut rust = vec![format!("unknowns {} constraints {}", s.unknowns, s.constraints.len())];
    for c in &s.constraints {
        let prods: Vec<String> = c.products.iter().map(|(a, b)| format!("{} ; {}", form(a), form(b))).collect();
        rust.push(format!("{} = {}", prods.join(" | "), form(&c.c)));
    }
    let lean: Vec<&str> = lean.lines().collect();
    assert_eq!(lean[0], rust[0], "sizes differ");
    for (k, (l, r)) in lean.iter().zip(&rust).enumerate() {
        assert_eq!(*l, r.as_str(), "line {k} differs");
    }
    assert_eq!(lean.len(), rust.len());
    eprintln!("Rust and Lean agree on all {} constraints", s.constraints.len());
}
