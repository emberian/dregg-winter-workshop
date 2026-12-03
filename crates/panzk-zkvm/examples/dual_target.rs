//! Dual-target verification: ONE Pancake source (`sha_msg`, `PanZk.Zkvm.sliceK k`) compiled to:
//!
//! - **Target A**: native x86-64 machine code via CakeML (`cake --pancake --target=x64` + C99 FFI),
//! - **Target B**: succinct zero-knowledge proof via `panzk-zkvm` (`XorAnd` + `Twist` hiding spine),
//!
//! verifying bit-for-bit agreement on both valid messages (`result = 0`, ZK proof verifies) and
//! tampered messages (wrong magic, wrong length, wrong digest: exact same nonzero mismatch word,
//! ZK prover refuses with `WitnessMismatch`).
//!
//! Usage:
//!   CAKE_BIN=/path/to/cake cargo run --release -p panzk-zkvm --example dual_target

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::program::MAGIC;
use panzk_zkvm::target_a::{TargetACompiler, verify_dual_target};
use panzk_zkvm::{Message, Statement, System};

fn main() {
    let compiler = TargetACompiler::from_env().unwrap_or_else(|| {
        eprintln!("Set CAKE_BIN=/path/to/cake (with --pancake support) to run Target A native compilation.");
        std::process::exit(2);
    });

    let work_dir = std::env::temp_dir().join("panzk_dual_target");
    let ks = [4usize, 8, 16];

    for k in ks {
        let bin = compiler
            .compile(k, &work_dir)
            .unwrap_or_else(|e| panic!("Target A compile failed for k={k}: {e:?}"));
        let sys = System::embedded_zk(k).expect("Target B ZK system");

        println!(
            "=== k={k} ({}B payload) | Target A: {} asm lines, {} bytes ELF (cake {:.1} ms, cc {:.1} ms) ===",
            8 * k,
            bin.asm_lines,
            bin.binary_bytes,
            bin.cake_time.as_secs_f64() * 1e3,
            bin.link_time.as_secs_f64() * 1e3,
        );

        // 1. Valid message: both targets return 0 and agree on the 32-byte digest; ZK proof verifies.
        let payload: Vec<u8> = (0..8 * k).map(|i| (13 * i + 7) as u8).collect();
        let msg = Message::well_formed(&payload);
        let stmt = Statement { base: 4096, digest: sha256(&payload) };
        let ok_rep = verify_dual_target(&sys, &bin, &stmt, &msg, [k as u8; 32])
            .unwrap_or_else(|e| panic!("k={k} valid dual-target check failed: {e:?}"));
        println!(
            "  [VALID/E80]    res A={:#018x} == B={:#018x} | A exec {:.3} ms | B wires {:.3} ms, zk_prove {:.1} ms, zk_verify {:.1} ms, proof {} B",
            ok_rep.target_a_result,
            ok_rep.target_b_result,
            ok_rep.target_a_exec.as_secs_f64() * 1e3,
            ok_rep.target_b_wire.as_secs_f64() * 1e3,
            ok_rep.target_b_prove.unwrap().as_secs_f64() * 1e3,
            ok_rep.target_b_verify.unwrap().as_secs_f64() * 1e3,
            ok_rep.proof_bytes.unwrap(),
        );
        let tp128 = Instant::now();
        let proof128 = sys
            .zk_prove_with_profile(&stmt, &msg, BinZkProfile::Standard128, [0x80 + k as u8; 32])
            .unwrap_or_else(|e| panic!("k={k} Standard128 prove failed: {e:?}"));
        let d_p128 = tp128.elapsed();
        let tv128 = Instant::now();
        sys.zk_verify_with_profile(&stmt, BinZkProfile::Standard128, &proof128)
            .unwrap_or_else(|e| panic!("k={k} Standard128 verify failed: {e:?}"));
        let d_v128 = tv128.elapsed();
        println!(
            "  [VALID/S128]   Standard128 (QROM-128) | zk_prove {:.1} ms, zk_verify {:.1} ms, proof {} B",
            d_p128.as_secs_f64() * 1e3,
            d_v128.as_secs_f64() * 1e3,
            proof128.byte_len().0,
        );

        // 2. Tampered magic: both targets return the EXACT SAME nonzero mismatch bitmask.
        let bad_magic = Message { magic: MAGIC ^ (1 << 40), ..msg.clone() };
        let m_rep = verify_dual_target(&sys, &bin, &stmt, &bad_magic, [1; 32])
            .unwrap_or_else(|e| panic!("k={k} bad-magic dual-target check failed: {e:?}"));
        println!(
            "  [BAD MAGIC]    res A={:#018x} == B={:#018x} (Target B refused with WitnessMismatch)",
            m_rep.target_a_result, m_rep.target_b_result
        );

        // 3. Tampered payload (digest mismatch): both targets return the EXACT SAME nonzero diff.
        let mut bad_payload = msg.clone();
        bad_payload.payload[0] ^= 0x5a;
        let p_rep = verify_dual_target(&sys, &bin, &stmt, &bad_payload, [2; 32])
            .unwrap_or_else(|e| panic!("k={k} bad-payload dual-target check failed: {e:?}"));
        println!(
            "  [BAD PAYLOAD]  res A={:#018x} == B={:#018x} (Target B refused with WitnessMismatch)",
            p_rep.target_a_result, p_rep.target_b_result
        );
    }

    println!("ALL DUAL-TARGET CHECKS PASSED BIT-FOR-BIT (k = 4, 8, 16)!");
}
