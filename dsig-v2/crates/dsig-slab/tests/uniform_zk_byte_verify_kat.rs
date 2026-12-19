//! Cross-implementation Rust <-> Lean KAT for the executable byte-level hiding `ZKU1` verifier
//! (`Dsig.Spine.UniformZkByteVerify` / `Dsig.Spine.UniformZkByteVerifyKat`).
//!
//! Builds the exact 32-row `SLBC` v2 circuit matching Lean's `kat32Circuit`, emits real hiding
//! `ZKU1` `SlabCircuitProof` wire bytes (`SLP1` + `ZKU1` `UniformPlan`) under both
//! `Everyday80` (its own hiding rows at the default destination, 32-byte digests) and
//! `Standard128` (`Qrom128`, 48-byte digests), verifies honest
//! acceptance and 1-bit corruption rejections in Rust, and checks (or with
//! `DSIG_WRITE_UNIFORM_ZK_KAT=1` writes) `lean/Dsig/Spine/UniformZkByteVerifyKatData.lean`.
//! `DSIG_WRITE_UNIFORM_ZK_KAT=<path>` writes the vectors to `<path>` instead and checks nothing
//! (a binary built elsewhere, such as an integrator build on hbox, writes into its own directory).

use dsig_binfield::pcs::uniform::UniformPlan;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use std::fmt::Write as _;

const OUT: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../lean/Dsig/Spine/UniformZkByteVerifyKatData.lean"
);

fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_lin(buf: &mut Vec<u8>, c: u64, terms: &[(u32, u8, u8)]) {
    push_u64(buf, c);
    push_u32(buf, terms.len() as u32);
    for &(idx, tag, amt) in terms {
        push_u32(buf, idx);
        buf.push(tag);
        buf.push(amt);
    }
}

/// Exact `SLBC` v2 encoding of Lean's `kat32Circuit` (64 words, 16-instance `UniformRowBlock` +
/// 16 flat `andRows` = 32 AND rows, `pubIoWords = [0, 1, 63]`).
fn build_kat32_slbc() -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(b"SLBC");
    push_u32(&mut buf, 2); // v2
    push_u32(&mut buf, 64); // numWords
    push_u32(&mut buf, 3); // pubIoWords.len
    push_u32(&mut buf, 16); // flat andRows.len
    push_u32(&mut buf, 0); // mulRows.len
    push_u32(&mut buf, 0); // shoutTables.len
    push_u32(&mut buf, 0); // shoutReads.len
    push_u32(&mut buf, 1); // blocks.len
    // pubIoWords = [0, 1, 63]
    for &w in &[0u32, 1, 63] {
        push_u32(&mut buf, w);
    }
    // 16 flat AND rows: (rotr64(w[32+i], 7) & w[16+i]) ^ (w[48+i] ^ (0xA5A5_0000_0000_0000 ^ i)) = 0
    for i in 0u32..16 {
        push_lin(&mut buf, 0, &[(32 + i, 5, 7)]); // rotr64 7
        push_lin(&mut buf, 0, &[(16 + i, 0, 0)]); // id
        push_lin(&mut buf, 0xA5A5_0000_0000_0000u64 ^ (i as u64), &[(48 + i, 0, 0)]);
    }
    // 1 UniformRowBlock: count=16, idxBase=1, refs=[affine 0 1, affine 1 1, affine 32 1, index]
    push_u32(&mut buf, 16); // count
    push_u32(&mut buf, 1); // idxBase
    push_u32(&mut buf, 4); // n_refs
    push_u32(&mut buf, 1); // n_and
    push_u32(&mut buf, 0); // n_reads
    // refs
    buf.push(0);
    push_u32(&mut buf, 0);
    push_u32(&mut buf, 1);
    buf.push(0);
    push_u32(&mut buf, 1);
    push_u32(&mut buf, 1);
    buf.push(0);
    push_u32(&mut buf, 32);
    push_u32(&mut buf, 1);
    buf.push(1); // index
    // template AND row: (code0 & code1) ^ (code2 ^ code3) = 0
    push_lin(&mut buf, 0, &[(0, 0, 0)]);
    push_lin(&mut buf, 0, &[(1, 0, 0)]);
    push_lin(&mut buf, 0, &[(2, 0, 0), (3, 0, 0)]);
    buf
}

fn build_kat32_witness() -> ([u64; 3], Vec<u64>) {
    let mut w = vec![0u64; 64];
    for (k, slot) in w.iter_mut().take(32).enumerate() {
        *slot = ((k as u64) + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    for r in 0..16 {
        w[32 + r] = (w[r] & w[r + 1]) ^ ((1 + r) as u64);
    }
    for i in 0..16 {
        w[48 + i] = (w[32 + i].rotate_right(7) & w[16 + i]) ^ (0xA5A5_0000_0000_0000u64 ^ (i as u64));
    }
    let pub_io = [w[0], w[1], w[63]];
    (pub_io, w)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn find_first_diff(a: &[u8], b: &[u8]) -> (usize, u8) {
    assert_eq!(a.len(), b.len());
    for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
        if x != y {
            return (i, x ^ y);
        }
    }
    panic!("tamper produced identical bytes");
}

struct ProofKat {
    name: String,
    profile_id: u8,
    wire: Vec<u8>,
    off_zku1_magic: usize,
    off_outer_sc: usize,
    off_inner_sc: usize,
    off_wiring_sc: usize,
    off_batch_sc: usize,
    off_pcs_fiber: usize,
}

fn make_case(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    name: &str,
    profile: BinZkProfile,
    seed: u8,
) -> ProofKat {
    let mut rng = XofRng::from_seed([seed; 32]);
    let proof = prove_slab_circuit(circuit, pub_io, witness, b"", profile, dsig_binfield::Destination::Chain, &mut rng)
        .expect("honest prove");
    let wire = proof.to_wire_bytes();
    let decoded = SlabCircuitProof::from_wire_bytes(&wire).expect("canonical decode");
    assert_eq!(decoded, proof);
    verify_slab_circuit(circuit, pub_io, b"", profile, dsig_binfield::Destination::Chain, &decoded)
        .expect("honest verify");

    // 1. PubIo 1-bit flip must fail in Rust.
    let mut bad_pub = pub_io.to_vec();
    bad_pub[0] ^= 1;
    assert!(verify_slab_circuit(circuit, &bad_pub, b"", profile, dsig_binfield::Destination::Chain, &decoded).is_err());

    // 2. ZKU1 magic offset (locate `b"ZKU1\0\0\0\0"`).
    let off_zku1_magic = wire
        .windows(8)
        .position(|w| w == b"ZKU1\0\0\0\0")
        .expect("ZKU1 magic present");
    let mut bad_magic = wire.clone();
    bad_magic[off_zku1_magic] ^= 1;
    assert!(SlabCircuitProof::from_wire_bytes(&bad_magic).is_err());

    // 3. Outer degree-3 sumcheck coefficient 1-bit flip (`SLP1` [8] + `inner_len` [8] + `cnt` [8] + `width` [8] = 32).
    let off_outer_sc = 32usize;
    let mut b_outer = wire.clone();
    b_outer[off_outer_sc] ^= 1;
    let p_outer = SlabCircuitProof::from_wire_bytes(&b_outer).expect("tampered outer decodes");
    assert_ne!(p_outer.and_proof.inner().outer[0][0], proof.and_proof.inner().outer[0][0]);
    assert!(verify_slab_circuit(circuit, pub_io, b"", profile, dsig_binfield::Destination::Chain, &p_outer).is_err());

    // 4. Inner degree-2 sumcheck coefficient 1-bit flip.
    let outer_rounds = proof.and_proof.inner().outer.len();
    let off_inner_sc = 32 + outer_rounds * 3 * 40 + 3 * 40 + 8;
    let mut b_inner = wire.clone();
    b_inner[off_inner_sc] ^= 1;
    let p_inner = SlabCircuitProof::from_wire_bytes(&b_inner).expect("tampered inner decodes");
    assert_ne!(p_inner.and_proof.inner().inner[0][0], proof.and_proof.inner().inner[0][0]);
    assert!(verify_slab_circuit(circuit, pub_io, b"", profile, dsig_binfield::Destination::Chain, &p_inner).is_err());

    // 5. Wiring sumcheck coefficient 1-bit flip, at the one place the wire holds the first
    // round's first coefficient.
    let wir_coeff: Vec<u8> = proof.wiring_proof.inner().parts[0].rounds[0][0]
        .0
        .iter()
        .flat_map(|limb| limb.0.to_le_bytes())
        .collect();
    let mut found = wire.windows(wir_coeff.len()).enumerate().filter(|(_, w)| *w == wir_coeff.as_slice()).map(|(i, _)| i);
    let off_wiring_sc = found.next().expect("the wiring coefficient is on the wire");
    assert!(found.next().is_none(), "the wiring coefficient's bytes occur once");
    let mut b_wir = wire.clone();
    b_wir[off_wiring_sc] ^= 1;
    let p_wir = SlabCircuitProof::from_wire_bytes(&b_wir).expect("tampered wiring decodes");
    assert_ne!(p_wir.wiring_proof.inner().parts[0].rounds[0][0], proof.wiring_proof.inner().parts[0].rounds[0][0]);
    assert!(verify_slab_circuit(circuit, pub_io, b"", profile, dsig_binfield::Destination::Chain, &p_wir).is_err());

    // 6. ClaimBatch degree-2 sumcheck coefficient 1-bit flip (`ZKU1` [8] + `profile` [8] + `root` [48] + `rounds` [8]).
    let off_batch_sc = off_zku1_magic + 72;
    let mut b_batch = wire.clone();
    b_batch[off_batch_sc] ^= 1;
    let p_batch = SlabCircuitProof::from_wire_bytes(&b_batch).expect("tampered batch decodes");
    assert_ne!(p_batch.opening, proof.opening);
    assert!(verify_slab_circuit(circuit, pub_io, b"", profile, dsig_binfield::Destination::Chain, &p_batch).is_err());

    // 7. BinPcs stage-0 base query fiber 1-bit flip.
    let mut p_fiber = proof.clone();
    match &mut p_fiber.opening {
        dsig_slab::zk::ZkSlabOpening::Uniform(o) => {
            o.pcs.openings[0].base_fibers[0] ^= dsig_binfield::GF2_64(1);
        }
    }
    let (off_pcs_fiber, mask) = find_first_diff(&wire, &p_fiber.to_wire_bytes());
    assert_eq!(mask, 1);
    assert!(verify_slab_circuit(circuit, pub_io, b"", profile, dsig_binfield::Destination::Chain, &p_fiber).is_err());

    ProofKat {
        name: name.to_string(),
        profile_id: profile.id(),
        wire,
        off_zku1_magic,
        off_outer_sc,
        off_inner_sc,
        off_wiring_sc,
        off_batch_sc,
        off_pcs_fiber,
    }
}

fn render_lean_data(slbc: &[u8], pub_io: &[u64], cases: &[ProofKat]) -> String {
    let mut out = String::new();
    out.push_str("/-\n# `Dsig.Spine.UniformZkByteVerifyKatData` — real Rust hiding `ZKU1` proof vectors\n\n");
    out.push_str("Written by `crates/dsig-slab/tests/uniform_zk_byte_verify_kat.rs` (`DSIG_WRITE_UNIFORM_ZK_KAT=1`);\n");
    out.push_str("do not edit by hand.\n-/\n");
    out.push_str("namespace Dsig.Spine.UniformZkByteVerifyKat\n\n");
    writeln!(out, "def kat32SlbcHex : String := \"{}\"\n", hex(slbc)).unwrap();
    write!(out, "def kat32PubIoWords : Array UInt64 := #[").unwrap();
    for (i, w) in pub_io.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        write!(out, "{w}").unwrap();
    }
    out.push_str("]\n\n");
    out.push_str("structure Zku1KatCase where\n");
    out.push_str("  name : String\n");
    out.push_str("  profileId : Nat\n");
    out.push_str("  proofHex : String\n");
    out.push_str("  offZku1Magic : Nat\n");
    out.push_str("  offOuterSc : Nat\n");
    out.push_str("  offInnerSc : Nat\n");
    out.push_str("  offWiringSc : Nat\n");
    out.push_str("  offBatchSc : Nat\n");
    out.push_str("  offPcsFiber : Nat\n\n");
    for c in cases {
        writeln!(out, "def katCase_{} : Zku1KatCase where", c.name).unwrap();
        writeln!(out, "  name := \"{}\"", c.name).unwrap();
        writeln!(out, "  profileId := {}", c.profile_id).unwrap();
        writeln!(out, "  proofHex := \"{}\"", hex(&c.wire)).unwrap();
        writeln!(out, "  offZku1Magic := {}", c.off_zku1_magic).unwrap();
        writeln!(out, "  offOuterSc := {}", c.off_outer_sc).unwrap();
        writeln!(out, "  offInnerSc := {}", c.off_inner_sc).unwrap();
        writeln!(out, "  offWiringSc := {}", c.off_wiring_sc).unwrap();
        writeln!(out, "  offBatchSc := {}", c.off_batch_sc).unwrap();
        writeln!(out, "  offPcsFiber := {}\n", c.off_pcs_fiber).unwrap();
    }
    out.push_str("def allZku1KatCases : List Zku1KatCase := [");
    for (i, c) in cases.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        write!(out, "katCase_{}", c.name).unwrap();
    }
    out.push_str("]\n\nend Dsig.Spine.UniformZkByteVerifyKat\n");
    out
}

#[test]
fn uniform_zk_byte_verify_kat_file_is_current() {
    for (bv, target) in [
        (18usize, BinTarget::Classical128),
        (19, BinTarget::Classical128),
        (19, BinTarget::Qrom128),
        (19, BinTarget::Qrom148),
        (20, BinTarget::Qrom148),
    ] {
        let p = UniformPlan::for_slab_128(bv, target).expect("for_slab_128");
        eprintln!(
            "[micro-shape] bv={} target={:?} rate={} folds={:?} final={} pow={} q={} pad_bits={} theta={} m={} D={}",
            p.params.bit_vars,
            p.params.target,
            p.params.log_inv_rate,
            p.params.fold_schedule,
            p.params.final_vars,
            p.params.pow_bits,
            p.params.queries,
            p.pad_bits,
            p.params.agreement,
            p.params.mca_m,
            p.params.mca_d,
        );
    }

    let slbc = build_kat32_slbc();
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("load kat32 slbc");
    let (pub_io, witness) = build_kat32_witness();
    circuit.check_witness(&pub_io, &witness).expect("kat32 witness sat");

    let e80 = make_case(&circuit, &pub_io, &witness, "e80", BinZkProfile::Everyday80, 0x5A);
    let s128 = make_case(&circuit, &pub_io, &witness, "s128", BinZkProfile::Standard128, 0x6B);
    eprintln!(
        "[zku1-kat] e80={} B (zku1@{}), s128={} B (zku1@{})",
        e80.wire.len(),
        e80.off_zku1_magic,
        s128.wire.len(),
        s128.off_zku1_magic,
    );

    let want = render_lean_data(&slbc, &pub_io, &[e80, s128]);
    match std::env::var("DSIG_WRITE_UNIFORM_ZK_KAT").as_deref() {
        Ok("1") => std::fs::write(OUT, &want).expect("write UniformZkByteVerifyKatData.lean"),
        Ok(path) => return std::fs::write(path, &want).expect("write the KAT vectors"),
        Err(_) => {}
    }
    let have = std::fs::read_to_string(OUT)
        .expect("UniformZkByteVerifyKatData.lean exists (DSIG_WRITE_UNIFORM_ZK_KAT=1 writes it)");
    assert!(
        have == want,
        "UniformZkByteVerifyKatData.lean is stale: rerun with DSIG_WRITE_UNIFORM_ZK_KAT=1"
    );
}
