//! A public statement sent with its witness, checked by the Lean definition of satisfaction.
//!
//! For a public statement a proof buys succinctness only: its receiver could run the circuit
//! itself. A small circuit's witness is smaller than any proof of it (the blinded-port buyer leg:
//! 337 words, 2,696 bytes, against 21,232 bytes for its transparent `Everyday80` proof) and is
//! checked in microseconds. [`SlabWitnessProof`] is that witness; [`verify_slab_witness`] runs
//! `Dsig.Verifier.SlbcCheckC.check`, compiled to C from `dsig-v2/lean/Dsig/Verifier/SlbcCheckC.lean`
//! and linked by `build.rs`, on the circuit's `SLBC` bytes, the public words and the witness.
//! `Dsig.Verifier.SlbcCheckCSound.check_iff_sat4` proves that on the bytes of a circuit `c` with
//! sum rows `sums` (`encodeSlbc4 c sums`: `SLBC` v4 when there are sum rows, v1 or v2 otherwise;
//! public words, AND and multiplication rows, lookup tables and reads, uniform row blocks with
//! template reads; every count and index within the format, every witness-slice table inside the
//! witness) the check accepts exactly when `SlabCircuit.Sat c pub_io w` holds and every sum row
//! holds modulo `2^320 - 1` (`SumRow.Sat 320`), `w` the witness read as zero past its end. Nothing else is trusted: no transcript, no hash, no
//! soundness error. The check reads a word past the witness as zero, as `Sat` does.
//! That `slbc` are the circuit's own bytes, the pinned ones its Lean emitter wrote, is the caller's to ensure.
//!
//! A witness proof binds no transcript context: it shows that the public words have a
//! satisfying witness, which anyone holding that witness can show again. It hides nothing.
//!
//! [`SlabPublicProof`] chooses between the witness and a transparent proof
//! ([`crate::slab_circuit::prove_slab_circuit_transparent`]) by size, the same rule on both
//! sides ([`witness_is_smaller`]): the witness when the check covers the circuit and the witness's
//! bytes are at most a lower bound on the transparent proof's (its opening's lane evaluations,
//! final polynomial, rounds and expected stage-0 fibers and Merkle siblings, no coprocessor
//! message counted).

use dsig_binfield::accounting::{expected_distinct, expected_siblings};
use dsig_binfield::pcs::BinPcsParams;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::BinTarget;
use dsig_field::rng::XofRng;

use crate::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitTransparentProof, prove_slab_circuit_transparent,
    verify_slab_circuit_transparent,
};

unsafe extern "C" {
    fn sc_check(cx: u64, len: u64, npub: u64) -> u64;
    fn sc_check_slcl(cx: u64, len: u64, npub: u64) -> u64;
}

/// What the compiled check reads, behind the address it carries.
struct Reads<'a> {
    slbc: &'a [u8],
    witness: &'a [u64],
    pub_io: &'a [u64],
}

/// # Safety
/// `cx` is the address [`lean_check`] passed for the duration of its call into the compiled code.
unsafe fn reads<'b>(cx: u64) -> &'b Reads<'b> {
    unsafe { &*(cx as usize as *const Reads<'b>) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sc_byte(cx: u64, p: u64) -> u64 {
    let r = unsafe { reads(cx) };
    usize::try_from(p).ok().and_then(|p| r.slbc.get(p)).map_or(0, |&b| u64::from(b))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sc_wit(cx: u64, i: u64) -> u64 {
    let r = unsafe { reads(cx) };
    usize::try_from(i).ok().and_then(|i| r.witness.get(i)).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sc_pub(cx: u64, k: u64) -> u64 {
    let r = unsafe { reads(cx) };
    usize::try_from(k).ok().and_then(|k| r.pub_io.get(k)).copied().unwrap_or(0)
}

/// Whether the compiled check decides circuits of this header: `SLBC` v1, v2 (uniform row
/// blocks) or v4 (sum rows). The check refuses any other header (`SLCL` calls).
pub fn lean_checkable(slbc: &[u8]) -> bool {
    slbc.starts_with(b"SLBC") && matches!(slbc.get(4..8), Some([1 | 2 | 4, 0, 0, 0]))
}

/// The compiled Lean check (`Dsig.Verifier.SlbcCheckC.check`) on the circuit's bytes, its public
/// words and a witness: `true` exactly when the circuit is satisfied (`check_iff_sat`, for the
/// circuits [`lean_checkable`] admits; `false` for any other).
pub fn lean_check(slbc: &[u8], pub_io: &[u64], witness: &[u64]) -> bool {
    if pub_io.len() >= 1 << 32 {
        return false;
    }
    let r = Reads { slbc, witness, pub_io };
    let cx = &r as *const Reads<'_> as usize as u64;
    // SAFETY: the compiled code reaches `r` only through `sc_byte`, `sc_wit` and `sc_pub`, each
    // given `cx`, for the duration of this call.
    unsafe { sc_check(cx, slbc.len() as u64, pub_io.len() as u64) == 1 }
}

/// The compiled Lean check of an `SLCL` call circuit (`Dsig.Verifier.SlbcCheckC.checkSlcl`) on its
/// bytes, its public words and a witness: `true` exactly when the circuit is satisfied
/// (`Dsig.Verifier.SlbcCheckCSound.checkSlcl_iff`, for a base circuit within the format and call
/// blocks of the `keccak-f1600` coprocessor); `false` for any other, `arx` blocks included.
pub fn lean_check_slcl(slcl: &[u8], pub_io: &[u64], witness: &[u64]) -> bool {
    if pub_io.len() >= 1 << 32 {
        return false;
    }
    let r = Reads { slbc: slcl, witness, pub_io };
    let cx = &r as *const Reads<'_> as usize as u64;
    // SAFETY: as in `lean_check`.
    unsafe { sc_check_slcl(cx, slcl.len() as u64, pub_io.len() as u64) == 1 }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessProofError {
    /// The compiled check does not cover this circuit ([`lean_checkable`]).
    NotCheckable,
    /// The witness does not satisfy the circuit for these public words.
    Refused,
    /// The proof's kind is not the one [`witness_is_smaller`] chooses.
    Kind,
    Circuit(SlabCircuitError),
}

/// A public statement's proof that is its witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabWitnessProof {
    pub witness: Vec<u64>,
}

impl SlabWitnessProof {
    const WIRE_TAG: &'static [u8; 4] = b"SLW1";

    pub fn byte_len(&self) -> usize {
        COUNT_BYTES + COUNT_BYTES + 8 * self.witness.len()
    }

    /// `SLW1`, the word count, the words.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(Self::WIRE_TAG);
        w.count(self.witness.len());
        self.witness.iter().for_each(|&x| w.word(x));
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        let n = r.count_within(usize::MAX, 8)?;
        let witness = (0..n).map(|_| r.word()).collect::<Option<Vec<_>>>()?;
        r.finish()?;
        Some(Self { witness })
    }
}

/// The witness as the proof of `slbc` on `pub_io`; refused unless the compiled check accepts it.
pub fn prove_slab_witness(slbc: &[u8], pub_io: &[u64], witness: &[u64]) -> Result<SlabWitnessProof, WitnessProofError> {
    let proof = SlabWitnessProof { witness: witness.to_vec() };
    verify_slab_witness(slbc, pub_io, &proof)?;
    Ok(proof)
}

/// Accept exactly when the compiled check accepts the proof's witness for `slbc` and `pub_io`.
pub fn verify_slab_witness(slbc: &[u8], pub_io: &[u64], proof: &SlabWitnessProof) -> Result<(), WitnessProofError> {
    if !lean_checkable(slbc) {
        return Err(WitnessProofError::NotCheckable);
    }
    if lean_check(slbc, pub_io, &proof.witness) { Ok(()) } else { Err(WitnessProofError::Refused) }
}

/// A lower bound on the bytes of a transparent proof of `circuit` at `target` and `dest`: its
/// opening's lane evaluations for one claim, its rounds and fold terms, its final polynomial and
/// the expected distinct stage-0 fibers and Merkle siblings of its queries. Coprocessor messages
/// and later stages are not counted.
pub fn transparent_bytes_floor(circuit: &LoadedSlabCircuit, pub_io: &[u64], target: BinTarget, dest: Destination) -> Result<usize, SlabCircuitError> {
    let plan = circuit.build_plan(pub_io)?;
    let params = BinPcsParams::for_destination(plan.layout.committed_vars(), target, dest)
        .map_err(|e| SlabCircuitError::Transparent(crate::slab::SlabError::Pcs(e)))?;
    let e = 40usize;
    let leaves = params.stage_leaf_bits()[0];
    let fibers = expected_distinct(1 << leaves, params.queries as f64) * (8usize << params.fold_schedule[0]) as f64;
    let siblings = expected_siblings(1 << leaves, params.queries as f64) * params.digest_width().bytes() as f64;
    let fixed = e * (64 + (1 << params.final_vars) + 1 + 2 * params.word_vars + 2 * params.total_folds());
    Ok(fixed + (fibers + siblings) as usize)
}

/// Whether a public proof of `circuit` is its witness: the compiled check covers it and the
/// witness's bytes are at most [`transparent_bytes_floor`]. Both sides decide it the same way.
pub fn witness_is_smaller(
    circuit: &LoadedSlabCircuit,
    slbc: &[u8],
    pub_io: &[u64],
    target: BinTarget,
    dest: Destination,
) -> Result<bool, SlabCircuitError> {
    if !lean_checkable(slbc) {
        return Ok(false);
    }
    let witness_bytes = 2 * COUNT_BYTES + 8 * circuit.num_words();
    Ok(witness_bytes <= transparent_bytes_floor(circuit, pub_io, target, dest)?)
}

/// A public statement's proof, the backend chosen by size ([`witness_is_smaller`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabPublicProof {
    Witness(SlabWitnessProof),
    Transparent(SlabCircuitTransparentProof),
}

impl SlabPublicProof {
    pub fn byte_len(&self) -> usize {
        match self {
            Self::Witness(p) => p.byte_len(),
            Self::Transparent(p) => p.byte_len(),
        }
    }
}

/// Prove the public statement `(circuit, pub_io)`: the witness itself when [`witness_is_smaller`],
/// a transparent proof bound to `context` otherwise. `slbc` are the circuit's bytes.
#[allow(clippy::too_many_arguments)]
pub fn prove_slab_public(
    circuit: &LoadedSlabCircuit,
    slbc: &[u8],
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<SlabPublicProof, WitnessProofError> {
    if witness_is_smaller(circuit, slbc, pub_io, target, dest).map_err(WitnessProofError::Circuit)? {
        Ok(SlabPublicProof::Witness(prove_slab_witness(slbc, pub_io, witness)?))
    } else {
        prove_slab_circuit_transparent(circuit, pub_io, witness, context, target, dest, rng)
            .map(SlabPublicProof::Transparent)
            .map_err(WitnessProofError::Circuit)
    }
}

/// Verify a [`SlabPublicProof`]: refused unless it is of the kind [`witness_is_smaller`] chooses.
#[allow(clippy::too_many_arguments)]
pub fn verify_slab_public(
    circuit: &LoadedSlabCircuit,
    slbc: &[u8],
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabPublicProof,
) -> Result<(), WitnessProofError> {
    let witness = witness_is_smaller(circuit, slbc, pub_io, target, dest).map_err(WitnessProofError::Circuit)?;
    match (witness, proof) {
        (true, SlabPublicProof::Witness(p)) => verify_slab_witness(slbc, pub_io, p),
        (false, SlabPublicProof::Transparent(p)) => {
            verify_slab_circuit_transparent(circuit, pub_io, context, target, dest, p).map_err(WitnessProofError::Circuit)
        }
        _ => Err(WitnessProofError::Kind),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blinded_port::{
        BLIND_PORT_DOMAIN_BYTE, BUYER_LEG_SLBC, SELLER_LEG_SLBC, compute_blinded_port_anchor, digest50_pub_words,
        encode_blinded_port_preimage, salt_words, turboshake12_commit_trace,
    };

    fn leg(slbc: &[u8], inner: Vec<u64>, port: [usize; 3]) -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
        let salt = [0x5au8; 32];
        let y: Vec<u64> = port.iter().map(|&i| inner[i]).collect();
        let anchor = compute_blinded_port_anchor(&y, &salt);
        let trace = turboshake12_commit_trace(&encode_blinded_port_preimage(&y, &salt), BLIND_PORT_DOMAIN_BYTE).unwrap();
        (circuit, digest50_pub_words(&anchor).to_vec(), [inner.as_slice(), &salt_words(&salt), &trace].concat())
    }

    fn legs() -> [(&'static [u8], LoadedSlabCircuit, Vec<u64>, Vec<u64>); 2] {
        let y = [0xA55E_0042u64, 12_500, 4200];
        let (b, bp, bw) = leg(BUYER_LEG_SLBC, vec![900_000, 900_000 - y[1], 50_000 - y[1], y[0], y[1], y[2], 50_000], [3, 4, 5]);
        let (s, sp, sw) = leg(SELLER_LEG_SLBC, vec![y[0], y[1], y[2], 3_000_000, 3_000_000 + y[1], 0], [0, 1, 2]);
        [(BUYER_LEG_SLBC, b, bp, bw), (SELLER_LEG_SLBC, s, sp, sw)]
    }

    /// The compiled Lean check and the Rust `check_witness` agree on each leg's witness and on
    /// every witness with one word changed (two values a word: one bit and the complement), and on
    /// every public word changed; the honest witness is accepted.
    #[test]
    fn lean_check_agrees_with_check_witness_on_every_one_word_change() {
        for (slbc, circuit, pub_io, witness) in legs() {
            assert!(lean_checkable(slbc));
            assert!(circuit.check_witness(&pub_io, &witness).is_ok());
            assert!(lean_check(slbc, &pub_io, &witness));
            let mut refused = 0;
            for i in 0..witness.len() {
                for flip in [1u64 << (i % 64), !0] {
                    let mut w = witness.clone();
                    w[i] ^= flip;
                    let rust = circuit.check_witness(&pub_io, &w).is_ok();
                    assert_eq!(lean_check(slbc, &pub_io, &w), rust, "word {i} flip {flip:#x}");
                    refused += usize::from(!rust);
                }
            }
            assert!(refused > witness.len(), "most changes are refused ({refused})");
            for k in 0..pub_io.len() {
                let mut p = pub_io.clone();
                p[k] ^= 1;
                assert!(!lean_check(slbc, &p, &witness), "public word {k}");
                assert!(circuit.check_witness(&p, &witness).is_err());
            }
            // A shorter witness reads its missing words as zero; a public word count off by one fails the header.
            assert_eq!(lean_check(slbc, &pub_io, &witness[..witness.len() - 1]), circuit.check_witness(&pub_io, &[&witness[..witness.len() - 1], &[0]].concat()).is_ok());
            assert!(!lean_check(slbc, &pub_io[..pub_io.len() - 1], &witness));
        }
    }

    /// An `SLBC` v2 circuit of one uniform row block, written byte by byte as the Lean encoder
    /// writes it: four instances of two template rows, `x & y = z` on affine references and
    /// `ones & (100 + r) = t` on an index reference. Its words are `x`, `y`, `z`, `t`, four each.
    fn block_circuit() -> Vec<u8> {
        let mut b = Vec::new();
        let u32w = |b: &mut Vec<u8>, v: u32| b.extend_from_slice(&v.to_le_bytes());
        b.extend_from_slice(b"SLBC");
        for v in [2, 16, 0, 0, 0, 0, 0, 1] {
            u32w(&mut b, v);
        }
        for v in [4, 100, 5, 2, 0] {
            u32w(&mut b, v);
        }
        for (off, stride) in [(0, 1), (4, 1), (8, 1)] {
            b.push(0);
            u32w(&mut b, off);
            u32w(&mut b, stride);
        }
        b.push(1);
        b.push(0);
        u32w(&mut b, 12);
        u32w(&mut b, 1);
        let lin = |b: &mut Vec<u8>, c: u64, code: Option<u32>| {
            b.extend_from_slice(&c.to_le_bytes());
            b.extend_from_slice(&(code.is_some() as u32).to_le_bytes());
            if let Some(k) = code {
                b.extend_from_slice(&k.to_le_bytes());
                b.extend_from_slice(&[0, 0]);
            }
        };
        lin(&mut b, 0, Some(0));
        lin(&mut b, 0, Some(1));
        lin(&mut b, 0, Some(2));
        lin(&mut b, !0, None);
        lin(&mut b, 0, Some(3));
        lin(&mut b, 0, Some(4));
        b
    }

    /// The compiled check and `check_witness` agree on the block circuit's witness and on every
    /// witness with one word changed.
    #[test]
    fn lean_check_agrees_with_check_witness_on_a_block_circuit() {
        let slbc = block_circuit();
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("the Rust loader reads it");
        let x = [0xF0F0_1234u64, 7, !0, 0x8000_0000_0000_0001];
        let y = [0xFF00_FF00u64, 5, 0x1234, !0];
        let mut witness: Vec<u64> = x.iter().chain(&y).copied().collect();
        witness.extend(x.iter().zip(&y).map(|(a, b)| a & b));
        witness.extend((0..4).map(|r| 100 + r));
        assert!(lean_checkable(&slbc));
        assert!(circuit.check_witness(&[], &witness).is_ok());
        assert!(lean_check(&slbc, &[], &witness));
        let mut refused = 0;
        for i in 0..witness.len() {
            for flip in [1u64 << (i % 64), !0] {
                let mut w = witness.clone();
                w[i] ^= flip;
                let rust = circuit.check_witness(&[], &w).is_ok();
                assert_eq!(lean_check(&slbc, &[], &w), rust, "word {i} flip {flip:#x}");
                refused += usize::from(!rust);
            }
        }
        // Every complemented word breaks its row; a one-bit change of x or y can leave x & y alone.
        assert!(refused >= witness.len(), "{refused}");
    }

    /// An `SLBC` v2 circuit with both kinds of lookup table and reads flat and in a block, written
    /// byte by byte as the Lean encoder writes it. Table 0 is public, four entries of two words
    /// (`10 + i`, `20 + i`); table 1 is the witness slice of words 0 to 3. Public word 4 is the
    /// address of a flat read of table 0 into words 5 and 6; word 7 addresses a flat read of
    /// table 1 into word 8. Two instances of a block read table 1 at word `9 + 2r` into word
    /// `10 + 2r` and table 0 at the index `1 + r` into words `13 + 2r` and `14 + 2r`, beside one
    /// template AND row `x & x = x`.
    fn table_circuit() -> Vec<u8> {
        let mut b = Vec::new();
        let u32w = |b: &mut Vec<u8>, v: u32| b.extend_from_slice(&v.to_le_bytes());
        let lin = |b: &mut Vec<u8>, k: u32| {
            b.extend_from_slice(&0u64.to_le_bytes());
            b.extend_from_slice(&1u32.to_le_bytes());
            b.extend_from_slice(&k.to_le_bytes());
            b.extend_from_slice(&[0, 0]);
        };
        let read = |b: &mut Vec<u8>, tid: u32, addr: u32, vals: &[u32]| {
            b.extend_from_slice(&tid.to_le_bytes());
            b.extend_from_slice(&(vals.len() as u32).to_le_bytes());
            lin(b, addr);
            vals.iter().for_each(|&v| lin(b, v));
        };
        b.extend_from_slice(b"SLBC");
        for v in [2, 17, 1, 0, 0, 2, 2, 1, 4] {
            u32w(&mut b, v);
        }
        for v in [2, 2] {
            u32w(&mut b, v);
        }
        b.push(0);
        for i in 0..4u64 {
            b.extend_from_slice(&(10 + i).to_le_bytes());
            b.extend_from_slice(&(20 + i).to_le_bytes());
        }
        for v in [2, 1] {
            u32w(&mut b, v);
        }
        b.push(1);
        u32w(&mut b, 0);
        read(&mut b, 0, 4, &[5, 6]);
        read(&mut b, 1, 7, &[8]);
        for v in [2, 1, 5, 1, 2] {
            u32w(&mut b, v);
        }
        for (k, (off, stride)) in [(9, 2), (10, 2), (0, 0), (13, 2), (14, 2)].into_iter().enumerate() {
            if k == 2 {
                b.push(1);
            } else {
                b.push(0);
                u32w(&mut b, off);
                u32w(&mut b, stride);
            }
        }
        for _ in 0..3 {
            lin(&mut b, 0);
        }
        read(&mut b, 1, 0, &[1]);
        read(&mut b, 0, 2, &[3, 4]);
        b
    }

    /// The compiled check and `check_witness` agree on the table circuit's witness, on every
    /// witness with one word changed and on addresses past a table.
    #[test]
    fn lean_check_agrees_with_check_witness_on_tables_and_reads() {
        let slbc = table_circuit();
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("the Rust loader reads it");
        let witness = vec![111, 222, 333, 444, 3, 13, 23, 2, 333, 1, 222, 3, 444, 11, 21, 12, 22];
        let pub_io = [3];
        assert!(lean_checkable(&slbc));
        assert!(circuit.check_witness(&pub_io, &witness).is_ok());
        assert!(lean_check(&slbc, &pub_io, &witness));
        let mut refused = 0;
        for i in 0..witness.len() {
            for flip in [1u64 << (i % 64), !0, 4] {
                let mut w = witness.clone();
                w[i] ^= flip;
                let rust = circuit.check_witness(&[w[4]], &w).is_ok();
                assert_eq!(lean_check(&slbc, &[w[4]], &w), rust, "word {i} flip {flip:#x}");
                refused += usize::from(!rust);
            }
        }
        assert!(refused >= 2 * witness.len(), "{refused}");
        // The slice table follows its words: change word 2 and the reads of entry 2 with it.
        let mut w = witness.clone();
        w[2] = 7;
        w[8] = 7;
        assert!(circuit.check_witness(&pub_io, &w).is_ok() && lean_check(&slbc, &pub_io, &w));
        // Address 4 is past both tables, whatever the values read.
        for (addr, vals) in [(4usize, [5usize, 6]), (7, [8, 8]), (9, [10, 10])] {
            let mut w = witness.clone();
            w[addr] = 4;
            for v in vals {
                w[v] = 0;
            }
            let p = [w[4]];
            assert!(circuit.check_witness(&p, &w).is_err() && !lean_check(&slbc, &p, &w), "address word {addr}");
        }
    }

    /// Bytes past the circuit's end, a truncated circuit and another header are refused.
    #[test]
    fn lean_check_refuses_other_bytes() {
        let [(slbc, _, pub_io, witness), _] = legs();
        let mut longer = slbc.to_vec();
        longer.push(0);
        assert!(!lean_check(&longer, &pub_io, &witness));
        assert!(!lean_check(&slbc[..slbc.len() - 1], &pub_io, &witness));
        let mut v3 = slbc.to_vec();
        v3[4] = 3;
        assert!(!lean_checkable(&v3) && !lean_check(&v3, &pub_io, &witness));
        // A v1 circuit relabelled v4 reads its public words as block and sum row counts: refused.
        let mut v4 = slbc.to_vec();
        v4[4] = 4;
        assert!(!lean_check(&v4, &pub_io, &witness));
        // A v1 circuit relabelled v2 declares no blocks: refused.
        let mut v2 = slbc.to_vec();
        v2[4] = 2;
        assert!(!lean_check(&v2, &pub_io, &witness));
    }

    /// The witness proof round-trips its bytes and verifies; the chooser takes the witness for the
    /// legs, whose witness is a few kilobytes against a transparent floor above it, at both tiers.
    #[test]
    fn small_public_statements_take_the_witness() {
        for (slbc, circuit, pub_io, witness) in legs() {
            let proof = prove_slab_witness(slbc, &pub_io, &witness).unwrap();
            assert_eq!(SlabWitnessProof::from_bytes(&proof.to_bytes()), Some(proof.clone()));
            assert_eq!(proof.to_bytes().len(), proof.byte_len());
            verify_slab_witness(slbc, &pub_io, &proof).unwrap();
            for target in [BinTarget::Everyday80, BinTarget::Common128] {
                for dest in [Destination::Offchain, Destination::Chain] {
                    assert!(witness_is_smaller(&circuit, slbc, &pub_io, target, dest).unwrap());
                    let mut rng = XofRng::from_seed([7; 32]);
                    let p = prove_slab_public(&circuit, slbc, &pub_io, &witness, b"ctx", target, dest, &mut rng).unwrap();
                    assert!(matches!(p, SlabPublicProof::Witness(_)));
                    verify_slab_public(&circuit, slbc, &pub_io, b"ctx", target, dest, &p).unwrap();
                }
            }
        }
    }
}
