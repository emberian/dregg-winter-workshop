//! Direct Pool5 binary WHIR. Experimental blinding, no general ZK claim.
//!
//! `lean/Dreggference/Evm/P3Hiding.lean` states what hiding means here and
//! which parts are theorems. The 71 gate fields are one-time padded for every
//! witness. Everything else a packet shows is a linear measurement of the
//! committed shares, hidden where a rank condition on that tape holds. S03
//! and ExitP screen the condition before release, and the crate's tests
//! reproduce sampled witness-free S03 and ExitP views with the real prover
//! paths at one tape each. Neither is a proof. ExitP's screen is the S03
//! screen at ExitP's shape (one fold group of 6, three kernel vectors).
pub use dreggference_wire::pool5_joinsplit_evm::{
    EvmNote, Pool5JoinSplitEvmInput as Input, Pool5JoinSplitEvmPublic as Statement,
    Pool5JoinSplitEvmWitness as Witness,
};

#[cfg(not(target_arch = "wasm32"))]
pub mod deployment;
mod p3_exit;
mod p3_native;
#[cfg(not(target_arch = "wasm32"))]
pub use p3_exit::run_exit_tool;

use zeroize::Zeroizing;

/// Phase marks of the provers and the screen before release. A test build
/// records each mark's name and time on the calling thread; every other
/// build compiles the marks away.
#[cfg(test)]
pub(crate) mod clock {
    use std::{cell::RefCell, time::Instant};
    thread_local! {
        static MARKS: RefCell<Vec<(&'static str, Instant)>> = const { RefCell::new(Vec::new()) };
    }
    /// The phase named `name` ends now.
    pub(crate) fn mark(name: &'static str) {
        MARKS.with(|m| m.borrow_mut().push((name, Instant::now())));
    }
    /// Milliseconds per phase name, in first-seen order, summed over every
    /// interval that ends at a mark of that name; clears the record.
    pub(crate) fn phases() -> Vec<(&'static str, f64)> {
        let marks = MARKS.with(|m| m.take());
        let mut out: Vec<(&'static str, f64)> = Vec::new();
        for w in marks.windows(2) {
            let ms = (w[1].1 - w[0].1).as_secs_f64() * 1e3;
            match out.iter_mut().find(|(n, _)| *n == w[1].0) {
                Some((_, t)) => *t += ms,
                None => out.push((w[1].0, ms)),
            }
        }
        out
    }
}
#[cfg(not(test))]
pub(crate) mod clock {
    #[inline(always)]
    pub(crate) fn mark(_: &'static str) {}
}

fn encode(statement: &Statement) -> [u8; 352] {
    statement.fields().concat().try_into().unwrap()
}

/// Key of the precise folded, salted transfer relation.
pub fn transfer_key() -> [u8; 32] {
    p3_native::program()
}

/// Prove with fresh private entropy. This also runs the S03 disclosure screen.
/// A refusal must not release any of the attempted packet. Masks and salts
/// are derived from the entropy together with the statement and the witness,
/// so the same entropy under another input gives unrelated coins.
pub fn prove_transfer(input: &Witness, entropy: &[u8; 32]) -> Result<(Statement, Vec<u8>), String> {
    if input.pub_out != 0 || input.recipient != [0; 20] {
        return Err("expected a shielded transfer".into());
    }
    prove_s03(input, entropy)
}

/// The full JoinSplit relation, including ordinary withdrawals.
pub fn prove_s03(input: &Witness, entropy: &[u8; 32]) -> Result<(Statement, Vec<u8>), String> {
    let (statement, _, words) = input.build_quarter_trace().map_err(|e| format!("{e:?}"))?;
    if words.len() != 6176 || !words.starts_with(&statement.public_words()) {
        return Err("wrong quarter-trace layout".into());
    }
    let raw = p3_native::prove(&words, &encode(&statement), entropy)?;
    let mut packet = p3_native::ENVELOPE.to_vec();
    packet.extend(raw);
    Ok((statement, packet))
}

/// Only the proof decision. A vault must still check live state and memo availability.
pub fn verify_transfer(statement: &Statement, packet: &[u8]) -> Result<(), String> {
    verify_transfer_bytes(&encode(statement), packet)
}

/// Verify a transfer in the vault's exact 11-word public encoding.
pub fn verify_transfer_bytes(statement: &[u8; 352], packet: &[u8]) -> Result<(), String> {
    if statement[256..320].iter().any(|&b| b != 0) {
        return Err("expected a shielded transfer".into());
    }
    verify_s03(statement, packet)
}

/// Check an ordinary S03 spend, with or without a public withdrawal.
pub fn verify_s03(statement: &[u8; 352], packet: &[u8]) -> Result<(), String> {
    let proof = packet
        .strip_prefix(p3_native::ENVELOPE)
        .ok_or("wrong S03 envelope")?;
    p3_native::receiver::verify(statement, proof)
}

/// A single positive native-ETH input and a fresh zero-value second input
/// using the same credential. This also runs the disclosure screen at ExitP's
/// shape: checked before release and measured, not proved. A refusal must not
/// release any of the attempted packet.
pub fn prove_exit(input: &Witness, entropy: [u8; 32]) -> Result<(Statement, Vec<u8>), String> {
    let (statement, opening) = exit_opening(input)?;
    let proof = p3_exit::issue_exit(&encode(&statement), &opening, entropy)?;
    Ok((statement, proof))
}

/// The statement of a single-note exit and the 1,668-byte opening ExitP
/// proves: key, policy, both salts, the leaf index and 16 path steps.
fn exit_opening(input: &Witness) -> Result<(Statement, Zeroizing<[u8; 1668]>), String> {
    let [real, dummy] = &input.inputs;
    if real.is_dummy
        || !dummy.is_dummy
        || dummy.leaf_idx != 0
        || real.sk_spend != dummy.sk_spend
        || real.guardian_policy_root != dummy.guardian_policy_root
    {
        return Err("wrong single-note exit shape".into());
    }
    let (statement, _, _) = input.build_quarter_trace().map_err(|e| format!("{e:?}"))?;
    let mut opening = Zeroizing::new([0; 1668]);
    opening[..32].copy_from_slice(&real.sk_spend);
    opening[32..64].copy_from_slice(&real.guardian_policy_root);
    opening[64..88].copy_from_slice(&real.note.salt);
    opening[88..112].copy_from_slice(&dummy.note.salt);
    opening[112..116].copy_from_slice(&(real.leaf_idx as u32).to_le_bytes());
    for (step, bytes) in real.path.iter().zip(opening[116..].chunks_exact_mut(97)) {
        bytes[0] = step.position;
        bytes[1..].copy_from_slice(step.siblings.as_flattened());
    }
    Ok((statement, opening))
}

/// Verify a canonical native packet without the issuer, opening or private trace.
pub fn verify_exit(statement: &Statement, packet: &[u8]) -> Result<(), String> {
    verify_exit_bytes(&encode(statement), packet)
}

/// Verify the native ExitP proof against the vault's exact 11 public words.
pub fn verify_exit_bytes(statement: &[u8; 352], packet: &[u8]) -> Result<(), String> {
    p3_exit::check_exit(statement, packet)
}

/// Derive the compact proof body for exitPrivate(bytes,bytes) from a
/// verified native packet. Does not authorize or perform a withdrawal.
pub fn exit_evm_body(statement: &Statement, packet: &[u8]) -> Result<Vec<u8>, String> {
    p3_exit::evm_body(&encode(statement), packet)
}

/// The ExitP verifier's challenger hash calls on a packet (u32-LE length,
/// message, digest each). Public data only; the Lean EVM transcript kernel
/// carries the protocol labels these messages begin with.
pub fn exit_transcript(statement: &Statement, packet: &[u8]) -> Result<Vec<u8>, String> {
    p3_exit::transcript(&encode(statement), packet)
}

/// Public, fixed-tape linear algebra only. This neither checks a proof nor
/// establishes the distribution of the Fiat–Shamir tape or private coins.
pub use p3_native::p3_native_hiding::Report as TapeRanks;

pub fn transfer_tape_ranks(statement: &Statement, packet: &[u8]) -> Result<TapeRanks, String> {
    let proof = packet
        .strip_prefix(p3_native::ENVELOPE)
        .ok_or("wrong S03 envelope")?;
    p3_native::p3_native_hiding::prepublication(
        p3_native::PLAN,
        &transfer_key(),
        &encode(statement),
        proof,
        p3_native::RATE,
        true,
    )
    .map_err(|e| format!("fixed tape: {e:?}"))
}

#[cfg(test)]
mod tests {
    #[test]
    fn opening_targets_do_not_certify_workshop_profiles() {
        use dsig_binfield::accounting::{EVERYDAY80, STANDARD128, classical_bits, qrom_bits};
        for (name, bits) in [
            ("S03", super::p3_native::p3_native_pcs::opening_bits()),
            ("ExitP", super::p3_exit::opening_bits()),
        ] {
            assert!(bits >= 104.0);
            eprintln!("{name} binary WHIR opening alone {bits:.4} bits");
            // A what-if, NOT an RBR reduction. Give the opening number full
            // RBR credit and minimize the round penalty (k=0). Even this
            // arithmetic cannot establish either named target. No PoW credit.
            for target in [EVERYDAY80, STANDARD128] {
                let rom = classical_bits(bits, 256.0);
                let quantum = qrom_bits(bits, 0, target.log_qrom_queries as f64, 256.0);
                eprintln!(
                    "  if RBR={bits:.4}, ROM@64 {rom:.4}, QROM@{} {quantum:.4}",
                    target.log_qrom_queries
                );
                assert!(rom < target.classical_bits as f64);
                assert!(quantum < target.qrom_bits as f64);
            }
        }
    }
}
