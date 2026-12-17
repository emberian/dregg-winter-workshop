//! The clauses of `Dsig.CallTree.Authorization.Authorized` about public values, compiled from
//! `Dsig.CallTree.PublicDecision` and linked by this crate's build. Each is the clause it names
//! (`Dsig.CallTree.PublicDecisionSound`: `validId_iff`, `synth_amount`, `capOk64_iff`); the Rust
//! here only walks the bytes of an identifier.

unsafe extern "C" {
    safe fn dww_calltree_id_byte(b: u8) -> u8;
    safe fn dww_calltree_id_len(n: u64) -> u8;
    safe fn dww_calltree_amount(amount: u64, cap: u64) -> u64;
    safe fn dww_calltree_cap_ok(cap: u64) -> u8;
}

/// `validId`: 1 to 64 bytes, each a digit, a letter or `_`.
pub fn valid_id(id: &[u8]) -> bool {
    dww_calltree_id_len(id.len() as u64) != 0 && id.iter().all(|b| dww_calltree_id_byte(*b) != 0)
}

/// The amount `synth` puts in an action: the order's amount, at most the manifest's cap.
pub fn amount(amount: u64, cap: u64) -> u64 {
    dww_calltree_amount(amount, cap)
}

/// Whether a cap (or an amount within one) is below the policy automaton's bound, `2^24`.
pub fn cap_ok(cap: u64) -> bool {
    dww_calltree_cap_ok(cap) != 0
}
