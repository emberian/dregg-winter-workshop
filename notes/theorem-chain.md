# Theorem chain for hfhss

The audit of whether the hfhss Lean theorems compose into malicious security and correctness of
the 3-custodian pipeline is in dsig-v2, `notes/theorem-chain.md`, section "Claim 4"
(https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md). It has the statements
copied from the source, a Rust-versus-Lean parameter table and the dependency graph. In short
(2026-11-29, tree `bcc2c8c`):

- No mirrors were found. The Lean models of the rounding, lift, truncation, mask binding and
  settlement checks match the Rust, and the constants agree: p61, M61, Q_PT6, Q5, Δ and the noise
  bounds.
- The honest worst-case rounding chain (`unwrap_exact` → `joint_round_exact` → `worstcase_correct`
  → `pt6_3c_worstcase_correct*`) is proved and instantiated at the shipped parameters.
- The malicious-security bounds are islands: MAC 1/p61, sacrifice, fingerprint, two-prime
  settlement, mask binding. Nothing composes them over a run or proves that the corrupt party's
  view is independent of the keys each bound treats as uniform.
- The fingerprint bound is over GF(229) while the check runs over Z_Q5. The reduction between
  them is not a theorem.
- The default `pt6()` decryption path at K > 688 relies on a float tail bound that is not in Lean.
