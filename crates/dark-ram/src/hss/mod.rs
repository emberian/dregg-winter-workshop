//! Homomorphic secret sharing gates for a garbled RAM from HSS (Fickes, He, Lin, ePrint 2026/1998), two parties
//! (garbler `G`, evaluator `E`).
//!
//! - [`ring`]: RNS arithmetic in `R_q`, the exact rounding `R_q -> R_p`, public offsets.
//! - [`bks`]: RLWE HSS (BKS19): input encodings, memory shares, `Mult(input, memory)`; error analysis.
//! - [`ahmac`]: RLWE aHMAC (ILL25a): Auth, EvalTag, EvalKey on CP-RLWE public data; error analysis.
//! - [`prf`]: the wire-mask PRF evaluated inside the HSS (five HSS multiplications per mask character).
//! - [`hgate`]: HGate, privacy-free (Eq. (1)) and private with PRF masks (Eq. (2), Algorithm 1).
//! - [`paillier`]: Paillier HSS (Orlandi–Scholl–Yakoubov 2021) with errorless distributed discrete log.
//!
//! **Security model.** Semi-honest garbler and evaluator. The aHMAC tag equation is checked by the designated
//! verifier (the garbler, who knows `s`). RLWE parameters are 128-bit only at `N >= 2^13` (see [`bks`] and
//! [`ahmac`]); `N = 2^12` is used as a cache-resident timing point. Distributed rounding leaks, to an insider
//! who sees its own pre-rounding residue, whether its residue lies near a rounding boundary; the public offsets
//! make the failure probability exact but do not remove that leakage (see the repository's HSS rounding note).

pub mod ahmac;
pub mod bks;
pub mod hgate;
pub mod paillier;
pub mod prf;
pub mod ring;
