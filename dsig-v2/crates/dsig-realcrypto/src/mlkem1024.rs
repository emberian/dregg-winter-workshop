// SPDX-License-Identifier: Apache-2.0 OR MIT
//! FIPS 203 ML-KEM-1024 (`k = 4, eta_1 = eta_2 = 2, d_u = 11, d_v = 5`): `ek` 1,568 B, `dk` 3,168 B,
//! ciphertext 1,568 B, shared secret 32 B. NIST security category 5 and the CNSA 2.0 KEM. A
//! parameterisation of the shared constant-time core in [`crate::mlkem`]; see there for the
//! side-channel and FO-comparison notes.

crate::mlkem::mlkem_parameter_set! {
    name: "ML-KEM-1024",
    key: MlKem1024DecapsKey,
    error: MlKem1024Error,
    k: 4,
    du: 11,
    dv: 5,
}
