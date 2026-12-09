// SPDX-License-Identifier: Apache-2.0 OR MIT
//! FIPS 203 ML-KEM-768 (`k = 3, eta_1 = eta_2 = 2, d_u = 10, d_v = 4`): `ek` 1,184 B, `dk` 2,400 B,
//! ciphertext 1,088 B, shared secret 32 B. A parameterisation of the shared constant-time core in
//! [`crate::mlkem`]; see there for the side-channel and FO-comparison notes.

crate::mlkem::mlkem_parameter_set! {
    name: "ML-KEM-768",
    key: MlKem768DecapsKey,
    error: MlKem768Error,
    k: 3,
    du: 10,
    dv: 4,
}
