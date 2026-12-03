// SPDX-License-Identifier: Apache-2.0 OR MIT
//! TurboSHAKE256 (RFC 9861) re-exported from the single authoritative `hfhss-wire::keccak`.

pub use hfhss_wire::keccak::{keccak_p12 as keccak_p1600_12, turboshake256, TurboShake256};

/// Domain bytes used across `dark-pcg-custody`.
pub mod ds {
    pub use hfhss_wire::keccak::ds::{
        BATCH, CHALLENGE, COMMIT, GGM_PRG, MAC_KEY, REFRESH, ZERO,
    };
    pub const NOISE: u8 = 0x1C;
    pub const PUBLIC_A: u8 = 0x1D;
}
