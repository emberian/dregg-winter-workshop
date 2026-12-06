// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Constant-time `#![no_std]` zero-alloc RFC 7748 X448 Diffie-Hellman over Curve448.

use subtle::{Choice, ConstantTimeEq};
use zeroize::Zeroize;

use crate::error::IdError;
use crate::field::FieldElement;

/// Length of an X448 secret key, public key, or shared secret in bytes.
pub const X448_LEN: usize = 56;

/// RFC 7748 X448 basepoint `u = 5`.
const X448_BASEPOINT: [u8; X448_LEN] = {
    let mut b = [0u8; X448_LEN];
    b[0] = 5;
    b
};

/// RFC 7748 X448 secret scalar (56 bytes), automatically zeroized on drop.
pub struct X448Secret([u8; X448_LEN]);

impl Drop for X448Secret {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl Zeroize for X448Secret {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// RFC 7748 X448 public key (56-byte Montgomery `u`-coordinate).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct X448Public(pub [u8; X448_LEN]);

impl X448Public {
    #[inline]
    pub const fn from_bytes(bytes: [u8; X448_LEN]) -> Self {
        Self(bytes)
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; X448_LEN] {
        &self.0
    }
}

/// RFC 7748 §5 constant-time X448 Montgomery ladder.
pub(crate) fn x448_raw(secret: &[u8; X448_LEN], u_bytes: &[u8; X448_LEN]) -> [u8; X448_LEN] {
    let mut k = *secret;
    // RFC 7748 §5 clamping:
    k[0] &= 252;
    k[55] |= 128;

    let x_1 = FieldElement::from_bytes_mod_p(u_bytes);
    let mut x_2 = FieldElement::ONE;
    let mut z_2 = FieldElement::ZERO;
    let mut x_3 = x_1;
    let mut z_3 = FieldElement::ONE;
    let mut swap: u8 = 0;

    let mut t = 448usize;
    while t > 0 {
        t -= 1;
        let k_t = (k[t >> 3] >> (t & 7)) & 1;
        swap ^= k_t;
        FieldElement::conditional_swap(&mut x_2, &mut x_3, Choice::from(swap));
        FieldElement::conditional_swap(&mut z_2, &mut z_3, Choice::from(swap));
        swap = k_t;

        let a = x_2.add(&z_2);
        let aa = a.sqr();
        let b = x_2.sub(&z_2);
        let bb = b.sqr();
        let e = aa.sub(&bb);
        let c = x_3.add(&z_3);
        let d = x_3.sub(&z_3);
        let da = d.mul(&a);
        let cb = c.mul(&b);
        x_3 = da.add(&cb).sqr();
        z_3 = x_1.mul(&da.sub(&cb).sqr());
        x_2 = aa.mul(&bb);
        // a24 = (156326 - 2) / 4 = 39081
        z_2 = e.mul(&aa.add(&e.mul_u64(39081)));
    }

    FieldElement::conditional_swap(&mut x_2, &mut x_3, Choice::from(swap));
    FieldElement::conditional_swap(&mut z_2, &mut z_3, Choice::from(swap));

    k.zeroize();
    let res = x_2.mul(&z_2.invert()).to_bytes();
    x_2.zeroize();
    z_2.zeroize();
    x_3.zeroize();
    z_3.zeroize();
    res
}

impl X448Secret {
    #[inline]
    pub const fn from_bytes(bytes: [u8; X448_LEN]) -> Self {
        Self(bytes)
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; X448_LEN] {
        &self.0
    }

    /// Generate a fresh X448 secret key from a cryptographically secure RNG.
    #[cfg(feature = "std")]
    pub fn from_rng<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Self {
        let mut bytes = [0u8; X448_LEN];
        rng.fill_bytes(&mut bytes);
        Self(bytes)
    }

    /// Generate a fresh X448 secret key from the OS CSPRNG.
    #[cfg(feature = "std")]
    pub fn generate() -> Self {
        Self::from_rng(&mut rand::rngs::OsRng)
    }

    /// Derive the corresponding 56-byte X448 public key (`X448(self, 5)`).
    pub fn public_key(&self) -> X448Public {
        X448Public(x448_raw(&self.0, &X448_BASEPOINT))
    }

    /// Compute the 56-byte X448 Diffie-Hellman shared secret, rejecting the all-zero
    /// low-order output in constant time.
    pub fn diffie_hellman(&self, peer: &X448Public) -> Result<[u8; X448_LEN], IdError> {
        let mut shared = x448_raw(&self.0, &peer.0);
        let is_zero = shared.ct_eq(&[0u8; X448_LEN]);
        if bool::from(is_zero) {
            shared.zeroize();
            return Err(IdError::LowOrderSharedSecret);
        }
        Ok(shared)
    }
}
