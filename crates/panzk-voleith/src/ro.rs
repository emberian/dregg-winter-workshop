//! The random oracle: TurboSHAKE256 (`Keccak-p[1600, 12]`, the sponge of `dsig-field`) with a
//! length-prefixed label for domain separation.

use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, Sponge};

#[derive(Clone)]
pub struct Ro(Sponge);

impl Ro {
    pub fn new(label: &[u8]) -> Self {
        let mut s = Sponge::new(12);
        s.absorb(&(label.len() as u64).to_le_bytes()).absorb(label);
        Self(s)
    }

    pub fn absorb(&mut self, data: &[u8]) -> &mut Self {
        self.0.absorb(data);
        self
    }

    pub fn absorb_words(&mut self, data: &[u64]) -> &mut Self {
        for w in data {
            self.0.absorb(&w.to_le_bytes());
        }
        self
    }

    pub fn squeeze(&self, out: &mut [u8]) {
        self.0.clone().finalize_into(DOMAIN_IDEAL_ORACLE, out);
    }

    pub fn digest(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.squeeze(&mut out);
        out
    }
}
