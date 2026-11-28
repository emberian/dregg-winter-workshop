// SPDX-License-Identifier: Apache-2.0 OR MIT
//! TurboSHAKE256 (RFC 9861): Keccak-p[1600, 12], rate 136 bytes, domain byte `D in 0x01..=0x7F`.

const RC: [u64; 12] = [
    0x0000_0000_8000_808B, 0x8000_0000_0000_008B, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800A, 0x8000_0000_8000_000A,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];
const RHO: [u32; 24] = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44];
const PI: [usize; 24] = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1];
const RATE: usize = 136;

pub fn keccak_p1600_12(a: &mut [u64; 25]) {
    for rc in RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                a[5 * y + x] ^= d;
            }
        }
        let mut last = a[1];
        for i in 0..24 {
            let t = a[PI[i]];
            a[PI[i]] = last.rotate_left(RHO[i]);
            last = t;
        }
        for y in 0..5 {
            let row = [a[5 * y], a[5 * y + 1], a[5 * y + 2], a[5 * y + 3], a[5 * y + 4]];
            for x in 0..5 {
                a[5 * y + x] = row[x] ^ (!row[(x + 1) % 5] & row[(x + 2) % 5]);
            }
        }
        a[0] ^= rc;
    }
}

/// Streaming TurboSHAKE256 sponge.
#[derive(Clone)]
pub struct TurboShake256 {
    st: [u64; 25],
    pos: usize,
    domain: u8,
    squeezing: bool,
}

impl TurboShake256 {
    pub fn new(domain: u8) -> Self {
        assert!((0x01..=0x7F).contains(&domain));
        Self { st: [0; 25], pos: 0, domain, squeezing: false }
    }

    #[inline]
    fn xor_byte(&mut self, i: usize, b: u8) {
        self.st[i / 8] ^= (b as u64) << (8 * (i % 8));
    }

    #[inline]
    fn get_byte(&self, i: usize) -> u8 {
        (self.st[i / 8] >> (8 * (i % 8))) as u8
    }

    pub fn absorb(&mut self, data: &[u8]) -> &mut Self {
        assert!(!self.squeezing);
        for &b in data {
            self.xor_byte(self.pos, b);
            self.pos += 1;
            if self.pos == RATE {
                keccak_p1600_12(&mut self.st);
                self.pos = 0;
            }
        }
        self
    }

    pub fn absorb_u64(&mut self, v: u64) -> &mut Self {
        self.absorb(&v.to_le_bytes())
    }

    fn finalize(&mut self) {
        self.xor_byte(self.pos, self.domain);
        self.xor_byte(RATE - 1, 0x80);
        keccak_p1600_12(&mut self.st);
        self.pos = 0;
        self.squeezing = true;
    }

    pub fn squeeze(&mut self, out: &mut [u8]) {
        if !self.squeezing {
            self.finalize();
        }
        for o in out.iter_mut() {
            if self.pos == RATE {
                keccak_p1600_12(&mut self.st);
                self.pos = 0;
            }
            *o = self.get_byte(self.pos);
            self.pos += 1;
        }
    }

    pub fn squeeze_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    pub fn digest32(mut self) -> [u8; 32] {
        let mut o = [0u8; 32];
        self.squeeze(&mut o);
        o
    }
}

pub fn turboshake256(msg: &[u8], domain: u8, out: &mut [u8]) {
    let mut h = TurboShake256::new(domain);
    h.absorb(msg);
    h.squeeze(out);
}

/// Domain bytes used across the crate.
pub mod ds {
    pub const GGM_PRG: u8 = 0x1A;
    pub const BATCH: u8 = 0x1B;
    pub const NOISE: u8 = 0x1C;
    pub const PUBLIC_A: u8 = 0x1D;
    pub const MAC_KEY: u8 = 0x1E;
    pub const ZERO: u8 = 0x21;
    pub const CHALLENGE: u8 = 0x22;
    pub const COMMIT: u8 = 0x23;
    pub const REFRESH: u8 = 0x24;
}
