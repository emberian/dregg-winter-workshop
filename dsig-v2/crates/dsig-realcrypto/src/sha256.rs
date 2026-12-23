//! FIPS 180-4 SHA-256 (§6.2), with a per-block trace of the message schedule and the eight
//! working variables after every round.

/// §4.2.2 round constants.
pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
    0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
    0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
    0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

/// §5.3.3 initial hash value.
pub const H0: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

#[inline]
pub fn big_sigma0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}
#[inline]
pub fn big_sigma1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}
#[inline]
pub fn small_sigma0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}
#[inline]
pub fn small_sigma1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}
#[inline]
pub fn ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}
#[inline]
pub fn maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// §6.2.2 step 1: the 64-word message schedule of one 512-bit block.
pub fn schedule(block: &[u8; 64]) -> [u32; 64] {
    let mut w = [0u32; 64];
    for t in 0..16 {
        w[t] = u32::from_be_bytes(block[4 * t..4 * t + 4].try_into().expect("4 bytes"));
    }
    for t in 16..64 {
        w[t] = small_sigma1(w[t - 2]).wrapping_add(w[t - 7]).wrapping_add(small_sigma0(w[t - 15])).wrapping_add(w[t - 16]);
    }
    w
}

/// One compression's witness: the schedule, the working variables `(a..h)` entering round
/// `t` for `t = 0..=64` (entry 64 is the state after the last round), and the chaining values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressionTrace {
    pub h_in: [u32; 8],
    pub w: [u32; 64],
    pub vars: [[u32; 8]; 65],
    pub h_out: [u32; 8],
}

/// §6.2.2 step 3, one round: the working variables `(a..h)` after round `t` with schedule word `w`.
#[inline(always)]
fn round([a, b, c, d, e, f, g, h]: [u32; 8], t: usize, w: u32) -> [u32; 8] {
    let t1 = h.wrapping_add(big_sigma1(e)).wrapping_add(ch(e, f, g)).wrapping_add(K[t]).wrapping_add(w);
    let t2 = big_sigma0(a).wrapping_add(maj(a, b, c));
    [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
}

/// §6.2.2 steps 2–4.
pub fn compress_trace(h: &[u32; 8], block: &[u8; 64]) -> CompressionTrace {
    let w = schedule(block);
    let mut vars = [[0u32; 8]; 65];
    vars[0] = *h;
    for t in 0..64 {
        vars[t + 1] = round(vars[t], t, w[t]);
    }
    let mut h_out = [0u32; 8];
    for i in 0..8 {
        h_out[i] = h[i].wrapping_add(vars[64][i]);
    }
    CompressionTrace { h_in: *h, w, vars, h_out }
}

/// [`compress_trace`]'s `h_out`, in place.
pub fn compress(h: &mut [u32; 8], block: &[u8; 64]) {
    let v = schedule(block).iter().enumerate().fold(*h, |v, (t, &w)| round(v, t, w));
    for (x, y) in h.iter_mut().zip(v) {
        *x = x.wrapping_add(y);
    }
}

/// §5.1.1 padding: `M || 1 || 0^k || len64`, as whole 64-byte blocks.
pub fn pad(msg: &[u8]) -> Vec<[u8; 64]> {
    let mut m = msg.to_vec();
    m.push(0x80);
    while m.len() % 64 != 56 {
        m.push(0);
    }
    m.extend_from_slice(&((msg.len() as u64).wrapping_mul(8)).to_be_bytes());
    m.chunks_exact(64).map(|c| c.try_into().expect("64 bytes")).collect()
}

/// Every compression of `SHA-256(msg)`, in order.
pub fn hash_trace(msg: &[u8]) -> Vec<CompressionTrace> {
    let mut h = H0;
    pad(msg)
        .iter()
        .map(|b| {
            let tr = compress_trace(&h, b);
            h = tr.h_out;
            tr
        })
        .collect()
}

fn digest_bytes(h: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, x) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_be_bytes());
    }
    out
}

/// Incremental SHA-256.
#[derive(Clone, Debug)]
pub struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub fn new() -> Self {
        Self { h: H0, buf: [0; 64], buf_len: 0, total: 0 }
    }

    pub fn update(&mut self, mut data: &[u8]) -> &mut Self {
        self.total = self.total.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let b = self.buf;
                compress(&mut self.h, &b);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            compress(&mut self.h, data[..64].try_into().expect("64 bytes"));
            data = &data[64..];
        }
        self.buf[..data.len()].copy_from_slice(data);
        self.buf_len += data.len();
        self
    }

    pub fn finalize(&self) -> [u8; 32] {
        let mut h = self.h;
        // §5.1.1 padding of the buffered bytes: a second block when the length does not fit the first.
        let mut block = [0u8; 64];
        block[..self.buf_len].copy_from_slice(&self.buf[..self.buf_len]);
        block[self.buf_len] = 0x80;
        if self.buf_len >= 56 {
            compress(&mut h, &block);
            block = [0u8; 64];
        }
        block[56..].copy_from_slice(&self.total.wrapping_mul(8).to_be_bytes());
        compress(&mut h, &block);
        digest_bytes(&h)
    }
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    Sha256::new().update(data).finalize()
}

/// RFC 2104 HMAC-SHA-256.
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k = [0u8; 64];
    if key.len() > 64 {
        k[..32].copy_from_slice(&sha256(key));
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let inner = Sha256::new().update(&k.map(|b| b ^ 0x36)).update(msg).finalize();
    Sha256::new().update(&k.map(|b| b ^ 0x5c)).update(&inner).finalize()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hex;

    #[test]
    fn sha256_fips_180_examples() {
        // FIPS 180-4 / NIST CSRC example values.
        assert_eq!(sha256(b"abc").to_vec(), hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
        assert_eq!(sha256(b"").to_vec(), hex("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"));
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq").to_vec(),
            hex("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        );
        let million_a = vec![b'a'; 1_000_000];
        assert_eq!(sha256(&million_a).to_vec(), hex("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"));
    }

    #[test]
    fn sha256_abc_round_trace_matches_fips_example() {
        // FIPS 180-4 example "abc": a..h after round t = 0 and t = 63.
        let tr = &hash_trace(b"abc")[0];
        assert_eq!(tr.vars[1], [0x5D6AEBCD, 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xFA2A4622, 0x510E527F, 0x9B05688C, 0x1F83D9AB]);
        assert_eq!(tr.vars[64], [0x506E3058, 0xD39A2165, 0x04D24D6C, 0xB85E2CE9, 0x5EF50F24, 0xFB121210, 0x948D25B6, 0x961F4894]);
    }

    #[test]
    fn incremental_matches_one_shot_at_every_split() {
        let data: Vec<u8> = (0..300u32).map(|i| (i * 7 + 3) as u8).collect();
        for split in [0, 1, 55, 56, 63, 64, 65, 128, 299, 300] {
            let mut h = Sha256::new();
            h.update(&data[..split]).update(&data[split..]);
            assert_eq!(h.finalize(), sha256(&data), "split {split}");
        }
        // The hasher against the traced blocks of `pad`, at every length up to two blocks and a tail.
        for n in 0..=130 {
            let blocks = hash_trace(&data[..n]);
            assert_eq!(digest_bytes(&blocks.last().expect("block").h_out), sha256(&data[..n]), "{n} bytes");
        }
    }

    #[test]
    fn hmac_rfc4231_case_2() {
        assert_eq!(
            hmac_sha256(b"Jefe", b"what do ya want for nothing?").to_vec(),
            hex("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
        );
    }

    #[test]
    fn regression_one_bit_message_flip_changes_digest() {
        let mut m = b"abc".to_vec();
        m[1] ^= 1;
        assert_ne!(sha256(&m).to_vec(), hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
    }

    #[test]
    fn regression_forged_round_state_breaks_trace_consistency() {
        let mut tr = compress_trace(&H0, &pad(b"abc")[0]);
        tr.vars[30][4] ^= 1;
        let replay = |tr: &CompressionTrace| {
            (0..64).all(|t| {
                let [a, b, c, d, e, f, g, hh] = tr.vars[t];
                let t1 = hh.wrapping_add(big_sigma1(e)).wrapping_add(ch(e, f, g)).wrapping_add(K[t]).wrapping_add(tr.w[t]);
                let t2 = big_sigma0(a).wrapping_add(maj(a, b, c));
                tr.vars[t + 1] == [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
            })
        };
        assert!(!replay(&tr));
        assert!(replay(&compress_trace(&H0, &pad(b"abc")[0])));
    }
}
