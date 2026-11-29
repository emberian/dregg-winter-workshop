//! `Keccak-p[1600, n_r]`, the Keccak-256 hash (24 rounds, Ethereum padding `0x01`) and
//! RFC 9861 TurboSHAKE256 (the last 12 rounds, capacity 512 bits, rate 136 bytes).
//!
//! The commitment digest is TurboSHAKE256 truncated to [`DIGEST_BYTES`] = 50 bytes (400 bits):
//! two children are 100 bytes, under the 136-byte rate, so an internal Merkle node costs one
//! 12-round permutation.

pub mod bitsliced;

/// Lanes of the state, `A[x + 5y]`.
pub type State = [u64; 25];

/// Round constants of `Keccak-f[1600]`, round 0 first.
pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// `RHO[x + 5y]`: the rotation of lane `(x, y)`.
pub const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// `PI_SRC[i]`: after `pi`, lane `i = x + 5y` holds the (rotated) lane `PI_SRC[i]`, i.e.
/// `B[x, y] = A[(x + 3y) mod 5, x]`.
pub const PI_SRC: [usize; 25] = {
    let mut t = [0; 25];
    let mut i = 0;
    while i < 25 {
        let (x, y) = (i % 5, i / 5);
        t[i] = (x + 3 * y) % 5 + 5 * x;
        i += 1;
    }
    t
};

/// One round of `Keccak-f[1600]` with round constant `rc`.
#[inline(always)]
pub fn round(a: &mut State, rc: u64) {
    let mut c = [0u64; 5];
    for x in 0..5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    }
    for x in 0..5 {
        let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        for y in 0..5 {
            a[x + 5 * y] ^= d;
        }
    }
    let mut b = [0u64; 25];
    for i in 0..25 {
        let src = PI_SRC[i];
        b[i] = a[src].rotate_left(RHO[src]);
    }
    for y in 0..5 {
        for x in 0..5 {
            a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        }
    }
    a[0] ^= rc;
}

#[inline(always)]
fn count_permutations(rounds: usize, n: u64) {
    crate::opcount::count(if rounds == 12 { crate::opcount::Op::Permutation12 } else { crate::opcount::Op::Permutation24 }, n);
}

/// `Keccak-p[1600, rounds]`: the LAST `rounds` rounds of `Keccak-f[1600]`.
#[inline]
pub fn keccak_p(a: &mut State, rounds: usize) {
    count_permutations(rounds, 1);
    for &rc in &RC[24 - rounds..] {
        round(a, rc);
    }
}

/// `Keccak-f[1600]`.
#[inline]
pub fn keccak_f(a: &mut State) {
    keccak_p(a, 24);
}

/// Four independent `Keccak-p[1600, rounds]` instances, lane-interleaved so the compiler can
/// keep each lane operation in one vector register.
pub fn keccak_p_x4(states: &mut [State; 4], rounds: usize) {
    count_permutations(rounds, 4);
    let mut a = [[0u64; 4]; 25];
    for (i, lane) in a.iter_mut().enumerate() {
        *lane = [states[0][i], states[1][i], states[2][i], states[3][i]];
    }
    let xor = |p: [u64; 4], q: [u64; 4]| [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2], p[3] ^ q[3]];
    let rot = |p: [u64; 4], r: u32| p.map(|v| v.rotate_left(r));
    for &rc in &RC[24 - rounds..] {
        let mut c = [[0u64; 4]; 5];
        for x in 0..5 {
            c[x] = xor(xor(xor(a[x], a[x + 5]), xor(a[x + 10], a[x + 15])), a[x + 20]);
        }
        for x in 0..5 {
            let d = xor(c[(x + 4) % 5], rot(c[(x + 1) % 5], 1));
            for y in 0..5 {
                a[x + 5 * y] = xor(a[x + 5 * y], d);
            }
        }
        let mut b = [[0u64; 4]; 25];
        for i in 0..25 {
            b[i] = rot(a[PI_SRC[i]], RHO[PI_SRC[i]]);
        }
        for y in 0..5 {
            for x in 0..5 {
                let (p, q, r) = (b[x + 5 * y], b[(x + 1) % 5 + 5 * y], b[(x + 2) % 5 + 5 * y]);
                a[x + 5 * y] = [0, 1, 2, 3].map(|k| p[k] ^ (!q[k] & r[k]));
            }
        }
        a[0] = a[0].map(|v| v ^ rc);
    }
    for (i, lane) in a.iter().enumerate() {
        for k in 0..4 {
            states[k][i] = lane[k];
        }
    }
}

/// Rate of Keccak-256 and TurboSHAKE256, in bytes.
pub const RATE: usize = 136;

/// A byte-oriented sponge over `Keccak-p[1600, rounds]` with rate [`RATE`].
#[derive(Clone)]
pub struct Sponge {
    state: State,
    pos: usize,
    rounds: usize,
}

impl Sponge {
    pub const fn new(rounds: usize) -> Self {
        Self { state: [0; 25], pos: 0, rounds }
    }

    #[inline(always)]
    fn xor_byte(&mut self, i: usize, b: u8) {
        self.state[i / 8] ^= (b as u64) << (8 * (i % 8));
    }

    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            if self.pos == 0 && data.len() >= RATE {
                for (lane, chunk) in self.state.iter_mut().zip(data[..RATE].chunks_exact(8)) {
                    *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
                keccak_p(&mut self.state, self.rounds);
                data = &data[RATE..];
                continue;
            }
            let take = (RATE - self.pos).min(data.len());
            let mut k = 0;
            while k < take {
                let at = self.pos + k;
                if at.is_multiple_of(8) && take - k >= 8 {
                    self.state[at / 8] ^= u64::from_le_bytes(data[k..k + 8].try_into().unwrap());
                    k += 8;
                } else {
                    self.xor_byte(at, data[k]);
                    k += 1;
                }
            }
            self.pos += take;
            data = &data[take..];
            if self.pos == RATE {
                keccak_p(&mut self.state, self.rounds);
                self.pos = 0;
            }
        }
        self
    }

    /// Pad with `domain` (`0x01` for Keccak, the TurboSHAKE domain byte otherwise) and the final
    /// `0x80`, permute, and squeeze `out.len()` bytes.
    pub fn finalize_into(mut self, domain: u8, out: &mut [u8]) {
        self.xor_byte(self.pos, domain);
        self.xor_byte(RATE - 1, 0x80);
        keccak_p(&mut self.state, self.rounds);
        let mut written = 0;
        while written < out.len() {
            let take = RATE.min(out.len() - written);
            for k in 0..take {
                out[written + k] = (self.state[k / 8] >> (8 * (k % 8))) as u8;
            }
            written += take;
            if written < out.len() {
                keccak_p(&mut self.state, self.rounds);
            }
        }
    }
}

/// An incremental Keccak-256 hasher (the pre-standard padding used by Ethereum).
#[derive(Clone)]
pub struct Keccak256(Sponge);

impl Default for Keccak256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Keccak256 {
    pub const fn new() -> Self {
        Self(Sponge::new(24))
    }

    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        self.0.absorb(data);
        self
    }

    pub fn finalize(&self) -> [u8; 32] {
        let mut out = [0; 32];
        self.0.clone().finalize_into(0x01, &mut out);
        out
    }
}

/// `keccak256(data)`.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    Keccak256::new().update(data).finalize()
}

/// `TurboSHAKE256(data, domain, out.len())` (RFC 9861), `domain` in `0x01..=0x7F`.
pub fn turboshake256(data: &[u8], domain: u8, out: &mut [u8]) {
    debug_assert!((0x01..=0x7F).contains(&domain));
    let mut s = Sponge::new(12);
    s.absorb(data);
    s.finalize_into(domain, out);
}

/// Permutations a padded absorb of `len` bytes costs (rate 136, at least one padding byte).
pub const fn permutations(len: usize) -> usize {
    len / RATE + 1
}

/// The 400-bit commitment digest.
pub const DIGEST_BYTES: usize = 50;
pub type Digest = [u8; DIGEST_BYTES];

/// Every TurboSHAKE domain byte used in the workspace. Each purpose owns exactly one byte
/// (RFC 9861 allows `0x01..=0x7F`); a new purpose adds a constant here and to [`DOMAINS`].
pub const DOMAIN_LEAF: u8 = 0x1A;
pub const DOMAIN_NODE: u8 = 0x1B;
pub const DOMAIN_TRANSCRIPT: u8 = 0x1C;
/// The seeded randomness stream of [`crate::rng`].
pub const DOMAIN_RNG: u8 = 0x1D;
/// The pin of a canonical PIOP descriptor.
pub const DOMAIN_DESCRIPTOR_PIN: u8 = 0x1E;
/// The binding digest of the ideal column oracle.
pub const DOMAIN_IDEAL_ORACLE: u8 = 0x1F;
/// The pairwise correlated-randomness streams of threshold signing.
pub const DOMAIN_MPC_STREAM: u8 = 0x20;
/// The pin of a deterministic CBOR (RFC 8949 §4.2) PIOP descriptor.
pub const DOMAIN_DESCRIPTOR_DCBOR_PIN: u8 = 0x21;
/// The registry, for the distinctness test.
pub const DOMAINS: [u8; 8] = [
    DOMAIN_LEAF,
    DOMAIN_NODE,
    DOMAIN_TRANSCRIPT,
    DOMAIN_RNG,
    DOMAIN_DESCRIPTOR_PIN,
    DOMAIN_IDEAL_ORACLE,
    DOMAIN_MPC_STREAM,
    DOMAIN_DESCRIPTOR_DCBOR_PIN,
];

/// A Merkle leaf: `TurboSHAKE256(data, DOMAIN_LEAF, 50)`.
pub fn hash_leaf(data: &[u8]) -> Digest {
    let mut out = [0; DIGEST_BYTES];
    turboshake256(data, DOMAIN_LEAF, &mut out);
    out
}

/// An internal Merkle node: one 12-round permutation on `left | right` (100 of 136 bytes).
#[inline]
pub fn hash_node(left: &Digest, right: &Digest) -> Digest {
    let mut state = [0u64; 25];
    let mut block = [0u8; RATE];
    block[..DIGEST_BYTES].copy_from_slice(left);
    block[DIGEST_BYTES..2 * DIGEST_BYTES].copy_from_slice(right);
    block[2 * DIGEST_BYTES] = DOMAIN_NODE;
    block[RATE - 1] |= 0x80;
    for (lane, chunk) in state.iter_mut().zip(block.chunks_exact(8)) {
        *lane = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    keccak_p(&mut state, 12);
    squeeze_digest(&state)
}

/// Four internal nodes at once.
pub fn hash_node_x4(pairs: [(&Digest, &Digest); 4]) -> [Digest; 4] {
    let mut states = [[0u64; 25]; 4];
    for (state, (l, r)) in states.iter_mut().zip(pairs) {
        let mut block = [0u8; RATE];
        block[..DIGEST_BYTES].copy_from_slice(l);
        block[DIGEST_BYTES..2 * DIGEST_BYTES].copy_from_slice(r);
        block[2 * DIGEST_BYTES] = DOMAIN_NODE;
        block[RATE - 1] |= 0x80;
        for (lane, chunk) in state.iter_mut().zip(block.chunks_exact(8)) {
            *lane = u64::from_le_bytes(chunk.try_into().unwrap());
        }
    }
    keccak_p_x4(&mut states, 12);
    states.map(|s| squeeze_digest(&s))
}

fn squeeze_digest(state: &State) -> Digest {
    let mut out = [0u8; DIGEST_BYTES];
    for (k, o) in out.iter_mut().enumerate() {
        *o = (state[k / 8] >> (8 * (k % 8))) as u8;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain_bytes_are_distinct_and_valid() {
        for (i, a) in DOMAINS.iter().enumerate() {
            assert!((0x01..=0x7F).contains(a));
            assert!(DOMAINS[i + 1..].iter().all(|b| b != a), "domain byte {a:#04x} is reused");
        }
    }

    fn hex(s: &str) -> Vec<u8> {
        let s: String = s.chars().filter(|c| c.is_ascii_hexdigit()).collect();
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    fn ptn(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i % 251) as u8).collect()
    }

    fn ts(m: &[u8], d: u8, len: usize) -> Vec<u8> {
        let mut out = vec![0; len];
        turboshake256(m, d, &mut out);
        out
    }

    #[test]
    fn keccak256_known_answers() {
        assert_eq!(
            keccak256(b"").to_vec(),
            hex("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        );
        assert_eq!(
            keccak256(b"abc").to_vec(),
            hex("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
        );
        // Multi-block absorb, incremental and one-shot agree.
        let long = ptn(1000);
        let mut h = Keccak256::new();
        for chunk in long.chunks(37) {
            h.update(chunk);
        }
        assert_eq!(h.finalize(), keccak256(&long));
    }

    #[test]
    fn turboshake256_rfc9861_vectors() {
        assert_eq!(
            ts(&[], 0x1F, 64),
            hex("367A329DAFEA871C7802EC67F905AE13C57695DC2C6663C61035F59A18F8E7DB11EDC0E12E91EA60EB6B32DF06DD7F002FBAFABB6E13EC1CC20D995547600DB0")
        );
        let long = ts(&[], 0x1F, 10032);
        assert_eq!(long[10000..].to_vec(), hex("ABEFA11630C66126924974268 5EC082F207265DCCF2F43534E9C61BA0C9D1D75"));
        assert_eq!(
            ts(&ptn(1), 0x1F, 64),
            hex("3E1712F928F8EAF1054632B2AA0A246ED8B0C378728F60BC970410155C28820E90CC90D8A3006AA2372C5C5EA176B0682BF22BAE7467AC94F74D43D39B0482E2")
        );
        assert_eq!(
            ts(&ptn(17), 0x1F, 64),
            hex("B3BAB0300E6A191FBE6137939835923578794EA54843F5011090FA2F3780A9E5CB22C59D78B40A0FBFF9E672C0FBE0970BD2C845091C6044D687054DA5D8E9C7")
        );
        assert_eq!(
            ts(&ptn(17 * 17), 0x1F, 64),
            hex("66B810DB8E90780424C0847372FDC95710882FDE31C6DF75BEB9D4CD9305CFCAE35E7B83E8B7E6EB4B78605880116316FE2C078A09B94AD7B8213C0A738B65C0")
        );
        assert_eq!(
            ts(&ptn(17 * 17 * 17), 0x1F, 64),
            hex("C74EBC919A5B3B0DD1228185BA02D29EF442D69D3D4276A93EFE0BF9A16A7DC0CD4EABADAB8CD7A5EDD96695F5D360ABE09E2C6511A3EC397DA3B76B9E1674FB")
        );
        assert_eq!(
            ts(&[0xFF; 3], 0x01, 64),
            hex("D21C6FBBF587FA2282F29AEA620175FB0257413AF78A0B1B2A87419CE031D933AE7A4D383327A8A17641A34F8A1D1003AD7DA6B72DBA84BB62FEF28F62F12424")
        );
        assert_eq!(
            ts(&[0xFF], 0x06, 64),
            hex("738D7B4E37D18B7F22AD1B5313E357E3DD7D07056A26A303C433FA3533455280F4F5A7D4F700EFB437FE6D281405E07BE32A0A972E22E63ADC1B090DAEFE004B")
        );
    }

    #[test]
    fn node_hash_is_turboshake_of_children() {
        let (l, r) = ([7u8; 50], [9u8; 50]);
        let mut cat = [0u8; 100];
        cat[..50].copy_from_slice(&l);
        cat[50..].copy_from_slice(&r);
        let mut expect = [0u8; 50];
        turboshake256(&cat, DOMAIN_NODE, &mut expect);
        assert_eq!(hash_node(&l, &r), expect);
        let four = hash_node_x4([(&l, &r), (&r, &l), (&l, &l), (&r, &r)]);
        assert_eq!(four[0], expect);
        assert_eq!(four[1], hash_node(&r, &l));
        assert_eq!(four[3], hash_node(&r, &r));
    }

    #[test]
    fn x4_matches_scalar() {
        let mut states = [[0u64; 25]; 4];
        for (k, s) in states.iter_mut().enumerate() {
            for (i, lane) in s.iter_mut().enumerate() {
                *lane = (k as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32);
            }
        }
        let mut expect = states;
        for s in expect.iter_mut() {
            keccak_f(s);
        }
        keccak_p_x4(&mut states, 24);
        assert_eq!(states, expect);
    }
}
