//! Native Solana `sol_keccak256` syscall oracle with bit-for-bit identical pure-Rust Keccak-256
//! (`0x01` Keccak padding, `r = 136`, `c = 64`) fallback on host targets.

/// 32-byte Keccak-256 digest (`Everyday80`).
pub type Digest = [u8; 32];

/// 48-byte (`384`-bit) domain-separated double-Keccak-256 digest (`Standard128`).
pub type Digest48 = [u8; 48];

/// Byte width of an `Everyday80` Keccak-256 digest (`32 B`).
pub const DIGEST32_BYTES: usize = 32;
/// Byte width of a `Standard128` double-Keccak-256 digest (`48 B`, `384` bits).
pub const DIGEST48_BYTES: usize = 48;

/// Hash oracle interface shared identically between on-chain SBF (`SolKeccak256`) and host
/// (`HostKeccak256`).
pub trait Keccak256Oracle {
    /// Hash one contiguous byte slice (optimal `k = 1` syscall cost on Solana SBF).
    fn keccak256(&self, data: &[u8]) -> Digest;

    /// Hash multiple byte slices in order without requiring heap concatenation.
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest;

    /// Domain-separated `384`-bit (`48 B`) digest built strictly from two native `keccak256` calls:
    /// `keccak256(0x00 || data) || keccak256(0x01 || data)[..16]`.
    #[inline]
    fn keccak384(&self, data: &[u8]) -> Digest48 {
        let d0 = self.keccak256_slices(&[&[0x00u8], data]);
        let d1 = self.keccak256_slices(&[&[0x01u8], data]);
        let mut out = [0u8; DIGEST48_BYTES];
        out[..32].copy_from_slice(&d0);
        out[32..48].copy_from_slice(&d1[..16]);
        out
    }

    /// Domain-separated `384`-bit (`48 B`) digest over up to `7` slices (zero heap allocation).
    #[inline]
    fn keccak384_slices(&self, slices: &[&[u8]]) -> Digest48 {
        assert!(slices.len() <= 7);
        let mut s0: [&[u8]; 8] = [&[]; 8];
        let mut s1: [&[u8]; 8] = [&[]; 8];
        s0[0] = &[0x00u8];
        s1[0] = &[0x01u8];
        let mut i = 0;
        while i < slices.len() {
            s0[i + 1] = slices[i];
            s1[i + 1] = slices[i];
            i += 1;
        }
        let d0 = self.keccak256_slices(&s0[..slices.len() + 1]);
        let d1 = self.keccak256_slices(&s1[..slices.len() + 1]);
        let mut out = [0u8; DIGEST48_BYTES];
        out[..32].copy_from_slice(&d0);
        out[32..48].copy_from_slice(&d1[..16]);
        out
    }
}

/// The Solana Keccak syscall charges roughly half a CU per byte.
/// Leave header/dispatch room under the 1.4M transaction ceiling. An
/// oversized key is always frozen in two immutable halves, each at most
/// 2 MiB for MAX_VK_BYTES. This policy is specific to Solana key accounts.
pub const SBF_VK_SINGLE_HASH_LIMIT: usize = 2_790_000;

pub fn sbf_vk_leaf(h: &impl Keccak256Oracle, payload: &[u8], right: bool) -> Digest {
    let (lo, hi) = payload.split_at(payload.len() / 2);
    h.keccak256_slices(&[
        b"DRG/SBF/VK/LEAF/v1",
        &(payload.len() as u64).to_le_bytes(),
        &[right as u8],
        if right { hi } else { lo },
    ])
}

pub fn sbf_vk_root(h: &impl Keccak256Oracle, len: usize, left: &Digest, right: &Digest) -> Digest {
    h.keccak256_slices(&[
        b"DRG/SBF/VK/ROOT/v1",
        &(len as u64).to_le_bytes(),
        left,
        right,
    ])
}

/// Digest to pin in the Solana pool, proof transcript, stage and receipt.
/// EVM fixtures keep their existing flat Keccak digest even at large sizes.
pub fn sbf_vk_digest(h: &impl Keccak256Oracle, payload: &[u8]) -> Digest {
    if payload.len() <= SBF_VK_SINGLE_HASH_LIMIT {
        return h.keccak256(payload);
    }
    sbf_vk_root(
        h,
        payload.len(),
        &sbf_vk_leaf(h, payload, false),
        &sbf_vk_leaf(h, payload, true),
    )
}

/// Solana SBF native `sol_keccak256` syscall backend (`target_os = "solana"`).
#[cfg(target_os = "solana")]
#[derive(Clone, Copy, Debug, Default)]
pub struct SolKeccak256;

#[cfg(target_os = "solana")]
#[derive(Clone, Copy)]
#[repr(C)]
struct SolSlice {
    ptr: *const u8,
    len: u64,
}

#[cfg(target_os = "solana")]
impl Keccak256Oracle for SolKeccak256 {
    #[inline(always)]
    fn keccak256(&self, data: &[u8]) -> Digest {
        let slice = SolSlice {
            ptr: data.as_ptr(),
            len: data.len() as u64,
        };
        let mut out = core::mem::MaybeUninit::<Digest>::uninit();
        // SAFETY: `slice` points to a valid 1-element `VmSlice<u8>` and `out` is 32 writable bytes.
        unsafe {
            pinocchio::syscalls::sol_keccak256(
                (&slice as *const SolSlice).cast::<u8>(),
                1,
                out.as_mut_ptr().cast::<u8>(),
            );
            out.assume_init()
        }
    }

    #[inline(always)]
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest {
        const MAX_SLICES: usize = 8;
        assert!(slices.len() <= MAX_SLICES);
        let mut descs = [SolSlice {
            ptr: core::ptr::null(),
            len: 0,
        }; MAX_SLICES];
        let mut i = 0;
        while i < slices.len() {
            descs[i] = SolSlice {
                ptr: slices[i].as_ptr(),
                len: slices[i].len() as u64,
            };
            i += 1;
        }
        let mut out = core::mem::MaybeUninit::<Digest>::uninit();
        // SAFETY: `descs[..slices.len()]` holds valid `VmSlice<u8>` descriptors and `out` is 32 bytes.
        unsafe {
            pinocchio::syscalls::sol_keccak256(
                descs.as_ptr().cast::<u8>(),
                slices.len() as u64,
                out.as_mut_ptr().cast::<u8>(),
            );
            out.assume_init()
        }
    }
}

/// Pure-Rust Keccak-256 (`0x01` padding) matching Solana `sol_keccak256` bit-for-bit.
#[derive(Clone, Copy, Debug, Default)]
pub struct HostKeccak256;

const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

#[inline(always)]
const fn keccak_round(a: &mut [u64; 25], rc: u64) {
    let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

    let d0 = c4 ^ c1.rotate_left(1);
    let d1 = c0 ^ c2.rotate_left(1);
    let d2 = c1 ^ c3.rotate_left(1);
    let d3 = c2 ^ c4.rotate_left(1);
    let d4 = c3 ^ c0.rotate_left(1);

    let b00 = a[0] ^ d0;
    let b01 = (a[6] ^ d1).rotate_left(44);
    let b02 = (a[12] ^ d2).rotate_left(43);
    let b03 = (a[18] ^ d3).rotate_left(21);
    let b04 = (a[24] ^ d4).rotate_left(14);
    let b05 = (a[3] ^ d3).rotate_left(28);
    let b06 = (a[9] ^ d4).rotate_left(20);
    let b07 = (a[10] ^ d0).rotate_left(3);
    let b08 = (a[16] ^ d1).rotate_left(45);
    let b09 = (a[22] ^ d2).rotate_left(61);
    let b10 = (a[1] ^ d1).rotate_left(1);
    let b11 = (a[7] ^ d2).rotate_left(6);
    let b12 = (a[13] ^ d3).rotate_left(25);
    let b13 = (a[19] ^ d4).rotate_left(8);
    let b14 = (a[20] ^ d0).rotate_left(18);
    let b15 = (a[4] ^ d4).rotate_left(27);
    let b16 = (a[5] ^ d0).rotate_left(36);
    let b17 = (a[11] ^ d1).rotate_left(10);
    let b18 = (a[17] ^ d2).rotate_left(15);
    let b19 = (a[23] ^ d3).rotate_left(56);
    let b20 = (a[2] ^ d2).rotate_left(62);
    let b21 = (a[8] ^ d3).rotate_left(55);
    let b22 = (a[14] ^ d4).rotate_left(39);
    let b23 = (a[15] ^ d0).rotate_left(41);
    let b24 = (a[21] ^ d1).rotate_left(2);

    a[0] = b00 ^ ((!b01) & b02) ^ rc;
    a[1] = b01 ^ ((!b02) & b03);
    a[2] = b02 ^ ((!b03) & b04);
    a[3] = b03 ^ ((!b04) & b00);
    a[4] = b04 ^ ((!b00) & b01);

    a[5] = b05 ^ ((!b06) & b07);
    a[6] = b06 ^ ((!b07) & b08);
    a[7] = b07 ^ ((!b08) & b09);
    a[8] = b08 ^ ((!b09) & b05);
    a[9] = b09 ^ ((!b05) & b06);

    a[10] = b10 ^ ((!b11) & b12);
    a[11] = b11 ^ ((!b12) & b13);
    a[12] = b12 ^ ((!b13) & b14);
    a[13] = b13 ^ ((!b14) & b10);
    a[14] = b14 ^ ((!b10) & b11);

    a[15] = b15 ^ ((!b16) & b17);
    a[16] = b16 ^ ((!b17) & b18);
    a[17] = b17 ^ ((!b18) & b19);
    a[18] = b18 ^ ((!b19) & b15);
    a[19] = b19 ^ ((!b15) & b16);

    a[20] = b20 ^ ((!b21) & b22);
    a[21] = b21 ^ ((!b22) & b23);
    a[22] = b22 ^ ((!b23) & b24);
    a[23] = b23 ^ ((!b24) & b20);
    a[24] = b24 ^ ((!b20) & b21);
}

#[inline]
pub(crate) fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &RC {
        keccak_round(st, rc);
    }
}

/// Streaming pure-Rust Keccak-256 (`rate = 136`, `0x01` pad).
struct Keccak256State {
    st: [u64; 25],
    buf: [u8; 136],
    pos: usize,
}

impl Keccak256State {
    const fn new() -> Self {
        Self {
            st: [0u64; 25],
            buf: [0u8; 136],
            pos: 0,
        }
    }

    fn absorb_block(&mut self) {
        for i in 0..17 {
            let off = 8 * i;
            let w = u64::from_le_bytes([
                self.buf[off],
                self.buf[off + 1],
                self.buf[off + 2],
                self.buf[off + 3],
                self.buf[off + 4],
                self.buf[off + 5],
                self.buf[off + 6],
                self.buf[off + 7],
            ]);
            self.st[i] ^= w;
        }
        keccak_f1600(&mut self.st);
    }

    fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            let take = (136 - self.pos).min(data.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[..take]);
            self.pos += take;
            data = &data[take..];
            if self.pos == 136 {
                self.absorb_block();
                self.pos = 0;
            }
        }
    }

    fn finalize(mut self) -> Digest {
        self.buf[self.pos..136].fill(0);
        self.buf[self.pos] ^= 0x01;
        self.buf[135] ^= 0x80;
        self.absorb_block();
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.st[i].to_le_bytes());
        }
        out
    }
}

impl Keccak256Oracle for HostKeccak256 {
    #[inline]
    fn keccak256(&self, data: &[u8]) -> Digest {
        let mut st = Keccak256State::new();
        st.update(data);
        st.finalize()
    }

    #[inline]
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest {
        let mut st = Keccak256State::new();
        for s in slices {
            st.update(s);
        }
        st.finalize()
    }
}

/// Convenience helper for host code.
#[inline]
pub fn host_keccak256(data: &[u8]) -> Digest {
    HostKeccak256.keccak256(data)
}

/// Convenience helper for host `384`-bit (`48 B`) domain-separated double-Keccak-256 digests.
#[inline]
pub fn host_keccak384(data: &[u8]) -> Digest48 {
    HostKeccak256.keccak384(data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keccak256_matches_standard_vectors() {
        assert_eq!(
            host_keccak256(b""),
            [
                0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7,
                0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04,
                0x5d, 0x85, 0xa4, 0x70,
            ]
        );
        assert_eq!(
            host_keccak256(b"abc"),
            [
                0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f, 0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8,
                0xd6, 0x67, 0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36, 0xec, 0x44, 0xf5, 0x8f,
                0xa1, 0x2d, 0x6c, 0x45,
            ]
        );
        assert_eq!(
            HostKeccak256.keccak256_slices(&[b"a", b"bc"]),
            host_keccak256(b"abc")
        );
    }

    #[test]
    fn keccak256_cross_checks_dsig_field_at_rate_boundaries() {
        let mut input = [0u8; 273];
        for (i, byte) in input.iter_mut().enumerate() {
            *byte = (31 * i + 7) as u8;
        }
        for len in [0, 1, 135, 136, 137, 271, 273] {
            assert_eq!(
                host_keccak256(&input[..len]),
                dsig_field::keccak::keccak256(&input[..len]),
                "length {len}",
            );
        }
        let split = HostKeccak256.keccak256_slices(&[&input[..1], &input[1..137], &input[137..]]);
        assert_eq!(split, dsig_field::keccak::keccak256(&input));

        // 48-byte S128 double-Keccak-256 matches slice splitting and is domain-separated from keccak256.
        let d48 = host_keccak384(&input);
        let d48_split =
            HostKeccak256.keccak384_slices(&[&input[..1], &input[1..137], &input[137..]]);
        assert_eq!(d48, d48_split);
        assert_ne!(&d48[..32], &host_keccak256(&input)[..]);
    }
}

#[cfg(test)]
#[test]
fn sbf_vk_digest_binds_both_halves_and_length() {
    extern crate std;
    let h = HostKeccak256;
    let mut p = std::vec![0u8; SBF_VK_SINGLE_HASH_LIMIT + 1];
    let small = &p[..SBF_VK_SINGLE_HASH_LIMIT];
    assert_eq!(sbf_vk_digest(&h, small), h.keccak256(small));
    let left = sbf_vk_leaf(&h, &p, false);
    let right = sbf_vk_leaf(&h, &p, true);
    let root = sbf_vk_digest(&h, &p);
    assert_eq!(root, sbf_vk_root(&h, p.len(), &left, &right));
    assert_ne!(root, sbf_vk_root(&h, p.len(), &right, &left));
    assert_ne!(root, sbf_vk_root(&h, p.len() - 1, &left, &right));
    p[0] = 1;
    assert_ne!(root, sbf_vk_digest(&h, &p));
    p[0] = 0;
    *p.last_mut().unwrap() = 1;
    assert_ne!(root, sbf_vk_digest(&h, &p));
}
