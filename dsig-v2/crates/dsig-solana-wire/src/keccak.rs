//! Native Solana `sol_keccak256` syscall oracle with bit-for-bit identical pure-Rust Keccak-256
//! (`0x01` Keccak padding, `r = 136`, `c = 64`) fallback on host targets.

/// 32-byte Keccak-256 digest.
pub type Digest = [u8; 32];

/// Hash oracle interface shared identically between on-chain SBF (`SolKeccak256`) and host
/// (`HostKeccak256`).
pub trait Keccak256Oracle {
    /// Hash one contiguous byte slice (optimal `k = 1` syscall cost on Solana SBF).
    fn keccak256(&self, data: &[u8]) -> Digest;

    /// Hash multiple byte slices in order without requiring heap concatenation.
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest;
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
        let slice = SolSlice { ptr: data.as_ptr(), len: data.len() as u64 };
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
        let mut descs = [SolSlice { ptr: core::ptr::null(), len: 0 }; MAX_SLICES];
        let mut i = 0;
        while i < slices.len() {
            descs[i] = SolSlice { ptr: slices[i].as_ptr(), len: slices[i].len() as u64 };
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

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

#[inline]
fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                st[x + 5 * y] ^= d;
            }
        }
        let mut cur = st[1];
        for i in 0..24 {
            let next = st[PI[i]];
            st[PI[i]] = cur.rotate_left(RHO[i]);
            cur = next;
        }
        for y in 0..5 {
            let base = 5 * y;
            let t = [st[base], st[base + 1], st[base + 2], st[base + 3], st[base + 4]];
            for x in 0..5 {
                st[base + x] = t[x] ^ ((!t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        st[0] ^= rc;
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
        Self { st: [0u64; 25], buf: [0u8; 136], pos: 0 }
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
        assert_eq!(HostKeccak256.keccak256_slices(&[b"a", b"bc"]), host_keccak256(b"abc"));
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
    }
}
