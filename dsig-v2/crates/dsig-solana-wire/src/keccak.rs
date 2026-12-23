//! Keccak-256 (`0x01` padding) behind one trait: the `sol_keccak256` syscall on Solana, `dsig_field`'s on a host.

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
    /// Hash one contiguous byte slice (one syscall slice on Solana).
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

/// Keccak-256 of `dsig_field`, the same function as Solana's `sol_keccak256`.
#[derive(Clone, Copy, Debug, Default)]
pub struct HostKeccak256;

impl Keccak256Oracle for HostKeccak256 {
    #[inline]
    fn keccak256(&self, data: &[u8]) -> Digest {
        dsig_field::keccak::keccak256(data)
    }

    #[inline]
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest {
        let mut st = dsig_field::keccak::Keccak256::new();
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
    fn slices_hash_as_their_concatenation() {
        let mut input = [0u8; 273];
        for (i, byte) in input.iter_mut().enumerate() {
            *byte = (31 * i + 7) as u8;
        }
        let split = HostKeccak256.keccak256_slices(&[&input[..1], &input[1..137], &input[137..]]);
        assert_eq!(split, host_keccak256(&input));

        // 48-byte S128 double-Keccak-256 matches slice splitting and is domain-separated from keccak256.
        let d48 = host_keccak384(&input);
        let d48_split =
            HostKeccak256.keccak384_slices(&[&input[..1], &input[1..137], &input[137..]]);
        assert_eq!(d48, d48_split);
        assert_ne!(&d48[..32], &host_keccak256(&input)[..]);
    }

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
}
