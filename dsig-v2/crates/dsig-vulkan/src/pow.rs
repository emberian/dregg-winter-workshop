//! Vulkan 1.2 SPIR-V proof-of-work grinder (`turboshake_pow_grind.comp`) of the `TurboSHAKE256`
//! duplex and of the Keccak-256 chain.
//!
//! Sweeps contiguous nonce windows strictly in increasing `base_nonce` order and reduces via
//! workgroup shared-memory `atomicMin` + global `atomicMin` on the 32-bit in-window offset, so
//! the returned `u64` nonce is mathematically guaranteed to be the exact canonical lowest winning
//! nonce matching sequential CPU search `0, 1, 2, ...` bit-for-bit.

use dsig_field::keccak::State;

use crate::{Device, Error, Kernel, Step, to_u32, words_as_bytes};

/// Optimal nonce batch size per submission: small enough to avoid overshooting lucky low nonces
/// under out-of-order GPU workgroup scheduling, large enough to saturate all compute units (`64K..1M`).
#[inline]
fn batch_size_for_bits(bits: u32) -> u32 {
    match bits {
        0 => 1,
        1..=16 => 1 << 16,      // 65,536 nonces (~0.1 ms)
        17..=19 => 1 << 18,     // 262,144 nonces (~0.35 ms)
        20..=21 => 1 << 19,     // 524,288 nonces (~0.65 ms)
        _ => 1 << 20,           // 1,048,576 nonces (~1.2 ms)
    }
}

impl Device {
    /// Find the exact smallest `u64` nonce `n` such that XORing `n` into `base[nonce_word]` and
    /// permuting with `Keccak-p[1600, rounds]` (12 or 24) yields `state[0] & low_mask(bits) == 0`:
    /// the trials of [`dsig_field::duplex::PowGrindAccelerator`], `nonce_word == 16` included.
    ///
    /// Returns `(winning_nonce, cumulative_gpu_kernel_ms)`. Zero silent CPU fallback.
    pub fn keccak_pow_grind(
        &self,
        base: &State,
        nonce_word: usize,
        rounds: usize,
        bits: u32,
    ) -> Result<(u64, f64), Error> {
        if nonce_word > 16 {
            return Err(Error::Shape(format!("PoW nonce_word {nonce_word} > 16")));
        }
        if rounds != 12 && rounds != 24 {
            return Err(Error::Shape(format!("PoW over {rounds} rounds")));
        }
        if bits > 64 {
            return Err(Error::Shape(format!("PoW bits {bits} > 64")));
        }
        if bits == 0 {
            return Ok((0, 0.0));
        }

        let mask = u64::MAX >> (64 - bits);
        let mask_lo = mask as u32;
        let mask_hi = (mask >> 32) as u32;
        let batch_cap = batch_size_for_bits(bits);
        let max_wg = (self.info().max_work_group_count_x as usize).min(65535).max(1);

        let base_buf = self.buffer(25 * 8)?;
        let out_buf = self.buffer(4)?;
        let init_sentinel = u32::MAX.to_le_bytes();

        // Upload the 200-byte transcript prefix state once; sweep windows in increasing nonce order.
        self.run_with(&[Step::Upload(&base_buf, words_as_bytes(base))], |_| ())?;

        let mut base_nonce = 0u64;
        let mut total_kernel_ms = 0.0f64;

        loop {
            let remaining = u64::MAX - base_nonce;
            let batch = (batch_cap as u64).min(remaining.max(1)) as u32;
            let groups = to_u32((batch as usize).div_ceil(64).clamp(1, max_wg), "pow workgroups")?;
            let push = [
                base_nonce as u32,
                (base_nonce >> 32) as u32,
                mask_lo,
                mask_hi,
                batch,
                nonce_word as u32,
                24 - rounds as u32,
                0,
            ];

            let best_off = self.run_with(
                &[
                    Step::Upload(&out_buf, &init_sentinel),
                    Step::TimerStart,
                    Step::Dispatch8(
                        Kernel::TurboShakePowGrind,
                        vec![&base_buf, &out_buf],
                        push,
                        groups,
                    ),
                    Step::TimerStop,
                    Step::Download(&out_buf, 0, 4),
                ],
                |slices| u32::from_le_bytes(slices[0][0..4].try_into().unwrap()),
            )?;
            total_kernel_ms += self.last_kernel_ms().unwrap_or(0.0);

            if best_off != u32::MAX {
                return Ok((base_nonce + best_off as u64, total_kernel_ms));
            }
            match base_nonce.checked_add(batch as u64) {
                Some(next) if next < u64::MAX => base_nonce = next,
                _ => {
                    return Err(Error::Shape(format!(
                        "PoW search exhausted u64 nonce space for bits={bits}"
                    )));
                }
            }
        }
    }
}
