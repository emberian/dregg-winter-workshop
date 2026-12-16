//! Trusted local WebGPU device. Only for R=1, Everyday80 and two probes.
//! The GPU sees private verifier state. Nothing here belongs on the DPW stream.

use dark_pouw::{
    bonsai_ternary_pouw::IntWeight,
    stream_reinspire::{
        expand_ksk_a, expand_packed_a_block, LocalR1Adjoint, StreamError, StreamParams,
        StreamReinsPireProfile, Q_STREAM,
    },
    xof::Digest,
};

#[link(wasm_import_module = "gpu")]
extern "C" {
    fn contract(
        k: usize,
        n: usize,
        w: *const i8,
        polys: *const u64,
        probes: *const u64,
        dst: *mut u64,
    ) -> i32;
}

pub struct WebGpu;

impl LocalR1Adjoint for WebGpu {
    fn contract(
        &mut self,
        p: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        probes: &[u64],
        out: &mut [u64],
    ) -> Result<(), StreamError> {
        if *p != StreamReinsPireProfile::Everyday80.params()
            || (p.n, p.ell, p.z_bits) != (2048, 8, 8)
            || Q_STREAM != (1 << 58) - (9 << 28) + 1
            || !(p.n..=16 * p.n).contains(&w.k)
            || !(1..=16 * p.n).contains(&w.n)
            || w.k.checked_mul(w.n) != Some(w.w.len())
            || w.w.len() % 4 != 0
            || w.w.len() > 64 << 20
        {
            return Err(StreamError::Params);
        }
        let slots = w.n.div_ceil(p.n) * p.n;
        if probes.len() != 2 * slots || out.len() != 34 * slots {
            return Err(StreamError::Shape);
        }
        let polys: Vec<u64> = expand_ksk_a(seed, p)
            .into_iter()
            .chain((0..w.k.div_ceil(p.n)).map(|b| expand_packed_a_block(seed, p, layer, 1, p.n, b)))
            .flatten()
            .collect();
        // SAFETY: the synchronous host import holds no pointers after return.
        // The host copies the input slices to a private local worker and writes
        // exactly out.len() words. Rust checks the range and audits a full matrix.
        if unsafe {
            contract(
                w.k,
                w.n,
                w.w.as_ptr(),
                polys.as_ptr(),
                probes.as_ptr(),
                out.as_mut_ptr(),
            )
        } != 0
        {
            return Err(StreamError::Weight);
        }
        Ok(())
    }
}
