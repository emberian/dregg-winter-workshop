//! Batched `Keccak-p[1600]` traces on the GPU: natural per-round states and the prover's
//! bitsliced block layout (see [`crate::cpu::keccak_trace_bitsliced`]).

use dsig_field::keccak::State;
use dsig_keccak_gkr::Variant;

use crate::cpu::{STATE_BITS, check_count, trace_rounds};
use crate::{Buffer, Device, Error, Kernel, Step, bytes_to_words, words_to_bytes};

/// A bitsliced trace resident in device memory (`[block][layer][1600]` u64 words).
pub struct GpuTrace {
    pub buffer: Buffer,
    pub count: usize,
    pub rounds: usize,
    pub blocks: usize,
}

/// Which outputs a trace job writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceOutputs {
    pub states: bool,
    pub bitsliced: bool,
}

/// A downloaded trace.
pub struct KeccakTrace {
    pub rounds: usize,
    /// `[instance][layer]`, empty unless requested.
    pub states: Vec<State>,
    /// `[block][layer][1600]`, empty unless requested.
    pub bitsliced: Vec<u64>,
}

impl Device {
    fn trace_job(&self, variant: Variant, inputs: &[State], outs: TraceOutputs, download: bool) -> Result<(GpuTrace, KeccakTrace), Error> {
        let (rounds, rc0) = trace_rounds(variant)?;
        let count = inputs.len();
        check_count(count)?;
        let blocks = count.div_ceil(64);
        let layers = rounds + 1;
        let in_words: Vec<u64> = inputs.iter().flatten().copied().collect();
        let in_bytes = words_to_bytes(&in_words);
        let inp = self.buffer(in_bytes.len() as u64)?;
        let states_len = if outs.states { (count * layers * 25 * 8) as u64 } else { 16 };
        let bits_len = if outs.bitsliced { (blocks * layers * STATE_BITS * 8) as u64 } else { 16 };
        let sbuf = self.buffer(states_len)?;
        let bbuf = self.buffer(bits_len)?;
        let flags = outs.states as u32 | (outs.bitsliced as u32) << 1;
        let push = [crate::to_u32(count, "instances")?, rounds as u32, rc0 as u32, flags];
        let mut steps = vec![
            Step::Upload(&inp, &in_bytes),
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakTrace, vec![&inp, &sbuf, &bbuf], push, crate::to_u32(blocks, "blocks")?),
            Step::TimerStop,
        ];
        if download && outs.states {
            steps.push(Step::Download(&sbuf, 0, states_len));
        }
        if download && outs.bitsliced {
            steps.push(Step::Download(&bbuf, 0, bits_len));
        }
        let mut dl = self.run(&steps)?.into_iter();
        drop(steps);
        let mut host = KeccakTrace { rounds, states: Vec::new(), bitsliced: Vec::new() };
        if download && outs.states {
            let w = bytes_to_words(&dl.next().expect("states download"));
            host.states = w.chunks_exact(25).map(|c| c.try_into().unwrap()).collect();
        }
        if download && outs.bitsliced {
            host.bitsliced = bytes_to_words(&dl.next().expect("bitsliced download"));
        }
        Ok((GpuTrace { buffer: bbuf, count, rounds, blocks }, host))
    }

    /// Compute the trace and download the requested outputs.
    pub fn keccak_trace(&self, variant: Variant, inputs: &[State], outs: TraceOutputs) -> Result<KeccakTrace, Error> {
        Ok(self.trace_job(variant, inputs, outs, true)?.1)
    }

    /// Compute the bitsliced trace and keep it in device memory (input to
    /// [`Device::gkr_chi_round`]).
    pub fn keccak_trace_resident(&self, variant: Variant, inputs: &[State]) -> Result<GpuTrace, Error> {
        Ok(self.trace_job(variant, inputs, TraceOutputs { states: false, bitsliced: true }, false)?.0)
    }

    /// Download a resident trace.
    pub fn download_trace(&self, trace: &GpuTrace) -> Result<Vec<u64>, Error> {
        let len = (trace.blocks * (trace.rounds + 1) * STATE_BITS * 8) as u64;
        let dl = self.run(&[Step::Download(&trace.buffer, 0, len)])?;
        Ok(bytes_to_words(&dl[0]))
    }
}
