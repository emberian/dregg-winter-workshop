//! Batched `Keccak-p[1600]` traces on the GPU: natural per-round states and the prover's
//! bitsliced block layout (see [`crate::cpu::keccak_trace_bitsliced`]).

use dsig_field::keccak::State;
use dsig_keccak_gkr::Variant;

use crate::cpu::{STATE_BITS, check_count, trace_rounds};
use crate::{Buffer, Device, Error, Kernel, Step, copy_bytes_to_states, copy_bytes_to_words, states_as_bytes};

/// A bitsliced trace resident in device memory (`[block][layer][1600]` u64 words), with its
/// instances' final states (`[instance][25]` words).
pub struct GpuTrace {
    pub buffer: Buffer,
    pub outputs: Buffer,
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
    /// The trace job; `finals` (bitsliced only) also writes the final states, kept with the trace.
    fn trace_job(&self, variant: Variant, inputs: &[State], outs: TraceOutputs, finals: bool, download: bool) -> Result<(GpuTrace, KeccakTrace), Error> {
        let (rounds, rc0) = trace_rounds(variant)?;
        let count = inputs.len();
        check_count(count)?;
        let blocks = count.div_ceil(64);
        let layers = rounds + 1;
        let in_bytes = states_as_bytes(inputs);
        let inp = self.buffer(in_bytes.len() as u64)?;
        let states_len = if outs.states {
            (count * layers * 25 * 8) as u64
        } else if finals {
            (count * 25 * 8) as u64
        } else {
            16
        };
        let bits_len = if outs.bitsliced { (blocks * layers * STATE_BITS * 8) as u64 } else { 16 };
        let sbuf = self.buffer(states_len)?;
        let bbuf = self.buffer(bits_len)?;
        let finals = finals && outs.bitsliced && !outs.states;
        let flags = outs.states as u32 | (outs.bitsliced as u32) << 1 | (finals as u32) << 2;
        let push = [crate::to_u32(count, "instances")?, rounds as u32, rc0 as u32, flags];
        let mut steps = vec![
            Step::Upload(&inp, in_bytes),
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
        let host = self.run_with(&steps, |slices| {
            let mut it = slices.iter();
            let states = if download && outs.states {
                copy_bytes_to_states(it.next().expect("states download"))
            } else {
                Vec::new()
            };
            let bitsliced = if download && outs.bitsliced {
                copy_bytes_to_words(it.next().expect("bitsliced download"))
            } else {
                Vec::new()
            };
            KeccakTrace { rounds, states, bitsliced }
        })?;
        drop(steps);
        Ok((GpuTrace { buffer: bbuf, outputs: sbuf, count, rounds, blocks }, host))
    }

    /// Compute the trace and download the requested outputs.
    pub fn keccak_trace(&self, variant: Variant, inputs: &[State], outs: TraceOutputs) -> Result<KeccakTrace, Error> {
        Ok(self.trace_job(variant, inputs, outs, false, true)?.1)
    }

    /// Compute the bitsliced trace and the final states and keep them in device memory (input to
    /// the GKR layer kernels, [`crate::keccak_gkr`]).
    pub fn keccak_trace_resident(&self, variant: Variant, inputs: &[State]) -> Result<GpuTrace, Error> {
        Ok(self.trace_job(variant, inputs, TraceOutputs { states: false, bitsliced: true }, true, false)?.0)
    }

    /// Re-fill an existing VRAM-resident [`GpuTrace`] buffer in place without re-allocating.
    pub fn keccak_trace_into(&self, variant: Variant, inputs: &[State], trace: &mut GpuTrace) -> Result<(), Error> {
        let (rounds, rc0) = trace_rounds(variant)?;
        let count = inputs.len();
        check_count(count)?;
        let blocks = count.div_ceil(64);
        let layers = rounds + 1;
        let need_bytes = (blocks * layers * STATE_BITS * 8) as u64;
        if trace.buffer.size() < need_bytes {
            trace.buffer = self.buffer(need_bytes)?;
        }
        if trace.outputs.size() < (count * 25 * 8) as u64 {
            trace.outputs = self.buffer((count * 25 * 8) as u64)?;
        }
        trace.count = count;
        trace.rounds = rounds;
        trace.blocks = blocks;
        let in_bytes = states_as_bytes(inputs);
        let inp = self.buffer(in_bytes.len() as u64)?;
        let push = [crate::to_u32(count, "instances")?, rounds as u32, rc0 as u32, 6];
        let steps = [
            Step::Upload(&inp, in_bytes),
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakTrace, vec![&inp, &trace.outputs, &trace.buffer], push, crate::to_u32(blocks, "blocks")?),
            Step::TimerStop,
        ];
        self.run_with(&steps, |_| ())
    }

    /// Download a resident trace.
    pub fn download_trace(&self, trace: &GpuTrace) -> Result<Vec<u64>, Error> {
        let len = (trace.blocks * (trace.rounds + 1) * STATE_BITS * 8) as u64;
        self.run_with(&[Step::Download(&trace.buffer, 0, len)], |slices| copy_bytes_to_words(slices[0]))
    }
}
