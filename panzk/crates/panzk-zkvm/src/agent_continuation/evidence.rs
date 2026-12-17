//! Canonical parked answers. Decoding reconstructs evidence, never a
//! verification verdict. The receiver checks it against the original form.

use super::{
    ChainedLearningReceipt, HypergraphComputeReceipt, PqAttestation, PqTlsnOracleTranscript,
    ToolEvidence, Val, WorkerStreamReceiptBody, ZkTlsTranscript,
};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};
use dsig_field::{Ext5, Fp, libra::MaskedSumcheck};
use dsig_hypergraph::{
    chained_training::{ChainProof, Example},
    coeffects::{Coeffect, Usage, WidthGrade},
    kernel_receipt::{CoeffectCertificate, Commitment, WhirProof},
    optic_adjoint::{LevelProof, ZkAdjointProof, ZkLevelProof},
    optic_shout::OpticShoutProof,
    pancake_catena_weld::RegionProof,
    shout_lookup::{ShoutParams, ShoutProof},
};

const MAGIC: &[u8; 8] = b"DRGTEV01";
type ResultWire<T> = Result<T, WireError>;

// The fixed field order below is shared by the encoder and decoder.
// Counts and blobs are little-endian u32, with further bounds checked
// before a collection can allocate.
trait Part: Sized {
    const MIN: usize;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()>;
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self>;
}

macro_rules! record {
    ($ty:ident, $min:literal, $($field:ident),+) => {
        impl Part for $ty {
            const MIN: usize = $min;
            fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
                $(self.$field.put(out)?;)+
                Ok(())
            }
            fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
                Ok(Self { $($field: Part::get(r)?),+ })
            }
        }
    };
}

impl Part for u32 {
    const MIN: usize = 4;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        out.u32(*self);
        Ok(())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        r.u32()
    }
}

impl Part for [u8; 32] {
    const MIN: usize = 32;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        out.raw(self);
        Ok(())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        r.arr()
    }
}

impl<T: Part> Part for Vec<T> {
    const MIN: usize = 4;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        if self.len() > MAX_WIRE_BYTES / T::MIN {
            return Err(WireError::Limit("evidence count"));
        }
        out.u32(self.len() as u32);
        for item in self {
            item.put(out)?;
        }
        Ok(())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        let count = r.count(T::MIN, MAX_WIRE_BYTES / T::MIN)?;
        (0..count).map(|_| T::get(r)).collect()
    }
}

impl<T: Part> Part for Option<T> {
    const MIN: usize = 1;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        out.flag(self.is_some());
        if let Some(value) = self {
            value.put(out)?;
        }
        Ok(())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        r.flag()?.then(|| T::get(r)).transpose()
    }
}

macro_rules! field {
    ($ty:ident, $width:literal) => {
        impl Part for $ty {
            const MIN: usize = $width;
            fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
                out.raw(&self.to_bytes());
                Ok(())
            }
            fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
                Self::from_bytes(&r.arr()?).ok_or(WireError::Invalid("field element"))
            }
        }
    };
}
field!(Fp, 8);
field!(Ext5, 40);

impl Part for Val {
    const MIN: usize = 9;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        match self {
            Self::W(word) => {
                out.u8(0);
                out.u64(*word);
            }
            Self::F(f) => {
                out.u8(1);
                f.put(out)?;
            }
        }
        Ok(())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        Ok(if r.flag()? {
            Self::F(Fp::get(r)?)
        } else {
            Self::W(r.u64()?)
        })
    }
}

impl Part for Coeffect {
    const MIN: usize = 2;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        out.u8(match self.usage {
            Usage::Zero => 0,
            Usage::One => 1,
            Usage::Many => 2,
        });
        let width = match self.width {
            WidthGrade::Finite(bits) => Some(bits),
            WidthGrade::Inf => None,
        };
        width.put(out)
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        let usage = match r.u8()? {
            0 => Usage::Zero,
            1 => Usage::One,
            2 => Usage::Many,
            _ => return Err(WireError::Invalid("usage")),
        };
        let width = Option::<u32>::get(r)?.map_or(WidthGrade::Inf, WidthGrade::Finite);
        Ok(Self::new(usage, width))
    }
}

fn blob(out: &mut WireWriter, bytes: &[u8]) -> ResultWire<()> {
    if bytes.len() > MAX_WIRE_BYTES {
        return Err(WireError::Limit("evidence blob"));
    }
    out.blob(bytes);
    Ok(())
}

impl Part for Commitment {
    const MIN: usize = 55;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        blob(out, &self.to_bytes())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        Self::from_bytes(r.blob(MAX_WIRE_BYTES)?).map_err(WireError::nested)
    }
}

// Each fold consumes at least one variable of a u64-addressable table.
const MAX_WHIR_ROUNDS: usize = u64::BITS as usize;

impl Part for WhirProof {
    const MIN: usize = 16;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        if self.rounds.len() > MAX_WHIR_ROUNDS {
            return Err(WireError::Limit("WHIR rounds"));
        }
        blob(out, &self.to_bytes())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        let bytes = r.blob(MAX_WIRE_BYTES)?;
        // WHIR reserves its round vector eagerly. Bound it by the
        // dimension of a machine-addressable table before allocation.
        let mut header = WireReader::new(bytes)?;
        let points = header.count(40, MAX_WIRE_BYTES / 40)?;
        header.take(points * 40)?;
        header.count(1, MAX_WHIR_ROUNDS)?;
        Self::from_bytes(bytes).map_err(WireError::nested)
    }
}

impl Part for ShoutParams {
    const MIN: usize = 24;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        out.usize(self.d);
        out.usize(self.log_b);
        out.usize(self.log_n);
        Ok(())
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        Ok(Self {
            d: r.usize()?,
            log_b: r.usize()?,
            log_n: r.usize()?,
        })
    }
}

impl Part for (Ext5, Ext5) {
    const MIN: usize = 80;
    fn put(&self, out: &mut WireWriter) -> ResultWire<()> {
        self.0.put(out)?;
        self.1.put(out)
    }
    fn get(r: &mut WireReader<'_>) -> ResultWire<Self> {
        Ok((Ext5::get(r)?, Ext5::get(r)?))
    }
}

record!(CoeffectCertificate, 12, input_grades, budget, output_grades);
record!(LevelProof, 128, level, h, rounds, a, b);
record!(
    ShoutProof,
    131,
    commitment,
    address_rounds,
    f,
    cycle_rounds,
    read_evals,
    bool_rounds,
    bool_evals,
    whir
);
record!(
    OpticShoutProof,
    122,
    cut_commitment,
    shout_params,
    seam_evals,
    shout_proof,
    levels,
    input_rounds,
    input_value,
    whir
);
record!(RegionProof, 122, inner);
record!(
    HypergraphComputeReceipt,
    174,
    kernel,
    inputs,
    outputs,
    coeffect,
    proof
);

record!(Example, 8, x, target);
record!(MaskedSumcheck, 48, mask_sum, rounds, mask_evals);
record!(ZkLevelProof, 172, level, h, sumcheck, a, b);
record!(ZkAdjointProof, 56, levels, inputs, table_values);
record!(
    ChainProof,
    26,
    commitments,
    aux_commitments,
    losses,
    steps,
    initial,
    last,
    openings,
    aux_openings
);
record!(ChainedLearningReceipt, 62, kernel, examples, proof);

impl ToolEvidence {
    /// Preserve the complete answer, including its proof, for later verification.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, String> {
        self.encode_evidence().map_err(|e| e.to_string())
    }

    fn encode_evidence(&self) -> ResultWire<Vec<u8>> {
        let mut out = WireWriter::new();
        out.raw(MAGIC);
        match self {
            Self::CallTree(bytes) => {
                if bytes.len() > super::CallTreeSpec::MAX_RECEIPT_BYTES {
                    return Err(WireError::Limit("calltree receipt"));
                }
                out.u8(5);
                blob(&mut out, bytes)?;
            }
            Self::Kernel(receipt) => {
                out.u8(0);
                receipt.put(&mut out)?;
            }
            Self::ChainedLearning(receipt) => {
                out.u8(1);
                receipt.put(&mut out)?;
            }
            Self::NotarizedHttps {
                transcript,
                attested_slice,
            } => {
                out.u8(2);
                blob(&mut out, &transcript.to_wire_bytes())?;
                blob(&mut out, attested_slice)?;
            }
            Self::PqTlsnHttps {
                transcript,
                json_value,
            } => {
                out.u8(3);
                blob(&mut out, &transcript.to_wire_bytes())?;
                blob(&mut out, json_value)?;
            }
            Self::ModelReceipt { body, attestation } => {
                out.u8(4);
                out.raw(&body.encode());
                out.raw(&attestation.pk);
                out.raw(&attestation.signature);
            }
        }
        if out.bytes.len() > MAX_WIRE_BYTES {
            return Err(WireError::Limit("tool evidence"));
        }
        Ok(out.finish())
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, String> {
        Self::decode_evidence(bytes).map_err(|e| e.to_string())
    }

    fn decode_evidence(bytes: &[u8]) -> ResultWire<Self> {
        let mut r = WireReader::new(bytes)?;
        if r.take(MAGIC.len())? != MAGIC {
            return Err(WireError::Invalid("tool evidence magic"));
        }
        let result = match r.u8()? {
            5 => Self::CallTree(r.blob(super::CallTreeSpec::MAX_RECEIPT_BYTES)?.to_vec()),
            0 => Self::Kernel(Box::new(HypergraphComputeReceipt::get(&mut r)?)),
            1 => Self::ChainedLearning(Box::new(ChainedLearningReceipt::get(&mut r)?)),
            2 => Self::NotarizedHttps {
                transcript: Box::new(ZkTlsTranscript::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?),
                attested_slice: r.blob(MAX_WIRE_BYTES)?.to_vec(),
            },
            3 => Self::PqTlsnHttps {
                transcript: Box::new(PqTlsnOracleTranscript::from_wire_bytes(
                    r.blob(MAX_WIRE_BYTES)?,
                )?),
                json_value: r.blob(MAX_WIRE_BYTES)?.to_vec(),
            },
            4 => Self::ModelReceipt {
                body: Box::new(
                    WorkerStreamReceiptBody::decode(r.take(WorkerStreamReceiptBody::LEN)?)
                        .ok_or(WireError::Invalid("model receipt"))?,
                ),
                attestation: Box::new(PqAttestation {
                    pk: r.arr()?,
                    signature: r.arr()?,
                }),
            },
            _ => return Err(WireError::Invalid("tool evidence variant")),
        };
        r.end()?;
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::XofRng;
    use dsig_hypergraph::chained_training::Reveal;
    use dsig_hypergraph::kernel_receipt::{
        pinned, prove_chained_learning, prove_compute, verify_chained_learning, verify_compute,
    };

    fn roundtrip(value: ToolEvidence) -> ToolEvidence {
        let mut bytes = value.to_wire_bytes().unwrap();
        let decoded = ToolEvidence::from_wire_bytes(&bytes).unwrap();
        assert_eq!(decoded, value);
        assert_eq!(decoded.to_wire_bytes().unwrap(), bytes);
        assert!(ToolEvidence::from_wire_bytes(&bytes[..bytes.len() - 1]).is_err());
        bytes.push(0);
        assert!(ToolEvidence::from_wire_bytes(&bytes).is_err());
        bytes.pop();
        bytes[MAGIC.len()] = 255;
        assert!(ToolEvidence::from_wire_bytes(&bytes).is_err());
        decoded
    }

    #[test]
    fn parked_kernel_rechecks_against_original_context() {
        let kernel = pinned::catena_group_delta().unwrap();
        let inputs = [
            7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64,
        ]
        .map(Val::W);
        let proof = prove_compute(
            &kernel,
            &inputs,
            b"context",
            &mut XofRng::from_seed([9; 32]),
        )
        .unwrap();
        let evidence = ToolEvidence::Kernel(Box::new(proof));
        let mut bytes = evidence.to_wire_bytes().unwrap();
        let count = MAGIC.len() + 1 + 32;
        bytes[count..count + 4].fill(255);
        assert!(ToolEvidence::from_wire_bytes(&bytes).is_err());
        let ToolEvidence::Kernel(receipt) = roundtrip(evidence) else {
            unreachable!()
        };
        verify_compute(&kernel, &receipt, b"context").unwrap();
        assert!(verify_compute(&kernel, &receipt, b"different").is_err());
    }

    #[test]
    fn parked_learning_rechecks_with_hidden_final_weights() {
        let kernel = pinned::lora_memory().unwrap();
        let step = &kernel.step.step;
        let weights: Vec<_> = (0..step.n_params as u64)
            .map(|i| Fp::new(1 + i % 5))
            .collect();
        let examples = [Example {
            x: (0..step.n_data as u64).map(|i| Fp::new(2 + i)).collect(),
            target: (0..step.n_out as u64)
                .map(|i| Fp::new(40 + 3 * i))
                .collect(),
        }];
        let (_, proof) = prove_chained_learning(
            &kernel,
            &weights,
            &examples,
            Reveal {
                initial: true,
                last: false,
            },
            b"context",
            &mut XofRng::from_seed([1; 32]),
        )
        .unwrap();
        let ToolEvidence::ChainedLearning(receipt) =
            roundtrip(ToolEvidence::ChainedLearning(Box::new(proof)))
        else {
            unreachable!()
        };
        verify_chained_learning(&kernel, &receipt, b"context").unwrap();
    }

    #[test]
    fn model_wire_preserves_unsigned_status() {
        roundtrip(ToolEvidence::ModelReceipt {
            body: Box::new(
                WorkerStreamReceiptBody::decode(&[0; WorkerStreamReceiptBody::LEN]).unwrap(),
            ),
            attestation: Box::new(PqAttestation::UNSIGNED),
        });
    }
}
