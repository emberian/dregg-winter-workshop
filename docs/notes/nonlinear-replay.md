# Catching an omitted SiLU at the first consumer

The [Bonsai regression](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L17067) runs two full passes on the same synthetic one-layer model, prompt `[1, 2]`, temperature and draw nonces. The only change is the FFN mode. The second pass feeds $g u$ to the down projection in place of $\operatorname{SiLU}(g) u$. Each pass proves all five projections and its own inverse-CDF draw, then serializes and decodes the bundle.

The input to gate and up is shared by construction. They form one $1024 \times 256$ matrix. The test compares every proved input and output through that matrix, then compares the $2 \times 512$ down inputs after signed Hadamard rotation and row quantization. Both bundles passed projection verification against the same ordered model commitment. Omitting SiLU changed **1,019 of 1,024** quantized down inputs. The stock verifier accepted the stock bundle and rejected the other at `blk.0.ffn_down.weight` (projection index 3), leaving the step chain untouched on rejection.

This exercises the [portable replay path](public-inference-equations.md) with a local model. The matrix commitment alone does not select the FFN program. A verifier still needs the agreed program and enough state to derive the activation scales.

## Reconstructing projection inputs in transit

The opt-in [`into_replay_bytes`](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6086) transport uses `DRGRPLY1` magic and the existing bundle layout. Every input vector has length zero. Each projection keeps its original input commitment, public output, sumcheck messages and weight opening. The draw and step chain are unchanged. The HTTP and CLI defaults remain unchanged.

[`verify_next_replay_bytes`](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6268) derives the missing inputs from the prompt or previous token and the local replay state. It checks each supplied output's dimensions and length before using it provisionally in the portable forward pass. The verifier then checks the reconstructed bundle with the original sumcheck and draw verifier, checks the final logit scale, and only then advances the chain. A failure after replay begins makes the verifier unusable because its private KV and recurrent state may have changed. No second forward pass is needed.

The saving is exactly $8 \sum_i T_i K_i$ bytes for projection input widths $K_i$ and row counts $T_i$. Every field element occupies eight bytes and the length words stay in place. The vocabulary head consumes only the last row, even during prefill. Output vectors and proof sizes still dominate on the tiny fixtures. This is an open transport. It does not hide activations.

Measured serialized sizes for the synthetic fixtures, with group-scale tables supplied locally in both cases.

| Model and step | DRGSTPL1 bytes | DRGRPLY1 bytes | Saved bytes |
|---|---:|---:|---:|
| One layer, two-token prompt | 324,788 | 302,260 | 22,528 |
| Four layers, two-token prompt | 1,185,766 | 1,101,798 | 83,968 |
| Four layers, next token | 1,065,239 | 1,022,231 | 43,008 |

The [four-layer run](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L16854) saved 124 KiB across two steps with identical verdicts and final chain. On the one-layer run the reconstructed full bundle was byte-identical to the original. The skipped SiLU caused an input commitment mismatch. A truncated output and a corrupted server nonce were also rejected without advancing the chain. Both tests passed in 14.96 s combined in an optimized run on Apple silicon.

## Verifier setup

[`StapledReplayModel::commit`](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6027) now retains the ordered commitments and scale tables while dropping each packed matrix and its cached OuterLab71 prover state before packing the next. The prover still reuses packed matrices and OuterLab71 state across steps. On the one-layer fixture the five matrix sizes are 196,608, 65,536, 262,144, 131,072 and 16,384 trits. At four trits per byte the simultaneously retained packed trit buffers during verifier setup fall from 164 KiB to 64 KiB. This buffer count excludes the original model, scale tables, OuterLab71 state and allocator overhead. Process memory was not measured.

Run from the workspace root.

```sh
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --lib \
  -- bonsai_engine::tests::stapled_ --nocapture --test-threads=1
```
