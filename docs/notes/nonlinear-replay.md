# Catching an omitted SiLU at the first consumer

The [Bonsai regression](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L16957) runs two full passes on the same synthetic one-layer model, prompt `[1, 2]`, temperature and draw nonces. The only change is the FFN mode. The second pass feeds $g u$ to the down projection in place of $\operatorname{SiLU}(g) u$. Each pass proves all five projections and its own inverse-CDF draw, then serializes and decodes the bundle.

The input to gate and up is shared by construction. They form one $1024 \times 256$ matrix. The test compares every proved input and output through that matrix, then compares the $2 \times 512$ down inputs after signed Hadamard rotation and row quantization. Both bundles passed projection verification against the same ordered model commitment. Omitting SiLU changed **1,019 of 1,024** quantized down inputs. The stock verifier accepted the stock bundle and rejected the other at `blk.0.ffn_down.weight` (projection index 3), leaving the step chain untouched on rejection. The complete test took 2.32 s in one optimized run on Apple silicon, including setup, both proofs and all checks.

This exercises the [portable replay path](public-inference-equations.md) with a local model. The matrix commitment alone does not select the FFN program. A verifier still needs the agreed program and enough state to derive the activation scales.

## Verifier setup

[`StapledReplayModel::commit`](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6027) now retains the ordered commitments and scale tables while dropping each packed matrix and its cached Akita prover state before packing the next. The prover still reuses packed matrices and Akita state across steps. On this fixture the five matrix sizes are 196,608, 65,536, 262,144, 131,072 and 16,384 trits. At four trits per byte the simultaneously retained packed trit buffers during verifier setup fall from 164 KiB to 64 KiB. This buffer count excludes the original model, scale tables, Akita state and allocator overhead. Process memory was not measured.

Run from the workspace root.

```sh
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --lib \
  stapled_replay_checks_swiglu_at_down_input -- --nocapture
```
