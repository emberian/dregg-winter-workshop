# hfhss

Exploratory research on high-speed homomorphic encryption, homomorphic secret sharing, verifiable encrypted computation, and datapath-rate hardware realizations (AI/TPU systolic arrays, GPUs, FPGAs, and open-PDK ASICs).

## Scope

- **Algebraic representations & novel compositions**: Matrix-ring and multivariate-trace FHE, abelian decomposition subrings / Gaussian periods, Galois-ring arithmetic, and non-standard homomorphic encodings that eliminate slot-rotation and key-switching bottlenecks.
- **High-speed Homomorphic Secret Sharing (HSS), FSS & hybrid custody**: Distributed rounding, interval-encoded SIMD HSS, silent VOLE/PCG preprocessing, and threshold/multi-custodian encrypted state without blind-rotation walls.
- **Verifiable encrypted computation (`vFHE` / `vHSS`)**: Ring-native algebraic folding, multi-field commitments, hoisted integer rescaling certificates, and mechanized soundness in Lean 4.
- **Datapath-rate hardware co-design**: Mapping homomorphic and proof kernels onto commodity AI accelerators (TPU MXUs / GPU TensorCores via basis/memory-aligned GEMMs) alongside routing-first systolic open-PDK and FPGA architectures.

## Layout

- `notes/` — primary-source literature syntheses, cost/roofline models, refutations, and candidate constructions.
- `spikes/` — self-contained executable experiments, simulators, and mechanized proof sketches.
