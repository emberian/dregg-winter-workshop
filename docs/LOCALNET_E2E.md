# Local end-to-end workflows

Run `./scripts/localnet_validator_smoke.sh` to build and deploy all four programs to a fresh loopback validator. The flow includes Token-2022 escrow, the future-slot assignment, three authenticated custodians, a masked PTQ1 matrix worker, the native signature precompile and settlement. The script prints the work directory containing per-process logs. [Validator smoke](VALIDATOR_SMOKE.md)

Run `cargo test -p dreggference-node --test localnet_e2e` after building the core SBF binary for the masked-matrix workflow. The owner pads two authentic Bonsai rows before submission. The worker reads the masked rows by CID, authenticates the registered weights, and publishes a 256-cell result. The owner verifies the output root, unmasks every value, and compares it with direct multiplication. The test also checks altered output rejection. Run `cargo test -p dreggference-node --test custody_mesh` for the separate-process refresh and receipt test.

The SDK suite exercises all three committee locks, individual exoneration, expired refunds, and the two-program fraud judgment. Standalone LiteSVM suites run the complete order-book and column-cache fixtures. [Benchmarks](CU_BENCHMARKS.md) · [Contract integration](CONTRACTS_INTEGRATION_GUIDE.md)

## Run the masked matrix path

Register the matrix Merkle root and dimensions with the deployment authority. Only the worker needs the packed PTQ1 tiles online (`--model-path weights.ptq1 --matrix-dir public-objects --matrix-rows M --matrix-cols N --backend ptq1-matrix`). Precompute zero-weight online files once on a trusted host:

- Owner reusable thin-client hint (`TCH1`, `Standard128` `d = 2560`, `U = S W`): `dreggference-node prepare-matrix-hint weights.ptq1 N owner.tch1`
- Custodian Freivalds right-projection probes (`CPV1`, `TAU = 17`): `dreggference-node prepare-custodian-probes weights.ptq1 M N custodian.cpv1`

Start each custodian with `--custodian-probes custodian.cpv1 --matrix-dir public-objects --matrix-rows M --matrix-cols N` (`0 B` weights online). On the owner, use `user submit --keypair OWNER --model-id ID --known-worker WORKER_PUBKEY --lamports AMOUNT --masked-matrix-hint owner.tch1 public-objects private-output.bin --prompt-file activations.i8 --peer-urls PEERS --wait` (where `activations.i8` contains `M * 5120` signed `int8` activation bytes; `--masked-matrix weights.ptq1 ...` remains supported for one-shot local testing, and `--mode zero-custodian` skips the 3-custodian committee completely!). The output file is created exclusively; its little-endian 64-bit integers are the owner's exact unmasked product `X * W`.

When running all 13 multi-daemon tests in `localnet_e2e` on macOS, raise the file-descriptor limit first: `ulimit -n 4096 && cargo test -p dreggference-node --test localnet_e2e -- --test-threads=4`.
