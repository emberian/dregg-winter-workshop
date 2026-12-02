# Local end-to-end workflows

Run `./scripts/localnet_validator_smoke.sh` to build and deploy all four programs to a fresh loopback validator. The flow includes Token-2022 escrow, the future-slot assignment, three authenticated custodians, a masked PTQ1 matrix worker, the native signature precompile and settlement. The script prints the work directory containing per-process logs. [Validator smoke](VALIDATOR_SMOKE.md)

Run `cargo test -p dreggference-node --test localnet_e2e` after building the core SBF binary for the masked-matrix workflow. The owner pads two authentic Bonsai rows before submission. The worker reads the masked rows by CID, authenticates the registered weights, and publishes a 256-cell result. The owner verifies the output root, unmasks every value, and compares it with direct multiplication. The test also checks altered output rejection. Run `cargo test -p dreggference-node --test custody_mesh` for the separate-process refresh and receipt test.

The SDK suite exercises all three committee locks, individual exoneration, expired refunds, and the two-program fraud judgment. Standalone LiteSVM suites run the complete order-book and column-cache fixtures. [Benchmarks](CU_BENCHMARKS.md) · [Contract integration](CONTRACTS_INTEGRATION_GUIDE.md)

## Run the masked matrix path

Register the matrix Merkle root and dimensions with the deployment authority. The worker and each participating custodian need the same packed PTQ1 tiles and access to the masked-object directory. Pass `--model-path weights.ptq1 --matrix-dir public-objects --matrix-rows M --matrix-cols N` to each process. The worker also takes `--backend ptq1-matrix`. The first job audits every local tile over the 18 primes. Each member subsequently verifies the product and the complete output object for every job.

On the owner, use `user submit --keypair OWNER --model-id ID --known-worker WORKER_PUBKEY --lamports AMOUNT --masked-matrix weights.ptq1 public-objects private-output.bin --prompt-file rows.i40 --peer-urls PEERS --wait` with the same program and RPC options as the validator script. The output file is created exclusively. Its little-endian 64-bit residues are the owner's unmasked product modulo Q5.
