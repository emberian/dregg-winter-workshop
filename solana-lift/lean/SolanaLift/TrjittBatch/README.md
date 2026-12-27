# Deployed sBPF programs

Build the compiler on the workshop pool with `lake build solana-trjitt-batch`
in `solana-lift/lean`. Its two inputs have separate roles.

* `solana-trjitt-batch --key PROGRAM.so KEY` relocates and verifies the
  deployed ELF, runs Trjitt's full packed optimizer, and emits SBPCFGK1.
  The raw ELF is required because LoadedElf drops the original file.
* `solana-trjitt-batch RUN WIT` reads a direct-mapped SVMRUN02 invocation.
  Each visit reuses one region, including on a loop. W1 carries K1 for
  comparison. Both commands accept `--stdio` in place of the two paths.

The receiver calls `Registration::deploy` once using its own ELF bytes and
a local compiler executable. Verify with these deployments in transaction
order and compare the public invocation fields with the expected effects.
The prover may choose a public visit order and public memory addresses.
The verifier instantiates the deployed equations for each visit, binds
its entry PC, connects all 19 continuation words, checks each unsplit
access against the mapped windows, and wires the aligned effects to one
chronological Twist tape. Each invocation has a separate address space.
The route is public even in hiding mode.

Basic blocks use the original register effects wherever an optimized
slot would change a dead register visible on the continuation. Matching
compare/branch pairs use the fused operation. Every valid interior PC
has a one-instruction residual region. This specializes the fallback by
PC without enumerating paths. LDDW payloads have no region. The emitter
checks each visit against the reference dispatcher before exporting it.

`Static.receiveDeployment` rebuilds the key and validates the decoded rows,
the installed handler and the runtime input. `Static.sound` gives the SVM
execution at this boundary. The Rust slab verifier checks circuit and
memory consistency. The application must supply authenticated syscall
results. The static emitter currently refuses host calls that change
memory. The older single-run lowering remains available for decoded
runtime experiments in Lean. Its path registrations are incompatible with
the deployed-program batch API.

## Exercising both branch arms

From the root on a builder, run

```sh
cargo run --locked -p dsig-slab --features test-tamper --example trjitt_batch -- \
  solana-lift/lean/.lake/build/bin/solana-trjitt-batch
```

The example deploys a v3 ELF, proves a mixed batch of aligned and
unaligned accesses with zero to three loop iterations, and checks
changes to the route, final image, deployment, memory digit and proof.
Append `ELF SVMRUN02` pairs to use other deployments.

`ExecwitBlock::read` checks the file envelope once. `transaction` and
`changes` expose the signed wire, fees, units, resolved accounts, versions
and loader dependencies. The checksum detects file damage. A ledger must
also authenticate the message, deployed program and replayed effects.

## Native captured transactions

Append `--capture` to the example command to run the matched Emberdancer
EXECWIT1 and SVMWIRE1 fixture. The example checks the captured loader
images against the pinned SHA-256 digests of both deployed ELFs. To supply those files separately,
use `--capture DIRECTORY` with `block-101.execwit`, `block-101.wire`,
`crossing_counter.so` and `spl_token.so`. The example checks each
transaction against the separately captured wire and tests re-sealed
post-image and wire mutations and a mismatched deployment.

The capture uses the mini bank at slot 101, the upgradeable v3 counter
at address `[0xc0; 32]` and the legacy SPL Token program. The bank hash
was initialized to the sparse deployment lifetime before signing. The
counter adds seven and TransferChecked moves seven tokens with six decimals.
Both captures have feature word 7. Transaction replay checks all fixed-size
accounts, charges the fee before entry and allows either SDK representation
of the reserved original-length field. Raw invocation dumps always require
an exact match. The companion stream is a test oracle. In production the
caller authenticates the signed transaction and ledger state independently.
