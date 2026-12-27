# Batched sBPF path proofs

The compiler takes a direct-mapped SVMRUN02 invocation. It relocates the
ELF, verifies it under the supplied version and VAS mode, lifts it with
its raw text, then runs the full verified packed optimizer. The production
entry point is `SolanaLift.TrjittBatch.Emit.compile`. The CLI takes either
`RUN WIT` or `--stdio`. The file mode also exercises the wide-arithmetic
positive and mutant cases.

## What is registered

The output uses the SBPCFGW1 envelope. The key has one whole-invocation
region. A trusted registration fixes the circuit, path, touched virtual
addresses, operand specializations, instruction fetches, permission windows
and syscall tape. Programs need no registry of ELF names. A change to the
public specialization may require a new registration for the same ELF.

The compiler keeps stack and heap cells on local wires. Input memory is a
chronological aligned read/write tape. Each byte range is checked before
its cells are split. The verifier checks a guard against a single mapping
and falls back to the constituent accesses if adjacent guards straddle
mappings. A call that fails the bounded arithmetic specialization takes
ordinary dispatch. If packed lowering fails, emission can restart with
the reference residual dispatcher. Both paths currently require a normal
halt and fixed region lengths throughout the invocation.

## Proving and receiving

Use `dsig_slab::sbpf_cfg::trjitt_batch`. Create an `InvocationWitness`
with `from_svmrun`, or through a trusted `Registration::witness`. An
`ExecwitTx` checks the capture envelope and accepts a replay function that
supplies the invocation records. The capture by itself has no VM trace.

`prove_trjitt_batch` returns an ordered statement and one proof. A receiver
checks the expected public invocation fields and supplies independently
authenticated registrations to `verify_trjitt_batch`. It must never accept
a registration solely on the prover's authority. Logical lane numbers
isolate memory even for identical executions. SIMD groups share a layout,
a Twist table covers all accessed input cells, and a final probe fixes
the output of each touched cell. Untouched cells are compared directly.

`Sound.lean` proves the result for the **decoded receiver**, including
its local opcode and installed-handler checks. `fused_and_mapped` also
uses the packed step trace, a related starting state, related handlers
and a related program. Rust proof verification alone does not establish
those conditions. The Rust proof has no signed message, ledger-account
continuity, or Evidence fold. A ClosingBook child requires those joins
and a SemVM LastWireProof.

## Runtime admission

`SolanaLift.TrjittBatch.admit` reopens a
record using the runtime's selected ELF, invocation, feature set, and
meter. It loads and serializes from that transaction, checks the emitted
key and witness, and returns an `Admitted` value carrying the local and
balance proofs. `Admitted.batch` constructs a satisfied decoded batch
for any nonempty family of these values. `fromRuntime` can start from
the installed SVM instead of a record. It captures handler byte changes
and checks them again at admission.

The mapped test exercises both timed transactions plus SPL CloseAccount
and the counter's System Program CPI. CloseAccount changes the account
length at write-back. Its VM input mappings stay fixed while it runs.

## Reproducing the paired run on a build worker

With the workshop artifacts generated, from the workspace root, use a
writable output directory for the two records. The sparse test and the
batch example use the same inputs, including the serialized address of
instruction data in r2. The sparse baseline uses its own legacy RAM model.

```sh
export DSIG_THREADS=4
export TRJITT_RUNS="$PWD"
TRJITT_SPARSE=1 cargo test --locked --profile measure -p panzk-zkvm \
  --test sbpf_cfg_cost paired_trjitt_runs -- --nocapture
(cd solana-lift/lean && lake build solana-trjitt-batch solana-trjitt-mapped-test)
for name in counter checked
do
  solana-lift/lean/.lake/build/bin/solana-trjitt-batch "$name.bin" "$name.wit"
done
solana-lift/lean/.lake/build/bin/solana-trjitt-mapped-test \
  dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so counter.bin \
  solana-lift/programs/spl_token.so checked.bin .
cargo test --locked --profile measure -p dsig-slab --lib sbpf_cfg_memory_calls
cargo run --locked --profile measure -p dsig-slab --features test-tamper \
  --example trjitt_batch -- counter.wit checked.wit close.wit tip.wit
```

The sparse timer sums independent proofs. The batch timer covers
`prove_trjitt_batch`, including layout and prover construction. Both
exclude ELF loading, registration, record emission and verification.
The example verifies every proof and includes a mixed batch and mutations.
