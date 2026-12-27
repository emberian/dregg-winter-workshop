# Wired last proofs on Vulkan

Enable `dsig-lastproof/vulkan`. Pass a `dsig_vulkan::Device` to
`dsig_lastproof::wired::prove_gpu(&device, &key, &table, &statement)`.
`Device::open()` builds the full set of pipelines. For a dedicated worker,
`Device::open_lastproof()` builds just the four pipelines it needs. Reuse the
device on its thread and the circuit key across batches. A failed device
open, allocation or submission ends the GPU request with an error.

The node library exposes `LastProver::for_role(plan, rows, program, role)`.
It reads `RoleConfig.gpu`. A true setting requires both `last-proof` and
`vulkan` in the node build. `LastProver::new` remains the CPU constructor.
The role constructor is a library entry point. There is currently no
production loop in the node constructing a `LastProver`.

## Reproduce

Use the pinned glslang compiler and the generated artifacts of one revision.
For the small tests, run `scripts/emit-all solift/last-proof` if the plans
and programs are absent. The normal workspace emission order also supplies
the sidecar artifacts for the Vulkan dependency.

```sh
cargo test --locked -p dsig-vulkan --lib pipeline_cache_
DSIG_VULKAN_REQUIRE_GPU=1 cargo test --locked -p dsig-vulkan --lib tiled_openings_match_the_full_heap
cd dsig-v2/crates/dsig-lastproof
cargo test --locked --features vulkan --test on_solana vulkan_proofs_are_identical_and_accepted -- --nocapture
cargo build --locked --release --features vulkan --bin last-proof-wired
bin=target/release/last-proof-wired
mkdir -p cpu gpu
"$bin" sample 17 100000 cpu
cp cpu/lastproof.rows cpu/streams.bin gpu/
"$bin" prove artifacts/wired-17.plan cpu
"$bin" prove-gpu artifacts/wired-17.plan gpu
cmp cpu/lastproof.statement gpu/lastproof.statement
cmp cpu/lastproof.proof gpu/lastproof.proof
```

The CPU reference and GPU proof may run on separate machines. For a large
circuit, set `LAST_PROOF` to the directory with `last_proof.rows`,
`wired-<k>.plan` and the corresponding verifier `last_proof.so`.
Set `LAST_PROOF_CUSTODY` to the directory with the four input streams
in `streams.bin` and the CPU's `lastproof.proof`. Run the ignored test
`vulkan_custody_proof_matches_the_recording` in the same test binary.
It checks byte equality, device allocation peak and all verifier calls.

## Where the work runs

* The 54 variable digits in each group of 64 take Boolean differences,
  three variables per dispatch. The two coefficient buffers fit the
  largest plan at 864 MiB apiece. Each tile evaluates at most 2²¹ points,
  using the bit-reversed factors of the CPU code. SHA-256 takes the same
  little-endian words. Adjacent cosets merge on the device before their
  digests enter the heap in the verifier's order.
* The heap holds at most 2²⁴ bottom nodes and their ancestors. The challenge
  determines which missing subtrees to recompute. Only the cap, the rows
  drawn and the siblings requested by the multiproof cross back for each
  commitment. Both provers share the traversal, including duplicate draws.
* The device also computes the sums along rows, the 64-digit block values
  and the large cells rounds. The first three rounds group digits by class
  on the CPU. The GPU returns the last 4096 folded entries with their
  Montgomery factor. The CPU finishes the folds and converts the result
  with `lanes::plain`. Dispatch grids wider than the device's X limit use
  the common two-dimensional grid and `dsigGlobalX`.
* Circuit setup, table fill, transcript, remaining checks, fixed column
  openings and final serialization still use the CPU. Total readback
  includes the block values for those checks. The device meter counts
  allocated device buffers including the idle pool. Host staging, driver
  allocations and the CPU's fixed key are outside this figure.

## Measurements on hbox

RX 6750 XT, RADV NAVI22, eight Rayon threads under `swarm-build`.
The host was shared. The times are single observations. Proving starts
after the device, fixed key and table are ready. No transaction submission,
consensus or finality was timed.

The 6, 8 and 10 plans produced 71,583, 83,983 and 98,975 bytes respectively.
All matched the CPU and passed the Lean-emitted programs in LiteSVM.
Fresh processes on the four-pipeline path took 510.224 ms with a new
application cache, then 45.817, 139.227 and 56.758 ms at host load
110.73 / 77.97 / 56.42. The cache includes the driver UUID, pipeline cache
UUID, vendor, device, driver version and shader fingerprint. Warm startup
does not reliably stay under 50 ms.

For the 100,000-gate sample at k=17, the optimized development build took
8.414321 s to prove at load 55.83 / 71.50 / 59.96. The key took 18.294 s
once and fill took 1.517 s. The first code and tree took 1.912 s, cells
0.839 s and the second code and tree phase 0.566 s. The meter peaked at
3,863,191,552 bytes with 401,423,144 bytes uploaded and 101,204,000
downloaded. The 200,641-byte result matched the independent CPU reference
on burst-2. Its SHA-256 is
`f5ccad4a336ce993ef5ffd9e3d2ac69ad8ad6049b944d37471f52c68849606a9`.
