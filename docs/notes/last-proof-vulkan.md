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

For the full custody case, use the same revision to emit
`solift/last-proof-custody` and generate the native proof. This is the input
generator used in a temporary `panzk-zkvm` example. The seed is fixed for
this test fixture. Keep the four streams in their original order.

```rust
use panzk_zkvm::solana_squared::step::{closed::custody_room::ROOM, last_wire::LastOpening};
fn main() {
    let counts = ROOM.counts().unwrap();
    let (wire, _) = ROOM.full().unwrap().prove_last_wire(LastOpening::ROOM, &counts, [0; 32]).unwrap();
    let streams = wire.streams().unwrap();
    let bytes: Vec<u8> = streams.iter().flat_map(|s| {
        (s.len() as u32).to_le_bytes().into_iter().chain(s.iter().flat_map(|w| w.to_le_bytes()))
    }).collect();
    std::fs::write("streams.bin", bytes).unwrap();
}
```

Use `last_proof.rows` as `lastproof.rows` in each prover input directory.
The same ignored GPU test works for the k=17 sample with `LAST_PROOF_CUSTODY`
set to the sample CPU directory. Use that sample's rows as
`$LAST_PROOF/last_proof.rows` and emit its program with
`solana-lift-last-proof program "$LAST_PROOF/last_proof.rows" "$LAST_PROOF/last_proof.so"`.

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

The release build of the committed implementation gave the same bytes. On
k=17 it took 6.115493 s to prove, 1.058 s for fill and 11.748 s for the
reusable key at load 57.13 / 66.65 / 70.09. The first code and tree took
1.658 s, cells 0.378 s, the hashing check 0.991 s and the second code and
tree phase 0.552 s. Peak device buffers were 3,922,030,592 bytes. Traffic
was unchanged. Five consecutive fresh release processes with a populated
cache took 25.626, 19.016, 17.606, 30.635 and 82.127 ms to open.

The program emitted from the k=17 sample's rows also accepted the GPU
proof in LiteSVM. The two calls used 1,095,482 and 1,178,048 compute units.

The committed small GPU gate in one process measured the following at
load 10.93 / 70.59 / 71.84. The peak is cumulative across the three proofs.

| k | Proof time | Device peak in bytes | CPU bytes equal | LiteSVM |
| -- | --: | --: | -- | -- |
| 6 | 103.931674 ms | 31,879,168 | yes | accepted |
| 8 | 135.355649 ms | 102,821,888 | yes | accepted |
| 10 | 379.563016 ms | 377,548,800 | yes | accepted |

A separate k=17 run with `DSIG_VK_PROF=1` at load 87.29 / 72.76 / 71.73
recorded 2,122.698 ms in 4,212 dispatches. Of these, 2,464 butterfly
dispatches took 825.612 ms and SHA-256 dispatches about 810.116 ms.
Even these two operations exceed 0.5 s on their own. Device timestamps
are diagnostic under load. They exclude host work and readback. In this
run `blocks_at` took 4.150 ms on the device and 1.658 s for the entire
host phase, which also returns 96 MiB and constructs the CPU field values.
The host phase took 0.529 s in the preceding release run.

## Full custody circuit

A full custody batch from `2ac5bdc71` with the aligned `b4f99cc23` artifact
pack used 159,373 gates and 95,817 hashing rows at k=18. On the RX 6750 XT
at load 7.44 / 39.94 / 57.19, the release build took 18.556332 s to prove,
1.649 s to fill the table and 21.159 s once to build the key. Peak device
buffers were 4,220,325,888 bytes. There were 801,504,128 bytes uploaded and
201,871,352 downloaded in 176 jobs. The first code and tree took 2.990 s,
the second phase 1.321 s and cells 0.528 s. The largest remaining phase
was the 8.591 s CPU sumcheck for the circuit's hashing equations. It is
separate from the SHA-256 Merkle construction.

The 209,065-byte proof matched the CPU recording from burst-3 and its
SHA-256 was `c1aa0160b2c0e5fce50294f9d6698ae0f3ff8aad327bf4f3015dc1bb1d93b1ba`.
A separate run of the ignored GPU test re-proved it and passed all three
calls of the emitted verifier in LiteSVM, using 896,106, 877,749 and
759,504 compute units respectively.

The token-room revision at `965e3e6bc` needs a fresh
`panzk/sem-vm-state`, then `panzk/recorded-custody` and
`solift/last-proof-custody`. With the older pack on that checkout,
`ROOM.counts()` returned `Refused` before any last proof was attempted.
The regenerated full batch used 163,097 gates and 96,816 hashing rows at
k=18. The release run at load 53.71 / 57.26 / 60.83 took **18.605085 s**
to prove and 20.477 s including table fill. The reusable key took 23.567 s
and opening the device took 140.672 ms. The first code and tree took
2.950 s, the second phase 1.309 s, cells 0.859 s and the CPU hashing
check 8.128 s. Peak device buffers were **4,220,325,888 bytes** with
801,504,128 bytes uploaded and 201,871,384 downloaded in 176 jobs.
The 209,321-byte proof and the statement matched the CPU output from
burst-2. The proof's SHA-256 was
`6e9ba17e2e47d3cd9409109c2d83914cd86850015f633fb17defa3924d80c925`.
The ignored GPU test repeated the byte comparison and passed all three
calls in LiteSVM, using 897,567, 877,423 and 759,632 compute units.

Both custody cases exercised full local batches. These measurements do
not establish sub-second finality or a speedup against an identical CPU
host. The CPU reference ran on a different machine.
