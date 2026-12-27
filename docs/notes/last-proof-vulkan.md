# Wired last proofs on Vulkan

Enable `dsig-lastproof/vulkan`. Pass a `dsig_vulkan::Device` to
`dsig_lastproof::wired::prove_gpu(&device, &key, &table, &statement)`.
`Device::open()` builds the full set of pipelines. For a dedicated worker,
`Device::open_lastproof()` builds just the seven pipelines it needs
(`last_transform`, `last_hash`, `last_sum`, `last_cells`, `last_hashed_r0`,
`last_hashed_round`, `last_hashed_fold`). Reuse the device on its thread and
the circuit key across batches. A failed device open, allocation or submission
ends the GPU request with an error.

A node proves custody batches on the device when its role config has
`gpu = true` (`keygen --gpu` writes it for provers) or it is started with
`--gpu`. The setting says what the machine has. The proof, its bytes, the
circuit key and the program that checks it are the same on either prover, so
a network may have provers of both kinds and the vault cannot tell them apart.

`core::check_keys(manifest, role, gpu)` runs when a prover or a sequencer
starts, and `core::proves_for(manifest, gpu)` in `ops check`. With the
setting, the node needs `last-proof` and `vulkan` in its build and a device
that opens: it makes the circuit's key and opens the device once, or ends
there with `opening last-proof GPU: ...` (no device or driver) or `a device
needs a build with the vulkan feature`. Without the setting, a node opens no
device. `core::execute_prover_job` takes the same setting on the `ssq-prover`
thread, which opens a device of its own at its first proof and keeps it.
`core/custody.rs` keeps the key of each installed room for as long as the
process runs, a prover's from its start on (a sequencer makes the key to know
its name and lets it go): a room's rows and plan are read once, so new rows
need a restart. A device that fails later fails that job with an error, and no path
goes from the device's prover to the CPU's. `solana-squared prove --gpu`, the
prover outside a network, has no check at its start and reports a missing
device at each job. `LastProver::new` is the CPU constructor.

## Reproduce

Use the pinned glslang compiler and the generated artifacts of one revision.
For the small tests, run `scripts/emit-all solift/last-proof` if the plans
and programs are absent. The normal workspace emission order also supplies
the sidecar artifacts for the Vulkan dependency.

```sh
cargo test --locked -p dsig-vulkan --lib -- embedded_spirv_modules_are_well_formed pipeline_cache_ tiled_openings_match_the_full_heap --nocapture --test-threads=1
cd dsig-v2/crates/dsig-lastproof
cargo test --locked --test hashing_check -- --nocapture
DSIG_VULKAN_REQUIRE_GPU=1 cargo test --locked --features vulkan --test on_solana vulkan_proofs_are_identical_and_accepted -- --nocapture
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

The node's tests: a unit test of the prover a node's setting gives, in both
builds, and a network of nine processes whose prover is set to the GPU. The
second first starts that prover with a Vulkan driver that cannot be loaded
and requires it to end with the device's error.

```sh
cargo test --locked -p solana-squared-runtime --features last-proof --lib core::custody:: -- --nocapture
cargo test --locked -p solana-squared-runtime --features last-proof,vulkan --lib core::custody:: -- --nocapture
SOLANA_SQUARED_BATCH_CIRCUIT=$(cat dsig-v2/crates/dsig-lastproof/artifacts/last_proof.name) \
SOLANA_SQUARED_LAST_PROOF_SO=$PWD/dsig-v2/crates/dsig-lastproof/artifacts/last_proof.so \
LAST_PROOF_ROOM=$PWD/dsig-v2/crates/dsig-lastproof/artifacts \
DSIG_PIN=0 \
cargo test --locked -p solana-squared-node --features last-proof,vulkan \
  --test custody_live_batch live_multiprocess_custody_batch_settles_with_vulkan_last_proof \
  -- --exact --ignored --nocapture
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
* The device computes the sums along rows, the large cells rounds, and all
  `k` row-variable rounds of `Dsig.LastProof.Hashed` directly over the
  VRAM-resident digit table (`tree.input`, zero extra table upload):
  - Round `m = 0` (`last_hashed_r0`) runs the Keccak equations in `F_p`
    (single-word Montgomery arithmetic, handling arbitrary bytes `0..255`
    without overflow), one 64-thread workgroup per row pair (`1` thread per
    bit-place `u ∈ 0..64`).
  - Rounds `1 <= m < cut` (`last_hashed_round`, packed mode) reconstruct
    folded cells on the fly from `tree.input` using `R²`-scaled equality
    weights and Montgomery reduction (zero 64-bit modulo), loading each
    5-lane Keccak row once for `chi`.
  - Once remaining rows fit in `<= 2¹⁵` (`cut = k.saturating_sub(15).clamp(1, k)`,
    `~1.31 GiB` for the 28-word Montgomery `Bound` buffer), `last_hashed_fold`
    materializes `Bound` once and folds it in-place for rounds `cut <= m < k`.
  - Only `144 B` per round crosses back to the host transcript; after round
    `k - 1`, three `along_rows` calls produce the three bound rows
    (`144 KiB` total) for the eleven word-and-place rounds on the CPU.
  - Dispatch grids wider than the device's X limit use the common
    two-dimensional grid and `dsigGroupID`.
* Table fill (`Circuit::fill`) parallelizes hashing carries directly from the
  64-bit state words via bit-parallel full adders inside the row pass and
  uses `pclmulqdq` when the processor has it. The block values at beta are
  computed from the table in host memory by both provers (`wired::blocks_at`);
  the device used to compute them and send 192 MiB back, and has no such
  kernel now. Total readback at `k = 18` went from 201.9 MB to
  692 KB.
* Circuit setup, transcript, rows/reads/wires checks, fixed column openings
  and final serialization remain on the CPU. The device meter counts
  allocated device buffers including the idle pool. Host staging, driver
  allocations and the CPU's fixed key are outside this figure.

## Measurements on hbox

RX 6750 XT, RADV NAVI22, eight Rayon threads (`RAYON_NUM_THREADS=8`) under
`swarm-build`. The host was shared; host load is recorded beside each run.
Proving starts after the device, fixed key and table are ready.

### Differential & small-circuit gate (`k = 6, 8, 10`)

`vulkan_proofs_are_identical_and_accepted` verified bit-exact equality of all
`Ended { point, values, rows }` fields and transcript bytes from
`hashed::alone_gpu` against CPU across `cut ∈ {1, 2, 3, 4, 8}` on
`sample_hashed(8)`, random digit tables (`k = 6`, `cut ∈ {1, 2, 3, 6}`), and
non-digit byte tables (`0..255`, `cut ∈ {1, 3, 6}`), plus full proof byte
equality and LiteSVM acceptance across four circuits:

| k | Kind | Proof bytes | Device peak (B) | CPU bytes equal | LiteSVM |
| -- | -- | --: | --: | -- | -- |
| 6 | wired | 71,583 | 35,565,568 | yes | accepted |
| 8 | wired | 83,983 | 102,821,888 | yes | accepted |
| 10 | hashed | 98,975 | 377,552,896 | yes | accepted |
| 10 | lanes | 98,935 | 377,552,896 | yes | accepted |

On the seven-pipeline `open_lastproof()` path in release builds, cold open
with a fresh pipeline cache took 29.388 s and three consecutive warm opens
took 89.239, 46.495, and 40.192 ms (earlier 5-run warm check: 43.381,
421.646, 81.290, 56.028, 76.086 ms).

### Release `k = 17` and `k = 18` full custody (same-host CPU vs GPU)

Measured in release mode on `hbox` (`RAYON_NUM_THREADS=8`) with byte-for-byte
`cmp` and SHA-256 verification between CPU `prove` and GPU `prove-gpu` on the
same plan and inputs. Each is one run. The load is the one-minute average
before the GPU run; the CPU run followed it and its load was not recorded.

| Circuit | Gates / Hash rows | Load | Fill | CPU prove (w/ fill) | GPU prove (w/ fill) | Speedup | Hashed CPU -> GPU | Peak VRAM (B) | GPU download (B) | Proof SHA-256 (CPU == GPU) |
| -- | -- | -- | --: | --: | --: | --: | --: | --: | --: | -- |
| `k = 17` sample | 100,000 / 0 | 27.24 | 0.595 s | 27.528 s (28.286 s) | 4.694 s (5.289 s) | 5.86x | 0.288 s -> 0.108 s | 4,197,023,744 | 685,872 | `9b7221b12d3cc738...6168eb23` |
| `k = 17` hashed | 50,000 / 76,159 | 21.99 | 0.740 s | 31.607 s (32.388 s) | 5.651 s (6.391 s) | 5.59x | 4.489 s -> 0.726 s (6.18x) | 4,197,023,744 | 685,296 | `e52f2d5fe40a5c62...cf80c2d0` |
| `k = 18` custody | 163,097 / 96,816 | 20.46 | 1.069 s | 56.957 s (57.923 s) | 11.421 s (12.490 s) | 4.99x | 6.985 s -> 1.399 s (4.99x) | 4,220,325,888 | 692,440 | `9c8683ec6713f9e3...8773cd00` |

Full `k = 18` custody (`207,177 B` proof, `163,097` gates, `96,816` hashing
rows) by phase. The earlier GPU prover, with the hashing check on the CPU,
took `18.605 s` to prove and `20.477 s` with fill on a batch of the same gate
and row counts, at load 53.71, and downloaded `201,871,384 B`. The two runs had
different loads and different proofs, so the differences are not a controlled
comparison.

* Table fill (`Circuit::fill`): `1.872 s` -> `1.069 s`
* First code and tree: `2.988 s`
* Cells check: `0.708 s`
* Words at beta (`blocks_at`): `0.388 s` (on the host)
* Rows check: `0.594 s`
* Hashing check (`Dsig.LastProof.Hashed`): `8.128 s` (CPU) -> `1.399 s` (GPU: `0.067 s` round 0 + `0.392 s` round 1 + `0.728 s` rounds 2..17 + `0.176 s` Bound build/fold/ends)
* Reads check: `1.434 s` (`0.398 s` in the CPU prover's run; both are host code)
* Wires check: `0.584 s`
* Weights + first folds: `0.121 s` + `0.575 s`
* Second code and tree: `1.301 s`
* First rows read + other rounds: `0.654 s` + `0.641 s`
* Peak device buffers: unchanged at `4,220,325,888 B` (`< 4 GiB`); total GPU upload `820,480,304 B`, total GPU download `692,440 B` in 220 jobs.

### A network whose prover is set to the GPU

`custody_live_batch::live_multiprocess_custody_batch_settles_with_vulkan_last_proof`
is the gate `last-proof-custody-gpu`, which the integrator runs on hbox.

One run so far: hbox, 2026-12-27 16:43 EST, this change over main
`22b8637989`, test profile, eight Rayon threads, load 64 falling to 24.

* The prover started with a Vulkan driver that cannot be loaded ended after
  36.3 s with `opening last-proof GPU: no suitable Vulkan GPU:
  vkCreateInstance returned -9 (no driver)` (48.6 s and 56.0 s in two earlier
  starts, at loads 51 and 76). Nearly all of that is the `k = 18` key, which a
  node makes before it opens the device.
* Nine processes. The batch (a deposit, a payment of two legs, an exit) was
  certified at 3.75 s. The prover's log: `[last-proof] Vulkan GPU device
  opened: AMD Radeon RX 6750 XT`, then `custody batch 0 for L1: proved in
  25.7 s`, the key of its first batch included. The vault settled it at
  121.96 s and paid the exit of 1,500,000 lamports at 122.07 s (7,202 units).
* The test then failed where it lists the payer's transactions: three, where
  it expected two. That list was out of date at that base, and main has it
  mended since `0efacb77298e`. So the run shows a node proving on the device
  and its batch settling; it is not a green gate. The start before it, at
  load 76, failed earlier: the prover had not answered `/health` within the
  120 s that `localnet_up` waits, most of which went into the key.

The logs are with the lane that ran it
(`~/claude-tmp/fable-q1-h1b-vulkan-lastproof-live-node/evidence/`).
