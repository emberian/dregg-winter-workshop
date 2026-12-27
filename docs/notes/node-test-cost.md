# Rebuilding one node's unit tests after edits

For a series of edits to the same node in the same `lb` lane, keep the package, Cargo features and target directory fixed. Supply a test filter first or use `--no-run`.

```sh
lb run --lane NAME -- 'scripts/node-test solana-squared-node health::idle_purse_rate_tracks_recent_spending_and_resets_on_funding -- --exact'
lb run --lane NAME -- 'scripts/node-test dreggference-node binwire::packed_and_tab_codec_tests::packed_ksk_query_resp_and_tab_tick_wire_roundtrip -- --exact'
```

If the lane predates the helper, pass `--with scripts/node-test` to `lb run` from a checkout that contains it.

This is `cargo test --locked -p PACKAGE --lib` with incremental compilation enabled for that package. Cargo's `CARGO_INCREMENTAL` environment variable overrides per-package choices, so the script unsets it for this command. Other packages keep the pool's nonincremental profile. Rustc writes state in the lane's target directory. A new lane, a new feature set or a broad upstream edit can cost a full build. Use ordinary Cargo for a one-off build. The desk and integrator have a separate workspace feature mode that already enables incremental compilation for their frequently edited packages.

To switch back immediately, use `lb run --lane NAME -- 'cargo test --locked -p solana-squared-node --lib health::tests::'`. The helper changes no defaults. To remove both files, inspect the addition commit and run `git revert "$(git log -1 --format=%H --diff-filter=A -- scripts/node-test)"`.

## Trial on 2026-12-27 UTC

`dregg-burst-7`, 8 threads, 36 GiB limit, Rust 1.99.1, `lb` base `deb8d4ee5`, debug info off, opt-level 1 for both nodes. The artifact snapshot was `ad5d261e9`, supplemented by `private_defi/root_clearing_48x3.{slbc,slrn}` from `1f406d016`. This was a build and targeted test comparison at fixed inputs.

| Unit test executable | Ordinary warm dependencies, CPU s | First incremental build, CPU s | Two warm edits, CPU s | Ordinary wall s | Edited wall s | State after edits |
|---|---:|---:|---:|---:|---:|---:|
| solana-squared-node | 915 / 1,005 | 1,188 | 120 / 122 | 213 / 253 | 60 / 67 | 1.9 GiB |
| dreggference-node | 385 / 408 | 767 | 87 / 89 | 108 / 136 | 41 / 42 | 1.5 GiB |

Warm edits cut average build CPU by 87% for Solana and 78% for dreggference. Counting the first build, Solana broke even on the second build and dreggference on the third at those rates. Dreggference builds its own library as well as its unit test binary. Incrementality bypasses the library's ordinary sccache hit. Priming the library took 320 CPU seconds and subsequent edits took 40 and 42, included above.

CPU seconds are differences in the job's cgroup `cpu.stat`, including Cargo, the job's sccache server, rustc, the linker and the sampler. Each build in the table returned zero with `--no-run --timings --message-format=json-render-diagnostics`. The baseline forced recompilation by touching a source file twice with dependencies warm. Each warm incremental build restored the original bytes after a different edit to the same function. Cargo's JSON showed that only the requested package rebuilt on each warm edit. The table excludes inventory checks, test runs and negative controls. The two incorrect program edits used the helper with a test name and `-- --exact`, compiled successfully and returned 101 on the intended assertion.

The unfiltered `--list --format=terse` and `--ignored --list --format=terse` outputs matched byte for byte, including the ignored subsets (Solana 668 total, 5 ignored, dreggference 538 total, 35 ignored). Only focused tests ran. Both packages rejected an injected `compile_error!`. Changing the spending cutoff from 600 to 601 seconds failed the existing balance test. Raising the read chunk from 16 to 17 KiB failed the existing frame-header test. Restoring each made its test pass. The second restore followed a 599-second or 15 KiB edit. Debug assertions and overflow checks stayed enabled. No test sources or assertions changed on main.

At opt-level 0 the Solana peer-burst test exhausted the remaining time in a quick job. A separate paired run at opt-level 1 took 28.1 CPU seconds on the ordinary binary and 28.5 on the incremental binary. The dreggference BLE round trip took 27.8 and 27.7 CPU seconds, respectively. These are narrow tests. The helper preserves optimization.

## Where the CPU went

The pool already used lld. Its sampled CPU time was 6.7 and 6.0 seconds for Solana, 4.3 and 3.3 for dreggference. Baseline rustc test processes used 904 and 994 seconds for Solana, 375 and 399 for dreggference. At baseline the linker received 17 Rust objects per node (16 codegen units plus metadata). With incrementality it received 257 for each. Rustc's optimizer and local ThinLTO workers accounted for hundreds of CPU seconds. Stable Cargo timings did not isolate monomorphization. As an indicator of code volume, demangled text symbols containing `<` occupied 68 MB in the linked Solana executable and 53 MB in dreggference. That count includes dependencies and trait implementations.

For two diagnostic builds at opt-level 0, Solana used 173 and 175 CPU seconds. A single probe changing only codegen units to 256 used 185. Another with debug info level 1 used 227 and increased the executable from 296 to 505 MB. These probes isolated flags at opt-level 0 and do not predict their effect at level 1.

## dsig-slab

The workspace sets dev opt-level 1. Two warm `cargo check --locked -p dsig-slab --lib` runs with small source edits used 16.1 / 15.5 CPU seconds at level 1, versus 14.7 / 14.8 at level 0. Changing profiles also rebuilt generated C. An injected compiler error failed the check.

The test profile uses level 3. Building `--test slab_arx_circuit` spent 392 CPU seconds in the library compiler at level 3 and 312 at level 1 (one observation per level, excluding the different dependency and build-script costs). Both binaries listed the same eight tests. Running only `slab_arx_circuit_proves_one_sha256_compression` took 0.461 / 0.475 CPU seconds at level 3 and 0.645 / 0.706 at level 1. The one-time library saving comes with a recurring cost on this test. This sample does not establish a net saving for the workloads that share that library, so the profiles stay unchanged.

## Why keep the same test targets?

The dreggference dev-dependency on itself enables `litesvm-harness` and `fault-injection`. Its cold library compile used another 237 CPU seconds. A warm sccache hit took about two. Removing the edge changes the enabled code. Many node tests depend on private helpers, including the Solana L1 tests that use `book::tests`. Moving tests to an integration binary would also remove them from existing `--lib` filters.

In `panzk-zkvm`, 84 of the last 100 commits touching `src` at `d1c8259778` changed only `solana_squared` inside that directory. A cut there has edges in both directions. `mldsa_book` needs `step::wide`, `transparent320` uses shielded spend types and `commons_mind` calls agent functions. In the other direction, `step/{closing,fold,l1}.rs` uses crate-private `append_main_block`, `shape_in_room` and `with_marks`. A split needs a one-way interface, a way to retain the VM unit tests under the same package and updates to pinned source and artifact paths. Moving files alone would lose tests or break imports.
