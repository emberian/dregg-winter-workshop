# Zero-knowledge spine and slice: correctness runs and sizes, 2026-11-30

Correctness runs, not timing runs. The box was shared and loaded; times are recorded only to
show scale. Timing runs belong on an idle box with `-C target-cpu=native`.

**Host.** 24-core Linux workstation, load average 37 to 60 during the runs. `cargo test --release`,
`CARGO_BUILD_JOBS=8`, `RAYON_NUM_THREADS=8`, with a 24 GB cgroup memory cap.

**Revisions.** panzk `ebf1dd7`; dsig-v2 `7bcb322`, and `d953e34` for the two spine tests fixed
after this run.

## Results

| test | result | size | time (loaded box) |
| --- | --- | --- | --- |
| `dsig-spine` `zk::tests` (region rules, joint rank) | 5 passed (at `d953e34`) | | |
| `dsig-spine` `tests/zk_spine.rs` | 4 passed (at `d953e34`) | 9,000 gates with wiring: 885,120 B | prove and verify 1.76 s |
| `dsig-spine` `tests/zk_twist.rs` (1,024 cycles, 16 cells) | 1 passed | | 9.4 s for the test |
| `dsig-binfield` `zk_pcs` `pads_factor_has_no_zero_on_the_domain`, `high_basis_is_the_factor_times_the_low_basis` | 2 passed | | |
| `panzk-xorand` `tests/zk.rs` (SHA-256 in zero knowledge, distinguisher, rank check) | 3 passed | SHA 5,160 B, wiring 2,240 B, opening 876,780 to 885,890 B | 2.7 s for the test |
| `panzk-zkvm` `tests/zk_slice.rs` (32-byte payload) | 2 passed | 2^20-bit table, proof 1,039,940 B = opening 1,019,300 + prog 4,640 + sha 5,160 + ram 8,360 + wiring 2,480 | prove 3.60 s, prove and verify 5.40 s |
| `panzk-zkvm` `tests/slice.rs` (plain, both backends) | 14 passed | | |
| `panzk-xorand` `tests/circuit.rs`, `tests/prove.rs` | 5 and 3 passed | | |

At `7bcb322`, two spine tests failed. Both failures are fixed in `d953e34`.
- The unit test `two_claims_on_one_region_need_joint_rank` asked for rank 640 from a 9-variable
  span, which has only 512 vectors.
- The integration test that runs the circuit twice on one segment still expected the refusal
  that the joint-rank rule had replaced.

## The two opening sizes

`zk_bitpcs` quotes about 440 kB for one hiding opening of a `2^18`-bit table: the 64 lanes and
one `zk_pcs` opening. A zero-knowledge spine proof holds two `zk_pcs` openings, the table's
(through `zk_bitpcs`) and the mask bank's, plus the masked batching sumcheck. That is why the
9,000-gate proof is 885 kB with both openings at about 440 kB each. In the slice the opening part,
about 1.02 MB of 1.04 MB, is the same two openings at a `2^20`-bit table.
