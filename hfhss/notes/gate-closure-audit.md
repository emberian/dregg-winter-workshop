# Gate closure audit: odd-conductor ring, share lift, noise budget, Bench 3, precision fixes

Status of the gates raised by the external review of the `TM-HSS` / `Dark-GDN` custody path, checked against the
code at the commits cited. A gate is **CLOSED** when the claim is implemented, has a proof or test of its exact
statement, and has a negative check: a concrete mutated input that the real code rejects (or gets wrong) and that a
weakened version would accept. Everything else is **OPEN**.

| Gate | Status | Evidence |
| :--- | :---: | :--- |
| G1a: the slot tables are the conductor-127 index-7 period ring in both CRT coordinates | CLOSED | below |
| G1b: no public splitting of the secret ring (`Z[ζ_{2 n_Y}] ⊗ O_M` is one field) | OPEN: standard fact (coprime conductors), not mechanized or tested | below |
| G3a: the lift is exact on its window, for every split and pad; each opening is a bijection of its pad | CLOSED | below |
| G3b: one corrupted custodian's whole lift view is simulatable | OPEN: no simulation proof; PCG pad uniformity assumed | below |
| G4: `(Δ, q, C)` noise and scale reconciliation | CLOSED for `validation/`; the earlier compact `C = 2` claim was wrong and is corrected | below |
| G5: apples-to-apples Bench 3, local kernel separated from the 3-process path | OPEN: isolation harness built and self-tested; no uncontested ryzen_hx370 run archived yet | below |
| `OZAKI_M17` table | CLOSED | below |
| `H_max = 511` | CLOSED | below |
| Lazy-MAC guard in `rtl/p61_systolic_pe.v` | CLOSED; the 7-bit counter is redundant | below |

## G1: odd-conductor ring

`63205b1` moved `validation/`, `benches/`, `spikes/traced_matrix_hss_projected_epoch.py` and
`notes/crosspollinated-dark-matrix-hss-vfhe.md` from a power-of-two `W^κ + 1` to the index-7 Gaussian-period subring
`C_127^(7)` (`deg_W = 18`, conductor `127`, `n_Y` = the next power of two `≥ max(d, 256)`, `gcd(2 n_Y, 127) = 1`, `N_sec = 18 n_Y ≥ 4,608`).
In `validation/src/custody.rs` the ring enters only through the two slot tables `C127_OMEGA_D27` and
`C127_OMEGA_P61` (the period basis evaluated at the 18 embeddings over `Z_{2^27}` and `F_p61`). `2` splits completely in the
degree-18 field because the field is the fixed field of `<2>` (`2` has order `7` mod `127`), and `p61` splits
completely because `p61 ≡ 1 (mod 127)`.

- Test `custody::gate_tests::c127_tables_are_the_conductor_127_period_ring` (`76d0481`): rebuilds the period
  basis `η_w(σ_l) = Σ_{h ∈ <2>} ω^{g^{l+w} h}` from a primitive 127th root of unity `ω ∈ F_p61` and a generator
  `g` of `(Z/127)^* / <2>`, and finds the committed `F_p61` table among those bases. It also checks that the
  `Z/2^27` table has rank 18 (odd determinant) and that `gcd(2 n_Y, 127) = 1` for every `d` in `1..=512`. Negative checks: a
  perturbed `F_p61` entry has no witness, and a degenerate `Z/2^27` table loses rank.
- Test `custody::gate_tests::c127_slot_tables_are_one_integral_ring_in_both_coordinates` (`9665752`, bound
  tightened in `76d0481`): for every pair of basis elements the slot products have the same integer structure
  constants (`|n| ≤ 7`, the sharp bound for this ring) in both coordinates, and the periods sum to `-1`. Negative check:
  changing one entry of either table fails the check.
- Spike Falsifier T3 (`spikes/traced_matrix_hss_projected_epoch.py`, section 6) exhibits the public projection
  `W ↦ Y^{(n/κ)(2r+1)}` that splits `Z_q[W, Y]/(W^4 + 1, Y^8 + 1)`.

Together: the `F_p61` table is the conductor-127 index-7 period ring, and the `Z/2^27` table is a rank-18 image of
the same ring (it satisfies the same integer multiplication table with an invertible basis matrix).

That this ring admits no public splitting of the secret ring follows from a standard fact that is not checked here:
the conductors `2 n_Y` (a power of two) and `127` are coprime, so `Q(ζ_{2 n_Y})` and the degree-18 subfield of
`Q(ζ_127)` are linearly disjoint, and `Z[ζ_{2 n_Y}] ⊗ O_M` is the ring of integers of their compositum, a single
field. The power-of-two `W^κ + 1` ring fails exactly this (Falsifier T3). Neither a Lean proof of the disjointness nor
a search for a splitting map on the new ring is in this repository.

## G3: share lift

Protocol: `lift_round1_vec`, `lift_round2_vec`, `lift_finish_vec` in `validation/src/custody.rs` (`63205b1`),
with lift pads from the dealerless Ring-LPN PCG since `21e9933`. Custodians open only `X mod 2^16` masked by a
16-bit pad and `κ + r_k mod 2^27` masked by `r_k`, both uniform by the PCG assumption; no custodian or controller sees `u`.

- `lean/Hfhss/ValidationLiftAndRounding.lean` (`a4cf4ba`): `lift_carry_exact`, `lift_exact`. For every share split
  and every pad the lift is exact everywhere inside the window `-29 · 2^54 - 3 ≤ u + 2^51 ≤ 32 · 2^54 - 3`.
  Negative checks `lift_wrong_one_past_window_top`, `lift_wrong_one_past_window_bottom`: one step past either end, a concrete split and pad give the
  wrong `Z_{2^27}` coordinate, so this contiguous window cannot be widened. (This is not an "iff" over all `u`:
  outside the window some values still lift correctly, for example `u` congruent to an in-window value mod `q`.)
- Rust `lift_is_exact_across_its_whole_window` and `lift_breaks_one_past_each_edge_of_its_window` (`9665752`) run
  the real functions on the window edges, every reachable wrap count, extreme splits and extreme pads.
- The `Dark-GDN` residuals the code lifts are tiny (`|u| ≤ 2` in the benchmark).

- `lift_open16_onto`, `lift_open16_inj`, `lift_open27_bij` (`93ace6f`): each opening is a bijection of its pad for
  every secret, so under uniform independent pads the opened pair is uniform and independent of the secret. Negative
  check `lift_opening_without_pad_top_bit_tells_secrets_apart`: with a pad missing its top bit, one opening is
  reachable from one valid secret and not from another, so the opening tells them apart.

**Open:** a simulation proof of one corrupted custodian's whole view (its shares, its pad shares, both openings)
is not mechanized, and the PCG pads' uniformity is an assumption.

## G4: noise and scale

The readout rounding (`masked` / `extract`) adds `Δ/4` and is exact only for noise in `[-Δ/4, Δ/4)`.

- `readout_exact`, `readout_worstcase`, `readout_d128` (`|S| < 2^18`), `readout_d256` (`|S| < 2^17`) at
  `Δ = 2^27`; negative check `readout_wrong_for_row_of_2pow17_plus_1_at_d256` (`a4cf4ba`).
- Rust `w0_functional_reads_minus_eta0` (`9665752`) and `connector_readout_noise_is_the_row_times_the_client_noise`
  (`76d0481`): `connector_traced` returns the noise it sampled as seen through `L_0` (`ε_j`, `|ε_j| ≤ 1`), and
  through the real `contract` every row reads exactly `Δ <S_i, k> + Σ_j S_ij ε_j`. This is checked on unit rows
  (each reads exactly its `ε_u`) and on unequal mixed rows at `d = 256` with entries up to `2^17 - 1`. So the
  budget is `‖S_i‖_1 < 2^25`: with `|ε_j| ≤ 1` the noise then lies in `[-2^25, 2^25)`, which is the hypothesis of
  `readout_exact`. (`readout_worstcase` assumes the coarser `d · ‖S‖_∞ < 2^25`.)
- `readout_budget_ok` guards every `S_{t-1}` and `S_t` row in the `gdn` benchmark controller; negative check
  `readout_budget_rejects_the_first_row_past_quarter`.
- **Correction (`3c4fb18`):** Falsifier P7 had checked the compact regime against `Δ/2` and concluded that
  `SubChunk-2` fits `q = 2^28 p61`. Against `Δ/4` it does not (`77,205,504 ≈ 2^26.20 > 2^26`). `C = 1` fits
  `Δ = 2^27`, and `C = 2` needs `Δ = 2^29`. The spike asserts this; the dark-matrix note and `paper/` are updated.

**Open:** the connector-noise identity is tested on sampled noise, not mechanized. Sub-chunked recurrences (`C > 1`) are modeled in
the spike only; `validation/` runs `C = 1` with `α_t = 1`.

## G5: Bench 3

`notes/benchmarks-and-rtl-synthesis.md` §3 separates the single-custodian local contraction, the in-process
3-custodian step and (by reference) the 3-OS-process `validation/` cluster. Two problems remain:

1. None of the "measured" `i9-12900` figures in that note or in `notes/scaling-and-custody-validation.md` has an
   archived result file, and they stay `[Reported]` and attributed to that machine. They have not been re-measured:
   i9_12900 and epyc_milan never offer an idle core set (other lanes build there; at load 17 on i9_12900 and 31-38 on epyc_milan no
   measurement core was even 62% idle), and on ryzen_hx370, the quiet workstation designated for this, the run has not
   yet produced an uncontested result (see below). Build provenance: both binaries report, through `buildinfo`, how
   they were compiled: the rustc argv cargo resolved (recorded by
   `validation/build.rs` from `CARGO_ENCODED_RUSTFLAGS`), the effective `-C target-cpu` (the last one, in the
   `-C x`, `-Cx`, `--codegen x` and `--codegen=x` spellings), any argv token that overrides codegen behind the
   profile (`opt-level`, `debug-assertions`, `overflow-checks`, `target-feature`, or an `@argfile`), the
   compiled-in target features, the profile's opt-level and debug setting, whether debug assertions are on, and
   `rustc -V` of the compiler cargo invoked. `measure.py` refuses the run unless the two binaries agree, the
   effective target CPU is literally `native` (an explicit `znver4` with the same features is refused too), no
   codegen override is present, the compiled-in features equal the `rustc +1.99.1 --print cfg -C
   target-cpu=native` set of the measured host (over the probed features), the profile is opt-level 3 without
   debug info or debug assertions, and the compiler is `rustc +1.99.1`. Arguments passed after `cargo rustc --`
   never reach the build script, so builds for measurement go through `cargo build` with `RUSTFLAGS`. It refuses
   to merge rows from a different machine, compiler, WAL filesystem, build or case set, and discards contested
   samples. Result files are self-asserted; they are not signed. `HFHSS_BOX` is a label;
   the CPU model string and the affinity-mask size are recorded beside it.

   **Isolation** (`validation/measure.py`, `44a458f` to `d0af4f4`). The harness measures on a core set rather than
   waiting for the box: `HFHSS_CPUS=auto` takes whole physical cores from the quietest up while their summed busy
   load fits `0.10 + 0.05 n` cores, keeps 8 (or `HFHSS_AUTO_OUTSIDE`) logical CPUs outside for the driver and the
   box's own work, and exits 75 within seconds below 5 physical cores. Each case runs on one hardware thread per
   physical core, at a thread count clamped to the set (rows store the requested and the run command). A capture is
   discarded when foreign load on the set (busy time minus the benchmark's own process tree) exceeds that limit, or
   when one foreign thread, charged per second to the core it last ran on, averages more than 0.30 cores over the
   capture; CPU that no sampled thread accounts for is charged as one "unattributed" thread. Threads at nice ≥ 10
   are recorded and not counted, except on the SMT siblings of the cores a case uses, where all foreign load counts.
   That split rests on a measurement taken by the self-test on ryzen_hx370: a nice-15 busy loop on the same hardware
   threads left fixed work at 0.97-0.98 of its time alone, and on their SMT siblings slowed it 1.57-1.63x while
   taking none of its CPU time. The self-test (`--self-test-isolation`, run at the start of every measurement)
   requires: no intruder, and an intruder outside the set, accepted; a nice-0 busy loop on an unused set core, and
   on each of the four workload cores, refused by both the idle gate and the capture, and charged about one and
   about half a core; nice-15 loops on the workload's own threads accepted, with the workload keeping 90% of its CPU
   and fixed work within 10% of its time alone; nice-15 loops on the SMT siblings refused.

   **State on ryzen_hx370.** The self-test passes when the box is quiet. What keeps landing on the measurement set is
   another project's job in the shared build pool (a MESA sweep: nice 15, unpinned, one full core). Whenever the
   outside cores are busy, the scheduler moves it onto the measurement cores, including the SMT siblings of busy
   ones, and the harness then rightly refuses. A few rows were measured in one run with an earlier version of the
   harness and are not archived (that version did not watch SMT siblings). Six further attempts, ten minutes apart,
   found no quiet core set at all (ryzen_hx370's load rose to 28 on 24 threads). The two self-test transcripts are in
   `validation/results/isolation_selftest_ryzen_hx370.log`. G5 stays OPEN until a run archives
   `validation/results/validation_headline_ryzen_hx370.json`.
2. The `66.5 s/step` reference is an earlier single-server prototype (`dark_gdn_continual.rs`, Apple M2 Max). It is
   not in this repository and was never re-measured, so every "speedup vs `66.5 s`" divides an `i9-12900` number by
   an external number from another machine.

## Precision fixes

- `OZAKI_M17` (`63205b1`): `benches/src/lib.rs:347` is
  `[256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181]`; pairwise coprimality is
  asserted when the tables are built (`benches/src/lib.rs:365`).
- `H_max = 511` (`63205b1`): `spikes/ozaki_subring_matrix_boot_spike.py` asserts `h_i32_m256 == 511` and that
  `H = 512` overflows `int32`; `notes/crosspollinated-ozaki-subring-matrix-fhe.md` states `H_max = 511`.
- Lazy-MAC guard (`63205b1`, cleaned up): `rtl/p61_systolic_pe.v` enforces the 68-bit lazy guard band solely via the
  hardware `ovf == 127` pre-fold (`guard_sat`). The redundant 7-bit `mac_guard_cnt_q` / `cnt_fold` counter has been
  removed (`889 -> 882` `FDRE`s/PE, `1,000 -> 955` LCs/PE; `14,224 -> 14,112` `FDRE`s and `15,952 -> 15,008` LCs per
  `4x4` tile under `rtl/synth_check.ys`), and `rtl/check_guard_mutants.sh` verifies both `rtl/tb_p61_pe.cpp` and the
  functional 4x4 tile testbench `rtl/tb_p61_tile.cpp` pass on `real` and fail on `nosat` (`validation/results/rtl_guard_mutants.log`).

## Open items (2026-11-30)

- **G5.** Archive one uncontested `validation_headline_ryzen_hx370.json`, with its transcript, from
  `validation/measure.py` at `d0af4f4` or later. Then mark the custody and benchmark notes' headline rows
  measured, citing that file and the thread counts it ran at. If ryzen_hx370 stays contested, the remaining options are confining the foreign niced job to the outside cores for one run
  (needs the owner's or the human's agreement) or a root-configured cpuset on one box.
- **G1b.** Mechanize, or test, that `Z[ζ_{2 n_Y}] ⊗ O_M` admits no public splitting.
- **G3b.** A simulation proof of one corrupted custodian's whole lift view; the PCG pads' uniformity is assumed.
- **G4.** The connector-noise identity is tested on sampled noise (`connector_readout_noise_is_the_row_times_the_client_noise`), not mechanized.
- **RTL (closed).** Removed redundant `mac_guard_cnt_q` / `cnt_fold` from `rtl/p61_systolic_pe.v`, added full
  `rtl/tb_p61_tile.cpp` Verilator cosimulation + `nosat` mutation checks across both PE and 4x4 tile, and re-synthesized
  (`validation/results/rtl_synth_check.log`, `validation/results/rtl_guard_mutants.log`).
