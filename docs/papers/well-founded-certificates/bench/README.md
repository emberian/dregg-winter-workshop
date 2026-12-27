# Single-rank certificate measurements

The proof archive needs Lean 4.37.1, Lake and Python 3.9 or later. Run
`python3 check.py --lean-only` at the archive root to rebuild the extractor
and executable, replay the untimed tests and verify the recorded data.
`python3 check.py --data-only` checks the records without a build. The
standalone project uses the Lean distribution and its included libraries.

## Collect a new run

On the build host run the following from the paper directory.

```sh
lake build ExtractTheorems wfs-bench
lake env lean --version > lean-version.txt
```

Copy `.lake/build/bin/wfs-bench`, `lean-version.txt` and `bench/run.py` to
a quiet Linux host with a compatible architecture, Python and perf. Select
an available isolated CPU in place of 6. Use a fresh output directory.

```sh
python3 run.py --binary ./wfs-bench --lean-version lean-version.txt \
  --cpu 6 --max-load 2 --perf --output results
```

The driver pins itself and its children. It records the one-minute load
before measurement, every two seconds, between phases and at the end.
A reading at or above the cutoff prevents a completed environment record.
The binary and driver digests and the digests of all data files are in
`environment.json`. Durations are elapsed nanoseconds for whole batches.
Each median is the median of seven per-call times, in microseconds.
The separate hardware-counter batches use perf's FIFO control to exclude
construction, validation and warmup. `perf.csv` reports batch totals.
`--quick` is a ground-only smoke test and produces incomplete data.

## Workloads

* `time.csv` and `median.csv` cover the negative chain, positive cycle,
  guarded single component and mixed ground rules. The methods check a
  single rank, solve the whole system, solve by component, certify, and
  rank a saved trace with buckets. `generation.csv` selects the last
  method's raw batches. `size.csv` counts the emitted single-rank constraints.
  `census.csv` compares all nine interpretations for each of the sets of
  up to four distinct two-atom rules against an independent Horn evaluator.
* `applications.csv` and `applications-median.csv` use zero for inapplicable
  dimensions. For Datalog, the Herbrand count sums the relation powers.
  The naïve count includes all substitutions per clause, then all IDB
  clauses together. EDB facts are separate. An active join is a completed
  positive match in the final envelope. The solver includes envelope
  construction, active grounding, certification and its internal scan.
  The checker receives only the schema, database, table and columns.
  Its time includes rebuilding the indexes and materializing active rules.
  The compiled checker uses a hash index proved equivalent to the balanced
  search tree. A positive body of the form B(u,v), D(v,w) with distinct
  variables uses a fused join proved equal to the general implementation.
  The bucket test uses the previously computed trace.
* The win program has a path to a terminal vertex and a draw cycle.
  The access program has two three-variable rules. Each user has a group
  with one policy. Even resources conflict with themselves and odd
  resources point to the preceding even resource. This creates both
  decided grants and undefined grant/block cycles. There are two sets
  of N cubed substitutions and only 2N completed joins.
* Game CSR rows list successors. Framework rows list attackers. The
  guarded arena has one terminal vertex and a component of n−1 vertices
  with an exit to the terminal. A closed component with an outgoing edge
  at every vertex would have no initial loss or unattacked argument.
  For the timed even sizes, both whole-program iterations take n/2 + 1 rounds including the final
  equality test. The recorded solver rounds sum the two components.
  The timed scan reads the CSR directly and includes layout validation.
