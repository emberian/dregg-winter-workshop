# Measurements

`FixCertBench.lean` builds each input, checks that its certificate is accepted
and an altered one refused, and times the methods in turn. `run.py` pins it to
one core and records the samples, the processor, the load and the digests.

```sh
lake build fixcert-bench
python3 bench/run.py --binary .lake/build/bin/fixcert-bench \
  --lean-version lean-toolchain --output /path/to/results
```

* `raw_samples.tsv`: nine batches for each method, with repetitions and time.
* `medians.tsv`, `sizes.tsv`: medians and the sizes of inputs and certificates.
* `environment.json`: processor, core, load at intervals of two seconds, digests.
  The name of the machine was replaced after the run.
* `checks.txt`: the last line is written when all inputs passed.

Columns `dim1` to `dim3` are, by family: rules, premises, rounds
(`singleSccChain`, `agg_*`); edges, priorities, recursive calls of the solver
(`deepLadder`, `jurdzinskiLadder`); edges, worlds, calls (`modal_mu_fairness`);
modules, edges, calls (`openfix_hcomp`).

Checkers and the solvers for normal programs and Datalog are the definitions
that the theorems are about. Defined here, and not covered by a theorem:
`solveParityFast`, `solveAggFlatFast`, `pasteLinearK`, and
`checkGuardedAccessLoglinear`, which checks guarded tables for the one clause
of the measurement.
