# Replaying the examples and proofs

Run these commands from the unpacked paper directory. The first needs only
Python 3.10 or newer with assertions enabled. The second adds the Lean proofs.
The third includes all of those checks and an optional numerical comparison.

```sh
python3 -B artifacts/check.py --python-only
elan toolchain install leanprover/lean4:v4.37.0-rc2
python3 -B artifacts/check.py
python3 -B artifacts/check.py --scipy
```

The last command requires SciPy in the active Python environment. The reference
run used CPython 3.15.2, SciPy 1.18.1 and Lean 4.37.0-rc2 on macOS. The script
compares each requested section against [expected.txt](expected.txt) and exits
with a nonzero status on failure. The sparse tree fixture uses CPython's seeded
sampling order. If a different runtime changes this order, compare with the
reference interpreter.

The archive includes the paths in [sources.txt](sources.txt) under
`evidence/`. The checker uses no Git history, Lake project, prebuilt proof
objects or network services. With the toolchain installed, Lean compiles in
a fresh temporary directory with one worker. To use a repository checkout,
run this command from its root.

```sh
python3 -B docs/papers/unresolved/artifacts/check.py --root . --scipy
```

## What to inspect

| Question | Source and check |
|---|---|
| Can owners wait until exit? | `DarkLadder` checks the reversible example and backing invariant. `dark-ladder.py` enumerates two successive exits. `claim_laws.py` compares full adaptive payout laws, including the zero versus 1/36 collision. |
| Which guarantees precede a draw? | `tree_law.checks` compares adaptive transcript probabilities with direct tree enumeration. `claim_floor.exhaustive` checks 2,048 portfolios. The depth-18 sparse run is one seeded trace. |
| When does a common plan exist? | `PrefixNet` and `CommonPlan` cover descending cuts, the greatest permitted plan (`greatest_allowed`), the full product of permissions with a type set per action (`uniform_actions`) and the shared-bit counterexample. `prefix_net.all_certificates` tries all 110,592 labelings of the tiny fixture family. `protocol/PermissionCircuit.lean` checks the Boolean dependency rule, conservation of each asset's total over all parties at settlement (`conservation`) and the three-wallet reference balances (`reference`). |
| What can a participant infer or choose? | `private-dispatch.dispatch` checks supplier marginals. `SlotPrivacy`, `SwitchChoice`, `ChoiceResource`, `ChoiceEffects` and `BranchRights` separate timing, coordination and preview rights. The Python checks enumerate small schedules, Boolean tables and finite coin constructions. |
| Which labels suffice? | `OpenMarket`, `BonsaiContinuation`, `DecisionInterface`, `BoundedMenu` and `JointObservation` test replacement and observation criteria under their stated interfaces. |

The Lean section of [expected.txt](expected.txt) lists each namespace and
the names checked with `#print axioms`. Compilation treats warnings as errors.
The audit permits only `propext`, `Classical.choice` and `Quot.sound`, so a
dependency on `sorryAx` fails. The optional SciPy pass compares floating-point
linear programs on 33 graph classes. The fractions printed there summarize
numerical answers. Exact bounds come from the proofs and finite constructions.

## Allocation traffic

For the separate synthetic allocation comparison, install NumPy and a version
of cryptography with HPKE support (tested with 2.5.4 and 50.0.2, respectively).
Run `python3 -B artifacts/eager_control.py` from the paper directory. It checks
three histories against a sorted reference and compares online byte counts with
[measurements.csv](measurements.csv). The admitted-prefix scan skips only
publicly vacant slots. It is a sensitivity check added to the archived
`turnover.json` measurements.

The main checker does not repeat performance measurements or run a private
network. Its proofs concern the stated models. The finite examples use clear
synthetic inputs. Neither establishes implementation equivalence, secure
deployment, custody or recovery.
