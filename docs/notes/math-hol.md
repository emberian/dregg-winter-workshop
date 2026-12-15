# Mathematical HOL certificates from real library articles

A good unit of reuse is a **proved sequent with its theory and all hypotheses**. For the query “does a prime at least 2026 exist?” HOL Light already supplies the hard part, the unboundedness of primes. Specializing that theorem took 18 additional primitive inferences. Replaying its transitive proof costs far more.

The [library example](../../panzk/crates/panzk-zkvm/examples/hol_library.rs) translates the selected v6 article subset into the [Rust HOL builder](../../panzk/crates/panzk-zkvm/src/zkhol.rs). It checks each declared export against the derived sequent, reuses earlier exports within a shared arena, then calls `check_dag`. It also rebuilds individual dependency cones and checks them again. The builder now borrows equality views instead of cloning every table per inference. Exact ordered substitution environments are interned separately for type and term substitutions. The checker still enforces first-match lookup. The uninterned baseline came from the initial isolated replay before integrating sharing.

Use the [OpenTheory checkout](https://github.com/gilith/opentheory/tree/7a51b621eacd1bfa75600dac3827f1a1f6a89978/data/theories). The prime example pins SHA-256 of the article, including its imports, and constructs the expected typed target independently of the derived conclusion. The general article reader is a benchmark for these local fixtures.

```sh
DSIG_THREADS=2 cargo build --offline --locked -j2 --profile test -p panzk-zkvm --features lean-native --example hol_library
theories="$HOME/dev/opentheory/data/theories"
set --
for name in add mult factorial divides divides-gcd prime fibonacci; do
  set -- "$@" "$theories/natural-$name-thm/natural-$name-thm.art"
done
DSIG_THREADS=2 target/debug/examples/hol_library "$@"
DSIG_THREADS=2 target/debug/examples/hol_library --prime-at-least 2026 --prove "$theories/natural-prime-thm/natural-prime-thm.art"
```

## Measured work

| Witness | Steps | Arena nodes | Memo rows | Sum | Imported sequents |
|---|---:|---:|---:|---:|---:|
| Seven theorem articles | 66,220 | 111,674 | 328,226 | 506,120 | 539 |
| Same, intern environments | 66,220 | 111,674 | 250,491 | 428,385 | 539 |
| Prime article alone, interned | 7,011 | 15,160 | 31,781 | 53,952 | 93 |
| Unbounded primes only, export 12 | 4,321 | 9,303 | 18,751 | 32,375 | 75 |
| Specialized to 2026, inline | 4,339 | 9,346 | 18,786 | 32,471 | 75 |
| Same conclusion, cached theorem | 21 | 110 | 76 | 207 | 3 |

The seven HOL Light articles in order are `natural-{add,mult,factorial,divides,divides-gcd,prime,fibonacci}-thm`. They export 221 theorems. Earlier checked exports supply 133 of 672 import occurrences. The remaining 539 are assumptions, counted with repetition. The in-tree Lean [OpenTheory checker](../../panzk/lean/PanZk/OpenTheory/Check.lean) also accepted the seven original files separately with matching export counts. This checks article syntax and inferences under imports. No separate correspondence theorem ties the Rust translator to the Lean reader.

The **157×** reduction is a ratio of logical rows for the same conclusion after caching one universal theorem. Rows have unequal costs. This excludes name and environment tables, library construction, authentication, padding, hiding, and cryptographic proving. It measures neither elapsed speedup nor the gain over SemVM. With a single query the cache has to be built. If a batch already shares one DAG with the universal theorem, each additional instance can use the earlier proof step directly. Repeatedly charging the full theorem for every instance would overstate the gain.

## What ran and what a verifier still needs

The specialization finds the actual assumed sequents for truth and the definition of universal quantification in the article. It instantiates the definition at the natural type, lifts it over the predicate, beta-reduces and uses equality modus ponens to obtain equality with the constant true function. Applying both sides to the binary numeral 2026 and reducing gives the desired existential. The full DAG is checked before building a second DAG where the universal theorem is a local assumption alongside truth and the quantifier definition. Both reconstructions compare the exact translated target and hypotheses to the full proof. Replacing the cached query's conclusion with a different well-typed imported proposition fails checking.

The host replays the pinned article and checks that the new theory has the same name and string tables. Each imported sequent of the warm proof, including its hypotheses, must be either the actual proved universal sequent or one of the article's original assumptions. Exactly one import must reference the newly proved sequent. Both the warm and inline conclusions must match the goal independently built from the numeral. With a single fixed public class, Everyday80 proofs for bounds 0, 2026 and 4,294,967,295 passed, taking 1.14, 1.14 and 1.05 seconds respectively in single runs. The 2026 certificate occupied 458,288 bytes and decoded and verified in 15.59 ms. The earlier automatic class took 3.51 seconds and 541,864 bytes. [Certificate search](math-certificates.md) also compares a smaller class and an alternative derivation.

The host check discharges the added assumption relative to the article imports. It is separate from the warm cryptographic receipt. A third party needs either that replay or an authenticated theory manifest rooted in approved sequents and definition provenance with an acyclic derivation chain. There is no cryptographic proof here for the entire library. The [HOL DAG soundness theorem](../../panzk/lean/PanZk/ZkHol/Soundness.lean) gives a derivation relative to the axiom table. [HolMeta's linker](../../panzk/lean/PanZk/HolMeta/LinkFastSem.lean) is a starting point for package closure.

## Direct arithmetization

Use the existing node, memo and step predicates as the specification. Commit immutable typed tables once, check each constructor locally, and prove lookups for premise sequents and child obligations with strict predecessor indices. Include binder coverage, unique views, name tables, environment lookup semantics, and membership of the requested export. A substitution certificate supplies the environment and the transformed endpoints. The verifier checks its image over hypotheses as well as its conclusion. Search for a unifier can stay outside the proof.

Interning preserves order even for repeated keys. In this corpus the environment count fell from 16,362 to 9,143. Memo rows fell 23.7%, including type and term type instantiation from 32,898 to 1,964. After interning, free-variable substitution still costs 94,692 rows and closing costs 48,571. A useful next experiment is to certify each term's free-variable support and share substitution results across environments that agree on that support. Charge support construction and comparison before claiming savings. Direct tables also need a strategy for hiding rule frequencies if matching the SemVM privacy contract.
