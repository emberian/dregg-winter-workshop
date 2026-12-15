# A refusal test for every store in a settlement

A useful rule for the [SDK router](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs#L3880) is that every local error must leave the *next operation* with the same choices and balances it had before the call. A clone alone does not establish that property. Conversely, an absent response to an externally submitted payment does not establish refusal.

## A small control

The previous review identified ignored venue restoration errors. The current router stages two pools, two orders and each venue before running the fallible operation. Its old snapshot decoder and restore loop have disappeared. The [pilot](review-value.py) reads the actual Rust staging implementation and outer method from the working tree. It substitutes simple stores for the domain objects and replaces the inner operation with six observable writes. It checks every possible return of an error before, between and after these writes. It then retries once and compares the result with one successful operation.

Run from the repository root with a warm Rust toolchain. All objects are local and ephemeral.

```sh
work=$(mktemp -d)
python3 docs/notes/review-value.py | rustc --edition=2021 -Ccodegen-units=1 --test - -o "$work/check"
DSIG_THREADS=2 "$work/check" --test-threads=1 --nocapture
```

On hbox, independent copies passed all seven cuts. The deliberately nonconforming venue with an `Rc<Cell<u64>>` balance diverged at cuts 2 through 6, beginning with its first fill. A discarded copy had already changed the original balance. This is a counterexample to deriving isolation from the Rust `Clone` trait. It is not evidence that a shipped venue has this behavior. The scope covers ordinary error returns in one process. It excludes crashes during publication, external chain effects, and cryptographic verification of orders.

## Automating the next cycle

Generate a participant-specific test suite from the list of fallible transitions and the state each touches. Use the same two-order case for the simulated Solana and EVM venues and the OTC adapter. Capture balances, residual orders, venue capacity, nullifier membership, append positions, authenticated roots and delivery records independently of the staging code. At each cut, exercise refusal, a second action from the same owner, and retry. Compare with an uninterrupted reference. A small Lean specification can quantify over the stores with the explicit premise that writes to each working copy preserve every original observation. Each concrete implementation still needs a refinement or conformance test for that premise.

Where a step leaves the process, add a second oracle. A confirmed external effect plus a lost local write leaves an unresolved receipt to recover. Preserve its identity and check that the next attempt reconciles the same operation. The [sponsor book](../../dreggference/crates/dreggference-node/src/chain/payword/risk.rs) already records one payer's pending obligations under a trusted single-writer file assumption. Template the restart tests on that model and keep the separate grant, delivery and host checks.

The same rule helps wallet scans. The [bounded reader](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs#L3045) currently counts a matching hint past its decapsulation budget as a false positive. Require an explicit incomplete result with the next position. Splitting a scan at any position, reopening and finishing against the same snapshot should return the same owned notes as one unbounded scan, modulo duplicate suppression. A budget limit must never become evidence that no payment arrived.
