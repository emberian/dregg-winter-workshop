# A fixed predecessor schedule inside the guest

The [Lean emitter](../../panzk/lean/PanZk/Zkvm/RegisteredOrdinals.lean)
turns a verifier-selected schedule into a standalone SemVM check.
The [Rust differential](../../panzk/crates/panzk-zkvm/src/sem_vm/ordinals/registration.rs)
uses public statements from the [positional guest](guest-routes.md).
The verifier's [structural recipe](guest-ordinals.md) counts checks and
products. Replay supplies the offsets for this exact schedule.
The verifier must approve the resulting registration independently.
An incoming certificate cannot select its own checker.

| Child | Bits | Runs | Coprocessor slots | Claims | Exponent |
|---|---:|---:|---:|---:|---:|
| 1 | 28 | 52 | 15,845 | 258 | 1,315 |
| 2 | 31 | 68 | 27,558 | 429 | 2,403 |
| 3 | 32 | 69 | 28,788 | 447 | 2,496 |
| 4 | 32 | 69 | 28,807 | 447 | 2,496 |

All four generated programs accepted the matching views. Substituting
the step-three program for step four failed despite the matching width,
run count, claim count and exponent.

The guest checks the eight book and hash words, skips 15 variable
execution words, then checks the trace shape and channel topology. It
checks each coprocessor descriptor and computes the final channel's
α, cross and ClaimBatch c₀ coefficients as λ^(q−2), λ^(q−1) and λ^q.
All three are compared to the packed view. Coordinated rescaling still
satisfies the two relative equalities but fails this check on each
tested receipt. The controls also cover changed descriptors, statement
binding, coefficients and a synthetic zero challenge.

This does not prove a self-referential registration. Each generated
book targets one existing predecessor book and shape. Embedding it
into that predecessor would change the book digest. The harness passes
the actual transcript, pointers, λ and bank as inputs and executes the
guest without generating another proof. A parent must derive those inputs,
bind the skipped execution words and validate the remaining hidden
algebra. The next step is to make the shape rule independent of the
specific predecessor digest, then bind the digest at the parent boundary.

## Reproduce

Use the library test executable from [the recursive experiment](fp-pcs.md),
a positional q20/28/31/32 combined directory D and a matching four-step
receipt directory RUN. Use the same absolute paths in every process.
The emitter overlay supplies the matching FpRaggedCore module.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
O=$(mktemp -d /tmp/ordinal-check.XXXXXXXX)
test_schedule() {
  DWW_FP_PCS_INLINE="$D" DWW_FP_PCS_RECEIPT="$RUN/receipt$1" \
    DWW_FP_PCS_STEPS="$1" DWW_ORDINAL_DIR="$O/$2" \
    "$TEST_BINARY" --ignored predecessor_query_ordinals --nocapture --test-threads=1
}
for n in 1 2 3 4; do
  mkdir "$O/$n"
  DWW_REGISTER=1 test_schedule "$n" "$n" || exit 1
done
overlay=$(find "$D" -type d -name 'build.*' | head -1)
(cd panzk/lean && lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j2 --run \
  PanZk/Zkvm/RegisteredOrdinals.lean "$2/1" "$2/2" "$2/3" "$2/4"' sh "$overlay" "$O")
for n in 1 2 3 4; do test_schedule "$n" "$n" || exit 1; done
DWW_OTHER_SCHEDULE=1 test_schedule 4 3
```

If the book directory only contains emitted plans, set overlay to the
corresponding private build directory from FpPcsEmit.sh.
