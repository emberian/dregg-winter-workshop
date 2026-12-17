# Where the real opening tapes separate

16 December 2026. The [native Rust regression](../../panzk/crates/panzk-zkvm/examples/opening_coupling.rs)
uses two valid SemVM payment executions with the same public statement,
trace shape and one different unused private Arena bit. It proves and
verifies a complete receipt for each under Everyday80 and Qrom148.
Both use the ordinary prover path and operating-system entropy.

The first differing word absorbed by each actual verifier is word 146,
the first word of the 48-byte committed root. Every subsequent squeezed
rate block differs, 313 of 313 under Everyday80 and 314 of 314 under
Qrom148 in the measured runs. The complete receipts are distinct.
Their lengths varied with the merged PCS opening.

| Profile | Complete receipt bytes | First changed absorbed word | Changed squeeze blocks | Joint fiber rank |
| --- | ---: | ---: | ---: | ---: |
| Everyday80 | 145,952 and 149,472 | 146, root | 313 / 313 | 257 against 256 pads |
| Qrom148 | 161,936 and 161,968 | 146, root | 314 / 314 | 257 against 256 pads |

The one-bit logical difference maps to committed word 7,448. That word
lies outside the uniform rows and every bank range. A correction using
only the allowed uniform words and bank pads cannot make the complete
committed tables equal at that word. An identical committed root for
those different tables would therefore require a hash collision. The
test checks the placement and the first transcript divergence on the
actual receipts. It is an algebraic statement about equality of these
two commitments, not a proof that their roots are distinguishable.

The test also extracts the actual first-stage PCS addresses from both
verifier tapes. Reusing one pad correction across the union of those
addresses has augmented rank 257 with only 256 pad columns. Separate
fresh pads are required, consistent with the [broader fixed-tape
measurement](guest-opening.md).
The complete regression passed ten additional Everyday80 pairs and
five additional Qrom148 pairs with fresh operating-system entropy.

This locates the next whole-proof hiding obligation. The fixed-tape
repair preserves many verifier equations after the root is chosen.
The real prover rebinds its random generator to the full witness before
drawing masks, commits the masked table, absorbs its root and only then
draws verifier challenges. A distributional proof must bridge the two
root distributions under a stated commitment assumption and couple the
adaptive transcript, retries and later PCS messages. No exact-root
algebraic correction or repeated-seed experiment supplies that bridge.
The Rust regression establishes correct complete receipt acceptance and
the location of the boundary. It does not establish whole-proof hiding.
