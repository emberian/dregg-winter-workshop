# When may two parents use the same opening?

**Replay the same child proof. Give each newly proved parent fresh masks.**
The [journal recorder](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
reads a supplied child proof and replays its transcript. Repeating that
read adds no equations on the child's pads. Asking for another opening of
the same commitment can add equations, even at the same claim point.

On the [single payment layout](guest-portfolio.md), two separately verified
PCS openings each admitted a change of the same logical bit with all
algebraic messages preserved on its own tape. No common correction exists
for these two tapes. The second opening is a test of a possible optimization.
The journal does **not** issue this second opening.

## Whose view is being compared?

Compare witnesses for the same permitted disclosures. Fix public verifier
challenges and query indices externally, and use independent uniform mask
bits. This is an algebraic experiment. Conditioning a real Fiat–Shamir
execution on its resulting tape can change the law of the masks.

| Party | Information to account for |
|---|---|
| Leaf issuer | Has the input and execution trace, plus the coins it supplies or retains. Hiding that same input from its issuer is outside the experiment. |
| Append prover or aggregator | Sees supplied child statements and proofs, their shapes, digests, public claims and opening fields. It prepares the transcript, folds, Arena and VP export salt. A theorem about receipt bytes cannot protect inputs handed to this party. |
| Lair or observer given a [receipt](../../panzk/crates/panzk-zkvm/src/fixed_point_wire.rs) | Sees the leaf book digest, budget, count, frontier, statement roots, fuel and return fields, VP commitment, matrix IDs, counts, points and values, and the encoded parent proof with its shape and length. The VP salt and child proofs are absent. A Lair that also appends has the preceding row's view too. |
| Observer of multiple deliveries | Add the union of the disclosures, including repeated identities, order, sizes and any supplied statements or child proofs. Include any separately opened bus payload and salt. |

Different public arguments, shape, route, length or matrix groups can
already distinguish requests. Either allow those differences explicitly
or prove they are hidden. For example a 36-byte journal head fixes an
ordered commitment. It does not make a low-entropy statement secret.

## From actual recorder order to a joint view

[RecorderCoupling.lean](../../panzk/lean/PanZk/Zkvm/RecorderCoupling.lean)
tracks one send pad per recorded word and the three slots per product,
in the order used by Slab. It constructs inverse maps between uniform pad
banks and the adaptive prefix transcript over BinExt320. The common
challenge can depend on all earlier masked sends, products and crosses.
Both product equations follow for the explaining bank.

`joint_exact_iff` requires one mask change to cover the opening and batch
observations together, including the same batch slots in both maps.
`Tail.repair` proves the algebra of a two-stage correction. For a
deterministic commitment with the other coins fixed, `Rooted.exact_iff`
separately requires the same compatible root-and-message pairs in both
worlds. Revealing a pad as a root can destroy the coupling. Reusing a
product pad at two distinct challenges can determine the original value.

A real privacy claim still needs coverage for the deployed maps,
commitment and other coins jointly, the seeded sampler, openings and
selection. This does not give hiding to transparent SFQ1.

## A criterion for one shared vector of masks

The [Lean development](../../panzk/lean/PanZk/Zkvm/GuestPrivacy.lean)
uses finite uniform coins. Equality is permutation of the lists of
observations over a full enumeration, including multiplicities.

1. Group the [recorder](../../dsig-v2/crates/dsig-slab/src/hidden.rs)
   pads as sends, product pads, α and cross pads. At fixed challenges the
   four offsets are the clear sends, uv, eu and αv. Order the observed
   fields as sends, padded products, opened z and padded cross. These
   offsets may be nonlinear functions of the earlier groups. The first
   must be fixed for this witness and tape. `Recorder.explain` inverts all
   four XORs. For each observed prefix o there is exactly one explaining
   set of recorder pads per witness. This requires the triangular
   dependencies in `Recorder` and a fixed schedule of successful sends.
2. For this o, let x contain **one bit per remaining independent coin**.
   Let the two remaining observations of witness i be
   `(aᵢ(o) + Aₒ x, bᵢ(o) + Bₒ x)`. Addition is XOR. The offsets include
   the recorder pads recovered in step 1. The maps are common to the two
   witnesses, linear over the bits and allowed to depend on o.
3. `Node.criterion` proves equality of the whole distribution iff for
   **every** o a single t solves both equations
   `Aₒ t = a₀(o) + a₁(o)` and `Bₒ t = b₀(o) + b₁(o)`. An intersection of
   the conditional supports supplies t by subtracting the two explanations.
   Conversely translation by t pairs every choice of x. A failed test
   gives disjoint supports at that o. The failure probability still
   depends on how often such a prefix occurs.
4. Given any first correction t₀, `Shared.residual` reduces the second
   test to membership of `b₀ + b₁ + B t₀` in `B(ker A)`. Two separately
   solvable systems do not imply this. For two sends under the same pad,
   `reuse` reduces the condition to equality of the two clear differences.

For the [native batch](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs),
write T for the table with the recovered recorder masks and zero remaining
coins. Write E for the placement of x, including the 2q batch slots **and**
all uniform words. At fixed claim points, γ and round challenges, Q gives
the clear round pairs. P selects those same batch slots in x. Thus the
padded pairs have offset Q(T) and mask map **QE + P**. Treating the slot
in the table and the slot on the wire as independent would give a different
test. Include the clear final evaluation, the bank constraints and the
[opening](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs) in the
other measurement. Multiple readings of that table stack more rows on
the same columns. Use bit linearity for the combined system. The fiber
subsystem below also admits elimination over the word field.

`Match.post` preserves a pairing when any number of consumers project the
same observation. `Match.fresh` extends it to one more parent with
independent coins. For **each** earlier coin assignment and its matched
assignment, the corresponding parent inputs must satisfy `Node.Covers`.
This permits different private Arena contents. The maps may depend on the
common earlier view. Repeating the step in creation order gives a pairing
for a finite graph with fan-out. `Match.exact` then covers any deterministic
projection to a recipient. A new observation reading old pads directly
must be included in the earlier joint test or justified separately.

## A measured boundary on the q21 route

The [Rust check](guest-privacy.rs) executes the Keccak payment fixture,
derives its actual Qrom148 layout and 643-slot placement, then uses
synthetic table and bank values. Both openings use the same commitment,
evaluation claim and five-limb weighted bank claim with different
transcript contexts. Each passes native opening and verification.

For each tape separately the native shift solver changed logical word
512 by one bit at physical row 5, column 256. It adjusted only uniform
words. Reopening and verifying with the **original post-root transcript**
preserved the claimed evaluation, all opening coins and every PCS proof
field except the stage-zero siblings. The commitment and those siblings
changed. This comparison deliberately excludes their binding into a new
Fiat–Shamir transcript.

| Measurements accumulated | Distinct fibers | Pad rank | Rank with the one logical column | Full row rank |
|---|---:|---:|---:|---:|
| A | 188 | 188 | 188 | 188 |
| A again | 188 | 188 | 188 | 188 |
| A and B | 364 | 256 | 257 | 364 |

B alone has 185 distinct fibers. The table has 32 rows of 1,024 words.
For fiber index o the row measurement at column y has coefficient

```text
z_t = subspaces.point(f₀ + t, o >> t)
E[o,y] = product_t (if bit_t(y) then z_t else 1 + z_t)
```

The test evaluates these row equations, applies the low-coordinate
butterflies and compares **every** symbol against the verified base
fibers. Each butterfly takes (a,b) to (a + x d, a + x d + d), d = a + b.
It is invertible since the outputs determine d and then a. Thus observing
one full fiber imposes one equation per row. Uniform rows cannot correct
a failed equation in row 5. That row contains no bank words. Its uniform
columns are precisely 0 through 255. Elimination checks every prefix,
including duplicates. At the 257th distinct fiber, adding the logical
column raises the rank by one. Hence no choice of those pads can realize
this one-bit difference jointly even if all other rows are free.

This is a statement about a placed table direction. It does not exhibit
two valid payment histories with the same public statement. The test
weights follow the native bank layout but do not come from a SemVM
verifier replay. The 256-column threshold is for these fibers. Passing
that rank check alone says nothing about the other opening equations.

## Remaining obligations

* Instantiate the recorder dependencies and both maps from the registered
  guest, including the exact sparse queries, folded bank, matrix claims,
  clear evaluation, all use of child advice and any reused randomness.
  Check coverage for admissible witness differences across all permitted
  tapes or bound failures, including retries and observable lengths.
* Account for commitment roots, sibling hashes, VP commitments, salts,
  Fiat–Shamir and seeded expansion jointly. The [native prover](../../dsig-v2/crates/dsig-slab/src/zk.rs)
  rekeys on the statement, layout, shape and data. The ideal uniform
  coin argument does not establish the required computational replacement.
* The [journal](semvm-journal.md) still needs the authenticated hidden
  equations and extraction described in the [proof log](proof-log.md).
  These results change no privacy or soundness tier.

## Replay

Run at the repository root with warm debug dependencies and the pinned
Lean toolchain. The loader reuses the portfolio's fingerprint matching.

```sh
D=$(mktemp -d)
DSIG_THREADS=2 python3 -B - "$D/check" <<'PY'
import runpy, subprocess, sys
from pathlib import Path
g = runpy.run_path("docs/notes/guest-portfolio.py")
b = Path("target/debug")
args = ["rustc", "--edition=2024", "-Ccodegen-units=1", "-Copt-level=2", "-L", f"dependency={b}/deps"]
for name, path in g["libraries"](b, None).items():
    args.extend(["--extern", f"{name}={path}"])
subprocess.run([*args,"docs/notes/guest-privacy.rs","-o",sys.argv[1]],check=True)
subprocess.run([sys.argv[1]],check=True)
PY
(cd panzk/lean && LEAN_PATH="$PWD/../../dsig-v2/lean/.lake/build/lib/lean" \
    LEAN_NUM_THREADS=2 lean -j2 -o "$D/GuestPrivacy.olean" PanZk/Zkvm/GuestPrivacy.lean)
```
