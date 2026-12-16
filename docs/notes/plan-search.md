# Delivering a verified set of theorems

Requesting the ordered pair of prime statements for 2026 and 2033
selected a sealed [link](math-linker.md). Adding a separate request for
the 2033 statement changed the cheapest delivery. The [planner](evidence-plans.md)
reused the 2033 projection in a join and supplied its other premise with
the published 2026 proof. It saved **62,584 bytes** over preserving the
original link. The receiver reconstructed the proofs in a separate
process with only a pinned release index, policy, packet and any stated
cache. It verified each required receipt once.

| Request and receiver holdings | Selected route | Verified receipt bytes | Packet bytes |
|---|---|---:|---:|
| Pair, cold | Single + eight + link | 1,496,408 | 1,496,596 |
| Pair and right, cold, link required by available files | Single + eight + link + right | 1,995,232 | 1,995,490 |
| Pair and right, cold | Single + eight + right + join | 1,932,648 | 1,932,906 |
| Pair and right, cold, coded only | Single + alternate eight + link + right | 1,996,808 | 2,622,894 |
| Pair and right, one group per published proof | Two missing groups + whole right + whole join | 1,934,224 | 1,727,104 |
| Pair and right, first row retained | Only right added | 1,995,232 | 499,082 |
| Pair and right, third row retained | Four full receipt references | 1,932,648 | 258 |

These are actual file lengths for the four-proof [repository](proof-repository.md)
fixture, [diamond](hol-diamond.md) indices 0 and 7, and a newly produced
503,576-byte link. Fresh proofs can vary. In coded delivery the link
and join both require two 262,144-byte groups, despite their different
raw lengths. The same rounding makes the two eight-way realizations tie.
The split case had group 2 at the sender and group 3 at the receiver.
Neither side alone could recover either published proof.

## Reproduce

Build the existing examples with the repository's normal resource controls.
Set WORK to the output directory of [check-proof-repository](../../scripts/check-proof-repository),
HEAD to its printed release ID, and P to the original input directory.

```sh
export DSIG_THREADS=2
tools=target/debug/examples
out=$(mktemp -d)
D="$out/proofs"
"$tools/hol_diamond" 0 7 --prove "$P/shared-eight.zolean" "$D"
"$tools/hol_linker" "$P/prime-2026.zolean" "$P/shared-eight.zolean" 7 \
  --prove "$D/linked-2026-2033.zolean"
repo="$tools/proof_repository"
python3 panzk/crates/panzk-zkvm/examples/repository/check_package.py \
  "$repo" "$WORK/union" "$WORK/policy" "$HEAD" "$D"

"$repo" "$WORK/union" "$WORK/policy" pack "$HEAD" pair,right auto \
  "$out/cache" "$out/packet" "$D" 3000000
"$repo" "$WORK/union" "$WORK/policy" receive "$HEAD" pair,right auto \
  "$out/cache" "$out/packet" 3000000
```

Use comma-separated theorem IDs or the aliases `left`, `right`, `pair`
and `eight`. The current conditional rules target those four statements.
Closed lookups can name other admitted theorem IDs. The route is
`whole`, `coded` or `auto` for the cheaper form per missing object.
An exact cached receipt is eligible on every route. The optional final
byte limit includes all framing. A fresh cache path is fine.
The receiver saves complete receipts by hash after verification and
indexes conditional alternatives by permit. A preexisting
`shard-i/<manifest-id>` in that directory can also reduce delivery cost.
These local examples let the planner inspect that cache directly.

## What is checked

The [packager](../../panzk/crates/panzk-zkvm/examples/repository/package.rs)
validates candidate receipts and compares complete plans under the byte
limit. It can discard a more expensive verified producer for the same
theorem with the same ordered inputs because this request names reusable
theorems. A request for a particular realization would need a separate
constraint. An invalid sidecar or unavailable published proof leaves
other options available. The search includes the four sealed rules
and published leaves. It excludes public derivation replay and creation
of new proofs.

The packet starts with ASCII `PPACK001`, the 32-byte release ID,
a route byte (whole 0, coded 1, auto 2), a count byte and the ordered
32-byte theorem IDs. Each row carries a rule byte (published 0, left 1,
right 2, join 3, link 4), SHA-256 of the full receipt, delivery byte
(reference 0, whole 1, coded 2), big-endian u32 body length and body.
A coded body has the standard [DA manifest](../../panzk/crates/panzk-zkvm/examples/repository/da.rs),
one mask byte and the transmitted groups in ascending order. High mask
bits select retained groups and low bits select transmitted groups.
The receiver requires exactly two distinct groups and checks recovery,
padding and a full re-encoding.

Both processes use the caller's release and policy. Each closed proof
must match a published theorem and receipt digest and pass admission.
For a conditional step the verifier reconstructs the local HOL theory,
Everyday80 class and ordered import sequents from the
[shared interface](../../panzk/crates/panzk-zkvm/examples/hol_diamond/interface.rs).
It requires all imports at earlier verified ranks under the prime root.
Structural replay checks reachability, uniqueness, requested outputs
and byte accounting. The regression exercises a damaged link, wrong
request, missing cache, malformed data, missing and forward imports,
duplicate and unused steps, a join presented as closed, and a
budget one byte below the optimum.

The packet cap is 64 MiB with up to 16 requests. Byte totals exclude
the already loaded index and policy, sender discovery and verification,
cache inspection, CPU, transport protocol overhead and settlement.
See [pickup pricing](receipt-pricing.md) for a different transport.
The host checks reusable mathematical facts. This demo provides no
recursive compression, private lookup, payment or continuing DA guarantee.
