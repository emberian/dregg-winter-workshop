# Exit1 · a dedicated one-note proof

This experiment starts with an independent note design. A holder proves
knowledge of the secret, salt, position and membership path of one note.
The entire value goes to a public destination. The verifier receives a
168-byte request and a proof. It has no access to a witness trace or
sender-supplied challenges. The fixture is public synthetic data.

## What the verifier checks

The request consists of 32-byte scope, root, nullifier and asset fields,
a little-endian 128-bit payout and a 20-byte destination followed by four
zero padding bytes. The transcript absorbs the profile, Keccak constants
and all 168 bytes before deriving the gate challenges. Amount, destination
and nullifier must be nonzero. The secret and salt are 32 bytes each.

* Owner hashes the eight ASCII bytes `EXIT/OWN` followed by the secret.
* The commitment hashes `EXIT/CMT`, asset, amount, owner and salt.
* The nullifier hashes `EXIT/NUL`, scope, secret, commitment and index.
  The 32-bit index is zero-extended to eight little-endian bytes.
* Each internal node hashes four ordered 32-byte children. At each of
  16 levels, the circuit uses two constrained all-zero or all-one masks
  to select the child equal to the preceding digest. The same masks
  reconstruct the index used by the nullifier. The last digest must
  equal the receiver's root.

The four preimage lengths are 40, 120, 112 and 128 bytes. Each fits
one Keccak256 rate block with padding. The 19 permutations require
456 rounds. The circuit omits dummy inputs, change commitments and
balance addition. The public payout is the exact amount inside the
committed note. No separate assertion of balance equality is needed.

The [Rust prover and verifier](../../dreggference/scripts/p3_exit.rs)
use 12,331 witness words and 12,139 gate words. Both fit the padded
20-bit tables. A masked gate sumcheck with 20 rounds reduces to three
readings. A second sumcheck contracts their affine wiring and the mask
terms against two XOR shares of the witness. It uses one share selector
and 20 bit coordinates. The verifier generates every affine form and
evaluates the wiring at the derived point. It then checks the same value
and point against a salted Plonky3 binary WHIR opening. The 21-variable
profile uses log inverse rate 8, folds 4/3/3, first reduction 2, five
terminal variables, one OOD sample per commitment and zero grinding.

## Measurements

The synthetic native proof took 1.19 seconds and 53,297 bytes.
With the streaming commitment adapter on one Chrome thread, proving
and checking took 1.885 seconds and the Wasm linear memory reached
26.94 MiB. The 53,708-byte browser proof passed native verification
in 12.55 ms excluding process startup. These are individual runs.
The receiver rejected changes in each of 21 public words, six proof
locations, truncation and trailing data. The native issuer rejected
a changed position, key and path. Six existing masked gate, trace and
wiring tests passed with the shared helpers. Both requested independent
review calls timed out.

The browser proof plus request used 53,876 calldata bytes in the raw
data control, including 174 zero bytes. Osaka charged 2,170,820 gas.
At the same encoding, ordinary intrinsic gas is 880,928. A 5M target
therefore allows **4,119,072 gas** for all execution, since the floor
and ordinary bill compete by maximum. Additional framing would change
these numbers. Only the data control ran on Osaka.

## Scope

The independently implemented JavaScript fixture computes the request
from a synthetic branch covering every possible child direction. Chrome
uses fresh randomness to prove the fixture. A separate native process
replays the proof against the JavaScript request. Native fixture seeds
are deterministic for testing only. The packet uses the native postcard
opening encoding. An EVM reader and a structured, inexpensive terminal
wiring evaluator remain open. The existing S03 verifier would need a
different key, gate layout, proof parser and transcript.

The receiver must independently establish the pool root, authorize the
registered relation, prevent nullifier reuse across every spending method,
and atomically account for the payout. A real pool also needs a matching
issuance relation. This experiment does not grant spending authority.
The mask and salt machinery has no disclosure theorem or rank screen
for this new layout. The destination is bound by Fiat–Shamir replay.
The circuit alone checks no external payment policy.

## Reproduce

Use the existing native release libraries and a single-thread browser
target from [the wallet dependency builder](p3-salted-delivery.md).
For the streaming version build that dependency target with `--cosets`
and omit `--threads`. NODE_PATH must make Playwright available.

```sh
python3 -B dreggference/scripts/p3_exit.py --deps "$P3_NATIVE_DEPS" --browser-target "$P3_WASM_TARGET" --meter
```

Omit the browser target to exercise native issuance only. The optional
meter sends the request and proof together to an empty address on a
temporary loopback Osaka Anvil. This measures the data charge only.
