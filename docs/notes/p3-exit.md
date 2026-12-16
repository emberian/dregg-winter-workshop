# Exit1 · a dedicated one-note proof

A fresh Chrome wallet received a synthetic ETH deposit and produced complete
withdrawal calldata in Wasm. A separate local fee payer submitted those
bytes after Chrome closed and the root changed. The Lean-generated
vault verified the proof and transferred 739 wei in **8,859,354 gas**
on Osaka Anvil. [Two funded runs](p3-exit.json) include the full gas
breakdown and separate setup costs.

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
allocate 15,656 logical witness words and 15,939 gate slots. A 32-word
lane stride puts the regular products at their source addresses. The
ordinary gates start at 15,200 and masks at 15,872 in the separate
witness table. Both fit the padded
20-bit tables. A masked gate sumcheck with 20 rounds reduces to three
readings. A second sumcheck contracts their affine wiring and the mask
terms against two XOR shares of the witness. It uses one share selector
and 20 bit coordinates. The verifier generates every affine form and
evaluates the wiring at the derived point. It then checks the same value
and point against a salted Plonky3 binary WHIR opening. The 21-variable
profile uses log inverse rate 8, folds 4/3/3, first reduction 2, five
terminal variables, one OOD sample per commitment and zero grinding.

## Funded experiment

The [pool](../../dreggference/lean/Dreggference/Evm/ExitVault.lean)
derives each leaf from the transaction value, owner and salt, and
updates a depth-16 quaternary tree. The proof scope binds the chain
and deployed vault address. Changing the deployment nonce on each run
changes that address. The deployment pins an independently generated
ordinary wiring graph and the addresses of all verifier modules before
funding.

The [browser](../../dreggference/web/scripts/p3-exit-funded.mjs)
generates a fresh synthetic secret in Chrome and gives the depositor
its owner hash. The host funds seven leaves, with the 739-wei note
at position five. The browser rebuilds the path from the deposit logs,
checks the resulting root and proves the full withdrawal to a fresh
destination. The owner key stays in the browser. A native replay
checks the public packet and matches its reconstruction against
the exact browser calldata. A Python implementation independently
matched all 3,624 advice bytes in the first run.

The [local driver](../../dreggference/scripts/p3_exit_evm.py) adds
an eighth deposit after proving. The older root stays eligible. The
vault checks the proof, consumes the nullifier, debits liability and
pays the fixed address. Seven one-wei test deposits remain backed.
The other deposits use synthetic random owner hashes and serve as
tree inputs. This run exercises one withdrawal.

| Second run | Gas |
|---|---:|
| Ordinary transaction intrinsic charge | 872,780 |
| Gate and wiring checks, including both evaluators | 3,567,710 |
| Polynomial opening including ring advice, folds, Merkle and terminal | 4,331,318 |
| Remaining vault and call costs | 87,546 |
| **Total** | **8,859,354** |

The calldata floor was 2,150,450 gas for 53,648 bytes. Ordinary gas
dominated. The table uses inclusive costs only at the top level.
The ring runs both directly and inside transcript replay. Adding all
nested entries in the archive would double count work.

Chrome spent 1.905 s creating, self-checking and encoding the proof,
with 27.69 MiB of Wasm linear memory. The native proof was 53,569
bytes before conversion to the EVM format. The independent native
check took 10.29 ms. These timings exclude setup and transaction
inclusion. The first run cost 8,859,582 gas.

The funded runner refused 19 changed inputs and lengths. A separate
snapshot gave the selected destination a reverting fallback. The failed
payout consumed 8,832,573 gas and left the vault balance, liability,
root, recipient balance and nullifier unchanged. After restoring the
destination the original proof paid successfully. Replaying it cost
the data floor and produced no second payout. Native checks also
refused changed secret, path, position, all 21 request words, six
packet locations and two frame lengths. A fresh S03 rate-5 encrypted
delivery and both exits passed after the shared kernel edits. Both
external review calls returned no report.

## Remaining work

The 5M target requires another 3.86M gas of savings. The entire outer
check costs less than that. The opening also needs improvement.
The biggest measured components are ordinary wiring (1.76M), ring
calls (1.81M), regular wiring (1.19M), folding (1.06M) and the
terminal equations (1.03M). A proposed 333-product ordinary schedule
lost terms in a consumed iterator and failed comparison. The deployed
local schedule uses all 1,069 products.

This experimental pool supports public deposits and full withdrawals.
It uses its own note, owner and nullifier rules. It has no private
transfer circuit, passkey recovery or Lair authorization integration.
The synthetic depositor and test driver know the funded note and
its payout. The new layout has no rank screen or general hiding proof.
The Lean compiler refinements link generated programs to their DSL
execution under the stated premises. They do not establish end-to-end
cryptographic soundness or economic safety.

## Reproduce

Use warm native release libraries, the single-threaded coset dependency
target from [the wallet build](p3-salted-delivery.md), warm workshop
Wasm libraries and Lean artifacts. NODE_PATH must resolve Playwright.
Run from the workshop root.

```sh
DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 python3 -B dreggference/scripts/p3_exit.py --deps "$P3_NATIVE_DEPS" --browser-target "$P3_WASM_TARGET" --settle
```

The optional `--out` takes a new directory for local test artifacts.
Without `--settle` the command exercises a deterministic test request.
The separate `--meter` mode measures calldata alone at an empty address.
