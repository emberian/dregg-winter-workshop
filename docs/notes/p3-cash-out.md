# One-note full cash-out

A recipient who withdraws the entire balance of one private note can
finish in one vault transaction, with no subsequent root publication.
The browser supplies one real input and the circuit's dummy second
input. The wallet still generates a full S03 proof.

| Rate | Shared width | Standalone exit gas | Same group, direct mean | Shared mean | Reduction from previous shared mean |
|---|---:|---:|---:|---:|---:|
| 5 | 8 | 12,398,198 | 12,393,547 | 9,207,194 | 201,377 |
| 8 | 16 | 11,139,227 | 11,132,832 | 7,685,196 | 191,396 |

[Standalone receipts](p3-cash-out.json) cover a sender and a recipient,
each using a separate gas account for their own exit. The recipient
takes 150 test wei and the sender recovers 50 wei of change.
[Shared receipts](p3-batch-cash-out.json) cover independently discovered
200-wei notes. Each group runs on two local Osaka Anvil histories with
identical browser packets for direct and shared verification. Shared
figures allocate one certificate equally. The reduction compares to
[earlier shared runs](p3-salted-joint.json) with new randomness and
different path lengths. Costs exclude funding and deployment. Rate 8
enables the local rank screen. General privacy remains open.

## How a wallet returns without publishing a root

A private transfer still carries its encrypted delivery. A full exit
uses the empty byte string for the memo and binds its Keccak digest.
The witness has three zero-amount outputs in the same asset, with
all-zero owner, application tag and salt. The router requires the three
exact note commitments and a positive withdrawal to a nonzero address.
It checks the existing arithmetic and opening against the complete
original statement, including the three commitments. Only then does
it map the commitments to the vault's three absent slots, recompute
the authorized spend digest and call the vault. The effective statement
in the router event is exactly the one applied to the vault.

This depends on binding of the note commitment, the arithmetic proof
and the registered router. It is an explicit statement-to-effect
translation. Compiler refinement covers execution of the emitted
program. A proof of application-level equivalence remains open.
Both nullifiers are consumed and the balance moves in the same
transaction. No leaves are appended. A wallet that retains private
change takes the ordinary encrypted route.

The new exit replaces the 6,386-byte memo with zero bytes and removes
6,400 padded calldata bytes. The delivery log data shrinks from 6,816
to 416 bytes. New readers validate both forms and include the compact
spend in their spent history. Use the matching reader for this local
deployment. The public method shape reveals a full cash-out.

## A smaller exit relation for existing notes

The [host experiment](../../dreggference/scripts/p3_exit_shape.py)
extracts the first input from the quarter layout. It uses the existing
ownership derivation, standard note commitment, index-dependent
nullifier and the same 16-level private path. It requires a real input,
the same asset and the full balance. Private outputs and a second
input are absent. It checks 970 ordinary equations and replays the hash
checkpoints. In the synthetic withdrawal fixture, changes to the root,
nullifier, amount, credential, membership data and each port's last state
were refused. The script uses the existing witness format to exercise
the slice. The following counts describe a proposed compact layout.

| Component | Packed 64-bit words |
|---|---:|
| 18 full permutations and 3 short permutations, including input states | 12,225 |
| Ordinary words and the zero constant | 401 |
| Total witness | 12,626 |
| Round constraints | 11,700 |
| Ordinary, copy and binding equations | 1,158 |
| Total gates | 12,858 |

The two padded tables each need 20 bit coordinates, versus 22 in the
full spend before masking. Under a hypothetical two-share layout, the
pinned Plonky3 constructor accepts 21 variables with folds 4/3/3 and
a five-variable tail at rate 8. The schedule reads 432 base and 320
extension symbols versus 432 and 624 in S03. Its upstream estimate is
105.219 bits under the same Johnson assumptions. The 3/3/3 schedule
reads 216 and 352 symbols with a six-variable tail. These numbers omit
the new wiring maps, transcript, ring reduction and required hiding
analysis. Changing the number of variables alone does not establish a
gas saving.

A complete implementation needs an approved exit key and binding of the
entire public request, especially the payout address. The destination
is public context in the host test. It is not authenticated there. A
single-nullifier vault transition must consume the same real nullifier
as ordinary spends and retain all live liability and freshness checks.
The existing mask rank argument and structured wiring tables assume
the old layout. The smaller relation has no EVM authority.

The 16-wallet compact exit still spends about 6.89M gas on the individual
row before its 0.80M share of the certificate. A 5M target needs a
different opening or further reductions across multiple components.
A second design moves verification to issuance by paying a recipient-
chosen public claim contract instead of creating a freely spendable note.
It can make later collection cheap but makes funding and collection
linkable. It cannot redeem an existing ordinary private note.

## Checks

* Both the AIR and PCS accepted a control proof with one wei left as
  private change. The compact route refused it. This extra proof is
  included in the fixture's recipient recovery wall time, outside the
  recorded full-exit proof timer and transaction gas.
* Standalone tests check the recipient balance, replay refusal, stable
  root and next leaf index, compact event size and spent rescan.
  Shared tests also exercise direct fallback, stale rows, replacement
  submitters and a fresh scan of every wallet after exit.
* The host tests check canonical empty commitments, amount, recipient,
  memo and a compact record whose payout disagrees with the vault log.

Both independent reviewer calls timed out. The funded comparisons and
host checks above are local results.

## Reproduce

```sh
# Use the synthetic withdraw fixture from p3_native_trace.py.
python3 -B dreggference/scripts/p3_exit_shape.py "$FIXTURES/withdraw/words.bin" --deps "$P3_NATIVE_DEPS"
scripts/check-direct-p3-payment --archive --salted --delivery --cash-out
scripts/check-direct-p3-payment --archive --batch --salted --delivery --cash-out
scripts/check-direct-p3-payment --salted --delivery --cash-out --rate 8 --stream-salts --rank-check --p3-target "$COSET_WORK/target"
scripts/check-direct-p3-payment --batch --salted --delivery --cash-out --rate 8 --width 16 --stream-salts --rank-check --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
```

The archived runs replay the accounting. The live checks use local
synthetic wallets and the [threaded prover](p3-salted-delivery.md).
