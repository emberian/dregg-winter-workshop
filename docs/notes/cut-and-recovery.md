# Which payment data can disappear?

**An intermediate value can stay private to one atomic proof. A surviving
balance needs a recovery path.** Count settlement bytes, delivery bytes and
proof openings separately.

## Self-change without a second ML-KEM ciphertext

The [Pool5 browser](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts#L572-L584)
sends output 0 to the recipient and output 1 to itself. Both get
[random 24-byte salts](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/vault.ts#L264-L268).
[Discovery v3](../../dreggference/crates/dreggference-wire/src/pool5_discovery.rs#L17-L140)
requires two 2,136-byte frames. It checks the ordered pair hash, scope,
tree, slot, both commitments and both inclusion paths. Replacing one frame
with 32 bytes would save **2,104 delivery bytes** before new framing.
It needs a matching decoder. A short second slot also reveals the output
role unless the format is uniform across transfers.

The [EVM spend](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs#L306-L320)
has three outputs including a shielded fee. Standard means a zero app tag.
The [relation](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs#L579-L602)
allows another owner in slot 1. The [vault](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean#L245-L270)
already logs only a 32-byte memo hash. Shortening an off-chain envelope
saves **zero bytes** there. A hash authenticates available data but cannot
restore missing ciphertext. The [walk-away test](../../dreggference/evm/test/DreggFiWalkAwayExit.t.sol#L191-L210)
recovers deposits using a public amount and derived salt. Change has a
private amount.

**Experiment.** For wallet-owned standard change only, derive the salt
from a recovery key and fresh public nonce. Store the encrypted amount
with that nonce, binding the record to the pool, transaction and slot.
Check the reconstructed commitment against the settled leaf. Budget the
nonce, authentication and amount explicitly before claiming 32 bytes.
Keep recipient and fee delivery independent. For log-only recovery the
record itself must survive relay loss. Test on a blank wallet with only
the recovery secret and finalized logs, then spend the recovered change.
If an encrypted export is needed, document it as required backup.

## Eliminate only values consumed inside the proof

[PaymentBook](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean#L29-L55)
feeds debit one's outputs straight to debit two. This works when the
prover can supply both witnesses and both operations succeed or fail
together. Compare a fused payment with sequential execution for identical
final balances, fees and replay protection. Make debit two fail and check
that neither settles. Keep commitments for anyone who must independently
receive, spend or exit between steps.

## RV64 needs an ordered memory link

The [ELF verifier](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1809-L1901)
matches the mapped proof object's 48-byte port, checks Twist's two
roots and requires the [caller's starting RAM root and a0](rv64-boundary.md).
SemVM binds an event digest. Twist never checks that digest.
The [measured Standard128 bundle](../foundations/rv64-execution.md#measurements)
is 981,512 B before outer framing. Removing its 70,464 B Twist slab
opening for free would still leave 911,048 B. The two RAM boundary
openings alone cost 204,752 B.

Follow the [shared-slab experiment](../foundations/semvm-cuts.md#where-rv64-can-actually-lose-an-opening).
Constrain consecutive event indices and
match each operation, address and value to Twist. Require inert padding.
Test reordered events that preserve both endpoints. Measure the whole ELF
bundle at the same hiding profile after those checks pass.
