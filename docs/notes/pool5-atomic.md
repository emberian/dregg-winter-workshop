# Spendable on inclusion

16 December 2026 · local Osaka Anvil · Chrome virtual passkeys · DWWP3S03 rate 8

**The payer can publish all new notes in the payment transaction.** Bob
recovered a payment after Alice went offline. He combined it with a later
receipt to pay Carol, who made a partial withdrawal and recovered change.
No one had to notice a pending root or pay to publish it. Inclusion here
means the local canonical receipt. Users still need a history provider,
a compatible wallet and their own keys. On-chain finality is separate.

## A matched comparison

The [browser driver](../../dreggference/web/scripts/ethereum-wallet-check.mjs)
approved each operation once on the atomic deployment. It then discarded
the browser and restored the local chain to before deployment. It
deployed the separately compiled deferred router at the same address,
checking the same scope, key, contracts other than the router and the
same vault. Each deployment passed its own 13 code checks. The
[control](../../dreggference/web/scripts/evm-publication-control.mjs)
replayed **identical calldata from the same accounts** and sent a
separate commit immediately after every deferred delivery. No second
round of proving and no substitution of a successful packet.

| Continuing history | Deferred | Atomic |
|---|---:|---:|
| Transactions | 12 | 8 |
| Calldata bytes | 410,128 | 410,112 |
| Gas including two deposits and three payouts | 67,733,507 | 67,618,019 |
| Peak transaction gas | 11,297,251 | 11,339,814 |
| Deployment gas, separately | 32,062,728 | 32,101,227 |

The four saved transactions account for **115,488 gas**, about 0.17%
of continuing cost. Immediate publication is mostly about removing a
second approval and the need for someone to follow up. The peak charge
to the sender rises. A deferred service can still amortize one root
across multiple sends. This control commits after each send.

The control compares non-publication logs including both burns,
insertions, encrypted deliveries and payouts, and compares each published
count and root. Timestamps and transaction grouping can differ. It
checks the deferred state against the atomic effects, verifies the spent
flags and reconciles ETH and liability. Both histories finish empty.
The first payment also exercised a lost provider reply and a reload.

| Separate branches from the same two funded positions | Atomic gas | Deferred including publication |
|---|---:|---:|
| Withdraw both separately | 22,137,387 | 22,137,387 |
| Withdraw both together | 11,064,257 | 11,064,257 |
| Send to two people, keep change | 11,308,128 | 11,335,000 |
| Send to three people, exact balance | 11,310,357 | 11,337,229 |
| Third payee independently withdraws afterwards | 11,070,811 | 11,070,811 |

[Receipt table and code pins](pool5-atomic.json). In the three-payee
case one sender paid 3,770,119 gas per destination. This is a single
proof with all three slots occupied. The exit is separate. The branch
with two recipients uses the optional pair preference to spend four
and one units on two two-unit bills and one unit of change. The default
would spend the four-unit input alone.

## Where the protocol changed

The [Lean router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
reuses the trade router's publication call. The usual statement and
memo checks, reduction, opening and vault call run first. After the
transient authorization is cleared, the router requires a successful
commit returning 32 bytes before emitting Delivery. The existing
RootCommitted event identifies the prefix. The two calls are part of
one EVM transaction. The caller has no lazy selector on this deployment.
Full cash-out still creates no leaves and does no publication work.

The manifest pins this choice. The ordinary lazy, shared and Sepolia
profiles retain their existing behavior. A wallet accepting a local
atomic release looks for the publication and the three vault insertions
in the same receipt, checks the count against the last position, then
rescans and checks membership. The ordinary proof does not encode the
publication schedule. The independently pinned router enforces it.
The atomic router grew from 5,912 to 6,095 bytes. The Lean
`atomicDelivery_refines` theorem relates compiled execution to EvmDsl
exit observations under the same Jaune hypotheses as the existing
router. It does not prove the payment relation sound or private.
Publication-call failure is guarded by the same checked-call mechanism
as matched trades. This rehearsal did not separately force that inner
call to fail after a successful spend.

## Wallet recovery and payment choices

* The [wallet reader](../../dreggference/web/src/evm-discovery.ts) uses
  the [depth-16 update](pool5-path16.md) directly. The public checkpoint
  retains the opening of the final leaf and index zero. It borrows
  currently displayed paths, checks them at the saved root and advances
  them using the public suffix. It obtains new openings in the same
  pass. It checks the resulting root even for a wallet with no notes.
  Cold scans request missing positions in pairs from Wasm. An altered
  retained path was refused. Replacing two blocks at the same height
  forced a cold rebuild, then the next read reused the new checkpoint.
  A twelve-leaf append crossing count 16 matched full recovery with
  zero whole-tree Wasm calls, including for a stranger.
* A mirror can send up to 1,536 bytes of common hashes for existing
  membership paths. This browser derives them locally from the new
  commitments. No mirror or extra path request is required. Neither
  method removes discovery or burn checking. Very large suffixes can
  cost more than a full Wasm traversal. The session still copies the
  public prefix and revisits retained ciphertexts. Beyond the
  [cache bounds](pool5-next.md) it replays a growing tail. A durable
  public index needs authenticated continuity and independent recovery.
  Merely remembering a later height would drop the evidence for earlier
  burns. Direct ETH calldata recovery can miss internal deposits.
* **Combine two notes if possible** is an explicit send preference.
  The default still prefers one, withdrawals are manual, and three
  recipients still require exact funding. The [hundred-bill
  simulation](pool5-economy.md) explains why pairing can cut later
  payout work. Its 18.8% example uses previous deferred prices and
  assumes full liquidation. A tight-liquidity example tied. The
  TypeScript selector now matches the Python oracle for both policies
  across 47,520 choices or refusals, including ties. This is a forecast
  for one hundred payments. The table above is the funded rehearsal.

## Next decisions

1. **Circulation.** Add a separately authorized claim-only terminal to
   the service host. In the [D12 proof experiment](pool5-supplier.md)
   two assumed post-claim notes already paid a supplier with change,
   and the cold supplier proved an exit. Two association proofs took
   91% of raw relay bytes. Measure those separately from packet and
   settlement cost. No actual service claim or SBF payout ran there.
2. **Exit specialization.** The [ordinary-note differential](pool5-exit-gap.md)
   fits 480 rounds into the smaller grid. Require a separately pinned
   complete verifier, evaluate the public dummy's disclosure and
   contention, and consume exactly the ordinary real burn on alternate
   forks. The 480-round result has no funded gas price yet.
3. **Fee policy.** Charging a fresh operator note on every ordinary
   send raised total proof count from 93 to 156 in the example.
   Test cumulative service claims under Lair-authorized limits before
   adding an output to every transaction.

## Repeat with local artifacts

Use the [browser prerequisites](pool5-wallet.md#reproduce) and set
`DREGGFI_WASM_OUT` to the combined S03 directory. From the repository
root, use two fresh directories or supply existing matching local plans.
The driver's verify step recompiles each plan and checks its pins.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
work=$(mktemp -d)
deployer=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
scripts/prepare-evm-payment plan --chain-id 31337 --deployer "$deployer" --nonce 0 --atomic --output "$work/now"
scripts/prepare-evm-payment plan --chain-id 31337 --deployer "$deployer" --nonce 0 --output "$work/later"
python3 -B dreggference/scripts/test_evm_payment.py
python3 -B dreggference/scripts/pool5_economy.py --check --compare-wallet
cd dreggference/web
node_modules/.bin/tsc --noEmit
node scripts/evm-select-check.mjs
node scripts/evm-path-refresh-check.mjs "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
node scripts/evm-deposit-check.mjs "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
node scripts/ethereum-wallet-check.mjs "$work/now/plan.json" "$DREGGFI_WASM_OUT" "$work/later/plan.json"
```
