# Pool5 as a spendable balance

**Follow-up.** [Spendable on inclusion](pool5-atomic.md) reports the
matched local payment run, the live depth-16 path update and the
optional two-input preference. The measurements and plan below are
the earlier deferred-publication baseline.

16 December 2026 · settlement · local test funds

**Start with the next use of a payment.** Alice can pay Bob and Carol
together. Carol can save, forward or withdraw. Letting Bob buy compute
from that same balance is the next integration goal. The
balance should remain usable after the sender, device and relay leave.
A chain receipt is only one step. The recipient needs a discoverable
opening, published membership, current spend status, an affordable
submission path and control over where value goes next.

Keep the two-input, three-output JoinSplit as the common operation.
Specialize the work beneath it. The unit of comparison is one *completed
user intent*. Always count the underlying proofs, submissions, unrelated
parties who had to be online, and the remaining route to cash. A change
output is never a second payment.

## What the browser can do

The [ordinary ETH wallet](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/src/ethereum-wallet.tsx)
uses [S03](p3-salted-joint.md) and the existing Lean-generated delivery
router. The wallet selects from a single verified snapshot. Enter the
amounts and receiving codes, check the proposed leaves, owner fingerprints
and change, then approve. Manual selection remains available. A public
withdrawal always uses explicit selection.

| Payees | Available change | Selection |
|---|---|---|
| One | One real change note, one padding note | Smallest covering single, otherwise least excess pair |
| Two | One remaining slot | Same |
| Three | None | Exact single or exact pair, otherwise stop before approval |

The [selector](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/src/evm-select.ts) sorts by value
and leaf, then walks both ends of the sorted list. It takes O(n log n)
time and O(n) space. The preference for one note avoids automatically
combining independent receipts. It can leave more change than a pair
would. No hidden consolidation or automatic public payout. The
[comparison](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/scripts/evm-select-check.mjs)
enumerates all singles and pairs for 23,764 requests including exact
mode, ties, impossible payments and the uint128 boundary.

The [builder](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/src/evm-wallet-spend.ts) uses three
ordinary output commitments and one 6,386-byte delivery, shuffling each
note with its encryption key. Everyone uses the same format. A mix of
scan codes and standard descriptors stops at review. No descriptor is
silently downgraded. The UI rejects duplicate owner fingerprints and
asks the payer to combine the amounts. With a deployment loaded, Copy
offers a pool-specific scan code. The standard descriptor is available
for older wallets. The public scan marker reveals the format. People
with the same receiving code can still compare identities off chain.
The gas account, deposit details, exit value and timing remain public.
Before proving, the wallet re-finds the reviewed leaf numbers and
commitments against a fresh snapshot. It never substitutes a different
pair at signing time. Recipients provide public codes and need no shared
proving session. The authorizing proof is submit-ready once shared.

## History without an account-specific server

The [session reader](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-discovery.ts) saves
a block height and hash, chain, vault, router, deployment height, pool
scope, the published leaf bytes, public burns, validated direct deposit
fields and positioned public ciphertexts. No new persistent wallet
store. It saves neither the decrypted deliveries nor an unspent verdict.
A separate bounded memo-miss cache still lives in unlocked custody.
Lock, account and chain changes reset the reader.

* Match the deployment and the previous block hash. Replay both
  public event streams strictly after that block. Read every new direct
  ETH deposit transaction regardless of ownership. Rebuild on rollback.
* Recheck each nonempty published root, even for empty wallets, and
  all surviving memberships. Test spent status locally against both
  old and new nullifiers. A withdrawal can leave the root unchanged.
  A missing spend/memo pair or duplicate burn aborts the extension.
* Advance only after stable chain and block checks and full publication.
  Until then, honor new burns immediately and replay the unpublished tail
  on the next scan. A spend and its memo occupy one transaction, so a
  block checkpoint cannot bisect that pair.
* Bound retained public history at 2,048 ciphertexts, 16,384 direct
  deposits, 65,536 commitments and 65,536 burns. Above any cap keep the
  previous complete checkpoint and read the rest again. These are cache
  limits, not bounds on peak memory during a scan.

| Experiment | History requests |
|---|---:|
| Cold Chrome, deposit plus delivered change | 4 |
| Refresh at the same head | 0 |
| Cold Anvil fixture with five deposits | 7 |
| One more deposit on that prefix | 3 |
| Replace two blocks at equal height with six total deposits | 8 |

The counts cover log pages and deposit transaction fetches only. Chain,
deployment, code, liability, header and root checks still run. The
[deposit rehearsal](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-deposit-check.mjs)
compares full returned notes and snapshots against cold scans. The
[spent rehearsal](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-spent-check.mjs)
checks the unchanged-root case and a repeated burn across the boundary.

The [standalone ETH vault](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
has just two kinds of liability changes. Add every public ETH deposit
including internal calls and subtract every authorized public payout,
even when no leaf is appended. Compare the running total with the
wallet’s existing pinned liability read before saving a checkpoint.
A synthetic trace dropping a complete 150-unit exit with a 200-unit
deposit still matches the root. It fails reconciliation against 50.
No per-note RPC lookup is needed. This equality does not apply to a
vault with other routes that move reserves.

**Residual trust.** A matching tree root does not authenticate the burn
set. The net sum cannot identify compensating omissions, authenticate
individual spends or validate a provider's own state replies. The chain
endpoint must still provide complete history. Direct ETH
recovery needs visible outer transaction arguments. The session cache
does not recover factory deposits, solve history availability or make
local path building incremental. The reader is for the delivery-only
deployment. Do not point it at an RFQ-only event stream.

## Where the saving comes from

The [Chrome rehearsal](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/scripts/ethereum-wallet-check.mjs)
uses four independent virtual passkeys, the rate-8 S03 browser Wasm and
13 checked local contract runtimes on Osaka Anvil. Two branches restore
the same funded positions, worth four and one units. One unit is
0.0001 test ETH. Bob already holds six units.

| Branch | Transfer gas | Root publication | Total | Per external payee |
|---|---:|---:|---:|---:|
| Bob 2, Carol 2, Alice 1 change | 11,261,648 | 71,605 | 11,333,253 | 5,666,627 |
| Bob 2, Carol 2, Dan 1 | 11,259,856 | 71,605 | 11,331,461 | 3,777,154 |

The sender published the root and went offline. After dropping site
storage, Bob found eight units, Carol two, and Dan zero or one as
appropriate. Alice recovered one or zero. All eleven units stayed in
the vault at this point. Dan reopened with the other wallets offline
and withdrew his one unit for **11,056,104 gas**. The wallet checked his
net ETH credit and the ten remaining units in custody. The
[receipt figures](pool5-next.json) keep this exit separate. Per-payee
figures round to whole gas. The sends include two transactions and
exclude funding, deployment and later exits. Each branch used **one** payment proof.
Fresh proofs change the precise price. The three-payee result cannot be
applied to three unrelated senders.

The continuing branch separately tests the recipient's ability to
spend again. Alice sends her five to Bob, who pays Carol nine using
automatic selection from six and five. Carol withdraws three, rediscovers
six and withdraws that too. Bob withdraws his two. Solvency checks use
both ETH balance and recorded liability. That full history used
67,737,894 gas including deposits, three sends, four publications and
three payouts. It excludes the comparison forks and setup. No test asserts general
zero knowledge of S03. See the [observer analysis](pool5-wallet.md)
and [conditional simulation](p3-salted-simulation.md).

The [earlier eight-payer groups](p3-paired-exits.md) measured 2,700,980
gas per payment on the way in and 6,772,930 through a paired payout
at rate 8. They require enough willing participants, all three slots
filled and two receipts per withdrawing wallet. The ordinary wallet here
needs no grouping service and uses the standalone ETH vault. Adopting
the shared router requires its own pins and accounting for all of that
vault’s liability writers.

## Experiments in order

### 1. Make receiving a single action for the payer

First try a Lean EvmDsl entry point that verifies the ordinary delivered
spend and calls the existing permissionless root commit in one transaction.
The [router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
already commits after a matched pair. Keep the lazy path for a payer
amortizing publication over several sends. A full cash-out needs no new
root. Test both routes from identical funded states. Require identical
published positions, burns and recoverable openings, then remove the
payer and have each recipient independently spend. Measure peak gas,
sender approvals and time to usable balance. Count a failed publication
as a failed atomic send. Never equate proof acceptance with publication.

A separate gas payer can reduce the need for a recipient's public
account to signal interest. A Lair should authorize chain, pool,
amounts, destinations, allowed disclosure, total fee and expiry at
review. Use Anchorcalls and Powercalls for that authority boundary.
Treat a released spend proof as usable by its holder. A local expiry
does not revoke a proof already handed out. Require an enforced expiry
before offering a revocable quote. A fee note uses a real output slot.
Two recipients, change and a fee need four slots. Price the resulting
second operation or fund fees separately.

**Before unattended operation**, extend the existing tab-local pending
record. The wallet saves public event match fields before asking the
provider to send. A lost response followed by a reload is covered.
For a full process crash, evaluate an encrypted wallet journal with a
separate key and rollback policy. Persist the exact authorization digest,
selected inputs, expected change and release state before handing out
proof bytes. Restart after the provider accepts but before a hash is
saved. Require reconciliation without automatic resubmission and recover
shuffled change exactly once. Absence from one block is insufficient
evidence that a released proof can no longer land. Preserve a cold path
for a wallet that has lost the journal.

### 2. Make recovery cheap for a returning wallet and possible for a newcomer

Extend the [quaternary update](pool5-path-refresh.md) to depth 16 and
compare against the existing browser path builder after every interval.
The depth-12 experiment uses at most three hashes per level. At depth
16 the candidate bound is 48 hashes or 1,536 bytes per interval for
*all retained paths*. This covers neither new ciphertexts nor burns.
Verify independently authenticated starting and ending snapshots.
Use common public intervals for every reader. Test a fork halfway
through an update, a wallet with no matches and a wallet with many
notes. Compare request sequences as well as bytes, local decryptions,
peak memory and time to first spendable balance.

Separately prototype an authenticated sequence of public burns, with
a committed count and incremental digest updated by every route that
can consume a note. Replay contiguous public pages from an authenticated
checkpoint. Dropping a complete cash-out, a flash settlement or an
escrow burn must prevent advancing the cursor. Price the extra writes
and the cost of publishing all records. A digest alone cannot restore
missing history. Keep an archive-independent recovery experiment on the
list until a newcomer can actually retrieve the data it needs.

### 3. Buy work without a public withdrawal between jobs

Run one provider payment through [the independent collection
test](compute-next-swarms.md). Fund once, authorize cumulative work,
turn off the buyer before collection, then require the provider to
recover and **pay another provider** with the result. Also test refund
after expiry, duplicate attempts and a lost relay. Count proof work
per completed job and per accepted tick. The current [ETH inference
lease](eth-inference-lease.md) publicly links payer, worker, model,
amount and timing. Do not label it a private Pool5 payment. Start with
the [Solana PayWord package](solana-payword-rpc.md) for the service
experiment and keep its custody and retention requirements explicit.

### 4. Spend research time on the remaining costs

| Target | Measured starting point | Decision test |
|---|---|---|
| Independent EVM payers | [16-wallet S03](p3-salted-joint.md) averages 7.838M per transfer including shared work. Its individual row still costs 7.036M. | A free certificate alone cannot get below 5M. Replace part of the per-row opening. Require a complete funded proof, include calldata and keep a solo exit if no group forms. |
| Unilateral redemption | [Exit2](exit-signs.md) uses 7.807M for a different relation. | Reopen a general payment note and burn its exact nullifier with both routes on alternate forks. Then require the second route to refuse the consumed note. A fast opening alone does not qualify. |
| Sponsored Solana | Five paid spends used 250 packets in LiteSVM and returned the lease after each spend. | Test the same two-payee intent and a supplier payout, retaining full-width destination and fee checks. Count packets, CU, rent duration, permanent accounts and who pays after abandonment. |
| Native receipts | The [recursive cycle](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle.rs) decides a history of any length from one receipt of 300 to 340 KB with one Slab verification. | Require a fresh receiver, independently pinned setup, actual effects and recovery. Charge for queries and setup. Keep proof privacy a separate gate. |
| Cooperative degree checks | [Hankel and SmallWood+](smallwood-hankel.md) saved 7,027 of 487,256 products at one setting and lost at the revised 34-query setting. | Compare complete receivers at equal error budgets including transcript, interpolation, memory and wire. Keep the Lean reduction separate from the still-open end-to-end proof. |

Start with one common intent and a local receipt for each chain. Preserve
ownership, asset conservation, single consumption, payout binding and
recipient recovery. Keep chain-specific encodings, root rules, proof
profiles and finality visible. Shared user semantics do not create a
bridge or a shared global nullifier set.


## Repeat locally

Use the [wallet prerequisites](pool5-wallet.md#reproduce). From
`dreggference/web`, run the following against a matching warm nonce-zero
local plan and directory with both Wasm modules. All rehearsal funds and
passkeys are synthetic.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
node_modules/.bin/tsc --noEmit
node scripts/evm-select-check.mjs
node scripts/evm-deposit-check.mjs "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
node scripts/evm-spent-check.mjs
node scripts/evm-discovery-check.mjs
node scripts/evm-scan-check.mjs "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
(cd ../.. && POOL5_CHROME=1 scripts/check-pool5-preproduction exit)
```

Independent reviews emphasized branch changes, uniform requests, pending
outputs, review visibility and the distinction between session state
and durable recovery. Persisting private matches would
require a separate privacy and recovery design. The discovery checkpoint keeps
only public inputs. The suggestion that a pending note could enter selection
did not reproduce. Discovery filters unpublished indices before returning
a wallet snapshot. A payment still burns two nullifiers even if only
one input is funded. The review now remains visible while the provider
asks for approval.
