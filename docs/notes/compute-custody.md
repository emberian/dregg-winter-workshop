# Can the same operator claim with a different wallet?

16 December 2026 · local R1 Everyday80 · D12 compact settlement

**No.** The encrypted operator has two distinct jobs. The signing process
accepts a reservation and persists authorized vouchers. The offline wallet
opens proceeds and proves the spend. A signing key, all of the signed job
records and the operator's fixture number cannot substitute for the wallet
secret. Both processes still occupy the same trust domain in the workshop.

## Provision before funding

Generate each wallet at its operator. Use an absolute, new directory per
wallet, separate from signer state. The command generates a fresh random
32-byte PRF with the SDK's OS entropy source. Use local test assets only.

```sh
umask 077
"$PRIVATE_PURCHASE" wallet-init 43 "$PWD/wallet-43" >43.wallet
"$PRIVATE_PURCHASE" wallet-init 45 "$PWD/wallet-45" >45.wallet
```

A lost initialization reply is recoverable with
`"$PRIVATE_PURCHASE" wallet-public 43 "$PWD/wallet-43" >43.recovered`.
The output is the exact same public descriptor. Repeating initialization
refuses an existing directory. Protect the `prf` file like a spending key.
Do not put it in the roster. This file contains private test key material
in plaintext and is not a hardware-backed credential.

Independently provision the buyer and both signers with the two public
files `43.wallet` and `45.wallet` in a mode 0700 directory. Set
`DREGG_WALLET_ROSTER` to that absolute directory and
`DREGG_COMPACT_ORDER=1` on those processes. The directory may coincide
with the existing trusted signing roster. Preserve those settings across
restarts. Each signer pins its own payout owner before advertising. The
buyer pins both public descriptors along with both signing identities.
Omitting the roster on a retry of a funded independent order fails.
Omitting it on a fresh order with fresh signers selects legacy fixtures.

For a terminal payout, stop the signer and run the existing
[compact encrypted operator command](market-node.md). Pass only the
selected recipient's own key path to the payout process.

```sh
DREGG_LOCAL_WORKER=43 DREGG_OPERATOR_WALLET="$PWD/wallet-43/prf" \
  "$MARKET_NODE" encrypted-payout "$STATE" "$LEAF_HEX" "$TICK" "$PROVIDER" >terminal.bin
```

The operator still needs its signed grant, channel opening, voucher, and
signer state. Its payment process checks the private key's owner against
the signed terms before contacting the host. The same PRF supplies the
claim proof and opens the encrypted outputs for the final spend. Neither
the payout host nor the buyer requires this key. The [wallet codec](../../dreggference/crates/dreggference-sdk/examples/funded_inference/operator_wallet.rs)
checks exact lengths, slot, descriptor validity and private file mode.
The proof destination, operator slot labels, clock, buyer and funding
authority remain workshop fixtures. Keep independent directory access
and authenticity controls in deployment planning.

## Controls

Run with the [compact order environment](market-node.md), absolute
executable paths and fresh short directory names.

```sh
swarm-build taskset -c 6,7 scripts/compute-custody-check custody-check
DREGG_TEST_OPERATOR_WALLETS=1 swarm-build taskset -c 4,5 scripts/check-compact-order custody-finish finish
DREGG_TEST_OPERATOR_WALLETS=1 swarm-build taskset -c 4,5 scripts/check-compact-order custody-twice twice
```

The decisive negative control uses a **different valid wallet with the
same operator ID**. A test using only swapped operator IDs could pass even
if the implementation only checked the label. The check also tries an
absent wallet, the other operator's wallet, missing and replaced public
rosters and unavailable openings. Rejected attempts must return no receipt
and leave the ordered ledger unchanged. The final control removes live
buyer files, exercises both withdrawal orders in separate runs, loses the
signed submission reply and recovers from retained operator evidence.

The private hbox integration exercised both payout shapes on fresh R1
orders with independent wallets enabled. The complete run paid two and
six, leaving 132. Two losses paid two and two in reverse withdrawal
order, leaving 136 with no completed token. These runs predate the
additional signer-restart pin test. The independent wallet checks extend
the existing encrypted purchase and compact proof path. No production
wallet, live funds, public endpoints or new chain authority were used.

The focused hbox check then passed with a 41-byte private wallet
record, 1,705-byte public export and 32-byte signer payee pin. It
re-exported an identical descriptor, rejected duplicate initialization,
wrong ID, insecure permissions, hard link and trailing bytes, then
restarted a signer successfully only after restoring the pinned public
roster. Its intentionally damaged disposable credential remained unreadable.
A signer can advertise an existing public descriptor without access to
the corresponding private credential. It cannot prove that credential
will still be available when collection is due.
