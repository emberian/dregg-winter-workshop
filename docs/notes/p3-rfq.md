# Two encrypted invoices and one atomic S03 exchange

On local Osaka Anvil, Alice paid 100 test wei from a 125-wei deposit.
Bob paid 250 units of a synthetic ERC20 called Q from a 300-unit
deposit. Two Chrome contexts created independent rate-8 S03 proofs.
The first call authorized one leg without debiting it. A different gas
payer submitted the other proof. Its transaction spent both legs and
published one root. Four fresh contexts then withdrew the proceeds
and change. Both vault asset balances finished at zero.

This is an opt-in browser exercise with a new local router. The
public deployment, site and verifier key registry were untouched.
The [threaded receipt archive](p3-rfq.json) contains transaction costs,
local addresses, timings and controls. It contains no note openings,
invoice frames, channel secrets, private recovery records or proofs.

## Agreement and authority

The two peers already know the asset pair, amounts, ordered owners,
deadline, pool and a session identifier. The test driver provisions
a fresh shared 32-byte secret to model an authenticated private session.
The [quote box](../../dreggference/web/src/evm-quote-box.ts) imports a
nonexportable AES-GCM key. Each recipient samples a 24-byte invoice
salt inside its own context. The 52-byte frame carries a random 12-byte
IV, encrypted salt and tag. Locally supplied associated data binds the
version, scope, session, both owner roots, issuer side, asset, amount
and absolute expiry. The issuer side is directional. Changing a term
or swapping the frame between sides fails authentication. The old
[RFQ1 capsule and memo](settlement-rfq-host.md) then bind the two
ordered public statements, recipient commitments and deadline. Each
wallet recomputes its own preview and checks its incoming payment
against its private invoice before releasing a proof.

The driver is a trusted synthetic setup, with test passkey inputs and
knowledge of the negotiated terms and shared secret. The simulated
session does not authenticate a stranger's identity, prevent either
key holder from creating frames, provide a directory or implement remote
AuthMesh transport. A real wallet must independently pin the peers,
price and session. The channel must use fresh keying material and a
fresh session per negotiation. The same authenticated frame can be
replayed in the same session. The vault enforces single consumption.

The [Lean router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
uses the chosen leg's 352 bytes twice, in the gate verifier and in the
salted polynomial opening. The second check previously used offset 132
for delivery. A quote leg instead starts at 196 or 580 during staging
and 164 or 548 during final settlement. Hard-coding either side would
break the reverse path. The opening call receives the same selected
statement as the gate check. The wallet and the deployed verifier agree
on the S03 program digest in the archive. The browser uses the combined
vault's `proveEvmDirect` client directly, with no source injection.

The isolated router accepts only paired trades and full canonical
cash-outs. Each trade statement requires a nonzero first commitment
and zero public outflows. The approvals are keyed by their complete
statement digests. The router checks the ordered pair and deadline
at staging and again at settlement. Both legs must carry the same
RFQ1 memo. Calling the legacy single-spend methods, using a tagged
leg as a cash-out or calling the vault directly failed. In contrast
with the [independent-writer Solana exercise](fi-private-exchange.md),
the restriction is part of the local EVM router. A relayer can
complete the agreed pair without a fresh signature from the first wallet.

## What survives a failure

| Moment | What can still be done |
|---|---|
| One proof staged | Both owners retain control of their original notes. A staged receipt never reserves an input. |
| Both proofs released | Either order can finish. Staging both separately permits a small third call. Execution is allowed through the inclusive deadline. |
| First owner spends elsewhere | A fresh nullifier check aborts settlement. The other owner loses no note. There is no guarantee a quoted trade will execute. |
| Expired | Anyone with both public statements and the deadline can clear ready flags. Repeated cleanup is harmless. No refund transaction is needed to unlock the notes. |
| Trade settled, peers gone | A wallet can use its original credential, two self-encrypted records and public history to cash out without the other peer or the original relay. |
| Private records lost | The public RFQ1 digest alone cannot recover salts. This deployment has no automatic encrypted event feed for trades. |

Each wallet seals its own incoming note and change separately using
the existing WASM memo API before releasing its proof. The two 6,386-byte
records are held off-chain. The threaded run passed each fresh context
only its sealed record, public scope and expected public commitment,
plus vault and withdrawal routing. The wallet recovered the asset and
amount, matched the owner and commitment, found the index by scanning
the public prefix and verified the resulting root. The runner checked
all four destination and reserve deltas, replay refusal and unchanged
leaf counters after cash-out. This is a test of restoring credentials
and retained records. It assumes complete RPC history and does not
establish a general spent-history reader for mixed routes. The ordinary
delivery-only reader must not be used on this RFQ router.

## Observable information

* The two endpoints know each other, the terms and their exchanged invoice.
  The change salt stays local. A transport that sees just the fixed-size
  frame still sees message size, timing and any routing metadata.
* The settlement relay and the chain see two linked statements, expiry,
  public roots, four nullifiers, six output commitments including padding,
  the RFQ memo, gas accounts, timing and the final root. A staged leg
  already discloses both statements, even if nobody finishes.
* Deposit transactions expose asset, amount, deposit owner and salt.
  Cash-outs expose asset, amount and destination. The quote statements
  have zero public outflows. In a two-depositor rehearsal funding and
  withdrawal amounts readily suggest the trade. No anonymity or general
  zero-knowledge guarantee follows.
* Amounts, recipient and asset are checked by the wallet against its own
  intent. The contract does not discover a market price or adjudicate
  who is responsible for an abandoned negotiation.

## Whole receipt bill

| Threaded S03 success path | Calls | Calldata B | Gas |
|---|---:|---:|---:|
| First leg | 1 | 64,580 | 11,036,679 |
| Final leg, both debits and publication | 1 | 64,740 | 11,264,626 |
| Through trade | 2 | 129,320 | 22,301,305 |
| Through both proceeds | 4 | 257,648 | 44,481,910 |
| Through both additional change withdrawals | 6 | 385,592 | 66,639,454 |

The four withdrawals cost 11,103,300, 11,077,305, 11,068,443 and
11,089,101 gas respectively. The two quote proofs took 8.79 and
9.48 seconds in Chrome. The earlier single-thread run cost 22,293,503
through trade and 66,637,880 through all exits. It additionally supplied
known assets and amounts for recovery. The threaded run removed that
dependency. Neither run amortizes a batch certificate. In the threaded
run setup, vault and token deployment, mint and approval added 38,353,112
gas. Funding added another 267,956. No setup is included in the table.

Counterfactual branches ran on isolated snapshots of the same funded
state. The reverse order cost 22,301,348 gas. Separate staging of both
proofs plus settlement cost 22,370,574. The combined transaction at
expiry succeeded. After expiry it reverted at 2,591,460 gas, its
calldata floor. A competing cash-out cost 11,098,186. A stale final
submission then reverted for 2,591,460 or 2,582,880 depending on order.
With both approvals, the small expired and stale pair calls cost 45,460
and 178,794. Clearing one, both or already cleared flags cost 45,460
in this run. Failed pair transactions emitted no logs. The fixture
compared the root, published and pending counts, all four nullifier
flags, both reserves and both approvals before and after failure.

## Reproduce

Use the [combined S03 wallet build](p3-native-browser.md), local Foundry,
Chrome, Playwright, the existing vault bytecode and warm Lean artifacts.
Set NODE_PATH if Playwright is installed outside the web workspace.
The archive command checks accounting only.

```sh
scripts/check-direct-p3-payment --archive --rfq --salted --rate 8
DSIG_THREADS=2 scripts/check-direct-p3-payment --rfq --salted --rate 8 --wasm "$DREGGFI_WASM_OUT/dreggfi_vault_mt.wasm"
```

The [wallet exchange](../../dreggference/web/scripts/rfq-wallet.mjs)
uses [browser-local invoice and recovery preparation](../../dreggference/web/scripts/p3-rfq.mjs).
The compiler refinement covers the emitted router under its stated
premises. Browser and Anvil checks provide integration evidence. Proof
soundness, policy approval, production key agreement, durable private
backup and finality remain separate obligations.
