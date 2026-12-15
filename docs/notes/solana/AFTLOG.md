# Aftlog · What actually settled · 15 December 2026

[Forelog](FORELOG.md) · [Horizonlog](HORIZONLOG.md) · [Backlog](BACKLOG.md)

In the earlier fixed-price rehearsal both directions ran in a single local command. The chains are an
ephemeral Osaka Anvil and signed LiteSVM banks. They have independent
clocks, local test credentials and explicitly modeled checkpoints.
The two directions are separate purchases. They do not recycle the
same principal into a round trip.

[Current handoff results and prices](HANDOFF.md) supersede the earlier local controls.

## SOL → ETH → withdrawal

A maker reserved 5 SOL. A solver delivered 100 wei into an ETH vault
that already held five unrelated notes. The order declared 99. The
adapter verified the actual amount, typed receipts, publication and
the two occupied left siblings for index 5. Solana paid the full
32-byte beneficiary. A fresh process exported the buyer's 1,588-byte
opening from the strict reservation. A new Chrome context used it with
the original wallet credential, without the EVM snapshot reader.
The withdrawal left the unrelated 15 wei in the vault.

| Stage | Measurement |
|---|---|
| ETH fill and publication | 75,537 + 73,881 gas |
| Strict SOL funding and solver payout in the browser run | 3 signed v1 packets, 5,413 B, 63,819 CU, 25,000 lamports |
| Extra permanent opening data at index 5 | 68 B, 345,440 lamports paid by the relayer |
| JSP2 Everyday80 exit | 9 transactions, 101,639,533 gas |
| JSP2 Standard128 exit | 9 transactions, 102,691,156 gas |
| Experimental direct P3 folded rate 5 exit | 1 transaction, 14,380,412 gas, 1.24 s browser proving |
| Experimental direct P3 folded rate 8 exit | 1 transaction, 13,042,243 gas, 6.31 s browser proving |

The exits are separate controls. The P3 runs exercise actual withdrawal,
with open hiding and QROM questions. In the refund fork a live timer
alone could not release the strict reservation. An authenticated
post-expiry storage gap could. The alternative challenge policy still
depends on timely publication. See [origin policy](../solana-origin.md),
[receipt evidence](../solana-fill-evidence.md) and
[browser controls](../solana-exit.md). Commit `006df30c`.

## ETH → named SOL invoice → withdrawal → onward payment

The [runner](../../../dreggference/scripts/reverse_order.py) used one
EVM vault, Spine, adapter and Solana bank. A new recipient and separate
billing process issued each request. Billing announced an ML-DSA-44
key commitment before issuance, encrypted the signed invoice for the
payer and exited. The payer used a [scoped contact](../solana-named-invoice.md)
and EpochPIR. The [solver directory](../solver-directory.md) checked
a live Bushel grant and a signature over the proposed terms. This
authorizes a service choice locally. An open solver can still win by
actually delivering the authorized result.

The [payment book](../../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
reserved the invoice commitment before funding. Its local files retain
the approved invoice and precise order. The fixture tested a competing
order ID, cold reopen, changed evidence and superseded contact data.
The receipt watcher runs through the Lair interface.

On fill the [Solana program](../../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs)
deposited the solver's SOL and published a recovery capsule and permanent
outcome in one signed transaction. Expiry uses the same outcome address.
The test publisher committed a three-account tree from that bank. A
replacement relay supplied the inclusion path to the
[origin adapter](../../../dreggference/scripts/ReverseOrigin.sol.in).
The Lean vault and Spine resolved these three separate purchases.

| Order | EVM gas incl. funding and checkpoint | Signed SOL outcome | ETH credited |
|---|---:|---:|---:|
| Fill | 645,788 | 914 B, 26,429 CU | 10¹⁵ wei to solver |
| Expiry and separate collection | 564,888 | 659 B, 5,458 CU | 10¹⁵ wei to maker |
| Fill on reused deployment | 542,712 | 914 B, 18,988 CU | 10¹⁵ wei to solver |

These are one recorded run, excluding rejected controls. Deployment
cost 11,860,878 gas once. The two fills placed 50,000,000 lamports each.
The first funded 11,323,320 lamports of permanent accounts including
the new vault. The second added 2,545,080. The expiry marker retained
1,163,320. Each target outcome cost 5,000 lamports in signature fees.

Each successful recipient reopened, rejected a wrong unlock, generated
an Everyday80 withdrawal, received **48,000,000 lamports** after a
2,000,000-lamport service fee, then spent 1,000,000 onward. Each exit
used 50 signed packets, about 34.45M CU and 1,315,515 peak CU. The
additional reserve funding and onward spend each took one signed packet.
The 1.5 SOL line returned to the sponsor reserve. Each exit retained
1,381,760 lamports for markers. The public deposit exposes the invoice,
owner and salt. The quoted exchange is a test amount, not a market price.

The expiry run deliberately separated vault finalization and adapter
collection. Status 3 with a live adapter pin still meant the maker was
waiting for money. The Lair observed a refund only after collection.
The separate [four-order regression](../../../dreggference/scripts/reverse_origin_batch.py)
uses synthetic bank inputs to isolate concurrent pooled refunds and
swapped proof controls. Commits `5b4f89d7`, `9c85fc20` and `fec39317`.

## Replay

Use the existing [browser prerequisites](../solana-exit.md#replay),
Foundry, warmed Lean vault and Spine artifacts and Solana platform tools.
From the workshop root run either direction or both.

```sh
scripts/check-solana-intents --both
scripts/check-solana-intents --reverse
scripts/check-solana-intents --forward
```

For a warm run the launcher also accepts `ROW_STAGE_TEST_BINARY`,
`DSIG_SOLANA_SBF_SO`, `SOLANA_ORIGIN_TEST_BINARY`, `DREGG_PROGRAM_SO`,
`DREGG_FILL_ADAPTER_SO` and `ROW_TEST_BINARY`. The two row test
executables serve different purposes. The first drives LiteSVM, the
last checks browser JSP2 proof bytes. The forward command defaults
to JSP2 Everyday80. The [experimental direct run](../solana-exit.md#replay)
needs a matching direct wallet and verifier. No endpoint or public key
from a live network is needed.
