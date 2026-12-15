# What survived the handoff · 15 December 2026

[Earlier measurements](AFTLOG.md) · [Next tests](FORELOG.md) · [Open assumptions](BACKLOG.md)

## From a fresh name to actual payment

The two directions still run as separate purchases. In each, the solver
responds to an already funded order. The payer approves a particular
chain, destination and price. Neither a directory answer nor a signed
quote is evidence of a completed transfer.

**SOL to ETH.** The bank announces its deployment before the buyer
proposes an order. The [signed intake](../../../dreggference/crates/dreggference-sdk/src/named_recipient/eth.rs)
reuses the existing scoped directory and encrypted reply. It signs a
digest of all 596 order bytes. The maker already knows the proposal,
so the reply fits the delivery envelope. A fresh Anvil vault, recipient,
order salt, solver and clock replace the fixed positive-order export.
Chrome checks the signed reserve against the announcement and closes
before the fill. The local bank remains the trusted source of inclusion.

The receipt verifier now handles intervening transactions, publication
in the next block, multi-byte transaction indices and staged proofs of
absence. It rejects an unrelated parent and reversed receipt order.
After an upload acknowledgement is lost, the sender can compare the
actual bytes and resume the regenerated plan at a packet boundary.
A failed close rolls back the final packet. See [execution evidence](../solana-fill-evidence.md)
and [fresh browser runs](../solana-exit.md), including the 4,095 to
4,096 carry. A missing frontier or unavailable checkpoint can still
leave an order pending indefinitely.

**ETH to SOL.** The recipient creates a virtual WebAuthn credential in
Chrome and gives the invoice directly to a separate billing process.
The page is replaced and storage cleared between actions. The same
virtual authenticator stays attached. This demonstrates loss of the
document, credential ID and wallet state. It does not emulate losing
the device. Chrome signs an independent 1M-lamport onward payment.
The controller neither chooses the payout key nor receives the PRF.

The [maker](../../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
exits without receiving the funding receipt. Each new process reads the
encrypted record and checks the original order against a fresh escrow
observation. The original solver disappears. A standby independently
verifies the order, account pin, target vacancy, clocks, permitted price
and available balance. Only that standby receives the ETH. In the refund
branch, the wallet first waits, then identifies an uncollected payment
and supplies the exact collection call. Dropping the terminal response
and restarting still produces the same result in both branches.

The [book](../solana-named-invoice.md) uses an independent encrypted
guard to repair missing working records. In this rehearsal it lives on
the same filesystem as the working copy. Loss or rollback of both
copies, enrollment across untrusted devices and consensus are open.

## Who paid

The following numbers are a single Persvati run on private Osaka Anvil
and signed LiteSVM. The quote uses an illustrative 20,000,000 wei per
lamport, 250,000,000,000,000 wei service charge, 48M net lamports
and a separate 2M-lamport exit fee. No live exchange rate is implied.
The escrow held 1,250,000,000,000,000 wei. The maker's 3,000,000,000,000,000
wei ceiling includes that value and gas for one funding attempt. The
SDK divides the remainder by 400,000 gas. The harness verifies the mined
transaction's limit and maximum fee per gas plus the actual balance delta.
Intentional rejected funding controls run on discarded forks.

| Branch | Maker debit, wei | SOL-side debit, lamports | Combined operator margin, wei |
|---|---:|---:|---:|
| First fill | 1,430,805,853,707,078 | 61,328,320 | −337,304,274,633,577 |
| Expire and collect | 1,257,441,836,978,338 | 1,168,320 | −273,846,278,828,642 |
| Reused pool fill | 1,250,179,570,662,975 | 52,550,080 | −28,499,287,599,505 |

Expiry returned the escrow amount to the maker. Its SOL debit was paid
by the expiry caller. Each successful recipient withdrew 48M lamports.
The signer's balance check includes all new account rent and one
signature. The first fill opens the pool, which explains most of the
difference between fills. On a fill, subtracting the SOL debit valued at
the test rate from the ETH payout leaves a positive spread. Subtracting
the actual publication and relay fees makes both examples negative.

The combined column assumes that the solver, checkpoint publisher and
origin relay share costs. In the harness they are distinct actors.
The calculation excludes deployment, off-chain work, retries, capital
costs and the separately priced exit service. The protocol does not
promise to reimburse an expiry caller. A second first-fill run at
650,000,000,000,000 wei service charge left +62,708,428,889,068 wei
under the same accounting. It is one observation, not a break-even
guarantee. Base fees vary, including across orders on one private chain.

## Repeatability and limits

Two waves on Persvati used warm test binaries and two proof threads
per job. There were 234 passing test executions in 58 invocations,
including repetitions. Those jobs span multiple builds from this
workshop day. They are not a single-revision full-suite count.
The five-run ranges below use the same signed D12 harness and fresh
proofs. Setup and deliberate rejection controls are separate.

| Operation | Packets | Total CU |
|---|---:|---:|
| Independent RFQ through trade | 159–161 | 60,957,201–61,109,671 |
| Compact banked D12 verification, roomy | 79–80 | 30,278,323–30,358,206 |
| Private collection through fused payout | 107–110 | 89,727,175–89,913,200 |
| Public short collection | 1 | 379,801–382,802 |
| Public short timeout | 1 | 234,464–237,465 |

The public close discloses the terms and both outputs. No cost ratio
here establishes equivalent privacy. The older RFQ and short-close
controls do not depend on the new browser or billing code.

Run `scripts/check-solana-intents --both` from a warmed checkout, as in
the [earlier replay](AFTLOG.md#replay). To vary the reverse order use
the built row_stage binary with the matching verifier, Chrome, Playwright,
Foundry and the web dependencies from the current lockfile.

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/reverse_order.py \
  --row-test "$ROW_STAGE_TEST_BINARY" --branch fill \
  --net-lamports 13000000 --wei-per-lamport 15000000 \
  --solver-fee-wei 200000000000000 --max-debit-wei 1500000000000000
```

That case delivered 13M net. A cap below the approved escrow, or a
service quote below the cold pool's rent and signature allowance, is
refused before funding. These local tests assume the signed checkpoint
represents the correct chain history. They leave physical passkey
custody, remote finality and guaranteed inclusion unproved.
