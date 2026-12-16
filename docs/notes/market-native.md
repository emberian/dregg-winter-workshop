# Native auction-funded purchases

See [competing operators and private buyer recovery](market-network.md) for the shared ledger across participants and the encrypted route. The [registered purchase caller](../../dreggference/crates/dreggference-node/examples/verified_purchase.rs) buys independently checked whole-model Bonsai passes from the buyer's recovered auction proceeds. The local D12 host verifies funding, channel settlement and withdrawal. The encrypted grouped-projection buyer shares the auction and exit machinery and retains its own inference contract.

The auction fixture issues 140 quote to the buyer and 110 to the seller. The buyer chooses a cap, rate and spending limit. The limit constrains the reservation. It never becomes the buyer's starting balance. The buyer verifies the signed reservation over the proposed channel before proving a spend. The worker checks the resulting leaf, pool, unspent status and vault backing. A fresh serving-key challenge precedes each paid execution. The Lair controller admits the request and the client checks the response before releasing a cumulative payment.

## Run and close a local purchase

Use a private working directory on the designated host. Build the node example `verified_purchase` and SDK example `earned_exit` with two jobs and place them on PATH. The default tier is Everyday80. Set `DREGG_AUCTION_TIER=Standard128` consistently for a stronger run. No RPC or live transfers are involved.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
umask 077
verified_purchase --local-fixture MODEL.gguf purchase 760,314 1 4 3 20 ROW_CACHE
```

After the new directory name come prompt token IDs, requested steps, capacity, price per tick, budget and optional public row cache. Keep the printed funded ledger pin and the acknowledged tick independently. The result file contains the prompt, verified tokens and projected accounting. It cannot authorize withdrawal. Multi-step jobs reopen the buyer after the first payment and check the token prefix.

Once the producer has exited, set `PIN` to the retained base58 pin. The three commands below consume the actual checkpoint and payment. Keep binary authority and terminal records private and separately retained.

```sh
verified_purchase --collect purchase 4 3 1 "$PIN" > authority.bin
earned_exit --withdraw purchase/exit < authority.bin > terminal.bin
verified_purchase --balance purchase 4 3 1 "$PIN" < terminal.bin
```

The collector needs the worker journal, opening and funded ledger. It checks the original terms and tick before using the recovered payment. It persists the randomized claim once. The exit host needs only the exit directory and 72-byte authority. An independent wallet opens the exact worker note and verifies the spend against the predecessor before confirming the candidate ledger. Repeating the withdrawal checks the same result. The buyer independently reopens its change and any refund, checks the channel nullifier and vault movement, then reconciles the SDK bill. Full consumption leaves only the worker output.

For an interruption test after generation, use [check-registered-close](../../scripts/check-registered-close) with the same five arguments as collection. It runs the actual commands, cuts after the worker acknowledgment, retries the withdrawal and compares the retained claim, terminal pins and reopened bills. Supply VERIFIED_PURCHASE and EARNED_EXIT if the executables are outside PATH.

For an idle order, use `--reserve-only` with the same purchase arguments. After the fixture clock reaches expiry, the payer can recover with no worker journal or inference. Supply the slot to timeout and zero earned ticks to balance.

```sh
verified_purchase --timeout purchase 4 3 500 "$PIN" > terminal.bin
verified_purchase --balance purchase 4 3 0 "$PIN" < terminal.bin
```

A submitted claim blocks the opposite branch in this local directory. Use one ordered host and retain its latest pin independently. Copying an old directory can fork the local history. A pinned checkpoint authenticates its bytes relative to the holder's trust anchor. It supplies no network finality. Key material and slots are local fixtures.

## Evidence and remaining gaps

On hbox a registered run reserved 12, verified one token at price 3 and exited. A separate working directory contained only the worker journal, channel opening and funded ledger. The worker withdrew 3, the vault fell from 250 to 247, and the buyer found 128 change plus 9 unused units. A cut after wallet acknowledgment and two retries produced identical terminal pins. The inference-stage projection in this first development binary still used the spending limit as its starting balance. The cold reconciliation used the actual 140. The caller now projects from the recovered note as well.

A second registered run exhausted a one-tick reservation priced at 11 under a spending limit of 13. The worker withdrew all 11 through a single encrypted delivery, the vault fell from 250 to 239, and the buyer found 129 change and zero refund. Repeated claims, terminal pins and bills matched across the cut. These two warm-cache runs took 271 and 275 seconds respectively through generation, verification and acknowledgment on hbox. Those observations include funding and exclude the separate exit command. They do not isolate prover time or predict encrypted projection costs.

Controls covered an exact-capacity settlement and withdrawal of 14, a 15-unit idle refund at slot 500 under Everyday80 and Standard128, rejection at slot 499, an altered order with identical total price, the wrong tick, and both conflicting close directions. The encrypted buyer timeout and existing four-unit exit regression also passed. Reopening after only a worker claim or only a timeout claim had been saved blocked the opposite branch and reproduced the original authority or refund ledger. GLM and Kimi prompted explicit checks for suppressed outputs, the timeout race, and allocation changes. The full-capacity settlement control uses a payer-issued frame and makes no inference claim.

The [purchase library](../../dreggference/crates/dreggference-node/src/paid_service/purchase.rs) supports stable approval display, reopening an authenticated prior approval, and retry after a failed funded resume using the retained controller frontier. The application must retain the approval and controller pins. A prior two-step registered run restored the buyer with the same verified prefix. The in-process demonstration still constructs its worker with the prompt. The [resident operator](market-resident.md) authenticates before prompt transmission over a Unix socket and recovers retained responses across disconnects. Its distinct operator keys and fixture payout wallets have different roles. Durable award and funding decisions across a wallet crash and independently authenticated current bank observations remain open.

Use [the source audit](market-toy-audit.md) to track those boundaries.
