# Can the original operators leave?

A complete upload can be paid by a replacement. An incomplete upload
permits cleanup and recovery of the unspent note. The same reserve
cannot promise both jobs a full payment before their stages are known.

The private [paired withdrawal](../../dreggference/crates/dreggference-node/tests/paired_departure.rs)
uses the Rust SDK reservation book, a Rust funding signer and a native
Lean admission check. The browser supplies Everyday80 invoice proofs.
The exercise uses local Solana test funds. The earlier Osaka and passkey
experiment was a separate run.

## Ask before acting

Build the native programs on a private Linux checkout with Lean
4.37.0-rc2. From the workshop root on hbox, run

```sh
(cd consensus && SWARM_MEM_MAX=4G swarm-build lake build)
out=consensus/.lake/build/bin
"$out/departure" assess example complete 10 85 2078120 1 1
"$out/departure" assess example partial 10 85 2078120 1 1
```

The [assessment](../../consensus/compiler/Departure.lean) takes a job
name, stage state (complete, partial or missing), current slot, exclusive
deadline, available lamports above the payer floor, then two availability
flags for the operator and funder. Optional final arguments set the turn
and latency bounds, defaulting to 36 turns and two slots per transaction.
The command returns both assessments. Read the outcome on each row.

At slot 10 the complete stage needs 2,078,120 lamports. The spend can land
by 84 and recall by 87. A start at 11 is too late for payment. Cleanup
can wait until 85, sweep and recall by 89 for 900,880 lamports. Changing
either authority flag to zero blocks both plans. A quote reserves no
money and requires independently confirmed inputs.

[RecoveryRights.lean](RecoveryRights.lean) computes minimum requirements
backwards. A fee must leave the payer floor intact, and an outgoing debit
must be possible before any incoming credit. A choice keeps alternative
strategies. An observable outcome requires enough funding for every
branch, taking the maximum per purse. The caller must identify roles
that share money, distinguish a missing reply from an observed outcome,
and label any consumed rights. [Exit.lean](../../consensus/compiler/Exit.lean)
and [ExitLiquidity.lean](ExitLiquidity.lean) connect that calculation to
the single-purse quote. [Regression.lean](../../consensus/compiler/Regression.lean)
checks the compiled decisions against forward execution.

## Two jobs on one private validator

The harness initializes one local pool and deposits two fresh notes.
The browser generates a statement and proof for each. The sponsor funds
the stages, the writers upload different fractions, then their keys go
out of scope. The first upload stops after its first data packet. The
second finishes uploading. The supervisor checks the stage accounts,
lease, quote, deposit scope and balances and supplies the resulting
two-job snapshot to Lean before binding the rescue assignments.

| Decision | Free rescue allowance in lamports |
|---|---:|
| Genesis balance 3,869,880 less protected floor 890,880 | 2,979,000 |
| Hold the first job's maximum of 2,078,120 | 900,880 |
| Refuse a second maximum of 2,078,120 | 900,880 |
| Replace the first hold with 900,880 for cleanup and 2,078,120 for payment in one publication | 0 |
| Retire both holds against their confirmed effects | 0 |

The second upload proceeds despite the refusal in this controlled
exercise. It has no guaranteed backup until the pair is bound.
A service selling coverage before funding must reserve at that earlier
point. Both deposits have already landed in this test.

The [SDK book](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/rescue.rs)
publishes a single successor through AnchorPortal. A competing allocation
cannot take the amount released by narrowing the first hold between
the two assignments. All writers must use the same rollback-protected
directory. The [book controls](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/rescue/tests.rs)
check process interruption around publication, retries, a one-lamport
shortfall, cloned authority and separately assigned allowances.

The wallet test kills a child controller after it publishes the paired
hold and reports the new tip, before either funding wire exists. The
supervisor reopens at that tip. It requires both holds, no additional
capacity, no accepted unsigned payment and no change to the payer balance.
The enrolled signer is still available at this point.

The [node signer](../../dreggference/crates/dreggference-node/src/chain/payword/rescue.rs)
checks the enrolled loopback genesis, exact capital, payer floor,
destinations and fees. It signs both transfers against one recent
blockhash, saves the wires and returns a digest to the supervisor. The
supervisor attempts the second transfer before the first has landed and
requires refusal. One run kills the signer immediately after it submits
the first transfer. Another waits for the first reservation to close,
then kills the signer after it submits the second transfer. The surviving
supervisor reopens the book and the wire pair using its own pins and
assignments. It reconciles each original signature against confirmed
transaction history. An unknown outcome keeps the holds. A missing or
expired wire cannot be replaced without new authority.

* The keeper waits until expiry, sweeps the incomplete stage and recalls
  the reserve to the sponsor. The pool debit is zero. The browser can
  still construct a withdrawal for the unspent note.
* The closer has at most 36 turns to spend before the second deadline.
  The pool debit is 13,700,000 lamports. The recipient receives 11,000,000
  and sends 1,000,000 onward. The browser sees that the paid note cannot
  be used again. The closer also recalls the reserve after expiry.

The supervisor binds each terminal receipt to the original job commitment,
actor, funding, terminal and recall signatures. It checks an exact repeat
of each release and reopens the funding pair to recover the same signature.
The payer history must contain exactly the two expected successful
signatures. The final payer balance must be 890,880. The allowance retires the entire
amount transferred plus funding fees, irrespective of what a replacement
may earn or retain.

## Independent evidence choices

The separate [Run10 reader](../../consensus/src/bin/route-compare.rs)
compares native, SlotHashes, public fragment and Qrom128 fragment routes
against the receiver's deployment and order policy. It cannot authorize
the two fresh jobs. Each successful route must produce the same three
197-byte EVM inputs. These transfer sizes were measured on the original
compressed packets. Repacking the native envelopes can change their size.

| Run10 route | Bytes transferred for three outcomes |
|---|---:|
| SlotHashes with an independently held 2,382,344-byte ELF | 16,471 |
| Public fragments including registration | 20,364 |
| Qrom128 omitted bodies including registration | 718,013 |
| Standalone native SlotHashes | 1,036,183 |

Missing evidence can change the plan. Corrupt selected evidence stops
verification. The reader preserves request order and duplicates, checks
the independently held request pin on resume, and rejects a public
substitute for a required proof. Omitted bodies imply no privacy
guarantee. See [retention and replay](consensus-wave.md#authority-and-evidence-are-separate-inputs)
for the additional cost of surviving a packet loss.

## Run the wallet

The [workshop gate](../../scripts/check-consensus-wave) runs the
deterministic checks separately from the signed wallet. Use a private
Linux checkout, offline Rust dependencies, a C compiler and an Agave
4.5.0 `solana-test-validator` on PATH. Reserve loopback RPC 18892, faucet
19892, gossip 21492 and the validator port range 21000–21100. The
[web directory](../../dreggference/web/scripts/solana-rows.mjs) must have
Node, Vite, Playwright, Chrome and matching browser vault WASM in public/.
Set CHROME_CHANNEL if a different installed channel is required. Use a
row-verifier build of dsig_solana_sbf.so for SBF v3.

```sh
export DEPARTURE_WEB="$PWD/dreggference/web"
export DSIG_SOLANA_SBF_SO=/absolute/path/to/dsig_solana_sbf.so
scripts/check-consensus-wave core
scripts/check-consensus-wave wallet
```

The binding controller and the funding signer are separate child
processes lost at different points in the native wallet test. The supervisor,
actor keys, private signed files, retained pins, validator history and
wallet fixtures survive. The two transactions are independently spendable
while valid. Their sequencing relies on the trusted supervisor. The book
and the chain have separate commit points. Packet fees, timely observation,
bounded inclusion and a canonical local store remain assumptions. This
exercise has no independent finality proof or distributed reserve service.
