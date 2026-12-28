# Provers

A prover needs a key and nothing else: no address, no log, no Solana account. It asks a sequencer for a batch over a connection that it opens, proves it, and sends the proof back. Stop it at any time, and its job goes to another.

## Prove for a network

```sh
scripts/emit-all --run solana-squared-node     # localnet.md says what you need for it
cargo build --release --locked -p solana-squared-node

target/release/solana-squared prove \
  --sequencer https://<host>/node \
  --key-file prover.key
```

The key file is made if there is none, and the command prints its public key. Nobody has to know that key: a network takes proofs from everybody, through its public address if its [front](operating.md#face-strangers) names the sequencer.

**No claim keeps out a proof.** The sequencer takes the first good proof of a job, whoever brings it and whoever else is at it. The network's own provers share the jobs among them, and may take one that a stranger is at. So strangers make a batch sooner or leave it as it is, and one of the network's own provers that is gone holds up nothing that a stranger proves.

**Nor does one stranger hold up another.** A key costs nothing, so no stranger has a job for itself, and what others claim has no part in what you are given: you are given one of the jobs that no prover of the network's own is at, drawn so that urgent ones come up more often, or one of the others when there is none left. Where few batches wait and many prove, you may work for nothing. What is no proof costs whoever sends it a part of what the front takes from one address (`proofs`, 200 in ten minutes).

You may also choose: `to_prove` in the sequencer's `/status` has every job there is, the most urgent first, and a [request](#the-requests) with `start_seq` and `end_seq` asks for one of them.

An operator can name provers in `prover_keys`. Those are waited for like the network's own.

| Flag | |
|---|---|
| `--sequencer` | The network's public address, or its sequencer's. More than once for a network of many producers, which are asked in turn |
| `--vault` | Base58 or hex. Without it, the vault that the first address names |
| `--gpu` | Prove on a graphics card, and stop when none opens. Without it, a build with the `vulkan` feature uses a card of its own (no integrated one) when it finds one, unless `SOLANA_SQUARED_GPU=0` |
| `--threads` | How many threads to prove on. By default, as many as the machine has cores, and each keeps a core to itself while the prover runs |
| `--idle-s` | Stop after so many seconds without a job |

## On a graphics card

```sh
cargo build --release --locked -p solana-squared-node --features vulkan
target/release/solana-squared prove --gpu --sequencer … --vault … --key-file prover.key
```

The build compiles the shaders with the `glslang` release that `dsig-v2/crates/dsig-vulkan/shaders/GLSLANG_VERSION` names, and stops when it does not find it. It looks in `$GLSLANG`, then on `PATH`. The card has to offer compute subgroups of 32. A Radeon RX 6750 XT has run it, and no NVIDIA card has yet. The proof has the same bytes whether the processor or the card made it. A proof that needs more memory than the card has is made by the processor: a closing or a fold of the largest size does not fit 12 GB, a root does.

## Measure a machine

```sh
target/release/solana-squared prove-bench --room venues --threads 8
target/release/solana-squared prove-bench --room venues --gpu
```

`prove-bench` times a full batch for the committee and for Solana. It checks
both proofs and sends nothing anywhere. For an existing proof network, use
`l1_proofs.room` and `profile` from [`GET /status`](http-api.md#status) as
`--room` and `--profile`. The default profile is `everyday80`.

A *room* fixes the shape of the proof. For a new proof network, `keygen` pins the
`venues` key for a single batch. The `venues` room takes the same step as `open`,
including 20 transactions, 16 exits and 8 new accounts. It also checks one
[public order per Mosaic venue](http-api.md#public-venue-transactions) and can
leave up to 64 claims for Solana. All the step limits still apply. If an order does
not fit, send it in the next batch. The benchmark retains the claims of
returned entries. Even a batch with no venue orders uses the `venues` proof
shape on a network with that key.

**Proof sizes at `everyday80`.** Compare the bytes under `for L1` with the
row for your room. The `solana-squared-node` tests at `1f406d016` measured
these proof sizes for full batches on `dregg-burst-5` on 27 December 2026 (UTC).

| Room | Proof | Rounded size | Proof bytes |
|---|---|---|---|
| `open` | for Solana | 259 KB | 259,184 |
| `venues` | for Solana | 283 KB | 283,432 |

The `open` measurement comes from
[`prove::tests::the_guide_has_the_size_of_the_proof_that_a_network_asks_for`](https://github.com/emberian/dregg-winter-workshop/blob/1f406d016131c10ed2b847fcb0ee0606b9d55013/panzk/crates/solana-squared-runtime/src/prove.rs#L469-L477)
and `venues` from
[`prove::tests::mosaic_venues_benchmark_preserves_bounced_entries`](https://github.com/emberian/dregg-winter-workshop/blob/1f406d016131c10ed2b847fcb0ee0606b9d55013/panzk/crates/solana-squared-runtime/src/prove.rs#L454-L466).

**Earlier measurements.** On 26 December 2026 the full `venues` proof at
`everyday80` was 282,696 bytes. The timings and memory figures below are
from 24 December 2026, for a full batch in that day's `open` room at
`everyday80` on one core of a Ryzen AI 9 HX 370 held at 4 GHz.

| Proof | Size | Proved in | Memory |
|---|---|---|---|
| for Solana | 243 KB | 0.86 s | 0.8 GB |
| for the committee | 709 KB | 1.7 s | 0.8 GB |

An empty batch takes as long as a full one. The speedup from using more
cores was not measured on a quiet machine.

`prove-bench` also times `small`, `large`, `huge`, `queue`, `claims` and
`span`. For a breakdown of the bytes at `standard128`, see
[Where a batch's proof goes](../notes/proof-size.md).

## Settle a custody span

Check `execution.room` in `network.toml`. On a network with a
`custody-span:` pin, the producer offers a network prover the consecutive
certified batches waiting at the vault. Five waiting batches can settle
in one proof. A single ready batch can settle immediately. An outside
prover can prove steps for the committee while the network prover is
away. Only the network prover submits the custody settlement.

A span ends at or before a committee change. It can cover up to 64
batches, 256 inbox records and 256 exits. The proof has room for eight
committee places, counting stake weights. Keep the signing records with
the members' keys. A member can repeat an approval but cannot sign a
different statement with the same one-time key. If the producer cannot
collect enough approvals, it retries with a shorter prefix, down to
a batch already signed on its own. Epochs of 385 to 768 batches have
only the one signature slot per batch, so those settle individually.

Watch the certified header number, the vault settlement counter and the
inbox cursor separately. One proof of five headers advances the vault
counter by one. The inbox advances by however many records the five
batches took in. After a restart, check the accepted state root before
retrying the upload.

The span verifier is fixed when the vault opens. Changing a running
prover's files cannot convert a network with a different pin.
To build the verifier and the prover's matching files, run

```sh
scripts/emit-all solift/last-proof-custody-span
```

In `dsig-v2/crates/dsig-lastproof/artifacts`, register the program built from
`last_proof_span.so` with the circuit name in `last_proof_span.name`.

### Using the Rust client directly

Give `LastProver::new` the text of `wired-19.plan`, the bytes of
`last_proof_span.rows` and that program's address. Keep the corresponding
`panzk/crates/panzk-zkvm/artifacts/sem_vm` directory with the prover.

1. Load `fold::Keys` from `sem_vm/verifier` and `CustodySpanBook` from
   `sem_vm`. Make one child per batch. Close outstanding claims with
   `ClosingBook` before settlement. A bounced call that still owes a
   `Stuck` proof cannot settle this way.
2. Give `closed::custody_span::fold_children` one to 64 children in order.
   This limit applies to the driver's input list. The receipt commits to
   the combined transition and carries no batch count.
3. Construct `CustodySpan` from the root child, the vault and its opening,
   the ledger before the first batch, the ordered records, the previous
   inbox chain and the frame's reference slot. Save the chain before the
   vault closes the records. The room allows up to 256 records, 256 exits
   and eight committee places. The run must also fit the room's other
   limits. Obtain approval for the whole statement unless the vault's
   force window permits the entries alone.
4. Call `VaultClient::prove_custody_span`, save the returned `LastProof`,
   then call `VaultClient::settle_custody_span` with the same frame and
   proof. Reuse those bytes if submission is interrupted. Check the vault
   head before retrying a settlement whose reply was lost.

The vault advances its settlement counter once. Keep the exits in batch
order and use the settlement number for claims. The following LiteSVM
tests print the transaction count, compute units and fees for the whole
settlement, including any follow-up inbox closes. They exclude deposits
and later claims. See [measured costs](monitoring.md#what-a-custody-span-costs).

```sh
cargo test --locked -p solana-squared-runtime --lib -- \
  l1::external::custody_span::tests:: --include-ignored --nocapture --test-threads=1
```

To measure a backlog on a local network with separate processes, run

```sh
cargo test --locked -p solana-squared-node --test custody_live_batch -- \
  backlog::five_waiting_batches --ignored --exact --nocapture
```

The test times each header from the light client's observation of its
certificate to the corresponding vault update. That interval includes
the time with the network prover offline. Fees and compute units come
from the prover's transactions, including receipt cleanup.

## What a prover can do wrong

The sequencer checks a proof as the committee and Solana do. The worst that one of the operator's provers can do is waste its own lease, and then it is passed over for that batch while others ask. A stranger's lease keeps nobody out. A lease does not get longer by asking again. The operator's own provers say while they are at a proof, and keep it as long as they do, for ten minutes at most: so a proof that takes long on a busy machine is not made twice. `proving` in the sequencer's `/status` has the jobs that provers have in hand.

A batch of a vault that takes proofs has two to be made: one that the committee checks before it signs, and one for Solana. The sequencer lends both at once, so two provers make them side by side, and the batch settles sooner by the shorter of the two. One prover makes them one after the other, and does not wait for the certificate between them.

## When more batches come than Solana takes one by one

A settlement costs the same whatever is in it, but for the proofs of private notes that Solana is shown beside it, and Solana takes one after another. So batches that wait go together, first of all by one ordinary proof.

**One proof of several batches.** The proof of a batch is as large as its room, whatever is in it. The `open` and `venues` rooms have ticks for four batches, 20 transactions, 16 exits and 8 new accounts, and most batches are nearly empty: of 255 batches that 25 people made, 62 times four fitted into one proof. So whoever settles has the batches proved together that wait when a proof can begin: as many as follow the first one, are certified and fit, four at most. That takes no longer than the first of them alone, earns one ordinary proof fee and is one settlement. Nothing waits for company: with no batch behind it a batch goes alone at once, and one whose own proof is made already goes by that. The next proof is begun when Solana will be done with the settlement before it by the time that it is made, or as soon as four batches wait. A batch for which Solana is shown proofs of private notes holds up those that settle with it, so it goes with those before it only when enough batches wait behind it to gain by that.

A batch in which a [ledger inside the network](ledgers.md) settled cannot go so, nor what Solana's queue asks for when it lies more than a run of four batches ahead. For those, and in a room with one tick, provers fold:

| Job | What it is | Work, by that of the proof of one batch for Solana |
|---|---|---|
| a batch to be folded | a proof of one batch, in a form that another proof can check. Where ledgers inside the network settled in it, it takes in their proofs too | 2 |
| a fold | one proof of two such proofs, whose batches follow one another. It has the same form, so it is folded again | 8 |
| a root | a proof of one such proof, in the form that Solana checks | 8 |

A fold and a root take 8.5 GB of memory, on eight threads: ten times what the other proofs do. With less a prover swaps, and it is told so when it starts.

A root settles all the batches under it, 64 at most, with 256 exits between them, by one transaction and the certificate of the last. The headers name the batches before them, so that certificate is of all.

**Idle producers.** Each winning block still has its committee proof and a separate certificate on Solana. Batches with no deposit, exit, claim or queue progress are the one kind that waits for others: a payment inside the network is good when its batch is certified, and nobody waits for Solana. The first batch that has any of these closes the run at once.

The idle timer starts at the first block's slot on Solana and survives restarts. Stop waiting at 300 Solana slots at the latest. Take the earliest of these limits and leave time for up to 24 standby rounds, a prover lease and the estimated settlement, rounding up at 200 ms per slot.

* The first block plus the least of 1,500 slots, half the vault lease and half its queue window.
* The last settlement plus the lease, before the wind period.
* The beginning of the next lottery epoch.
* The oldest pending entry's slot plus the queue window.

The maker of the last batch goes first. The next producer in the list takes over after twelve rounds. The remaining backups take turns over the next twelve rounds. A combined proof still missing after that and one prover lease gives way to the ordinary planner. A shorter margin means immediate work. If the tape cannot fit, a recursive claim needs its own proof or the queue requires more entries, the existing settlement planner takes over. These are bounds on waiting to start work. The network still needs live provers, a funded payer and a responding Solana cluster.

The sequencer decides by itself, and there is nothing to set. It measures how long a settlement and each kind of proof take. In a room with one tick a batch is proved alone if Solana would come to it before it could be under a root, and is folded otherwise. A root is begun when Solana will need it by the time it is made, over the first proof that there is then, so that it has as many batches under it as could be folded until that moment. How many that is depends on the provers. Whatever the depth, each batch costs about one proof of the size of a fold, so with two provers that take 15 s for one, and a Solana that takes 8 s for a settlement, two batches settle at once; with six such provers, or a Solana that takes 30 s, it is four and more. `together.takes_ms` in the sequencer's `/status` has what it reckons with. A batch in which a [ledger inside the network](ledgers.md) settled always goes this way, by a root of its own if it comes alone. When Solana would wait and nothing is ready, the next batch is proved alone after all: one of the operator's provers that takes a fold and does nothing holds up the others for its lease, which is twice as long as such a fold has taken here, and for 30 seconds at least. A root that two provers in turn have let lie, each for its lease, is given up: its batches settle one by one, no other is begun for ten times as long as was lost, and the sequencer says `root_not_made`. Those in which a ledger inside settled have no other way, and wait for the next root.

A batch with a Mosaic venue order requires a direct proof. A recursive root ends before
that batch, and the next root can begin after it. Keep provers available
to settle direct batches before a later deposit is overdue.

A batch may also come too late. Solana's vault takes none that leaves a deposit behind which has waited out the vault's window, whenever the batch was made. It asks that of the last batch of a settlement alone, so the sequencer sees to it that a root goes far enough, and a network whose provers were away gets through. This requires a foldable span that takes the oldest deposit within 64 batches.

**Which proofs are folded follows from the numbers of the batches.** The batches `a` to `b - 1` are folded at the number strictly between `a` and `b` that the largest power of two divides, and both halves in the same way: 3 to 9 are 3 and 4 to 7 in one half, and 8 and 9 in the other. So provers who know nothing of each other make proofs that fit, whatever the order, and none becomes useless because another chose other pairs. A batch that is late keeps back only the folds that have it. `n` batches take `n - 1` folds, of which at most `log2 n + 2` lie on top of one another. As long as somebody proves what can be proved, a span is done in that many rounds, whoever stalls (`PanZk.Zkvm.SplitRangeProverMarket`). A job has all that a fold needs: the two proofs and what they say, about a megabyte. The sequencer checks a fold as it checks any proof.

A network takes roots if its vault was opened with their key, which `keygen` does since 24 December 2026. The vault's name has its keys in it, so an older one never does, and settles batch after batch as before.

A job holds the batch before it is published. The answers are not encrypted by this protocol, so an operator who takes provers from outside puts TLS or an SSH tunnel in front of the sequencer.

## The requests

| Request | |
|---|---|
| `GET /v1/prover/lease?wait_ms=N&book=B` | A job, at once or within `N` ms, 25,000 at most. With `&start_seq=a&end_seq=b`, the job of the batches `a` to `b - 1` if there is one, otherwise one inside them, otherwise none. With `&beside=1`, only a committee proof: a prover that is at a long proof asks so, and makes the short one beside it, since a batch is not certified before that. `B` is the digest of the prover's step book in hex. A prover whose program has another gets 409 and an error that names both: build the prover from the network's own commit. `{"ok": {"prover_id", "profile", "job"}}`, with `job` null when there is none |
| `POST /v1/prover/submit` | The proof. `{"ok": "accepted"}`, or `{"error": …}` with what is wrong with it |

Both are signed by the prover's key for one vault, method, target, body and time. The two clocks may be a minute apart. `solana-squared-runtime/src/prove.rs` has the bytes.

## Getting paid

The operator pays outside provers in SOL at the address of the key that signed the submission. In `sequencer.toml`, `prover_lamports` sets the price for a batch proved alone. `keygen` sets it to 10,000 lamports. A committee proof earns twice that price. The table above gives the rates for children, folds and roots.

**The first good proof of a job keeps its share.** When payments are enabled, the sequencer records the prover on disk before it replies `accepted`. If the sequencer restarts and another prover reconstructs the same proof, the first prover keeps the credit. The record is one entry of about seventy bytes at the end of a log in the sequencer's `provers` directory, whatever the number of proofs that wait for a settlement; the log is written anew once most of it is about settled batches. A release from before this log does not start on that directory.

The sequencer credits the work when Solana settles the batches. A settlement earns either the standalone rate for one direct proof or the shares of the root tree. For example, a two-batch root pays for two children, one fold and one root, even if a standalone proof arrived later. Committee proofs count separately. The operator keeps the share of its own provers.

Once you are owed at least 0.001 SOL, the sequencer checks for payment every half minute. It records the transaction before sending it so it can resume an interrupted payment without paying twice.

**What a settlement pays is known before anybody proves.** `n` batches under one root cost `2n + 8(n - 1) + 8` times `prover_lamports`, and 2 more for each batch's proof for the committee, whatever provers do. All of that is paid out, each part to who made that proof, and no more (`split_range_pay_exact_conservation`). What the network's own provers made stays with the operator. Many keys earn what one earns for the same work (`sybil_split_neutrality`). A proof that no settlement used earns nothing: one of a batch that settled in another way after all, because Solana would have waited for the rest.

With `provers_share_fees = true` in `sequencer.toml`, the operator also shares the fees of batches it produces. This works even with a base work price of zero. The [quote](http-api.md#quoting-a-fee) measures each placed request separately, so two small proofs can each round up to one lamport.

1. Set aside the price of publishing one key set when there are void orders, and return any excess deposits to their payers. The refunds apply even with fee sharing turned off.
2. The carrier's share covers publication of the data, up to the fees left. The proof pool then takes the quoted proving cost and 200,000 lamports per ledger settled inside this batch, up to the remaining fees.
3. The producer earns `prices.seat_bps` of what remains in basis points, rounded down. On a producer network, the signers in the first certificate sealing the inputs split the rest by their stake when they sealed. Where the batch has no separate input seal, the producer uses the precommits in its lock and the earliest retained stake table of that predecessor under which the lock has a quorum. A later conviction does not redistribute a recorded payment. A member outside that certificate earns none of this share. A single-sequencer committee splits it equally. The journal rounds cumulative shares in roster order so the parts add up exactly.
4. The proofs used in settlement, including the committee proofs, earn whole lamports per unit of work. The division remainder stays with the carrier (`funded_pay_within_fees`). Work done by the network earns no outside payment.

The operator's `payer.key` funds the journal payments on Solana. The journal records credits by batch and address before settlement and pays them at the same threshold as proofs. The carrier's share is what the operator retains when it carries the settlement and collects the fees.

Fee sharing is off by default. It creates obligations even when the operator cannot recover the fees. A batch without a draw leaves its fees in the ledger. When a draw does create a reserved value exit, the vault pays the account that opened the settlement. Signing the batch alone earns no carrier payment. A different carrier does not inherit the producer's journal obligations.

The operator decides which jobs there are, and pays from its own purse: no contract holds it to the price.

An exit addressed to the 32 bytes `SSQ exit to whoever settled this` goes to the key that carried the check of the batch on Solana, whoever signs the settlement (`SettlerPay.settler_is_who_carried`). Anybody can pay for a batch that way, and a batch that draws the ledger's fees has one (`Step.draw`): it can name nobody else, so nobody signs it, and no more leaves than the ledger collected (`fees_held_or_drawn`).
