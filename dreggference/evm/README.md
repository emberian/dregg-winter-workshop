# Vault liveness and proof costs

## Deploying the ETH payment wallet

The [payment contract](../lean/Dreggference/Evm/NativePayment.lean) accepts
the browser's [salted S03 proof](../../docs/notes/p3-salted-delivery.md)
at rate 8. The user deposits ETH with `depositEthAndCommit`. For a transfer,
the wallet submits `spendDelivered` to the router and publishes the new
root on the vault. A [full cash-out](../../docs/notes/p3-cash-out.md)
uses an empty memo and needs no publication. This is experimental testnet
software. The proof has no certified privacy tier. Deposits, withdrawals,
gas payers and transfer timing are public.

### Checking the Sepolia deployment

The [vault](https://sepolia.etherscan.io/address/0x8461d91c0f17cfb7945646b4a911ad92f7bfef40)
and [router](https://sepolia.etherscan.io/address/0xba7a2b51f7d4ab932fa1822690d0767524007d93)
were linked for Sepolia chain 11155111. The
[bootstrap transaction](https://sepolia.etherscan.io/tx/0x8658385f1a7202aef16640d0c0b84ebba4da17e72a0f7a210b8311ab2c9e7fdd)
completed at block 12,347,498. The twelve successful creation transactions
used 227,159,995 gas and cost 0.001634613045822253 test ETH. Four earlier
attempts with local gas limits failed and cost another 0.000074935222204950
test ETH. The fresh build begins at nonce 4 to account for those attempts.

To reconstruct the deployment record, run the following commands from
the repository root with solc 0.8.30 and a Sepolia RPC that serves
state at the deployment block. They send no public transactions.

```sh
work=$(mktemp -d)
scripts/emit-pool5 s03-sepolia "$work/modules"
cargo run --locked -p dreggference-p3 --bin pool5-plan -- "$work/modules" "$work/plan.json"
cargo run --locked -p dreggference-p3 --bin pool5-plan -- verify "$work/plan.json" "$RPC_URL" \
  0x8658385f1a7202aef16640d0c0b84ebba4da17e72a0f7a210b8311ab2c9e7fdd "$work/ethereum-deployment.json"
```

[`P3LocalLink.linkSepolia`](../lean/Dreggference/Evm/P3LocalLink.lean) links the
eleven modules and the vault; every runtime hash matches the record. The
verifier checks the bootstrap transaction's input against the plan, every
runtime at the receipt block, the vault configuration and the router callback.
The SHA-256 digest of the resulting `ethereum-deployment.json` is
`10012b2689d42d8a1f016629b41dde10996dcfe4817674cb884299f74a6f344a`, the
same as [the served record](../web/public/ethereum-deployment.json).

### Rehearsing a new deployment

The payment vault uses the depth-16 vault handlers with a restricted
selector table. Only the registered router can invoke the spend handler,
which checks initialization, the ETH asset, the known root, both nullifiers,
the transient proof authorization and the liability. ERC20 deposits,
flash fills and cross-chain actions are absent. The general vault used in
other experiments below has a larger interface.

The local rehearsal emits the modules from Lake, plans with
`pool5-plan`, deploys to a fresh loopback Anvil and settles from Chrome.
See [the dreggference-p3 README](../crates/dreggference-p3/README.md#reproduce-the-funded-run).

```sh
POOL5_CHROME=1 scripts/check-pool5-preproduction exit
```

A deployment schedule is a chain id, a deployer and a first nonce.
`scripts/emit-pool5 s03|exitp CHAIN DEPLOYER NONCE DIR` links the programs for it in
Lean ([P3LocalLink](../lean/Dreggference/Evm/P3LocalLink.lean) `linkAtomic`,
[ExitP](../lean/Dreggference/Evm/ExitP.lean) `linkAt`) and writes them with
`schedule.json`; `pool5-plan DIR plan.json`
([deployment.rs](../crates/dreggference-p3/src/deployment.rs)) plans from that
directory. Every router requires `CHAINID` to equal its chain id; in Lean,
`NativePayment.atomicWithExit_chain` and `configuredFor_chain` state that the
compiled router reverts on any other. The plan holds *unsigned*
transactions. Every transaction is a zero-value CREATE.
Addresses depend on the sender and nonces. Submit in the listed order
and verify the preceding receipt before advancing. If resuming, check
each mined address and runtime against the plan first.

**Local Osaka gas is not a Sepolia gas limit.** Sepolia may charge
substantially more for code storage. For example, the
[24,002-byte lookup table](https://sepolia.etherscan.io/tx/0x0e11cafb8d9742ba221124834bea2cf827144e4299cfc3cbf4c7fe2c6b015cb8)
cost 5,239,921 gas on Anvil and 37,321,687 on Sepolia.
Estimate each creation against the target network just before signing,
including the bootstrap after all its dependencies have landed.

```sh
cast estimate --rpc-url "$RPC_URL" --from "$DEPLOYER" --create "$DATA"
```

Take `DATA` from the plan entry whose nonce is the deployer's pending nonce.
Set gas limits with headroom and fee caps in the signer.
Leave the original plan unchanged for reproducible verification.

Eleven transactions install the linked verifier. The last installs a
[bootstrap](script/PaymentBootstrap.sol) that checks all eleven code
hashes, creates the vault, initializes it and checks its configuration
in the same transaction. The bootstrap then becomes a three-byte reverting
contract in the unused bridge slot. No separately callable initialization
step is needed.

After deployment, rebuild the plan and check the bootstrap transaction,
every runtime hash and the vault configuration at the receipt block. An
ExitP plan adds ten CREATEs after the bootstrap; give the last one's hash too,
and its runtimes are read at that block.
The reader rechecks that block's hash. Choose a sufficiently confirmed
receipt for publication. The verification command itself does not wait for
finality.

```sh
cargo run --locked -p dreggference-p3 --bin pool5-plan -- verify "$work/plan.json" "$RPC_URL" \
  "$BOOTSTRAP_TX" [$LAST_EXITP_TX] "$work/ethereum-deployment.json"
```

Serve the resulting `ethereum-deployment.json` under the site root and pin
the exact file's SHA-256 digest, lowercase without `0x`, in
`VITE_ETHEREUM_DEPLOYMENT_SHA256` at build time. The browser checks the
manifest, spend key and contracts. Previous vault deployments with a
different tree depth or key cannot supply this wallet's notes.

## Publishing a note

For a wallet depositing one note, call `depositEthAndCommit` or
`depositErc20AndCommit`. The parameters
match `depositEth` and `depositErc20`. The result is `(leafIndex, cm, root)`.
The root covers the new note and every earlier pending leaf. Both paths use
the same deposit logic and the same depth-16 frontier as the lazy calls.

For a group of payments already funded, append the notes and publish on the
last one. Flush a partial group immediately. A count threshold alone leaves
the last user waiting indefinitely. The contract has no timer that sends a
transaction. This also matters for leaves appended by spends and sweeps.

For lazy deposits, recover the note commitment from the logs
even if the note has no path yet. Use a published snapshot whose leaf count
is **greater** than the note's zero-based index. If none exists, any funded
account can call `commitRoot()`. Use the actual snapshot and its logged prefix
to build the path. Other leaves may arrive between the deposit and publication.
Later commits preserve previously known roots. A sender or sponsor still
needs to pay for inclusion. A third-party publisher can avoid linking a new
account to a deposit through its gas payment.

[Walk-away recovery](test/DreggFiWalkAwayExit.t.sol) exercises the lone-user
case with a cleartext witness verifier. It is a test harness. Never publish
the witness as a private spend.

## Measurements

The deposit measurement took receipts on a fresh Prague Anvil with the Lean vault runtime,
checked the root and count at every publication, and appended a one-note tail
after 128 deposits. Means below cover leaves 64 through 127, in gas per leaf.
A first-ever direct deposit with immediate publication cost 154,582 gas.

| ETH payment pattern | 1 | 4 | 16 | 64 |
| --- | ---: | ---: | ---: | ---: |
| Separate transactions, last deposit publishes | 98,350 | 59,065 | 49,852 | 47,701 |
| One payer funds all notes in one test bundle and publishes | 110,545 | 41,703 | 22,344 | 16,968 |
| Separate deposits plus a separate publication transaction | 126,328 | 66,060 | 51,601 | 48,138 |

Only the bundle combines funding in a single transaction. The other two rows
share the cost of publishing a root. The benchmark assumes no queue or
authorization protocol between unrelated payers.

## Proof boundaries

* [WHIR](../lean/Dreggference/Evm/WhirKeccakVerifier.lean) verifies an opening
  bound to a statement. On the n16 ZK fixtures, the Foundry transaction model
  fell from 2,796,116 to 2,550,762 gas at Johnson106 and from 3,445,320 to
  3,151,304 at Johnson128. The vault fixture costs 2,685,290 gas including
  settlement. Its proof demonstrates a polynomial opening. A spend verifier
  must also derive and check the claims required by the JoinSplit relation.
  Multiple evaluations of **one** committed table can share that opening.
* [The mixed Keccak benchmark](../../dsig-v2/crates/dsig-slab/examples/keccak_mix.rs)
  checks 42 full Keccak and six TurboSHAKE permutations per lane on random
  inputs, with masked gathers and a shared Standard128 opening. Both runs use
  4,096 words per lane. The two checks start with the same random input states.
  Midpoints occupy 1,050 additional words per lane in the checkpointed run.

| Lanes | GKR layers | Hidden proofs + opening, bytes | Counted Ext320 products | Carryless products |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 24 + 12 | 136,448 + 172,368 | 94,536 | 1,676,746 |
| 1 | 12 | 51,752 + 130,320 | 64,128 | 1,310,637 |
| 16 | 24 + 12 | 147,088 + 241,608 | 128,408 | 2,306,226 |
| 16 | 12 | 55,592 + 240,872 | 103,011 | 1,905,506 |

The operation counters cover native verification. Vectorized products may
only appear in the carryless count. These numbers exclude the surrounding
JoinSplit relation and outer framing. The 16 lanes share a prover.

## Complete native JoinSplit

The [browser and native prover](../crates/dreggference-wire/src/evm_joinsplit.rs)
uses the same two inputs, three commitments and eleven public fields as the
vault. The proof includes the ordinary rows, public wiring, all segments of
each Keccak permutation, and one hiding opening. Direct verification is
implemented in Rust and Wasm. The deployed EVM proof interface cannot verify
this wire yet. Do not submit it as a spend.

The [Lean circuit](../../panzk/lean/PanZk/Pool/Pool5JoinSplitEvmPorts.lean)
retains 859 ordinary words, one shared zero, 42 full permutation slots of 67
words and six shorter slots of 42. That is 3,926 words instead of 29,059.
The second block of each note takes its eight capacity words directly from
the previous output. [Layout proofs](../../panzk/lean/PanZk/Pool/Pool5JoinSplitEvmPortsLayout.lean)
cover every emitted port address and relate their equations to the spend
theorem. The theorem assumes satisfied rows and correct checkpoint equations.
Serialization, Rust decoding and the cryptographic verifier are separate obligations.

All three schedules use one bit per GKR pack, one shared gather, Standard128 and
18 grinding bits. Removing the packed multiplication messages and three
redundant gathers saves 591 mask slots. That leaves 834 for JSP1. At 20 committed
variables the bank needs 5 × (834 + 40) = 4,370 words. After alignment it
occupies 4,416 words. The padded table uses another 4,096. The small
schedule provides 9,216 usable words.

[JSP2](../../panzk/lean/PanZk/Pool/Pool5JoinSplitEvmPortsQuarter.lean)
appends 90 states of 25 words each to that same table. Keccak-f uses
rounds 0–5, 6–11, 12–17 and 18–23. TurboSHAKE occupies the last two
segments. All eight boundary evaluations share one gather. Lean derives
the original port equations from these six-round equations. The logical
8,192-word table has a zero tail. Tiling commits only 6,176 live words.
The 538 mask slots (99 rows, 40 wiring, 399 permutation) need a 2,944-word
aligned bank, leaving 96 usable words. JSP2 uses its own transcript domain
and the JSPQ wire tag. Fast and Small retain JSP1 and JSPF.

| Two funded inputs, self-submitted statement | Fast | Small | Quarter |
| --- | ---: | ---: | ---: |
| Committed bits | 2^21 | 2^20 | 2^20 |
| Encoded base symbols | 2^18 | 2^23 | 2^23 |
| Queries | 174 | 58 | 58 |
| Ordinary rows including tag + wiring | 5,480 B | 5,480 B | 5,640 B |
| Hidden Keccak | 28,032 B | 28,032 B | 16,032 B |
| Opening in the seeded test | 131,392 B | 72,608 B | 71,984 B |
| Complete native proof | 164,904 B | 106,120 B | **93,656 B** |

The larger code domain of Small and Quarter takes more proving time and
memory. Its [Lean certificate](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean)
checks the conditional opening bound at the exact query count and proximity
witness. This certificate does not establish whole-protocol security.

The [single-stage codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs)
omits five base symbols per distinct query. The final polynomial evaluation
and the fold challenges determine five linear equations over GF(2^64).
The verifier selects pivots from the public matrix, reconstructs the missing
symbols, and still checks every leaf hash and fold. Rank failure is an error.
No pivot indices travel on the wire.

Fixed bytes total 33,512 + 16,240 for Small and 21,672 + 16,240 for Quarter. At most 58
different groups of 59 transmitted words cost 27,376 bytes. At depth i,
at most min(2^i, 58) nodes of the height-17 tree are occupied. Summing twice
the occupied parents minus the occupied children gives at most 644 siblings
of 48 bytes each. Thus Small is bounded by 108,040 B and Quarter by
**96,200 B**. An experimental Quarter envelope repeats all 11 public fields
because the vault forwards a digest. Add these 352 bytes, round up to whole
ABI words and add the 388-byte spend header for at most 96,964 calldata
bytes before the Ethereum transaction envelope.

The vault's 131,072-byte proof cap is a local policy. The
[Geth legacy pool](https://github.com/ethereum/go-ethereum/blob/master/core/txpool/legacypool/legacypool.go)
applies its 128 KiB limit to the entire encoded transaction.
[EIP-7825](https://eips.ethereum.org/EIPS/eip-7825) sets the Osaka per-transaction
gas limit to 16,777,216. The [calldata floor](https://eips.ethereum.org/EIPS/eip-7623)
sets a minimum transaction charge. Take the maximum of the ordinary transaction gas and this floor.
The seeded small proof alone implies a floor of 4,246,270 gas including
the transaction base, before any ABI bytes.

## Settlement experiments

None of these components exposes a receipt selector. The first three
use a common seeded JSPQ fixture. The partial checks take intermediate
values as inputs. They cannot be composed by trusting the caller to choose
those values.

| Check | Measured execution gas | Scope |
| --- | ---: | --- |
| [Statement](test/Jsp2Statement.t.sol) | — | Shares the vault's packed digest function. Returns the exact 509-byte slab transcript input and checks the opening header. |
| [Merkle opening](test/Jsp2Tree.t.sol) | 25,468,274 | 58 expanded leaves, 591 sibling digests, 648 internal hashes. The caller supplies indices and root. |
| [Polynomial terminal](test/BinPcsTerminal.t.sol) | 5,787,453 | Replays six folds and eight tail rounds, absorbs 257 coefficients and evaluates the low polynomial. The initial transcript, sigma, weight evaluation and remaining PCS checks are separate. |
| [50-byte native control](test/Jsp2Keccak400.t.sol) | 374,728 | Lean runtime, two native hashes, 58 expanded leaves and 591 synthetic 50-byte siblings. [Scope and reproduction](../../docs/notes/optimization-pass.md). |
| [Native hash experiment](test/Jsp2PairBench.t.sol) | 320,320 | Same expanded records and sibling strings. Two domain-separated Keccak-256 calls per hash produce a different 48-byte root checked against Rust. |
| [Prime-field public inputs](test/Jsp2WhirPublic.t.sol) | 1,887,110 | n14 Johnson128 ZK WHIR opening plus public subcube check. Opening alone costs 1,767,394 in the same runtime. |

The [joined native row experiment](../../docs/notes/joined-row.md) uses a single Rust fixture and Lean RowTree and RowFold runtimes. Its 11.16M gas measurement covers the opening suffix and quotient.

[QuarterInstrument](test/QuarterInstrument.t.sol) joins the original tree and terminal with statement and wire reconstruction. Regenerate the runtimes including Jsp2Expand and the seeded fixtures as above, then run
`forge test --offline --use 0.8.30 --match-path 'test/Quarter*.t.sol' -vv`.
The [measurement note](../../docs/foundations/gemini-calibration.md) lists the fixture pins and remaining obligations. This test has no payment authority.

**Direct route.** The native hash experiment changes the hash and
implementation together. It does not establish a security bound, create a
new full commitment or fix binary-field arithmetic costs. Even a free
Merkle check leaves an expensive binary polynomial verifier.

The [prime-field fixture](../crates/dreggference-wire/src/jsp2_whir.rs)
splits each 64-bit word into two 32-bit limbs. The 44 public words occupy
88 cells padded to 128. The other 6,132 words bring the total to **12,392
cells**, fitting a 2¹⁴ table. The [verifier](../lean/Dreggference/Evm/Jsp2WhirPublic.lean)
pins folds 5/3/2 with 25/17/15 queries. A challenge derived after commitment
binds the public prefix. A valid opening for a different first limb fails
the public check. The private rows remain unconstrained.

The [calldata model](../crates/dreggference-wire/src/jsp2_whir.rs) batches
all 180 six-round segments with sign-encoded bits and the current Libra
degree padding. The direct GKR messages take 90,720 B. Sharing column
corrections and splitting χ into AND and XOR gives 79,440 B, or 75,717 B
with 61-bit packing. Adding the existing 43,136 B opening puts even that
packed sample at **4,750,370 gas** on the Osaka calldata floor alone. This
uses seeded masks over zero summands to model byte frequencies. It excludes
wiring, mask claims, bit decomposition and execution.

Exact-degree messages could take 59,520 B plus 13,680 B of mask sums and
evaluations in the current format. The [Lean simulator bijection](../../dsig-v2/lean/Dsig/Crypto/HalfDimRingSwitch.lean#L833)
already allows arbitrary degree with uniform polynomial masks, invertible
2 and ρ, fixed challenges and equal starting and final claims. The
`exact_degree_shared_opening` test converts coefficient vectors of degrees
four and six to power-point tables and checks both mask evaluations and
the public prefix in one native WHIR opening. This two-product sample takes
44,400 B with three explicit claims. Each claim at n14 includes a 560 B
point and a 40 B value, so a full design should also batch the claims.
A full proof still needs to enforce degrees, relate the implemented
mask distribution to the simulator, and establish hiding of intermediate
claims and the composed Fiat–Shamir protocol. Run both experiments with
`cargo test -p dreggference-wire --features evm-whir-fixtures --lib -- jsp2_whir:: --nocapture`.

Keep the binary proof as the complete local spending check. Evaluate WHIR
as an EVM option by proving a six-round Keccak segment over the same
commitment, including limb ranges, bit operations, wiring and selectors.
Require rejection of an incorrect intermediate state with correct public
inputs. Measure the incremental calldata and execution gas including changes
to the shared opening. Recompute the table size once the extra witness cells
are known. Compare a single spend against the [receipt budget](COMPARISON.md#target-for-the-terminal-verifier)
before counting any batching savings. Johnson128 and Standard128 use
different security accounting.

**Recursive route.** The [tree subproof](../crates/dreggference-wire/tests/jspq_recursive_tree.rs)
constrains the real 880 Keccak-p12 permutations and their wiring. On the
seeded path it uses 47,546 words and 22,006 rows. Its transparent outer proof
costs 4,464 + 49,776 + 170,320 = **224,560 B**, excluding the public
reconstructed fibers (29,696 B) and indices. The client verifier still
derives the queries and reconstructs the omitted words on the host.
A single tree wrapped this way expands the proof. Test shared openings
across independent children, including the one-child case, and account for
the constraints needed to reconstruct the transcript and fibers.

[Fixed-point recursion](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
checks the leaf on the host and samples fresh public-matrix evaluations.
[DAG PCD](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) extracts deferred
claims but passes an empty sumcheck list in that path. Bind child spend
statements, ordered state transitions, verifier checks and the terminal
opening. Measure the total for independent clients, including all
authentication, certification and settlement calls.

See [the comparison and wallet coverage tracker](COMPARISON.md) for the
reference workload, remaining protocol features and measurement boundaries.

## Packing verifier arithmetic into 256-bit words

Three experiments use different units. The PikkuFold numbers are receipts.
The other two compare isolated execution costs and keep the original hashes
and field arithmetic. Their Solidity probes are test code.

| Work measured | Before | After | Where to reproduce |
| --- | ---: | ---: | --- |
| PikkuFold s128_lrp_n28, Osaka Anvil transaction | 16,069,743 | 12,949,738 | [Verifier](../lean/Dreggference/Evm/PikkuFoldVerifier.lean) and [four fixtures](../../docs/map/MAP.md) |
| JSPQ tree, same expanded 60,000 B opening | 25,468,274 | 9,025,306 | [Four parallel TurboSHAKE permutations](test/Jsp2Swar.t.sol) |
| BinPcs terminal evaluateLow only, 255 products | 2,537,825 | 1,472,631 | [Four-bit tables](test/BinPcsSwar.t.sol) |

In PikkuFold a scalar unrolled convolution with delayed modular reductions
already took the n28 fixture to 13,165,563 gas. Packing two 49-bit coefficients
128 bits apart saved the remaining 215,825. The emitted runtime shrank from
17,294 to 16,740 B. [Arithmetic checks](../lean/Dreggference/Evm/PikkuFoldMulKat.lean)
cover 64 basis pairs and two dense cases.

The tree probe checks the original 48-byte root and took 9,983,226 gas as a
standalone Osaka Anvil transaction. It still consumes expanded records and
caller-supplied indices. The polynomial probe packs five 64-bit output limbs
into two words, with 84-bit spacing. Every pair in a round shares one challenge
table. The measurement includes table creation and compares with the isolated
span in the existing runtime. Adding these probes' standalone gas figures
would double count call overhead and omit the rest of the spend.

```sh
# From dreggference/evm
forge test --offline --match-path 'test/{PikkuFoldVerifier,CohortPrefix,Jsp2Swar,BinPcsSwar,TensorTree}.t.sol' -vv
```

## Sharing a path across four tables

[TensorTree](test/TensorTree.t.sol) opens four public 512-byte slices at
each of the same 58 Quarter positions. Both layouts send the indices once,
use the same 118,784 B of data and use two native Keccak calls per digest
with address and layout tags. The sparse fixture fills unopened subtrees
with addressed digests. These roots differ from the TurboSHAKE roots above.

| Layout | Wire incl. roots | ABI calldata | Execution gas | Osaka Anvil receipt |
| --- | ---: | ---: | ---: | ---: |
| Four trees | 234,304 B | 234,404 B | 1,648,535 | 9,315,740 |
| One tuple per leaf | 149,056 B | 149,156 B | 455,448 | 5,915,990 |

Each of three eliminated trees saves 591 siblings and one root, all 48 B.
The [transaction floor](https://eips.ethereum.org/EIPS/eip-7623) determines
both receipts. These savings cannot be added to the SWAR result. If a reader
only needs one plane, one separate tree costs 59,968 B on this wire. The
tuple still costs 149,056 B. Three separate planes cost 176,192 B, so three
is the break-even count for this shape when choosing between the two fixed
layouts. A custom grouping can do better for a predictable subset.

The probe tests authentication against supplied roots, including byte changes
and plane swaps. It omits proving, state binding, private masks and deriving the
positions. Shared positions must follow from the protocol. Independently
sampled proofs cannot acquire this property by changing serialization.
The current Quarter fixture already has one tree. See the
[tensor experiments](../../docs/foundations/tensor-openings.md) for a real
pair of tables sampled together.

## Replaying the checks

Contract bytecode and binary proofs are local build outputs. From the
repository root, generate the contracts, the four PikkuFold cases and
the seven JSP2 inputs before running the corresponding Foundry suites.

```sh
(cd dreggference/lean && lake exe emit-dreggfi-evm)
DSIG_THREADS=2 cargo run --locked --profile test -j2 -p dsig-lattice-pcs --example emit_pikkufold_keccak_kats
JSP2_FIXTURES="$PWD/dreggference/evm/test/fixtures" DSIG_THREADS=2 cargo test --locked -j2 -p dreggference-wire --features evm-fixtures,evm-whir-fixtures --lib -- jsp2_whir::public_prefix evm_joinsplit::tests::quarter_opening --test-threads=1
```

For the separate WHIR suite, see
[the generator](../../dsig-v2/crates/dsig-whir/examples/evm_whir_fixtures.rs).
With those fixtures available locally, run

```sh
(cd dreggference/evm && forge test --match-path 'test/DreggFi*.t.sol')
(cd dreggference/evm && forge test --match-path test/WhirKeccakEvmBench.t.sol -vv)
cargo run --release -p dsig-slab --example keccak_mix --features dsig-binfield/opcount,dsig-field/opcount
```


To regenerate and test the depth-16 proof, run

```sh
(cd panzk/lean && lake build PanZk.Pool.Pool5JoinSplitEvmPortsLayout && lake env lean --run Pool5EvmPortsEmit.lean /tmp/d16.jsp)
gzip -dc dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16.jsp.gz | cmp - /tmp/d16.jsp
(cd dsig-v2/lean && lake build Dsig.ConcreteSecurity.EvmJoinSplitPlan)
cargo test -p dreggference-wire --features evm-proof --lib -- evm_joinsplit pool5_joinsplit_evm --test-threads=1 --nocapture
cargo run -p dsig-slab --example evm_rates
```

Regenerate the quarter descriptor and EVM test vectors in this order.
Use the seeded randomness only for these fixtures.

```sh
(cd panzk/lean && lake build PanZk.Pool.Pool5JoinSplitEvmPortsQuarter && lake env lean --run Pool5EvmPortsEmit.lean --jsp2 /tmp/d16-q.jsp)
gzip -dc dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16_q.jsp.gz | cmp - /tmp/d16-q.jsp
export JSP2_FIXTURES="$PWD/dreggference/evm/test/fixtures"
cargo test -p dreggference-wire --features evm-fixtures --lib -- evm_joinsplit::tests::quarter_opening --nocapture
cargo test -p dreggference-wire --features evm-whir-fixtures --lib -- jsp2_whir --nocapture
cargo test --release -p dreggference-wire --features evm-fixtures --test jspq_recursive_tree -- --ignored --nocapture
(cd dreggference/evm && forge test --match-contract '(Jsp2.*|BinPcsTerminal)Test' -vv)
```
