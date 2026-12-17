# Census of the benchmark mainnet blocks

What it would take to have a leaf for each transaction of two mainnet blocks,
read from what the runtime model recorded when it replayed them.

## Source

`/Users/ember/dev/ar-lean-svm/bench/results/20261121T123354Z_post-ed25519-perf-baseline.json`
(sha256 `442295ac5a8cd08a2389987a10cd7a7ee536945dffe6f26611e802ff8cb50e27`),
the newest run in ar-lean-svm at 23b1d07. It was written by
`svm-test bench` (`Svm/Harness/Bench.lean`, `Bench.run`) on host `9i` at
ar-lean-svm commit 75a30888, replaying the Firedancer block dumps named in
`ar-lean-svm/bench/blocks.json` (slots 459690635 and 459691084; slot
459690636 has no transactions). The bank hash matched on both blocks. The
dumps themselves are not on this machine or on hbox.

Rows are in the order the model executed the transactions.

## `bench-txns.tsv`

One row per transaction: 446 for slot 459690635 and 1,106 for slot 459691084.

| column | meaning |
|---|---|
| `slot` | block slot |
| `index` | position in the block as replayed (`i` in the JSON) |
| `sig_prefix` | first 8 bytes of the first signature, hex (`sig`) |
| `stage` | `executed`, `fees_only`, `noop` or `rejected` (`stage`) |
| `ok` | 1 if the transaction succeeded (`ok`, i.e. no error) |
| `cu` | compute units consumed (`cu` = limit minus units left) |
| `cu_limit` | the transaction's compute-unit limit |
| `accounts` | number of account keys after loading, lookup tables included |
| `instrs` | number of top-level instructions |
| `programs` | the distinct top-level program ids, first 8 bytes hex, in order of first appearance (`Bench.programs`; `lookup` would mean a program id from a lookup table, and none occurs) |
| `program_names` | the same list with known ids named (`program-prefixes.tsv`); unknown ids stay as their prefix |
| `leaf_class` | see below |

`leaf_class` is assigned from `program_names` alone:

* `spl_token_only`: every top-level program is SPL Token or ComputeBudget,
  and SPL Token is among them.
* `no_cpi_programs`: every top-level program is one whose instructions run
  without invoking another program (System, ComputeBudget, SPL Token
  (p-token), Memo, Vote, Stake, the signature-verification precompiles,
  AddressLookupTable). Transactions with no instructions also fall here.
* `cpi_programs`: every top-level program is named and at least one of them
  can invoke others (Token-2022, AssociatedToken, AMMs and so on).
* `unnamed_program`: at least one top-level program id is not in
  `program-prefixes.tsv`.

The data does not say which instruction a transaction runs (no instruction
data) or whether it actually performed a cross-program invocation; the class
is a bound from the program set, not an observation.

## `bench-summary.txt`

Per block: transactions and successes per `leaf_class`, the count of each
top-level program set (with successes), and the number of transactions naming
each program at top level.

| slot | transactions | ok | spl_token_only | no_cpi_programs | cpi_programs | unnamed_program |
|---|---|---|---|---|---|---|
| 459690635 | 446 | 246 | 1 | 22 | 108 | 315 |
| 459691084 | 1106 | 354 | 2 | 28 | 184 | 892 |

The three `spl_token_only` transactions are slot 459690635 index 44
(`b4a7900759f76c00`, 3 instructions, 482 CU) and slot 459691084 indices 109
(`306dc570cb61607a`, 2 instructions, 255 CU) and 121 (`92dd3b1bc2bc4728`,
3 instructions, 482 CU). Which SPL Token instruction they run is not in
this data.

## `program-prefixes.tsv`

The table of known program addresses used for names: 8-byte hex prefix, name,
base58 address.
