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

# Census of the Firedancer fixtures

`test-vectors-txn.tsv` and `test-vectors-block.tsv` are the output of
`solana-lift-census` (`solana-lift/lean/SolanaLiftCensus.lean`) over
`txn/fixtures` and `block/fixtures` of `firedancer-io/test-vectors` at
b69ffda57cc9032162d548ec93c1ba5eb088dcd2 (ar-lean-svm `PINS`), checked
against `../programs/spl_token.so` (p-token 1.0.0, sha256
`8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697`). The
exe decodes with ar-lean-svm's own readers (`Pb.decode`,
`TxnTest.parseTxn`, `parseAcct`, `Txn.lookupKeys`, `Txn.isSigner`,
`Txn.isWritable`). Its module doc lists each condition and the leaf
hypothesis it stands for.

Run on hbox in `/tank/lanes/solana-lift-census` (a copy of the solcons lane's
built ar-lean-svm with this exe added):

    solana-lift-census txn   test-vectors/txn/fixtures   spl_token.so out/txn.tsv
    solana-lift-census block test-vectors/block/fixtures spl_token.so out/block.tsv

Columns: `source` (fixture file), `index` (transaction in the fixture),
`signature` (first, base58), `pre_state` (`transaction` when the accounts are
the transaction's own pre-state, `block_start` for later transactions of a
block), `outcome` (the fixture's recorded effects: executed, transaction
error, instruction error and its index, compute units), `instrs`,
`top_level` (`program:first data byte` per top-level instruction),
`token_ix` (index of the SPL Token instruction, `-` when the token program is
only an account of the transaction), `tag`, `data_hex` (first 64 bytes),
`accounts`, `verdict` (`match_<shape>`,
`match_<shape>_with_other_programs`, `miss_<shape>`, or `not_top_level`;
the shape is TransferChecked for tag 12 and Transfer otherwise), `reasons`
(every failed condition), `program_elf_sha256` (of the token program account
in the fixture).

Results:

| | txn fixtures | block fixtures |
|---|---|---|
| files (all decoded) | 7,736 | 611 |
| transactions | 7,736 | 448 |
| naming the SPL Token program among their keys | 83 | 0 |
| ... with a top-level SPL Token instruction | 10 (15 instructions) | 0 |
| top-level Transfer (tag 3) | 2 | 0 |
| top-level TransferChecked (tag 12) | 0 | 0 |
| exact match | 0 | 0 |
| token program account holding the p-token ELF | 0 | 0 |

The 15 top-level instructions: 6 CloseAccount, 5 MintTo, 1
InitializeAccount, 1 InitializeMultisig and 2 Transfer. The two Transfers:

* `18e7c0deb52e6454ac1eaeff9cf34dad1fc39035_2159910.fix`: misses only by
  naming a fourth account and by its program ELF (sha256 `5e7818b7…`, an
  older 134,080-byte spl-token build). It is the nearest fixture, delivered in
  `../vectors/` with a full account listing. It is a fuzzer input, not a
  mainnet transaction.
* `missing_fee_payer_f762e5455952.fix`: names no accounts; the token program
  account is owned by the upgradeable loader with empty data.

In the 15 rows with a top-level instruction, the token program account holds
one of four spl-token builds, all 134,080 bytes and none of them p-token
(sha256 `5e7818b7…`, `7b44674b…`, `822f8708…`, `fc7c676f…`), or, in
`missing_fee_payer_f762e5455952.fix`, no data. The 611 block fixtures hold
no SPL Token transaction at all. Of `instr/fixtures`, the directories that
run sBPF programs (`vm-programs`, `unknown`, `bpf-loader`, `bpf-loader-v2`,
`-v3`, `-v4`) have no fixture whose program is SPL Token: a byte search
for its id found 17 fixtures that name it, and the program field of each is
another program (read with a throwaway script, not with this exe). The other
directories (`compute-budget`, `precompile`, `system`, `vote`, `zk_sdk`)
hold native-program fixtures and were not fetched.
