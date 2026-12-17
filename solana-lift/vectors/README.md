# The nearest fixture to the Transfer leaf in firedancer-io/test-vectors

No fixture in `firedancer-io/test-vectors` at
b69ffda57cc9032162d548ec93c1ba5eb088dcd2 is an exact match for the leaf
(`SolanaLift.Refine.transfer_bpfExecute`), either as Transfer (tag 3) or as
TransferChecked (tag 12). This directory holds the nearest one, unchanged.

| | |
|---|---|
| repository | https://github.com/firedancer-io/test-vectors |
| commit | b69ffda57cc9032162d548ec93c1ba5eb088dcd2 (pinned in ar-lean-svm `PINS`); the file was last changed in bcbb075b, "regenerate fixtures with alpenglow and prerequisites hardcoded", 2026-10-27 |
| path | `txn/fixtures/18e7c0deb52e6454ac1eaeff9cf34dad1fc39035_2159910.fix` |
| file here | `18e7c0deb52e6454ac1eaeff9cf34dad1fc39035_2159910.fix`, 204,827 bytes, sha256 `c80faa894d2cedb470713fe239379dda6ba101d8524d0f22f5edfe99fb503eee` |
| format | protobuf `org.solana.sealevel.v1.TxnFixture` (input `TxnContext` in field 2, effects in field 3), as `Svm.Harness.TxnTest` reads it |
| first signature | `4hxU9486F3hbz9ihqH355FjsF5mBeXuN9aNKeTqYTNooBVgaEuZXFt8jjEFWeanTEQaoJ6ixUFbYrLKCjojnvXgK` |

## Origin: a fuzzer input, not a mainnet transaction

The `<sha1>_<n>.fix` name is the fuzzer corpus naming, and the content shows
the transaction was constructed. The fee payer holds 16,674,082,018,540,395,447
lamports. The SPL Token program id is one of the four signers (no one holds a
key for it). Instruction 0 calls a LoaderV4 program at
`1111111111111111111111111117a29yz`, which the fuzzer also made up. The
recorded run fails at instruction 0 (`txn_error=9`,
`instr_error=31`, `instr_index=0`), so the Transfer never runs. The token
accounts themselves carry real mainnet data: the mint is
`Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB`. No slot can be recovered.

## The transaction

v0 message, 4 signatures (keys 0-3 sign), 1 readonly signed, 1 readonly
unsigned, one address lookup table supplying key 6. Two top-level
instructions:

| # | program | accounts | data (hex) |
|---|---|---|---|
| 0 | key 5 `1111111111111111111111111117a29yz` (LoaderV4) | [5, 1] | (empty) |
| 1 | key 3 SPL Token | [4, 6, 2, 3] | `0383a8171e00000000` (Transfer, amount 504,866,947) |

Accounts as loaded, from `solana-lift-census show` (key, signer, writable as
`Svm.Txn.isSigner` / `Svm.Txn.isWritable` compute them):

| key | address | signer | writable | owner | lamports | data length |
|---|---|---|---|---|---|---|
| 0 | `EtQbD6sB9jt7qa4z5qoGA7441Sb743XY9AgfeDTeNeiK` | yes | yes | System | 16674082018540395447 | 0 |
| 1 | `1111111111111111111111111117a29z1` | yes | yes | LoaderV4 (executable) | 12952560 | 1733 |
| 2 | `CehhFEGPzNB8EEHpAHvs4vak6uTPYa1yzTRzjeYpM73h` (Transfer authority) | yes | yes | System | 890880 | 0 |
| 3 | `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` | yes | no | BPFLoader2 (executable) | 934087680 | 134080 |
| 4 | `9nbzzgSihEg4P7khfDek2oexoBWi9BrxbqNjfHKmSY8T` (source) | no | yes | SPL Token | 2039280 | 165 |
| 5 | `1111111111111111111111111117a29yz` | no | no | LoaderV4 (executable) | 59535840 | 8426 |
| 6 | `Gjufi2NCUkgEoGgkJmjmASQgsxPhJQSD4CNrK2bst4J6` (destination, from the lookup table) | no | yes | SPL Token | 2039280 | 165 |

Token account fields (offsets of the 165-byte layout):

| | mint | owner field | amount | delegate | state | native | close authority |
|---|---|---|---|---|---|---|---|
| source | `Es9vMFrz…wNYB` | `CehhFEGP…M73h` (= key 2) | 504,866,947 | none | initialized | no | none |
| destination | `Es9vMFrz…wNYB` | `AaZkwhkiDStDcgrU37XAj9fpNLrD8Erz5PNkdm4k5hjy` | 7,171,828,766 | none | initialized | no | none |

## What it violates

The census checked every condition of the leaf. The instruction meets all of
them (tag 3, 9 data bytes, distinct accounts, source and destination
writable SPL Token accounts of 165 bytes with the same mint, initialized,
not native, no delegate on the source, authority signs and is the source's
owner field, its data length 0 is not 355, amount positive and equal to the
whole source balance) except:

1. `TransferCall.count`: the instruction names four accounts, not three; the
   fourth is the SPL Token program itself.
2. The program: the token program account holds a 134,080-byte ELF with
   sha256 `5e7818b7543062cea594cf75b43b01da378ae10a1ab741b9d60825ee044a2ef1`,
   not p-token 1.0.0 (`solana-lift/programs/spl_token.so`, 108,600 bytes,
   sha256 `8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697`),
   which `SolanaLift.Refine` certifies.

It also has a non-ComputeBudget top-level instruction (instruction 0, which
fails), and its signer set and fee payer balance mean it is no mainnet
transaction.

Reproduce: `solana-lift-census show <this file> ../programs/spl_token.so`
(see `../census/README.md`).

## Run records of mainnet slot 482,658,242 (`slot482658242/`)

Interpreter runs of transactions of mainnet slot 482,658,242 as `svm-test dump-tx` (ar-lean-svm,
branch `svmexec/trace-stats`) wrote them from the captured block, whose replay by Svm matches the
bank hash: format SVMRUN02 (`SolanaLift.Path.RunDump.Run.parse`). Captured data; nothing here
regenerates them. `solana-lift-mixed lift` reads them (`scripts/artifacts.tsv`, jobs `solift/cpi-*`).

| file | run | sha256 (first 16) |
|---|---|---|
| `tx167-run2.bin` | transaction 167, run 2: SPL Token, called by CPI from the Raydium CLMM swap, 112 instructions | 4cd70058506ae9b9 |
| `tx167-run3.bin` | transaction 167, run 3: SPL Token, the swap's second CPI, 105 instructions | 10f95b99eefea9f5 |
| `tx104-run0.bin`, `tx244-run0.bin`, `tx528-run0.bin`, `tx56-run0.bin` | the first run of each of four failing transactions: one program, one path, 357 instructions, error code 1 | d880208cc966a1b5, 8df7a8d885ba47e0, 00ede893b8c16f72, 01208c650a29a9c8 |
