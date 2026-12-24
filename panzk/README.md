# panzk

The virtual machine whose runs the workshop proves, what is built on it, and [Solana²](../docs/guide/README.md).

The machine (`SemVM`) has no instruction set to decode. A program is a *book* of straight-line regions, compiled in Lean from a small language or lifted from other bytecode, and its calls, hashes, products and memory are links between regions. Lean has the compiler and the theorem that an accepted run is a run of the source.

## What is where

| Crates | |
|---|---|
| `solana-squared-node` | The nodes of a Solana² network, and the operator's command line |
| `panzk-zkvm` | The machine's prover and verifier (`sem_vm`), Solana²'s ledger (`solana_squared`), `.zolean` certificates (`zolean`), durable cells (`bushel_host`) |
| `panzk-passkey`, `panzk-passkey-wasm`, `panzk-passkey-vectors` | That a passkey signed, without showing which: the proof, in a browser, and its test vectors |
| `panzk-zktls` | Statements about records of TLS 1.3, and receipts of what a server answered |
| `panzk-unimodular-clearing` | Orders on baskets of goods, cleared at one price a good, with a certificate |
| `panzk-voleith`, `panzk-xorand` | VOLE in the head, for circuits of AND and XOR |

| Lean, in [`lean/PanZk`](lean/PanZk) | |
|---|---|
| `Zkvm` | The machine, its compiler and program logic, recursion, and Solana²'s rules |
| `ZkLean` | Lean's kernel as a book, and upgrades admitted by a proof |
| `HolMeta`, `OpenTheory`, `ZkHol` | The same for HOL |
| `Pancake`, `Compile` | The language Pancake and its verified compiler to regions |
| `Bushel`, `Authmesh`, `Pool`, `Passkey`, `ZkTls`, `WitnessedCall`, `ToolCall` | Cells and capabilities, the shielded pool, and what is proved of the outside world |

## Read on

* [Solana²'s documentation](../docs/guide/README.md): run it, build on it, what is proved. [Its specification](docs/SOLANA_SQUARED.md) has each theorem with the Rust that follows it.
* [`docs/PASSKEY.md`](docs/PASSKEY.md), [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md) and [`docs/VOLEITH.md`](docs/VOLEITH.md): specifications with measurements.
* [`docs/DRIFT_LEDGER.md`](docs/DRIFT_LEDGER.md): where Lean and Rust say a thing twice.
* [How the workshop's layers fit together](../README.md), and what each rests on.

[`AGENTS.md`](../AGENTS.md) says how to emit the generated files, without which nothing here builds, and how to check a change.

## License

[AGPL-3.0-or-later](../LICENSE).
