# Provers

A prover needs a key and nothing else: no address, no log, no Solana account. It asks a sequencer for a batch over a connection that it opens, proves it, and sends the proof back. Stop it at any time, and its job goes to another.

## Prove for a network

```sh
scripts/emit-all --for solana-squared-node panzk/solana-squared-l1     # localnet.md says what you need for it
cargo build --release --locked -p solana-squared-node

target/release/solana-squared prove \
  --sequencer https://<the operator's sequencer> \
  --vault <the vault's address> \
  --key-file prover.key
```

The key file is made if there is none, and the command prints its public key. The operator adds that key to `prover_keys` in `sequencer.toml` and restarts the sequencer. Until then the sequencer refuses the prover. The public Devnet network takes no outside provers yet.

| Flag | |
|---|---|
| `--sequencer` | More than once for a network of many producers, which are asked in turn |
| `--vault` | Base58 or hex |
| `--gpu` | Prove on a graphics card, in a build with the `vulkan` feature |
| `--idle-s` | Stop after so many seconds without a job |

## On a graphics card

```sh
cargo build --release --locked -p solana-squared-node --features vulkan
target/release/solana-squared prove --gpu --sequencer … --vault … --key-file prover.key
```

The build compiles the shaders with the `glslang` release that `dsig-v2/crates/dsig-vulkan/shaders/GLSLANG_VERSION` names, and stops when it does not find it. It looks in `$GLSLANG`, then on `PATH`. The proof has the same bytes whether the processor or the card made it.

## Measure a machine

```sh
target/release/solana-squared prove-bench --room small --runs 3
target/release/solana-squared prove-bench --room open --gpu
```

It times a full batch, once for the committee and once for Solana, checks each proof, and sends nothing anywhere.

A *room* is the shape a proof is made for: how many of each kind of action fit. A vault names one key, so it has one room. Measured on eight threads of a machine that other builds were using, so take the times as upper figures:

| Room | Actions | Proof | Proved in |
|---|---|---|---|
| `small` | 4 | 195 KB | 1.1 s |
| `large` | 28 | 242 KB | 7.8 s |
| `open` | 20 transactions, 8 deposits, 16 exits, 2 new accounts | 278 KB | 8.2 s |
| `huge` | 108 | 307 KB | 9.5 s |
| `span` | 1,032 | 380 KB | 79 s |

`docs/notes/proof-size.md` says where the bytes go. `keygen` makes a vault for the room `open`, since it is the smallest that takes every kind of entry of the queue.

## What a prover can do wrong

The sequencer checks a proof as the committee and Solana do. The worst that a prover can do is waste its own lease, and then it is passed over for that batch while others ask. A lease does not get longer by asking again.

A batch of a vault that takes proofs has two to be made: one that the committee checks before it signs, and one for Solana. The sequencer lends both at once, so two provers make them side by side, and the batch settles sooner by the shorter of the two. One prover makes them one after the other, and does not wait for the certificate between them.

A job holds the batch before it is published. The answers are not encrypted by this protocol, so an operator who takes provers from outside puts TLS or an SSH tunnel in front of the sequencer.

## The requests

| Request | |
|---|---|
| `GET /v1/prover/lease?wait_ms=N&book=B` | A job, at once or within `N` ms, 25,000 at most. `B` is the digest of the prover's step book in hex. A prover whose program has another gets 409 and an error that names both: build the prover from the network's own commit. `{"ok": {"prover_id", "profile", "job"}}`, with `job` null when there is none |
| `POST /v1/prover/submit` | The proof. `{"ok": "accepted"}`, or `{"error": …}` with what is wrong with it |

Both are signed by the prover's key for one vault, method, target, body and time. The two clocks may be a minute apart. `solana-squared-node/src/prove.rs` has the bytes.

## Getting paid

An exit addressed to the 32 bytes `SSQ exit to whoever settled this` goes to the key that carried the check of the batch on Solana, whoever signs the settlement (`SettlerPay.settler_is_who_carried`). Anybody can pay for a batch that way. No node makes that exit by itself, and the sequencer has no price for a proof.
