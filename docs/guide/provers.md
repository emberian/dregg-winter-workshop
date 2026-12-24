# Provers

A prover needs a key and nothing else: no address, no log, no Solana account. It asks a sequencer for a batch over a connection that it opens, proves it, and sends the proof back. Stop it at any time, and its job goes to another.

## Prove for a network

```sh
scripts/emit-all --for solana-squared-node panzk/solana-squared-l1     # localnet.md says what you need for it
cargo build --release --locked -p solana-squared-node

target/release/solana-squared prove \
  --sequencer https://<host>/node \
  --key-file prover.key
```

The key file is made if there is none, and the command prints its public key. Nobody has to know that key: a network that `keygen` made since 24 December 2026 takes proofs from everybody (`any_prover` in its manifest), through its public address if its [front](operating.md#face-strangers) names the sequencer. The public Devnet network of 23 December does not.

**A stranger's proof helps and never holds up.** The sequencer gives a stranger a batch that none of the network's own provers has at that moment, and those may take the same batch beside it. So a batch settles by whichever proof is there first, and where the network's own provers are gone, by the strangers'. What strangers send that is no proof is looked at three times in the length of a lease, 30 seconds, and then the batch is the network's own provers' until the lease is over.

An operator can name provers in `prover_keys`. Those are waited for like the network's own.

| Flag | |
|---|---|
| `--sequencer` | The network's public address, or its sequencer's. More than once for a network of many producers, which are asked in turn |
| `--vault` | Base58 or hex. Without it, the vault that the first address names |
| `--gpu` | Prove on a graphics card, in a build with the `vulkan` feature |
| `--threads` | How many threads to prove on. By default, as many as the machine has cores, and each keeps a core to itself while the prover runs |
| `--idle-s` | Stop after so many seconds without a job |

## On a graphics card

```sh
cargo build --release --locked -p solana-squared-node --features vulkan
target/release/solana-squared prove --gpu --sequencer … --vault … --key-file prover.key
```

The build compiles the shaders with the `glslang` release that `dsig-v2/crates/dsig-vulkan/shaders/GLSLANG_VERSION` names, and stops when it does not find it. It looks in `$GLSLANG`, then on `PATH`. The card has to offer compute subgroups of 32. A Radeon RX 6750 XT has run it, and no NVIDIA card has yet. The proof has the same bytes whether the processor or the card made it.

## Measure a machine

```sh
target/release/solana-squared prove-bench --room open --threads 8
target/release/solana-squared prove-bench --room open --gpu
```

It times a full batch, once for the committee and once for Solana, checks each proof, and sends nothing anywhere. `--profile` is the network's, which its `/status` names; the default is what `keygen` writes, `everyday80`.

A *room* is the shape a proof is made for: how many of each kind of action fit. A vault names one key, so it has one room. `keygen` makes a vault for the room `open`, since it is the smallest that takes every kind of entry of the queue. It has room for 20 transactions, 8 deposits, 16 exits and 2 new accounts. A full batch of it at `everyday80`, on one core of a Ryzen AI 9 HX 370 held at 4 GHz with nothing else on it (2026-12-24):

| Room | Proof | Size | Proved in | Memory |
|---|---|---|---|---|
| `open` | for Solana | 243 KB | 0.86 s | 0.8 GB |
| | for the committee | 709 KB | 1.7 s | 0.8 GB |

An empty batch takes as long as a full one. How much faster more cores make it was not measured on a quiet machine. The other rooms are `small`, `large`, `huge`, `queue`, `claims` and `span`: `prove-bench` times each. `docs/notes/proof-size.md` says where the bytes of their proofs go, at the profile `standard128`.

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
